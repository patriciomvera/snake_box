import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2488221 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (lf 1351717) (lf 1712209) (lf 132507057873125)) (node (node (lf 5435957257) (lf 139652339056726) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 48934106603545) (lf 1040503)) (node (lf 10256777031044749778962) (lf 12550824099) (lf 139103053717661) (lf 3293443)) (node (lf 103914654638229) (lf 55530236715013) (lf 1062975421309026468) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (lf 125906229436579) (lf 6107603027) (lf 132507192090855)) (node (lf 10134659219) (lf 3288637453) (lf 123709622493337) (lf 17114833147)) (node (lf 101715631349909) (lf 846777897163571348) (lf 140202699612375) (lf 3162383)) (node (lf 10805829787) (lf 1026937276964839556) (lf 9076870068535266164902) (lf 3440961))) (node (node (node (lf 40133852274697) (lf 3244417) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794660253730) (lf 12544200349672429731860) (lf 132507192074417)) (node (lf 46731190542357) (lf 16040452267) (lf 14832853203) (lf 139105000063164)) (node (lf 50031738740763) (lf 67623924883483) (lf 1013431976714764496) (lf 3522841)) (node (lf 53328528777241) (lf 128107132035271) (lf 132506789404873) (lf 3227987))) (node (node (node (lf 5167620109) (lf 116560312827956) (lf 5167620109) (lf 5167620109)) (lf 10920940892388331929608) (lf 103367511432038939215151126) (lf 811091)) (node (lf 99516071190661) (lf 132503030849705) (lf 105180088500219139439820828) (lf 1148553160883421374)) (node (lf 18143888236557) (lf 139100906021021) (lf 15504007331) (lf 3408169)) (node (lf 1008894837687255184) (lf 1925339) (lf 15906726059) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 6778298403) (lf 123709085556937) (lf 132507057823949)) (node (node (lf 11879456905) (lf 1966192) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 53332287332425) (lf 17114783975)) (node (lf 86871620378770) (lf 1387137825643986964) (lf 1826911) (lf 3416479)) (node (lf 6936696433977169445004) (lf 11953868503918762827780) (lf 57731273252903) (lf 3473719))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 12470404365078758055954) (lf 132507192058031)) (node (lf 12013723795) (lf 1351139265060569100) (lf 977398781112287384) (lf 17114816747)) (node (lf 119309428072601) (lf 3422871575) (lf 1144036915530088606) (lf 3293455)) (node (lf 10671579287) (lf 14362935495) (lf 57731273498697) (lf 3227973))) (node (node (node (lf 9740205152083120300036) (lf 116558433779736) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127005338427555) (lf 121510330785989) (lf 1085498367919587536)) (node (lf 46731190509573) (lf 1450033) (lf 14967070875) (lf 2089087)) (node (lf 120407194837147) (lf 1414197357163397146) (lf 1013430876934635680) (lf 3391773)) (node (lf 53328528744465) (lf 119311039013061) (lf 132506789388457) (lf 3473749))) (node (node (node (lf 253969) (lf 1474612) (lf 253969) (lf 253969)) (lf 97318121824393) (lf 122610110882003) (lf 2056439)) (node (lf 117108525670533) (lf 1466419) (lf 123709890977949) (lf 1040481)) (node (lf 51129505521685) (lf 138551150198940) (lf 13134568226422340206660) (lf 3522857)) (node (lf 6644097059) (lf 5167947789) (lf 1941613) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 132506252353737) (lf 1135039063399416012)) (node (lf 14027202705) (lf 129205167022243) (lf 12691792317210438467608) (lf 8389615723)) (node (lf 48930482233353) (lf 1387137825643986964) (lf 12913153249393756520478) (lf 3514795)) (node (lf 8117414157133615890572) (lf 125908377215173) (lf 108203214782563847118569510) (lf 3391803))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 14698602707) (lf 140203773452463)) (node (lf 1220629) (lf 7449468967) (lf 6376104027) (lf 16846119099)) (node (lf 7969822186296669536392) (lf 170432221560854) (lf 123710025212113) (lf 3211543)) (node (lf 14966579351) (lf 99135754527527676485877828) (lf 57731273269289) (lf 3490121))) (node (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 990910679573217476) (lf 1085497268139327664)) (node (lf 99516071190675) (lf 401449) (lf 51133398294557) (lf 140204578693311)) (node (lf 120407194820755) (lf 7010609527555859234970) (lf 6778806307) (lf 3522845)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 1049465172316979368) (lf 3408215))) (node (node (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (lf 128104447385737) (lf 8191327264458147414166) (lf 2056419)) (node (lf 1237015) (lf 3557187603) (lf 123709890928845) (lf 1729451534465237088)) (node (lf 10478164982626875818004) (lf 401441) (lf 13134568224772871192612) (lf 3457325)) (node (lf 12013838499) (lf 14832771277) (lf 62129722662989) (lf 3195235)))) (node (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (lf 6778298373) (lf 1008921229187940496) (lf 62129856897071)) (node (lf 1812127763) (lf 3288686629) (lf 123709622509769) (lf 8523833435)) (node (lf 10330573015638421454856) (lf 103916265447589) (lf 123710025195679) (lf 3178761)) (node (lf 2080595991) (lf 117111747289221) (lf 9076870068535266394310) (lf 3522875))) (node (node (node (lf 22541666164741) (lf 3359103) (lf 22541666164741) (lf 22541666164741)) (lf 6912548903) (lf 1744981) (lf 111225344864161882050265136)) (node (lf 46731190509587) (lf 12819243183) (lf 6376087579) (lf 1711436586065690716)) (node (lf 32437673631771) (lf 12416614568) (lf 123709890961617) (lf 3408153)) (node (lf 2214846493) (lf 114912455614661) (lf 62129453998121) (lf 3260747))) (node (node (node (lf 900803498022609028) (lf 125355600674856) (lf 900803498022609028) (lf 900803498022609028)) (lf 57727649128457) (lf 990910679573102740) (lf 974899)) (node (lf 117110136283283) (lf 925745) (lf 68725718556749) (lf 1148555360443678942)) (node (lf 981871590655615122) (lf 9224218816401005428890) (lf 15504023779) (lf 3211559)) (node (lf 123705863905425) (lf 876635) (lf 7181459499) (lf 3227993))) (node (node (node (lf 1140957193) (lf 1736788) (lf 1140957193) (lf 1140957193)) (lf 8560081976655523119240) (lf 9076798001593970114710) (lf 1859763)) (node (lf 47830836387863) (lf 3959840803) (lf 123709890863261) (lf 3219847)) (node (lf 88521223397525) (lf 55530505183301) (lf 130307497435301) (lf 3391797)) (node (lf 15235080355) (lf 13758931085) (lf 8389501029) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 2751766563) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 5436088337) (lf 1835104) (lf 5436088337) (lf 5436088337)) (lf 3959808043) (lf 53332287348809) (lf 7986798679)) (node (lf 87421443301523) (lf 12550824083) (lf 139103053652125) (lf 3326211)) (node (lf 121508719763613) (lf 55531042086981) (lf 1062977070777794724) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 5704933395) (lf 140203907735787)) (node (lf 10403094675) (lf 1351106279309082636) (lf 119311307448473) (lf 16980599019)) (node (lf 101715094446217) (lf 828761849185206420) (lf 140202699612319) (lf 3211535)) (node (lf 10805829783) (lf 1630279) (lf 9076870067985174806694) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 92369177608216) (lf 40134926016521) (lf 40134926016521)) (lf 96218610196643) (lf 12544182333624451366932) (lf 132507191877809)) (node (lf 29138736029701) (lf 12819226791) (lf 16846135515) (lf 139104999932092)) (node (lf 10404368998033204142098) (lf 1414162721943142426) (lf 1013431976714764448) (lf 3195163)) (node (lf 2214830097) (lf 128107668906183) (lf 132506789404841) (lf 3375445))) (node (node (node (lf 9887797112474236461060) (lf 123157382692916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331913224) (lf 103367511405016791359471638) (lf 811059)) (node (lf 117108257235077) (lf 132503030800529) (lf 105181121531399715726917660) (lf 9408965512754617893054)) (node (lf 51129505521691) (lf 139100905971869) (lf 15772442787) (lf 3424553)) (node (lf 1335331) (lf 15705260236) (lf 16040943787) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (lf 3557105701) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 14026940553) (lf 138554572243056) (lf 14026940553) (lf 14026940553)) (lf 102816082649251) (lf 53332287332377) (lf 17114783959)) (node (lf 117658348617879) (lf 169328347856932) (lf 53332690034775) (lf 3424517)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 108203214782563847118798918) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 1026919682362613922) (lf 14430150867) (lf 140203907735727)) (node (lf 14161207443) (lf 1433647) (lf 1008925627905540248) (lf 17114816731)) (node (lf 6789122479188201341064) (lf 7986274327) (lf 1843297) (lf 3326223)) (node (lf 12819095707) (lf 15436677319) (lf 57731273498665) (lf 3375433))) (node (node (node (lf 92919001325701) (lf 125354526933016) (lf 92919001325701) (lf 92919001325701)) (lf 95668787273890) (lf 121510599237829) (lf 1085498367919587504)) (node (lf 46732801187861) (lf 401455) (lf 9224371956933029675162) (lf 8523735135)) (node (lf 102814874558611) (lf 105016045559979) (lf 1859683) (lf 3440925)) (node (lf 6509830169) (lf 128107668971721) (lf 128108474212521) (lf 3490133))) (node (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 101716705222821) (lf 122610110881991) (lf 2023651)) (node (lf 117110136348821) (lf 434227) (lf 139103053766869) (lf 1024113)) (node (lf 51129505521677) (lf 140200551866543) (lf 13134568226422340206628) (lf 3195179)) (node (lf 6644129827) (lf 7315628109) (lf 62129722712165) (lf 3342687)))) (node (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 123709085524113) (lf 1135037413930598604)) (node (lf 7674638256168252833928) (lf 102266259726498) (lf 123709622509781) (lf 8389615707)) (node (lf 10330320810210796666888) (lf 169328347742228) (lf 12913288357932669026334) (lf 3522821)) (node (lf 1302559) (lf 117111478853765) (lf 108203214782563297027211302) (lf 3440955))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (lf 2751782947) (lf 14430134419) (lf 1080995317913796782)) (node (lf 15944596496403) (lf 11142328842871013457958) (lf 6241869907) (lf 2072701)) (node (lf 7969822190145161576584) (lf 1396180759026647062) (lf 123710025212065) (lf 3227927)) (node (lf 14966841503) (lf 99135754527523827993837576) (lf 62129454227529) (lf 3162443))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 57727112241189) (lf 990910679573217428) (lf 1007735)) (node (lf 117108257235091) (lf 3288670225) (lf 53332555767837) (lf 140204310388927)) (node (lf 120409073901723) (lf 9224227824150620029098) (lf 7181492323) (lf 3490079)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 1080992019110232232) (lf 3473751))) (node (node (node (lf 1433759) (lf 1638472) (lf 1433759) (lf 1433759)) (lf 101716705222793) (lf 9076798002144061571222) (lf 2056403)) (node (lf 1677910035) (lf 483379) (lf 139103322218709) (lf 3162371)) (node (lf 10478164982626875817996) (lf 21475229728) (lf 13134568226422339960868) (lf 3522861)) (node (lf 15235063971) (lf 15906513101) (lf 7584194661) (lf 3375461)))) (node (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 1080978823225868432) (lf 13503521126143666995246)) (node (lf 5570224147) (lf 3288686605) (lf 123709622509721) (lf 8523833403)) (node (lf 10330573015638421438472) (lf 103916265447573) (lf 140202833862871) (lf 3211529)) (node (lf 6375596059) (lf 125908377182341) (lf 9076870068535266394278) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (lf 3154436131) (lf 46734814781461) (lf 132507192107241)) (node (lf 46732801122323) (lf 16040468655) (lf 6107586587) (lf 139105067180221)) (node (lf 32437539397651) (lf 12416614552) (lf 123709890961569) (lf 3424537)) (node (lf 2214846489) (lf 119310502125765) (lf 132506789404901) (lf 3342667))) (node (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (lf 10920688686960707141640) (lf 1761367) (lf 1007715)) (node (lf 86321931657349) (lf 3288670225) (lf 51132995575837) (lf 1148555360443678910)) (node (lf 981886983952621714) (lf 9224227823600260169882) (lf 15772459235) (lf 3227943)) (node (lf 725166411895472272) (lf 181426532859980) (lf 16040960235) (lf 3490139))) (node (node (node (lf 2214731789) (lf 126458199326806) (lf 2214731789) (lf 2214731789)) (lf 8560118005452542083208) (lf 1777753) (lf 1728691)) (node (lf 5838675991) (lf 12550840499) (lf 139103322218653) (lf 3227907)) (node (lf 103914654638235) (lf 42336097181701) (lf 1062977070778040516) (lf 3424565)) (node (lf 12013887651) (lf 15906611405) (lf 7315693645) (lf 3506533))))) (node (node (node (node (node (lf 141839281831940) (lf 3457383) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969251) (lf 53331750363153) (lf 139104127639781)) (node (node (lf 10805715085) (lf 1867876) (lf 10805715085) (lf 10805715085)) (lf 3959775267) (lf 53332287348761) (lf 974951)) (node (lf 118207768879251) (lf 837768498751226002) (lf 8265136760400524181660) (lf 3350935)) (node (lf 103914386137229) (lf 46734412128261) (lf 1892455) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 6107619411) (lf 132507192090799)) (node (lf 12013707411) (lf 1351139265060618276) (lf 123709622395033) (lf 16980599003)) (node (lf 119307280490633) (lf 846776247694688404) (lf 140202699579551) (lf 3244303)) (node (lf 12819112095) (lf 56630687899719) (lf 1908841) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774371) (lf 12544200348022960848916) (lf 132507057856721)) (node (lf 46730922074117) (lf 16040452263) (lf 14832853147) (lf 1139548160517701820)) (node (lf 10404369013426501148690) (lf 1414197357163462698) (lf 1013431976714698912) (lf 3277083)) (node (lf 6509830173) (lf 119310502125705) (lf 128108608430249) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 125356405981236) (lf 112710479126669) (lf 112710479126669)) (lf 97318121824421) (lf 103367511432038939215052822) (lf 679987)) (node (lf 117110136316053) (lf 97318457376912) (lf 123709890978005) (lf 1040509)) (node (lf 51129237069845) (lf 103916332548252) (lf 1053968771944571042) (lf 3457321)) (node (lf 2617548835) (lf 1679437) (lf 15772442795) (lf 3244383)))) (node (node (node (node (lf 10872832132) (lf 3211631) (lf 10872832132) (lf 10872832132)) (lf 2751766533) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 11879587985) (lf 2064508) (lf 11879587985) (lf 11879587985)) (lf 129204361715875) (lf 48933972287513) (lf 16577781975)) (node (lf 117658348609682) (lf 169328347856916) (lf 53332690001951) (lf 3449251)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 108203214782563847118798886) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 1026919682161262724) (lf 14698586323) (lf 140203773485287)) (node (lf 12013756563) (lf 7449485359) (lf 1008925627771322520) (lf 17114816699)) (node (lf 7969714099905612644488) (lf 170427658059798) (lf 106389051217826615441096736) (lf 3424531)) (node (lf 14966579355) (lf 15436792007) (lf 62129454243913) (lf 3408201))) (node (node (node (lf 110512261111941) (lf 1245208) (lf 110512261111941) (lf 110512261111941)) (lf 126455515512999) (lf 119311307415701) (lf 1085498367919390896)) (node (lf 46732801122309) (lf 3288719401) (lf 1810525) (lf 14093884496544902529118)) (node (lf 120407060603027) (lf 105016045559963) (lf 6913040483) (lf 3473693)) (node (lf 6509830161) (lf 8560262142083443769540) (lf 132506789159081) (lf 3539285))) (node (node (node (lf 148437157003280) (lf 1523770) (lf 148437157003280) (lf 148437157003280)) (lf 97318121808009) (lf 122610110881943) (lf 2023635)) (node (lf 117110136283269) (lf 3959857203) (lf 121510733455517) (lf 1024097)) (node (lf 51129237020685) (lf 140200551866527) (lf 107598382910851810972958756) (lf 3391789)) (node (lf 11208532131) (lf 100344827939109294114897932) (lf 7315742821) (lf 3375457)))) (node (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (lf 3557072901) (lf 132505178546321) (lf 1957999)) (node (lf 1204243) (lf 128654538793122) (lf 119311441764553) (lf 8389615675)) (node (lf 10330573015638421454868) (lf 103915996995749) (lf 123710025195735) (lf 3547567)) (node (lf 2214846487) (lf 125907571875973) (lf 128108608413863) (lf 3473723))) (node (node (node (lf 22541129293829) (lf 3473789) (lf 22541129293829) (lf 22541129293829)) (lf 3154452519) (lf 14698569875) (lf 1144045712696983726)) (node (lf 29138736029715) (lf 11879702699) (lf 6241869851) (lf 8389615709)) (node (lf 7969822190145161560200) (lf 170432221462550) (lf 123710025179345) (lf 3277079)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 62129454227497) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 57727649128487) (lf 972894631594852500) (lf 974947)) (node (lf 99516339626131) (lf 7583703081) (lf 53332555702301) (lf 140204310257855)) (node (lf 120409073868947) (lf 9224227824150620029082) (lf 6913024035) (lf 3522847)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 1925227) (lf 3490135))) (node (node (node (lf 11678236816) (lf 138551887888456) (lf 11678236816) (lf 11678236816)) (lf 6789194545579406164104) (lf 9076770979996205891734) (lf 2056371)) (node (lf 47830433718291) (lf 417827) (lf 123709890928797) (lf 3187075)) (node (lf 10478164980977407000588) (lf 1613893) (lf 130307497681093) (lf 3440943)) (node (lf 11476983971) (lf 14832738501) (lf 8389533805) (lf 3391845)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063587) (lf 1728595) (lf 13503584177088541573166)) (node (lf 5570256915) (lf 7315267627) (lf 119311441666201) (lf 8255266875)) (node (lf 88520954929301) (lf 103915996881045) (lf 123710025162911) (lf 3227913)) (node (lf 6375596055) (lf 954875284611965060) (lf 8781695141208057757862) (lf 3375425))) (node (node (node (lf 40134925950981) (lf 3408255) (lf 40134925950981) (lf 40134925950981)) (lf 6912532515) (lf 51132995510293) (lf 132507192107217)) (node (lf 15944596496389) (lf 11745452199) (lf 104576584825608357357961242) (lf 139104127525053)) (node (lf 50029725442067) (lf 12416516248) (lf 123709890896033) (lf 3473689)) (node (lf 6509830175) (lf 110514274869385) (lf 128108608659657) (lf 3457357))) (node (node (node (lf 1946296333) (lf 1376296) (lf 1946296333) (lf 1946296333)) (lf 10920940892388331929636) (lf 52232775720983) (lf 1007699)) (node (lf 99516339658901) (lf 7583703081) (lf 68725718556701) (lf 1148555360443547838)) (node (lf 1286173) (lf 103916399665309) (lf 15369789603) (lf 3309863)) (node (lf 1008894837821505688) (lf 1794253) (lf 15906726115) (lf 3539291))) (node (node (node (lf 2214731785) (lf 131955757547606) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123400) (lf 53332287348821) (lf 1126035161941164210)) (node (lf 5838659603) (lf 12148170915) (lf 139103053717709) (lf 3252619)) (node (lf 103914386186389) (lf 55531042054213) (lf 1062977070778040484) (lf 3473717)) (node (lf 15235113123) (lf 14832738445) (lf 8389501005) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 3557072931) (lf 12396716473473078755344) (lf 139104396091621)) (node (node (lf 10805715081) (lf 1884262) (lf 10805715081) (lf 10805715081)) (lf 7181131819) (lf 48934106505241) (lf 974935)) (node (lf 118208171548823) (lf 1482805) (lf 9298154428528259072156) (lf 3391749)) (node (lf 121508719730829) (lf 55531042021381) (lf 57731273482279) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 5839151123) (lf 140203907735783)) (node (lf 10403111059) (lf 1351139264657915916) (lf 1008925627905638600) (lf 16980598971)) (node (lf 119307817394313) (lf 846777897163456660) (lf 1008928926708973726) (lf 3260687)) (node (lf 14966595743) (lf 127008023060679) (lf 62129454243941) (lf 3178821))) (node (node (node (lf 9740205143287027277828) (lf 109961363914776) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005338443943) (lf 12544200349672429617172) (lf 132507057660081)) (node (lf 46732801155093) (lf 16040583343) (lf 14967070931) (lf 139104060407996)) (node (lf 102815008792731) (lf 1414197357163462682) (lf 1013431976446263456) (lf 3375389)) (node (lf 2214797329) (lf 128106595147913) (lf 132506789388489) (lf 3424597))) (node (node (node (lf 112160656171140) (lf 131953475846196) (lf 112160656171140) (lf 112160656171140)) (lf 92919941079177) (lf 103367511432038389123694614) (lf 13651140118577370775602)) (node (lf 99516339626117) (lf 131953275027600) (lf 139103322218715) (lf 1040497)) (node (lf 18143888187405) (lf 138551150198964) (lf 1876069) (lf 3506473)) (node (lf 2886000675) (lf 6241755205) (lf 9224444023324234498218) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 6778331173) (lf 132505178579089) (lf 1080994218402152652)) (node (node (lf 14027071633) (lf 2080894) (lf 14027071633) (lf 14027071633)) (lf 129205167055019) (lf 53332287234073) (lf 2056315)) (node (lf 1253401) (lf 1387137825643986964) (lf 69825364451415) (lf 3482023)) (node (lf 8117414155484147122316) (lf 112713432342661) (lf 108203214755541699262988326) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026919682362613892) (lf 14295916691) (lf 140203773485231)) (node (lf 7748434236364146507923) (lf 3154468903) (lf 1794139) (lf 16846250171)) (node (lf 7969822190145161576596) (lf 170432221560870) (lf 123710025212121) (lf 3490067)) (node (lf 12819095703) (lf 1646665) (lf 62129454243881) (lf 3457353))) (node (node (node (lf 92919001391241) (lf 1277980) (lf 92919001391241) (lf 92919001391241)) (lf 126455515504802) (lf 121510330671253) (lf 1085498367650955440)) (node (lf 86321931657363) (lf 7583703087) (lf 68725718605909) (lf 140204578824383)) (node (lf 120409073885339) (lf 103916399583387) (lf 7181475939) (lf 3490077)) (node (lf 87046200935750735069642768) (lf 7969930299079227113608) (lf 1080992019110461640) (lf 3359063))) (node (node (node (lf 1302673) (lf 125357748158536) (lf 1302673) (lf 1302673)) (lf 128105521160357) (lf 9076798002144061571270) (lf 2023603)) (node (lf 6641530511650192507012) (lf 3557187619) (lf 139103053766813) (lf 925793)) (node (lf 10477894764999764770828) (lf 105015844126878) (lf 13134550210374361710628) (lf 3440941)) (node (lf 11476967587) (lf 14027432133) (lf 8389501035) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 6778429477) (lf 132506252353681) (lf 62129856929895)) (node (lf 1812111379) (lf 128655344124075) (lf 119311441764505) (lf 8523833451)) (node (lf 10330573011789929414664) (lf 103915996995733) (lf 140202833862875) (lf 3383707)) (node (lf 6375612447) (lf 125908377247941) (lf 131407143297191) (lf 3506491))) (node (node (node (lf 40133315338245) (lf 3539325) (lf 40133315338245) (lf 40133315338245)) (lf 56628003282983) (lf 981902380739747986) (lf 1974385)) (node (lf 46730922074131) (lf 11879702695) (lf 8255168603) (lf 8389501021)) (node (lf 1269787) (lf 101716973658265) (lf 123710025113761) (lf 3375385)) (node (lf 18144022470681) (lf 99135754527527676485861384) (lf 57731139051561) (lf 3244363))) (node (node (node (lf 756688309946753156) (lf 123156577386536) (lf 756688309946753156) (lf 756688309946753156)) (lf 57727112241161) (lf 990909030104334484) (lf 974931)) (node (lf 117108525670547) (lf 401425) (lf 68725987057693) (lf 140203773386943)) (node (lf 837756402579759250) (lf 9224227824150619963546) (lf 13060772241828668530722) (lf 3178785)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 7315742763) (lf 3539287))) (node (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 8560118009301034123428) (lf 9076798002144061472918) (lf 1859795)) (node (lf 2080579607) (lf 417811) (lf 139103322218701) (lf 3195139)) (node (lf 10478164982626875768844) (lf 46734412161093) (lf 128108474179749) (lf 3375413)) (node (lf 12013854883) (lf 15906480325) (lf 68726792429645) (lf 3424613)))) (node (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 5839167571) (lf 13503584176538450182190)) (node (lf 82814444134824463330082835) (lf 7315218469) (lf 123709622493385) (lf 8255135803)) (node (lf 88520954912905) (lf 846777897163571364) (lf 140202833862815) (lf 3178765)) (node (lf 10551960966121102983190) (lf 1026932878649892996) (lf 9076843046387410583718) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (lf 6912598055) (lf 12544200349672429731908) (lf 132507192107185)) (node (lf 29139004497941) (lf 12819226795) (lf 14967087323) (lf 139105000063196)) (node (lf 50031738724379) (lf 1531963) (lf 123709622460577) (lf 3490073)) (node (lf 2214830105) (lf 119311039013063) (lf 128108608659625) (lf 3178833))) (node (node (node (lf 1946263557) (lf 109963242962996) (lf 1946263557) (lf 1946263557)) (lf 10920940888539839889416) (lf 103367511432038939215151174) (lf 1007667)) (node (lf 117108525703317) (lf 7583703057) (lf 105181121531399715726983244) (lf 1148555359906676926)) (node (lf 18143888236565) (lf 139100906021045) (lf 15772475619) (lf 3375401)) (node (lf 1008894837821505680) (lf 1925325) (lf 16846266603) (lf 3178845))) (node (node (node (lf 3288473609) (lf 1753174) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034107016) (lf 48934106603593) (lf 2023543)) (node (lf 5838725143) (lf 12148170899) (lf 121510330736797) (lf 3285391)) (node (lf 121506572230805) (lf 46734143692805) (lf 1044961022799544484) (lf 3506485)) (node (lf 8338730055520019054755) (lf 8707854109071898083468) (lf 110016824881924623630630988) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x384448c21d0019 0xc7c190889381a2 0x225e1c88450912b 0x226623086650661) (w 0x226e277850307c5 0x3244ec0d10019 0x1d244fc21d0446 0x1de2450c1d703a2)) (q (w 0x1e0c19848a39062 0x105c171864e914b 0x22a6386877a914f 0x1eda455c4f30d7d) (w 0x141ed86fb104a 0x1bc038836e915b 0x139c27b83e2915f 0x22ce41887c49163))) (q (q (w 0xf8a45ac0f10661 0x1e8a45bc4eb09fa 0xbac18647a38e2a 0x22ee21884789173) (w 0x1df445ec8170ff1 0x1bea460c56b117f 0x1c8a37dc0050dfa 0x1403686f71056)) (q (w 0x17c09d81390dfb 0x1e82461c17702e2 0x7cc2b248c5904e 0x231e41d878283e7) (w 0xdcc19788c98f3a 0x232e34282d10472 0x19f23ffc83b0ffd 0x105c2a248cd886a)))) (q (q (q (w 0x20be418882e919f 0x1f2a468c2ed0619 0x22a441947cb8e22 0x234e17686b9061a) (w 0x194246ac2110615 0x17a435c48d78592 0x236e0fa824e91b3 0xc2a46ec2170615)) (q (w 0x1c1439548df8416 0x3ac192470580da 0x1c8441487188e57 0x199a470c06d0092) (w 0x76403a48e39036 0x34c217845291cb 0x23a63e5877e91cf 0x1de4475c8310e71))) (q (q (w 0x23be31e854491db 0x1e02478c42b08dd 0x209c3c347818e2a 0x23ce21584728f0f) (w 0x23d611082290019 0x23de0d480a70211 0xbfc47cc2fd0019 0x20e641d883891f7)) (q (w 0x1e3247ec137068d 0x209c401478d8e2a 0x23fe21584749007 0x1b0a480c4f308a5) (w 0x13d422949038a02 0x241e41587b4920b 0x242603683db0e46 0x242e3c1883b0e6d))))) (q (q (q (q (w 0xf6a486c8c70ebd 0x1a40008145050e 0xa22487c7b50e86 0x9ea144c3d9027e) (w 0xf662e58337044a 0x2172488c49d10fd 0x3940984913866e 0x1e7c1b949159226)) (q (w 0xaa43b689178e12 0x1f400a801107d6 0x128c098491980fe 0xf6442a491b81ca) (w 0x21c243bc91b10ee 0x21c6429886f0b92 0x247643285c710cd 0x1d2248fc3d91109))) (q (q (w 0x4448c8177122e 0x246603f807d0026 0x1be43b58289121e 0x248603580030e62) (w 0x1dbc3fbc8270fed 0x249615485711247 0x169c15489230ad9 0x2ba2b6c54d0be6)) (q (w 0x34c0064927885e 0x24ae25188789253 0x24b620883ad07a9 0x77a497c4110a91) (w 0x9f409982e700e6 0x24c42e588849263 0x224c43249319256 0xd94363886a9267)))) (q (q (q (w 0x4c449983d910d7 0x894437493384f6 0x1294441486f90be 0x9ec4378933126b) (w 0x24de19b88689267 0x21cc48f85cb10c9 0x213442e89371266 0x13340ae84dd09a6)) (q (w 0x24dc49848658bd2 0x215448a88509263 0x21cc495893110a3 0x17fc26f86370a56) (w 0x17fe20883d489bf 0x218c433891d1259 0x9ea42ac92b10ee 0x215642a887110de))) (q (q (w 0x24741d6892b0bfd 0x217e42f886310ce 0x215642f833710a9 0xeb449585c70bfd) (w 0x214c42b885910b6 0x137c26b85f510aa 0x135e2c2845b02ba 0xe442e582250b05)) (q (w 0x21244258843108a 0x17a443284d7108e 0x137e20f866689af 0x21ac2fac21d1139) (w 0x2222421c27b0262 0x24ac49b88430b9a 0x2134439892b10a2 0x15342b685f909be)))))) (q (q (q (q (q (w 0x51419f834109ae 0x9043ef880b0e8a 0x1ee43ac86f50dfe 0x243c1ed86f90f66) (w 0x133425a85e90bae 0x1de40bb82a90612 0x1c2440d87490eda 0xdcc3ce879f0e2e)) (q (w 0x44018800f0006 0x1dc00a8013002e 0x57403f807d006e 0x248408089190656) (w 0xcc01a83290002 0x3c4118806900d6 0x135e48f88688683 0xc3b58289121d))) (q (q (w 0x246c43c400380d6 0x1464265428990d2 0x34069813089bf 0x228c3cf45198946) (w 0x5da184c3730612 0x1dba384c70d0e96 0x344190476b904e 0x36449347df85fe)) (q (w 0x1db6418876c9017 0x206e1b982a30f3e 0x11ca3a1c82b0e85 0x211628d88438d16) (w 0x1f400a80111035 0x1d321a0c34100fe 0x206e0bb8771102e 0x1152423c41f0885)))) (q (q (q (w 0x212633b855d1252 0x2ba425c6a3116d 0x19e42ae800d01a2 0xfbc1d048518cee) (w 0x114a429c3d507a6 0x134c3844855885a 0x1c2622188830f8e 0xaa242bc4a5083a)) (q (w 0x206e2fc84dd1036 0x15ca42cc2f3065d 0x216e2fc82a91246 0x15b6444856d110d) (w 0x225242fc21d063d 0x7b41164863866e 0x2162432c27f04fa 0x1d1408081450d0e))) (q (q (w 0x1ee437c86ff0e62 0xfac2eb83db0006 0x5dc15482a3096a 0x1c343c1874b0ede) (w 0xc4c3bb877b0e2e 0x5400980110002 0x1fc03e803300d2 0x87c00640038682)) (q (w 0xd0641887f4828b 0x1d421f5c8170ee1 0x1f340bb85d78e2a 0x1d46387877c8e8b) (w 0x1dbe15c81a500e9 0x1dee3fc88170f91 0x9e23c1c8bf0add 0xe442bf47f58486))))) (q (q (q (q (w 0x20d640b883490cf 0x24ac43085f50261 0x89443445f5926e 0x4c2430c93704fe) (w 0x110a435c27f1126 0x220c20f84d30e8a 0x21ac23d84a51222 0x14642fa886110ca)) (q (w 0x24dc13f827d03da 0x1d340bb451990e6 0x22343b884dd0e1e 0x15f42f486070552) (w 0x2214434828910a2 0x11ec25287088beb 0x116c20f83ad10a6 0x1ed437c87310202))) (q (q (w 0x24942fd85ed07b6 0x91409f88870a9a 0x3441af800d10da 0x246c4468323063e) (w 0x21a4144881b11f6 0xadc17385f50ace 0x1a400a800104f6 0x146449b807f0066)) (q (w 0xdc03e80f1026e 0x4400b801300ee 0x215a000c00f0062 0x34409880af08f6) (w 0x21a414488fb113e 0x3c409b89370002 0x4400b801300fa 0xdc439800f0062)))) (q (q (q (w 0x172c2b688848003 0x443985cd0b8a 0xdc00a80170022 0x1a3423a400180fe) (w 0xc0004069874e 0xe31386da8003 0x1afa28cc6a10d7d 0x76a2fac3f707ea)) (q (w 0x1be62a08549034e 0x2132384c6070af9 0x1d22000c0330002 0x442e47459062) (w 0x15642bd4001806a 0xc0c180800c8e93 0x1dc647483108e9b 0x1de240dc0df109d))) (q (q (w 0xbac1844779922e 0x54009886910a3 0x110a429c07f00fa 0x7b413f485791d2) (w 0x12942a4486184fa 0x1a941f148658822 0x1522437c6a310d7 0x1dac3e348718812)) (q (w 0x1bb4446476b8552 0x23ec431836310ef 0x37409581d51106 0x3c431c337109e) (w 0x214c00080f10062 0xd442e8033109a 0x224e1b086c28003 0x129422384d31105))))))) (q (q (q (q (q (q (w 0x17142b6489588f6 0x90c26b827b0b9a 0x34183833700ea 0x1a2c43f44d7913e) (w 0x111c35086dd08fa 0x1ba4269888d111e 0x69c0d288830dda 0x4c406884d703a6)) (q (w 0x1c343e388950266 0xc1c144816f0e96 0x21cc078884f066e 0xa240ae88628513) (w 0x44018800f10a6 0x1dc00a8013002e 0x3c403f807d006e 0x19cc23940018002))) (q (q (w 0x146c34586dc8027 0xdac1b68074806f 0x135e388874e8513 0xf6a2b6c2f3068d) (w 0x15742be470d8f6a 0xcc000884c8e23 0xce1c8857a8003 0x21723a7c2c304f9)) (q (w 0xcc2000c0350002 0x209c3e340358d02 0x193a429c8330f8f 0x2212431c62b05c2) (w 0xc2a44ac8690422 0x1a6c1a2489d917e 0xc343328442921f 0x118248ac0c7091a)))) (q (q (q (w 0x1bc0f04917883e 0x182c43541dd83ba 0x78636386c30c06 0xea2435c1ab02ad) (w 0x1bf248cc3ad0b8a 0x3f411f891b847a 0xc2a48ec331065e 0x1ecc1ed491f85da)) (q (w 0xaec03a46f58dea 0xe2c22847b3811a 0xe35080029243 0x1152491c6710db5) (w 0x156c2bd492781c6 0x1d2496c6011253 0x10b4228493185c2 0x24e628b86d89267))) (q (q (w 0x24ee28a843108dd 0x24f6310855f0b31 0x188c49fc6030c91 0x250e28a85409283) (w 0x2516113839b0afd 0x1a944a3c39707c5 0x15fa4a4c4510d46 0x252e2ac83910b7a)) (q (w 0x11424a6c42d08ad 0x19cc4a4494f872e 0x69c04680749293 0x254e113827a92a3) (w 0x255605184c502b1 0x8ae1158009045d 0xc4a117c83b0f9d 0x13ac4a647cf818e))))) (q (q (q (q (w 0x1b041fa886e929b 0x16c412f495783c2 0x8e412e49598472 0x8e4197495b8b56) (w 0x16f42cf495d8d0a 0x257e2ac868d074e 0xe72472c1d311c9 0x15f42bf83f70046)) (q (w 0x25864a2822704f6 0x258e35c865b0ad5 0x15fa462c8c50e75 0x22c435f4965872a) (w 0x1cfa4b3c6710ab6 0x8d4197473f8fde 0xf6c37f87b892d3 0x19423dcc7e10dff))) (q (q (w 0x31c221496b8b9a 0x25be2df857c92db 0x12344b8c0450235 0x25c60e0897092e7) (w 0x211a4bac37d088d 0x12244ba484786fa 0x15bc330844292eb 0x25e6269897492ef)) (q (w 0x25ee24581cb0229 0x25f61be85b30ae5 0x15a24bfc6a1111d 0xd043b049818a9a) (w 0x1f1647587c49307 0x23ae3b288170e79 0xf6a4c2c5ed1159 0x243413047b78f6e)))) (q (q (q (w 0x261e179823912ba 0x15f24b8c0c112e1 0x209c3b149898b76 0x262e15a82968ec7) (w 0x2292387c70f0ec9 0x1c5e38b868701f6 0xd920adc1ad02b5 0x23b408d41ad81be)) (q (w 0x1c8e391806c914b 0x1cea38ac7150e81 0x20d43fc473b904e 0x1fe61d2858e8e83) (w 0x20d607d86870661 0x214e35c88530881 0x11023a8c7510ec9 0xdf44c047658cca))) (q (q (w 0x3dc07986fc9303 0x3de175830a81e7 0x20d24c6c65d0881 0x232617983731192) (w 0x15562a985551159 0xdf4221877b0ad1 0x15aa4c7c41f08fe 0x197c33186b90e82)) (q (w 0xc8c33d84549323 0x13d424f84589327 0x265e27584ca932b 0x20d24ccc66d08a1) (w 0x23b4186499b85da 0x15aa4cfc11b133b 0x15342d5895b1306 0x8442da82629343)))))) (q (q (q (q (q (w 0xc3447681129347 0x1eee3dd83da8227 0x1102476c0bf133d 0x1624d2c30d11d2) (w 0x269e043801f023e 0x15a440c6871101 0x26a6043801f023e 0x19a44d5c60b0d7d)) (q (w 0x1a243138598935b 0x1c76412871c935f 0x1ea24d8c05504f9 0x1bcc00247a9904a) (w 0x14c13e46f39052 0x89c2be49b385c6 0x26de2f18294936b 0x26924dcc559135d))) (q (q (w 0x254a4ddc6590cae 0x171c2bd4953809a 0x91c318859a937b 0x270620f8462937f) (w 0x1b7e37086690dbd 0xf32370c2eb11bd 0xf8a4e1c3f507e2 0x19441fd89c58bb6)) (q (w 0x107c22049c78c9e 0x272e08284729393 0x10ee330843b0add 0x146c24c80130db9) (w 0x57428340138d16 0x1704313864e939b 0x2746175895c939f 0xd424e9c20104f1)))) (q (q (q (w 0x26ba1a8c3570cea 0x1c9a1abc6271246 0xe9c23b4727901e 0x8c4197480f8d1a) (w 0x11c433684769247 0x1c84414875688e3 0x10ec21f447780da 0xfc41fd864c8eaf)) (q (w 0x275e02a813493ab 0x20323b2c7650619 0xf6c30d87b51056 0x238e41d88e28f6b) (w 0x10444ecc4990a81 0x166a4eec51b13b7 0x15740ff49df8ce2 0x1dbe046876e93c3))) (q (q (w 0x1ddc3c7c83b0f1d 0x1e943cc483b868e 0x1bde37b80048f33 0xf6e1ed89070fc5) (w 0x19ac2c049078a22 0x1c9e393806c93c7 0x279620f80fb08c1 0x279e34683a70b31)) (q (w 0x26da4aac17f12a9 0xaf446d49b78582 0xf6602a83d891b7 0x265a01ac2f30069) (w 0x1a244df4997885a 0x26ce2e689b2937f 0x25c24f2c48113c9 0x1a0c48e49718912))))) (q (q (q (q (w 0x1c0e3818004923b 0x72002c7010009 0x1c2c00e47018e0e 0x76389801c8e0f) (w 0x1b2385c72500d9 0x1ca403647138e42 0x1c86397809e80db 0x67a04fc72d013d)) (q (w 0x1d540cf47258ea6 0xace3ba82b2833f 0x10a21f6c7bd07d9 0x1f6c25e44298f82) (w 0x12f63ee84bc8e53 0x199a2abc7f10aad 0x207c333472d903a 0x1d4e41186668e5f))) (q (q (w 0x1eba333c8210ccd 0x205c4024755902e 0x1ebe40b88148eeb 0x1ec21f6c81707d9) (w 0x1fbc3ea47b18fde 0x1c863f787208f7b 0x1ca2392c7ef0e49 0x20c43c847298fde)) (q (w 0x1c0641887008f23 0x1c1a396c8310e59 0x209c04f4707904e 0x1cbe413872e813f) (w 0x1da23b9c7a50ee5 0x1e9400e47698f4a 0x67e3d2819e803b 0x1bda389c8290e25)))) (q (q (q (w 0x20ac38646f79056 0x155e41585568e1b 0x1d6a399c8250e65 0x20943ec475b904a) (w 0x10a641284288f4b 0x1b2002c7e90009 0x1e6c381406d8fd2 0x1e6e35289968e07)) (q (w 0x232a3e0c68713c9 0x55400647d585e6 0x167433585a08fb3 0x1f6418183588b3b) (w 0xcba3edc6b1001a 0xbac19847dd85d6 0x1fbe33d84568fd3 0x1ac43ed830106b1))) (q (q (w 0x153c47147db898a 0x54c27284de8fe3 0xd5226fc42d0d62 0x115a402c6b10fb2) (w 0x19f240ac3fb07ee 0x1a341d548178ab6 0x132a40ec47108e6 0x228c3c2481f8d62)) (q (w 0xbac3f4830d1043 0x10b428b881e9047 0x18b42af85e6904b 0x20a620b8650904f) (w 0x48e13c812304ed 0x432415c67308a5 0x1662053c1a9014e 0xcba418c6890c5a)))))))) (q (q (q (q (q (q (q (w 0x83c13149978d02 0x15f41fb839c93cb 0x80c12f49e98afe 0x83438049eb8466) (w 0x32402f837f007a 0x27b633b846e86ff 0x27be239843107c5 0x27c617f80d50641)) (q (w 0x25f239ec7550e79 0x31c18647558be6 0x39c06a800c93e7 0x27d6142834481ab) (w 0x27de169805d0551 0x27e602285b904c5 0x19f24fdc37d0add 0x134c22049fd8156))) (q (q (w 0x1cda4ffc48b0182 0x83c2b54a01845e 0x183430283e29407 0x1ce44598974940b) (w 0x28263fe856e940f 0x15bc505c3410f59 0x281c4b84a0d8766 0x15aa4b8c0c109a6)) (q (w 0x1c7a503c54d0b56 0xa9403182870dea 0x19944b646f58552 0x1fec3c087cb061e) (w 0x1b0a507c56f0ffa 0x8c42cd4a1186c6 0x284e2b5825d0a96 0x28561c685bd0af5)))) (q (q (q (w 0x15aa4dec38d1379 0x23422f5c5eb0a9e 0x12c422048d1818e 0x67408a44b18842) (w 0x1f842714a178376 0xf9c22144e38dfe 0x1f8638686ff8882 0x286601f81c70235)) (q (w 0x1512102c2050ad5 0x10342a24a1b8822 0x287e1698262943b 0x982510c6070d7d) (w 0x98a0f2c26303ca 0xe72511c0390426 0x15740064a258b8e 0x28a60e3870a944f))) (q (q (w 0x28ae101823304b9 0x150a516c4310cf9 0x16f42be4a2f8932 0x15441024a318ab2) (w 0x13863dc84e0840b 0x28ba3dcc2f312b9 0x154437d4a2f8a36 0x1aa436c45518f6e)) (q (w 0x19842c74a338c46 0x25a61798968946b 0x10fa156c2ad0f69 0x19f23dac8330f8e) (w 0x5c251bc43505fe 0x27220dbc139036e 0x1ef43c549c98902 0x3040df89729473))))) (q (q (q (q (w 0x15a4330843e9477 0x28fe162824a947b 0x3ca520c5f91405 0xccc130820d05a6) (w 0x1a1411c895913d6 0x162a169c0450b62 0x8e413049598c2a 0x290e31786da93d7)) (q (w 0x23c2522c67708a9 0x29142bf4a478a36 0x199422f4a498722 0x201c3c687bd12ba) (w 0x1a1411c858f1012 0x257451c845e9497 0x16c452586630cc2 0x83c4d04a4b8d0a))) (q (q (w 0xbd417b86f6949b 0xb542f989a085eb 0x3d437e4a4f841e 0xa440ff4a5181f2) (w 0x109421388ac94a7 0x295e054810c94ab 0x2966278840d0a91 0x114c52dc02b073d)) (q (w 0x1dd43c44a5d88a2 0x8e44ae859114bf 0x298e20883d694c3 0x283a532c1a30211) (w 0x215c1874a0f8422 0x283c331866114cf 0x22cc48a4a0f8422 0xec37e49159146)))) (q (q (q (w 0x24c6171893094d3 0x1f02535c1f50529 0xd5251cc8351472 0x299a536c3030296) (w 0xc3a00ac015002e 0x6c4b64a678436 0x1ce445188b3061e 0x5606180150236)) (q (w 0x1b6a00dc2bd14d5 0x20ca535c2c3058a 0xe6c0064a6f8e5e 0x29ce2e4870894e3) (w 0x29d622b85790d89 0x29c253bc5590b3d 0xc8c4c982ff05fa 0x25664ac86d89327))) (q (q (w 0x23ae13188eb0231 0x201a538c7a106e5 0x19c42bd4a798f7a 0x255e30386c112ae) (w 0x452525c3a51495 0x280408a4a7b8382 0x238c3bb4a0188c2 0x11043e2811494fb)) (q (w 0x69c29447c5837e 0x283e0638a0e8a53 0x10fa53fc75113f1 0x2a0e2b48a818ef6) (w 0x208a526c2d11499 0x1f2c3c54a85818e 0x117c45987d0950f 0x1b02544c41f0882)))))) (q (q (q (q (q (w 0xbac46a4a8b8d46 0x2a36016839c91ab 0x8445034a8f8bea 0x192415d8634940f) (w 0x19842b84a918ca2 0x2a561c989269527 0x242254bc4eb08a5 0x10ac22846998d32)) (q (w 0x2a6e20f845e9533 0x114a34bc6970d31 0x284086469981ca 0x1c7c0314a9d826a) (w 0x2a342bd40638e26 0x2a361fa83a08e3f 0x9ea54fca7908c9 0x160a550c023005a))) (q (q (w 0x84412e4aa38722 0x2a9e16e8aa58b6a 0xc4a507c37d141d 0x229605f81bf114a) (w 0x24224acc50912b1 0x432285c50d0a16 0x282c1d84aa98362 0x2cc37d4a0b8ad2)) (q (w 0x2dc06286f69557 0x3163328462816f 0xb0c1254aad8666 0x26bc2d08561155f) (w 0x1c8a2d0c62706ae 0x6bc36e4ab185ea 0x11c433984330212 0x163a559c51b08de)))) (q (q (q (w 0x1e343ba83330cc6 0x2ad634287d70fa6 0x19841998a5f0b1d 0x2ad42318ab78cca) (w 0x1a1407d8487074a 0x8d411986fc9573 0x2aee26686b88467 0x10fc55ec65d0d71)) (q (w 0x163255fc82f1166 0x2b064ae82390cc6 0x1a2436c81b30db5 0x146c36c4ac38c4e) (w 0x26e62dd89b8958b 0x2b1e310855f0b35 0x2b26310855f13cd 0x1d22565c2110ae5))) (q (q (w 0x1a240014acd8b76 0x146c345846e8007 0x4d40d18130959f 0x1bcc3d3838895a3) (w 0x1e9e24b88fe8de7 0x15a22a8c54f0aa1 0x127c49748ff8cc2 0x10d405184ca925f)) (q (w 0x1aac3458a2c8147 0xafc16181fe945b 0x2b5630183e295a7 0x13cc52e4ad78c16) (w 0x51252ec42b0926 0x22413d4145844e 0x16dc5074ad984ee 0x18842d14a0f891a))))) (q (q (q (q (w 0x1aac36e4adb8abe 0x124c4804add8a2e 0x2b7e02a827e9203 0x16362a685a70b19) (w 0x2b862a685a70ad5 0x245a571c62b0db5 0xa5248bc7ed045e 0x3640064ae5857e)) (q (w 0xfdc1d04ae788a6 0x2bae26686c295d3 0x217a384c2250e11 0x1ffc2c9485f85fa) (w 0x2bbe113827e95db 0x1bea2c6c2310b19 0xe941d84af1840e 0x3a433b845695e7))) (q (q (w 0x8413e4af5928a 0x29e42314af784ee 0x1a0c32d865d0b1e 0x114c1fa839e95f3) (w 0x13b41f14afb88aa 0xe6c57a855b09fe 0x19ec1914945928a 0x132a57ac42f113e)) (q (w 0x11ac36c4afd89d2 0x2bfe4d786270752 0x28f2188c2170621 0x1ae441987c70fee) (w 0x3ec54f858a947b 0x1fea54fc685074a 0x8c13a4b018f7a 0x199e3de86669607)))) (q (q (q (w 0x22b2582c02b0739 0x1fe2583c3790702 0x115a3fcc5a90a9a 0x9142cd4b09873e) (w 0x1dd42c64b0b8ac2 0x85c2f98ae08b1b 0xac050800c961b 0x9ea587c45108a6)) (q (w 0x1b0256ccad900b2 0x16fc53b4b118c0a 0x24a62e5892894ef 0x11ca4a9c5cb12a5) (w 0x321e1c4790786 0x19ac2be4b1381d2 0x20145728358962b 0xc0c005800707c2))) (q (q (w 0x16a42b5480582aa 0x10ac43f4ae58a9a 0x267408a4b1790f2 0x16c455c499d890e) (w 0xe0410d856e9633 0x139427883e28437 0x2c7608681329637 0x1ae258cc2391631)) (q (w 0x1dd451a47418e82 0xccc55a878908c6 0x3ec2428a7a946b 0x2c7e1c8845494f7) (w 0x462590cad10219 0x10140e483b50e7a 0x38411183228393 0x9fc15b824e880b))))))) (q (q (q (q (q (q (w 0x2c8e3b4825c8e7b 0xc2a592c66b13d1 0x2ca612e8b278ea2 0x1d4a3e2c4dd0f89) (w 0x2ac2595c8350f1a 0xe608b8a190072 0x2ac62d782dd04b9 0x179a596c4a514c5)) (q (w 0x19a433582bf058e 0x20c62af8830965f 0x2b32413c6a9104d 0x17045644acd8c0e) (w 0x209627288249593 0x28524dec6091379 0xc045294a158ab2 0x26262ac898894a7))) (q (q (w 0x2602562c68b1589 0x1ac440249818b52 0xd5e3448356900b 0x16824a9c95312c1) (w 0x19dc58745a18d12 0x2c3e340882292c3 0x2b02530c68514c1 0x1a1c44c4ac18d0a)) (q (w 0x2a7e2438a9e9133 0x2bfa0e4c48f0391 0x1a1c51a4aff8d12 0x294e2b18a52946b) (w 0x722480c42b1201 0x3043e241c98082 0x2cc627586be8f8b 0x29142bd4b3392fe)))) (q (q (q (w 0x2cde33b857a966b 0x269240fc14f103d 0x134c065841f08fa 0x2cee34087e89673) (w 0x21b24f2c5b713c9 0x1d8c5384b3d8d5a 0x242e485833094e3 0x150a0e7c477039d)) (q (w 0xf8a23bc51b0936 0x272a59fc6090c02 0x180c36049cb8866 0x1ac40a783549683) (w 0x2d16300857c9687 0x16042be83f51449 0x17e41be8a3c944b 0x2d1e1108324947b))) (q (q (w 0x2d2630086230c99 0x192a5a5c3ab08f1 0x1fba5a6c64f07e6 0x25fc3614b4f8736) (w 0x31c2204b5189f6 0x1b041fd86c296a7 0x2d5e175883496ab 0x2d661e0859b0759)) (q (w 0x4d2481c6a71205 0x24344e84b5b88f6 0x31c4264b5d92b6 0x198c32a832e96bf) (w 0x2d8e044805696c3 0xcb619a86590659 0xbac58682171139 0x2d963c88784866b))))) (q (q (q (q (w 0x84450388bf123d 0xb4410582a496cf 0x2dae0df88c896d3 0x2aca5b6c0e51325) (w 0x3c423c4ab38d16 0x265e179899696df 0x2dc627d83610d8d 0xc4a5b9c23704c1)) (q (w 0x9b409a4b758416 0x2de6339847896ef 0x23b25bdc22514e5 0x7d412541c18382) (w 0x2df6217800c83eb 0x11a5bfc2210452 0xe9422f4b818e3a 0x2e1607d8a849707))) (q (q (w 0x22325c3c37d12d9 0x2e2643c884f0a02 0x21fc439895f1109 0x2c9c131495f910e) (w 0x10441e64b278cb2 0x2dc44364b8b8b82 0x6fc4764b8d8bd2 0x21c4043805691db)) (q (w 0xf8c1ea838f07ea 0x2b24208893b1716 0xe3e1d384990b82 0x8c410082c904b5) (w 0x188456385830c96 0x280a12dc5bb0c02 0x15aa438c5f30b6a 0x19544384b8b8b6a)))) (q (q (q (w 0x13a4218881e90e3 0x2e4624a8896971f 0x23c44e184bf07c5 0x2e4e56485c1074e) (w 0x2e56045809104f9 0x2e5e32b848d16a5 0x15640a2895315b1 0x2b6645e856892a7)) (q (w 0x114422985f514b5 0x1144015845294b7 0x240e1b089029733 0x2c405f8905109d) (w 0x25ee063897a9737 0x2e42460c8c10615 0x2e7627a8b918856 0x2e7e33b84490b01))) (q (q (w 0x21ee342868710f5 0x23b25d0c6a907c5 0x12345c348ed8cb2 0x2e96313859a9747) (w 0x2e9e10582d1164d 0x1d20e0c6590381 0x1a044474ba98c56 0x2eb621683e29757)) (q (w 0x221a5d7c68710fd 0x17042d04bb18d0a 0x1bbc44483a70b43 0x2eac5d788831762) (w 0x182c20586489767 0x2ede3778888976b 0x2ee63778a211111 0x1acc21c81c11712)))))) (q (q (q (q (q (w 0x21cc24780450d42 0x22142db8ba68383 0x220c43980450382 0x70642e8bb31756) (w 0x3a61c980e908b1 0x7045d9c8771105 0x2eee1c984588383 0x31c4dd84cd1771)) (q (w 0x1bb444686a10916 0x168455388889773 0xcac443887f074e 0x25ec42e86850d0e) (w 0x1dfc3be873f0e1e 0x2254507830f10e6 0x21e40638bb9110a 0xc1c32c885d1106))) (q (q (w 0x21b20e0c1c11756 0x4dc1a688df1076 0x281456e85170f36 0x19fc27988ab0d86) (w 0xcae35086530cb2 0x213c37a836110d9 0xaa41b9801902d6 0x281416e84af0416)) (q (w 0x25b437f88890bd2 0x1b0c51085191432 0x1a8432b89bb099a 0x1dfc3e5873f018e) (w 0x22a43d0877d07d6 0x1964195887913e6 0x16861d38ab282d7 0x12345d8887310fe)))) (q (q (q (w 0x21e40b5847b0902 0x2eac42e810f0656 0x24cc56b416b8382 0xdd44398889093e) (w 0x15ac2b885b70b6a 0xc2c2f4877d117a 0x195432c84f31156 0x1df445e88708657)) (q (w 0xcac43c80c7061e 0x225432c86a1110a 0x7045d5830702d6 0x145c56b483b90ba) (w 0x221c31386d90c92 0x21c635085a50b56 0x25ee31385c10c91 0x1a0c43f851b13b1))) (q (q (w 0x17a44bd89d9910e 0x10444388aa78ad6 0x2d4c266883b1112 0x21cc32b86550cfe) (w 0x22f43bf87cb141e 0x21e4063830f0efa 0x2eac35088850656 0x21740b588950382)) (q (w 0xdca41dc659060e 0x1c3c16e89a30222 0xc3c45487a10efa 0x22c42a041118cb2) (w 0x44444484110c46 0x120443f851b0db2 0x283c439883b08f6 0x22541958879018e))))) (q (q (q (q (w 0x19fc350816b110a 0x21740e08bab060e 0x2c5c2498b9a8223 0x11ba0b5c87910fe) (w 0x21fc58b851b0926 0x19fc44383ab0d06 0x26a4497430f90f2 0x23b442784f5132a)) (q (w 0x127c1c88a630062 0x150c0da899e8657 0x146c24984f502d6 0x23b41d4884f08b6) (w 0x21cc18780451372 0xcaa0b5c8790cb2 0x1bac444816b0b8e 0x21740e08bab10f2))) (q (q (w 0x233a0b5c111111a 0xf8c17288a10a2e 0x166c3048601056e 0x1564313897b139e) (w 0x19fc20889d90822 0x20ee20683e28657 0x2b142a288718d56 0x26e412d83a90a36)) (q (w 0x25cc44381b50c4e 0xcac43980450b62 0x96e42e867f0b4a 0x2e9a195c5c70655) (w 0x96c1958873008a 0x25b41ba86eb1112 0x1cfc3e5870f109e 0x1dfc3be84cd09ba)))) (q (q (q (w 0x5ac06389f31376 0x7045d586570cb2 0x5ae088888d10ba 0x24bc22c89a907ad) (w 0x1ae42b884cd06ea 0x16ac443897b0bd2 0x217432a86530b4a 0x19545208411093e)) (q (w 0xf8a12dc87910ba 0x168c56d86711272 0x100420683b50746 0xb2411885e90c9a) (w 0x189c593825f0ad6 0x21cc18780450b6e 0x2eac32a867f04b6 0x70444286eb1112))) (q (q (w 0x22f4387877f0f62 0xc2c45488330efa 0xc1c42e816b112a 0x97e088888d0cb2) (w 0x16ac443838f175d 0x1044553885d0cfe 0x283c4dd8873099a 0x1df445e825f018e)) (q (w 0x2254375830b1112 0x195432c816b110a 0x7045d5810f060e 0x5ae088888d10ba) (w 0x252c4e7802116c5 0x7c05080ee8043 0x146c5ce84551086 0xf3401083ad0856))))))))) (q (q (q (q (q (q (q (q (w 0xe4420885c707ae 0x97e0d7836e8043 0x210c35686df0586 0x2c5c2cd8ac50a36) (w 0x156431385bb10fe 0x84439830f090e 0x21e423d810f0cfe 0x1aac41d864c8043)) (q (w 0x2b1416485e90d52 0x189c593856b10fe 0xc3c02285b7090e 0x22f4419825b10e6) (w 0x2254185877d1152 0x1bac4448021110a 0x2eac18386550cb2 0x444446885d0382))) (q (q (w 0xe3c5d8402182d6 0x21fc43986eb1112 0x5ac0108481091a 0x43c33f8111111a) (w 0x60407740218382 0x2e6436185430142 0x124c27989011086 0x3be350851b0856)) (q (w 0xf8a088c6271589 0x5ae3618b5509d6 0x14620e0c55d0cf9 0xc3e27e825b8c1a) (w 0x96a195c4dd1349 0x12642a3425b89ee 0x195c32c832a871f 0x10ce219867c8ca7)))) (q (q (q (w 0x2eba32ac6ef1105 0x24c43258ad70a42 0x170c3138ac30db2 0x8433f86551112) (w 0x2ec45d5888d0d42 0x15fa41dc8830dda 0x23b63558895928e 0x115a49cc8bf0ae1)) (q (w 0x205a4b9c4530776 0x18241f149958d52 0x26a630285809347 0x167a06bc0d71625) (w 0x12642e283a713da 0x27664ef8ac49377 0x166a4efc6eb1111 0x276248cc5a31232))) (q (q (w 0x1ab412f49d98b86 0x841238ac50dbe 0x21fc28d84931086 0x2c5c340888f1076) (w 0x277a12fc4390d0e 0x2234010825f13b2 0x223c183810f01de 0x21fc33f883b0d02)) (q (w 0x189c4ef425f8d0e 0x21fc077888d04be 0xc1c087883b0d0e 0x2762077c681111e) (w 0x1a8436c425f8c4e 0x1514354887093b3 0x22843758889158a 0x27644468653109e))))) (q (q (q (q (w 0x21cc2468b97099a 0x146c063867f13ce 0x27cc3bf87cb1076 0x156401085bf0cb2) (w 0xcb42188b6e8ca7 0x21c628d825b07c6 0x21c44f6c6eb1119 0x18b431385971112)) (q (w 0x1a1c43f867f0ca6 0x27cc3bb88c71076 0x8412382310cb2 0x168624c85a08b2f) (w 0x43c32b8ba310e6 0x1a1c43f8681111e 0x132c0568a2c8ca7 0x96c1f189530862))) (q (q (w 0x1334375888d0d42 0x18b43138b971112 0x165c2cd89bb12be 0x194c44285bf0ab2) (w 0x21fc3bf851b0f96 0x19fc43c868713e6 0x161441d80210cb2 0x223c183810f0676)) (q (w 0x865d880ef0d02 0x243a056c5f507c5 0x1a0444040ef8f1e 0xdf4244843e84b7) (w 0x14403a45978cae 0x195e40b89468ca7 0x192441dc0910c95 0x16002881090e3)))) (q (q (q (w 0x1062440c89b109d 0x192c2fa80918122 0x16ec56689e70c92 0xd2c149489b8ab2) (w 0x209c33e82bf03f6 0x146421588b70abe 0xf8a0fdc6a10d82 0xe9c56485c11386)) (q (w 0x1dfc3e5859710e6 0x7ec43c82170616 0x1464266889b110a 0xc36c852115ae) (w 0x19fc37788890c4e 0x21fc34288870cb2 0x2eac350852b0d0e 0x148436c400390ee))) (q (q (w 0x1e0446e41fb8d56 0x2394458847692a7 0x146c4ec862d0c62 0x21fc001888313da) (w 0x213434288870d0e 0x11de33f8bab0042 0x1d42a082b913a9 0x22bc1f18107081a)) (q (w 0x19cc35686a908e6 0x189c56281fb0dbe 0x11dc444495f8a36 0x19fc001888312be) (w 0x221c010884d1756 0xe343887f0d0a 0x21fc001849b0ca9 0x11de010884d0d0e)))))) (q (q (q (q (q (w 0x1bb457f86a11119 0x221c5d585590b76 0x126c441849d0d0a 0x2134343887f0006) (w 0x257e23b88890042 0x13342cb89530f99 0x1bb44468ad70a32 0x189c0fd895f110a)) (q (w 0x196433f84771112 0x21e434288871756 0x220c24e8873092e 0x1a1c43f80030936) (w 0xeda001c021109a 0x2c409540218802 0x148437143b78062 0x32c42744778d56))) (q (q (w 0x1b8e5a683e28b2f 0x226a493c39b124d 0x1940c8489b8c0e 0x364076800c80cb) (w 0xc8c1118afa92a7 0x26ee303898892bf 0x270e06880e10019 0x181c1ce802d1311)) (q (w 0x1d5c4ba4aa7959a 0x1d5e1be83411166 0x1c2a4bac3f5154d 0x63256dc1b90386) (w 0x171c2be4b1389de 0x1f40e74b278c0e 0x228c459876496a7 0x2d8e53e891e8ecb)))) (q (q (q (w 0x15341be8a810add 0x2e5e1af831e9503 0x2e6e1c885c70799 0x2e762a685ab1481) (w 0x179a5d3c41507a9 0x196c4604bab8ab6 0xbb45b148c18cbe 0x1ee03d81ce96c7)) (q (w 0x2e9a5d7c0e30019 0xb3c4844ba78b9a 0x2ec623e8878859f 0x39419184051121) (w 0x2ee610b83129123 0x11a5dec91110e5 0x15ba38ec71d070e 0x3f41194bbf870e))) (q (q (w 0x2b625e0c32f0662 0x28fa56cc7c90cb6 0x7b62cf859903da 0x21ca51fc14f1625) (w 0x1ba44414b138b62 0x9e013839e9787 0x115a5e2c94d07c5 0x22e25e3c6a5128e)) (q (w 0x23d41924bc98196 0x84e1098bbe9797 0x2b525dfc4231349 0x2b565aa86c109de) (w 0x11c2466c3031199 0x108c0804bcd820e 0xe542c14bcf883e 0x2f462758946872b))))) (q (q (q (q (w 0x28fa048c0910c95 0xb244e94a3f86c2 0xc8417f889e93a7 0x2f4e42f89c3064e) (w 0x12c5eac8fb0645 0xcdc5e94125824a 0x299e0668a6697af 0x299a5dfc0bb177d)) (q (w 0x215e066838710ae 0x1c22533c3ab08e1 0x24dc5e947098ab2 0x41444f4bd990d2) (w 0x1f1c549843e97b7 0x170c4434bdd8fee 0x1c225f0c64f17bf 0x20541f147098b86))) (q (q (w 0xc8c112895e97c7 0x22460728891085e 0x264a2dfc5bf110d 0x10b454b495f844a) (w 0x26a62ad89a89327 0xc8a54bc9b50739 0xc8a5f2c2ff01a2 0x2f0c4474be78cf2)) (q (w 0x2fae021823297d3 0x3da5f6c2391561 0x38c4244bef8f06 0x252c5bf845497e3) (w 0xbc45df4bf38722 0x1bdc38d8048977f 0x199417782f1170e 0xbbe20f88e28093)))) (q (q (q (w 0x50a5c3c24f04f1 0x21420a1c4210846 0x2b32428c2d10416 0x224a4baca2112ea) (w 0xb444f248938d4e 0x1d5e2db875697eb 0x18d25fbc01100c5 0x17244424bf98b86)) (q (w 0x2ff606a884e97f7 0x1c425cbc2fb172d 0xa0407747118442 0x2ffe0e3872281df) (w 0x7e00f802b14c5 0x1642600c89f10b9 0x11fc1d289c114f2 0x181c4b38a7294f3))) (q (q (w 0x107c23f8b829807 0x16c62d8885c980b 0x179a2ffc5cd0bfd 0x139c56b4c078cd6) (w 0x21b41af81e10d82 0x10fa604c68f0d36 0x23d2605c4db0706 0x1f7e1af8b970fbe)) (q (w 0x1924028862505c9 0x171c54883d50ca2 0x2e5e25286070822 0x30362b084050019) (w 0x172430389670af5 0xf7c2068a90981f 0x303c4b389b5073a 0x16b444288890c0e))))))) (q (q (q (q (q (q (w 0x221c1d785a50b52 0x303c2fa8a969823 0x19a433585c90c0e 0x260414f856e952f) (w 0x1e641a0890f1827 0xdf42a6883f107a 0x239408381328f33 0x9ec13f82b71262)) (q (w 0x20fe2e68055094a 0x2ba41d083df1521 0x2cb41d6883f0446 0x12942e684110bfe) (w 0x1cf4550483f80aa 0x23fe47f84448e7b 0x2a861a381370995 0x9140ff80ef0f85))) (q (q (w 0x2c44e18317108e 0x3be23f89c30ac2 0x7fc0918ac71315 0x270c18b8c0d048a) (w 0x170c5e9835f01a2 0x262e1d083ce8247 0x139c1f18ad71515 0x10fa545c1e109ee)) (q (w 0xae4327416d82da 0x2f4e27b86be965b 0xd12606cad707c6 0x15343c883411826) (w 0x8946014c1386fa 0x305e5368c00982b 0x86401d801d1411 0x17d41d0401d80be)))) (q (q (q (w 0xd140f382409413 0x306e28781009833 0x163a514c1bb1451 0x13ec4494c1d96c2) (w 0x32c2688444983f 0x10c0ca81cf1212 0xb444f285fb06e6 0xaec17241cf86fa)) (q (w 0x308e23f88469843 0x2ffa4f9c2eb13e5 0x17742b24bff8376 0x22e44748846984b) (w 0x13a440f484788fe 0x285c258890891d3 0x6fc0608114942f 0x136c0308174984f))) (q (q (w 0x2ec178830c82eb 0xbc633084448177 0x9a0fac2bd03e9 0x1a2c0fd402787f2) (w 0xaf6345847683f7 0x1fa2186c0030fb9 0x1a8436143f98006 0x101619b840488ef)) (q (w 0x2e9a3eec6830ff1 0x128c54a47e980a6 0x2a563418c048ff3 0xea2542c0031509) (w 0xc4114b5996b2 0x2e163438b849047 0x224212fc68b04bd 0x1e45fb4891866e))))) (q (q (q (q (w 0x29e63418a78974f 0x2d8a5c9c68d1725 0xcdc0924b638006 0x761c0801c824b) (w 0x2f02595c6871655 0x16a46094bc18d0e 0x2e4e24a8b9297ef 0x72540c5a91501)) (q (w 0xcdc091401d817a 0x21745ec884c8247 0xe0c20f844497b3 0xdf42484c058a22) (w 0x108428784b1088a 0x1fac60289088963 0x23fa258c4b10e0a 0x1ca2287c3830be2))) (q (q (w 0x12c434b89090842 0x12c60dc8adb0f4a 0x17c26d80c902ed 0x1a6c60c89968be3) (w 0x3004193469785e6 0x217442f89f101aa 0x217e4858c268e53 0xf8a2fbc5f70ad1)) (q (w 0x17ec49248ff89d2 0x1c8c37b8909070a 0xa1c09d813f02c2 0x243c1a38283050a) (w 0x2a6a492c54d1217 0x20043e8858b0d96 0x2e5c22d83ac8d97 0x256c4398491110a)))) (q (q (q (w 0xe14106837f088e 0x2b6c48487a50df6 0x4ec09f815f02c6 0xd1c1418285050e) (w 0x1e44459870f121e 0x1e143c481b90386 0x944168895d0faa 0x3024426852b0d92)) (q (w 0xbcc2c28363109e 0x2224545835f10da 0x2f3c47144918dce 0x1c9c4c087350fe6) (w 0x1e962a682d7053a 0x2b6c49282190df5 0x4e43d283730386 0x1e7c48783470276))) (q (q (w 0x17ec4c247a597ee 0x260421084230432 0x1e4c3fb872f0ade 0x265c11f823d0f4a) (w 0xdf45fb8785006a 0x2214439854d0b52 0x124442e8c15107e 0x2134364843905e6)) (q (w 0x21b41b1884f1812 0x1b9c4448a8b06be 0x1614372888d1786 0x1e9424889128f4b) (w 0x1b94446884d1786 0x1bdc1bf88728923 0x21fc398849b00d2 0x107420f8bcf01e2)))))) (q (q (q (q (q (w 0x1e7c46388e3006a 0x1e96179884d0f3a 0x1e941b981c31215 0x221410782d11786) (w 0x4e409d890f050a 0x2faa3d2c2f3068e 0x24221bfc9e506fe 0x19222f8c2330be2)) (q (w 0x27dc2f486511842 0x170420885f100ee 0x1d8c4cb837f10e6 0x1e8446387450eda) (w 0x22241b9879d0f3e 0x83c16882510dce 0x17ec3b5844486ff 0x58448486fb070a))) (q (q (w 0x70c56d815f02c6 0x4fc3d2866106fe 0xa14143813b0272 0x2f0c48783470506) (w 0x221410782f305a2 0xe1c22e844286ff 0x2f3c11981010192 0x12c42688510870b)) (q (w 0x4ec05c80fd02ea 0x153c30d86cd070a 0x1f9c4088bcf0e5e 0x2b6c393806d0e66) (w 0x25a41b981b90386 0x1e7441e8035132e 0x1e443c387c709ae 0xdfc3c987970f1e)))) (q (q (q (w 0x2f0c29586e7110a 0x5d617982d1110e 0xc4064805f0e0d 0x6e40e1812b0466) (w 0x265c1b980f1036a 0x1e3c3c3879d006a 0x2b2119c2d10f26 0x19b43398435158e)) (q (w 0x265c0788231015e 0xc45ad40ad806a 0x58437d8701088e 0x6d456d815f02c6) (w 0x231c459879d06e6 0xa1409b80ad0f0a 0x8cc48783470506 0x80447a8315012a))) (q (q (w 0x1c442be83751386 0x16ec2ac8607159a 0x213416882f302ea 0x21b41b1884f1812) (w 0x1b9c4448a8b06be 0x1c1a056c8871786 0x17c10c83870002 0x1d7437b806d0192)) (q (w 0x231c01a86970eb2 0xa14141879d0f42 0x1e22000c2f3121e 0x1a5c10c82a907d6) (w 0x24243ad86fb0bf6 0xdcc0e18adb02c2 0x4ec09c813f0002 0xd1c1418285050e))))) (q (q (q (q (w 0x1cba000c2f3121e 0x57e5e7824103d2 0x6e456d87330eb6 0x1edc3988c1a82c3) (w 0x17c2f686fb0dee 0x58e15182a500c2 0x21cc09780ef0201 0x1bdc02a81250e62)) (q (w 0x58c100821904f6 0x4ba077c0f1109a 0x21fc346849b0246 0x3bc04a80fd1802) (w 0xa0c11d82b10d9a 0x8c40da81b902c2 0xd44cb837301e2 0x1e1c1f5879d107a))) (q (q (w 0x1e4c3ca878f0f22 0xd8c4278c090002 0xbcc38488850b86 0x21b4426888710ba) (w 0x1b9c4448a8b06be 0x1d140bb40959786 0x136c34b80c90f0a 0x1c2c484875d0df6)) (q (w 0x4ec09c813f00da 0xd1c14282870536 0x57a077c2f3121e 0x1c9c03687350eba) (w 0x272c29b812e80db 0x18a4346849b0c9e 0x64c07f807510fe 0xc74600804f00da)))) (q (q (q (w 0x3c4118827704fa 0x1e4c3c38035132e 0xb5c1b882cb01de 0x170c17980950592) (w 0x302442680ad10ba 0xd7c4368363109e 0x2f0c37388891516 0x124444386e5111a)) (q (w 0xc644dd8174806b 0x124444380351226 0xd8c1af884f10da 0x1b944468c091516) (w 0x2f0c4448869109a 0x1afa01ac6810dce 0x2bea036c88915ae 0x1b204ac0550096))) (q (q (w 0x13cc4c9882b0dce 0x2fa425086e5111a 0x1b24426887901ca 0x22aa01ac307006a) (w 0x264c2798ad71056 0x179c162824c80db 0x2232056c29114a6 0x10b44a340ef8dca)) (q (w 0x20844e8410188b2 0x28fc56b412391aa 0x32c42781d516e2 0x247c189886d0162) (w 0x57e34d8b62824b 0x21a40b0c12310b9 0x85c5f74163806a 0x15bc45f812482eb)))))))) (q (q (q (q (q (q (q (w 0x30441be817483d3 0x21e4252817590e6 0x5d45f4423397d2 0x21e42c2854d02c6) (w 0x5d6364803510d2 0xe84472801f0259 0x192454883df0c4a 0x2cec2b880f10bd2)) (q (w 0x1ddc3be88c7117a 0x298c1ba821701ee 0x5d402a85cd0822 0x58c372888d0466) (w 0x21345f485850a9a 0x222401a88690d92 0x73a00fc8850dce 0x153c1868b3b046a))) (q (q (w 0xdf42b981e90cc2 0x1ddc463852b0b6e 0x22f4387877f0f96 0x49445487a10efa) (w 0x221410886e5111a 0x2fa443c86e71112 0xd4434884d0d92 0x2394458854882c7)) (q (w 0xdca0bac6210c52 0x139c43281cf836a 0xb440ba864915ae 0x21cc25284110b82) (w 0x49445487a102c6 0x2fa410886e5111a 0xd443486c9109a 0x221443c86e71112)))) (q (q (q (w 0x2e320b1c01f110e 0x22f4442857102be 0x222407781250efa 0x1b245f488790dce) (w 0x57e01a8869109a 0x19a428488ef0d7d 0x152c32d859f0d9a 0x133442788e502be)) (q (w 0x10fc06586150c52 0xea420f88470b3a 0x170c23d849b10fe 0x2214439837d110e) (w 0x8c43bf87cb1072 0x4943bb88c7061a 0x7c0b1885d01de 0x1b245f486e71112))) (q (q (w 0x21a40018879109a 0x57c2cb41e9806a 0x21cc1be841f108e 0xd44348879110a) (w 0x24c430a8b4c8467 0x145428e86cd07c6 0x107432e881d0a12 0x111426686be8477)) (q (w 0x57c347884f0196 0x1a34563823b11c6 0x15c42f4823310fe 0x21cc1be88870b86) (w 0x1f2c41c82eb110a 0x8c43be88bd0efe 0x217459d80f1061a 0x1ddc463801f02c6))))) (q (q (q (q (w 0x1b9c44480ef024a 0xc3648be910f2 0x7a401a8869109a 0x133431e86be82bf) (w 0x167c21f81750cd2 0x21fc1d4847f0b3a 0x139c2a1423390e6 0x2394206850907c6)) (q (w 0x185431481750d9a 0x8cc3468ac70b36 0x57c2a5865b0cc2 0x1f2c186823103d2) (w 0x1ddc3bf88c71072 0x3bc44385c3024a 0x2174442887306fa 0x1b9c444801f02c6))) (q (q (w 0xc3648be910f2 0x85c426803510d2 0x57e01a8869110a 0x24c427381d310c9) (w 0x5d4324864f15ae 0x3bc0af84a50822 0x221c0b1885d0b86 0x1b244268be9003e)) (q (w 0xea200fc6e71112 0x7b40ba815f8936 0x25d420686690c92 0x221c2dd8aa71312) (w 0x181c4b3885d13a2 0x4943bb88c7003e 0x1b9c44486e5111a 0x21343648be910f2)))) (q (q (q (w 0x29da0b1c03510d2 0x2a44132817502be 0xf7c20686510c92 0x303c4da8a97073a) (w 0x259c0b185c91806 0x1b244268be90c0e 0x223400f86e71112 0x1974366415f8dca)) (q (w 0x142442780cb088a 0x21942a384cd09f6 0xdd415d861511ca 0x10442bd86510c92) (w 0x1f2c0af84a50b8e 0x4943bb877f1072 0x21345f4860712ce 0xd443480030d92))) (q (q (w 0x7c43c86e71112 0x2172092c6e5111a 0x4941008c030416 0x222400f86e5111a) (w 0x21a43648be90dce 0x38c22c401f806a 0x57e2168ad6824b 0x58e2798a5b1156)) (q (w 0x2a2a092c39b0249 0x5d6250806d035a 0x21820d6c0e31775 0xd920f4c5cd1262) (w 0x2a2c0b180df0d4e 0x1284373888900da 0x3bc42686c917d2 0x5d206fc035003e)))))) (q (q (q (q (q (w 0x22240baca210d4e 0x3bc27980df0dce 0x7c364884d17d2 0xb441844233806a) (w 0x1b449780b1036a 0x217417586e71112 0x3bc27984a10466 0xd443486c917d2)) (q (w 0x2222119c84d003e 0x87c601823b8dce 0x12844738125001a 0x21345f4801f09e6) (w 0x90611980ef0d92 0x24bc0e9812103d1 0x34373888900da 0x90406f81ad00aa))) (q (q (w 0x3bc27988e70466 0x1b245f4801f0942 0x85c44240df909a 0x239c006412190d2) (w 0x2fc45244125824a 0x34c5d7423390ce 0x936086812c8483 0x8c4132c8c70619)) (q (w 0xaee2ad8b448563 0x3bc09084f302e9 0x7c06f86e71112 0x1b2401a884d17d2) (w 0xd65cc8ae6803f 0x2bea062c0c51069 0x2fc41140df885e 0x231c11780c482eb)))) (q (q (q (w 0x229c03a40c581f6 0xdc62a9858a858b 0x101a1bfc6090af5 0x1caa1c2c7130f7e) (w 0x17bc3dd440786ba 0xbec20344358bfa 0x11e447b84ca880f 0xb4453889e488bb)) (q (w 0x231c17988348923 0x12c6108891e894b 0x114418d83f70d8d 0x10ac4808a5d09e6) (w 0x147613783248a23 0x101c0c6814b113d 0x2a2c11d459781d6 0x17c6077835f0bdf))) (q (q (w 0xa1409c809714d1 0x243c1a38119022a 0x1e1c3c587930e7e 0x232441a82cb05ae) (w 0x213c0df82f301f6 0x1a6c11d8a8b06c6 0x21fc24385f110da 0x2f0c0778873003e)) (q (w 0x1cfc07d8114812f 0x6fc05f83130efe 0x121c1b0884f042e 0x17bc077801f10e6) (w 0x25c434887f01de 0x1c5c3bb45fd910a 0x21b41768217123e 0x17f443f888510d2))))) (q (q (q (q (w 0x17f65e1801f012e 0xe943318c110d95 0x214444389a510ba 0x21e44ba841f0eca) (w 0x181c51088ab099a 0x6fc05f86e71112 0x21fc2438361109e 0x1a9c2fe8873003e)) (q (w 0x21a4364825b01de 0x2f0c07785ef0be2 0x19cc3518bc684b7 0xffc0c284568be3) (w 0x14a42a44185928e 0x10340c284a90a82 0x19cc35186a507c6 0x1b9c44486071442))) (q (q (w 0x43c364836509f6 0x96c07785fd003e 0x1ba444185ef012e 0x114248409781de) (w 0x1b341798798830b 0x1cc0ed85450a12 0x1854443863500e2 0x194432685a50b86)) (q (w 0x1a9435d83e3081a 0x1a6c1b186c90d46 0x15c212dc35f10da 0x110c0b786610542) (w 0x1e5c3e387f709ae 0x4dc17983470f26 0x2b5c21885150996 0xb2412d86bf0bd2)))) (q (q (q (w 0x21b434d8363109e 0x221443c837d06be 0x19945fb800084b7 0x1e7c3c788b30886) (w 0x61434d83730f3a 0x3041be848d037e 0x230c17c89f48003 0x1f0c3e6878f0bae)) (q (w 0x1a0412d84cd088e 0x30400082cb05ae 0x43c43c848d06fa 0x1b9c444869b012e) (w 0x6fc442818510ba 0xd7c4368363109e 0x600f887301de 0xb8c13f8bf90c99))) (q (q (w 0xfdc4d386f900e2 0x144418e83df081a 0x240452e845114b2 0x4279842b0926) (w 0x1b24442818510ba 0x6fc04b8873021e 0x7c0778363109e 0x22aa000c6e71112)) (q (w 0x21e427984931292 0xdcc3d0873b1476 0x181c60a885d05a2 0x6fc37388890002) (w 0x21cc00f8363109e 0x3bc2f780ef012e 0x82c45240019786 0x238a12dc361109e))))))) (q (q (q (q (q (q (w 0xb4c3a185570286 0xa1c141828517fe 0x1e3c3878345068e 0x1df40df81bb118e) (w 0xbb4468899f0eee 0x283c12d886d0d36 0x123400180ef008a 0x7c43c80c710e6)) (q (w 0x1b320a1c00110d2 0xc2416582ad142e 0x136c2d485710bda 0x25dc32e86610842) (w 0x22f45d184470092 0x1df439c883d0f96 0x245401d80410efe 0x85c1be88a50626))) (q (q (w 0x31c24686e70006 0x2a3c6014049837e 0x213c0248885181e 0x21cc00f86a706c2) (w 0x2f0c43c86e71112 0x2174077800110d2 0x17ec27140498286 0x111c33084210ae2)) (q (w 0x123410b837d1746 0xf94271425b818e 0x25b4223839d0842 0x303c6018375005a) (w 0xd940ae825b110a 0x21cc24686b3050e 0x14ac4348879018e 0x1f2c45e834510da)))) (q (q (q (w 0x1ddc3bf877d0f1e 0x21b434d82ed11a2 0x22240a1885d0092 0x3bc43c8bc30dce) (w 0x12600f800110d2 0x22245e1849302c5 0x1a9c02480970dce 0x288411d414381de)) (q (w 0x1a9c02484f302c7 0x50e5e1814301de 0x222452c818106c9 0x40a18a5d0dce) (w 0x12404b89010926 0x25240b1400181de 0x12427980970926 0x65e180ef0002))) (q (q (w 0x2f0a024ca8b1111 0x600080ef0bde 0x25e20887e90df1 0x50e33b85610069) (w 0x320b1c38b07c5 0x8ee38888f5072a 0x10bc12dc8f51295 0xab65c88897075a)) (q (w 0x19dc2ad8b1b112d 0x180458d42d3893e 0x171c5cd8033055a 0xab6169849f0822) (w 0x241a169cb93110d 0xf8c09f80610baa 0x27240db817102ee 0x150426684f709ce))))) (q (q (q (q (w 0x1d1429580c10a12 0x173442e41b79166 0xbe616482d10ca2 0x15043cf86bd06e6) (w 0x10440df8509036e 0x217c07d887e836f 0x250a1c5c47b0932 0x221a1cacad70d7a)) (q (w 0x170442e84918faa 0x1b3430a86490b9a 0xbe41b9879d1072 0x6dc51c887f072a) (w 0xd7c43682f30716 0x10440778c091516 0x222400086811786 0x6de00f81bf0dce))) (q (q (w 0x2b5c4d984e70df1 0x43c42882f910ba 0x231c19782310822 0x3dc184838b0eee) (w 0x21a419d812105d6 0x5740df80c1036e 0x2f0c077801f021e 0x1b9c44480010d02)) (q (w 0x138e1b18a8a8613 0x14541b98ad705f1 0x1e842a48541036a 0x3dc43f88a90932) (w 0x138c4348121170a 0x1044184884f09f6 0x3bc000801f1786 0x48643c86e71112)))) (q (q (q (w 0x13ec4de886f1441 0x21a2184c60712ce 0x1e7c45187cf036e 0xb2410081bf06e6) (w 0xc243288b27109e 0x171c5e1841112ce 0x1b9c44481210c0e 0x3bc000801f10f2)) (q (w 0x19cc490886e8243 0x21720dbc49f09e6 0x604497430980a6 0x3bc373888900da) (w 0x6060008121093e 0x2172271c6630ae1 0x21fc0f488c905a2 0x1be40d38087001a))) (q (q (w 0x3b418d8541072a 0x1b4208892f01b2 0x6dc37386bf1112 0x484000810f093e) (w 0x213c0df835f10da 0x2f0c00f80ef06c6 0xc6e2798bc280db 0x1b609080ef00da)) (q (w 0x222443f84110729 0x2c3c37380fb0d7e 0x6dc0c0884f017e 0x484000801f093e) (w 0x2f0c036886901de 0x7e09080ef0636 0x48400081b70d85 0x65e1801f01de)))))) (q (q (q (w 0xcc411f823d01e5 0xc6c000401f865e 0x141a000c12101de 0x1734327406d87f6) (w 0x3ce065831281df 0x48606682150625 0x7fa0c0c71f0af9 0x1a1c50041b78486)) (q (w 0x2ff4192421581f6 0xc6e356888e8487 0xa9c0f182010485 0x18e39180630dee) (w 0x213a153c35d109d 0xa9c18d8243182e 0xdc43f424385f6 0x14461ed8512872b))) (q (q (w 0x19f200dc5e30035 0xd4c21b89b703fa 0x1ab45a18a6d0db6 0x14a6114832483fb) (w 0x107c24085090429 0xe541458075119e 0x5e4441800d1112 0x29b405880e702fe)) (q (w 0xd741aa814706a6 0x13e403240e785f6 0xa441f188a100ea 0xcf419040658516) (w 0x194121825102f3 0xd4c5a1815d1106 0xbec1ae8355028e 0x39e08780e700cb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127),(1,974901),(2,201762665545732),(9,9408852905719020109974),(10,217903139613398485610763853829),(13,16040419495),(14,31435797993676145474871301),(15,93696104915633407581618180),(16,99139628415845147576139784),(19,125357748953229),(25,8707908163813708046537),(26,8117540287063797440674),(27,1148555359034204350),(28,5679292581884883430838994936709140),(36,139103321948272),(49,27405252216397102759248474881151631834119829323780),(50,5071072874651806545978585577930848),(52,8523368657784919367830),(54,9298226487771967160476),(61,29015916919841163728584717),(72,596759038729728524001060946120),(74,564565947767651419570452988041),(75,4888617853996620970871827396264088),(79,127242468005662085500534803),(81,9224371956933029175443),(83,14362566807),(86,5071186779644338728026267014430883),(91,1769961385082691605),(93,169330495365139),(98,15237542078024470020121),(106,99516675235989),(107,117108861280405),(111,68916741670850387210559620),(115,2843685326752533547678651507016289901797965849),(116,8117540287063193264261),(119,8892402614602017669289),(121,1387155418031357981),(123,20669964324),(128,70730610047152245268177044),(136,9408965510005369086167),(137,16020111928430140967780360),(144,169330495365125),(145,56631627259945),(146,8449599696438547464345),(161,8523418200130002264245),(162,125905424130194),(173,1004422576154566802),(175,1139543212782428371),(176,92365889773621),(177,1053962173867958469),(181,1139548160383426748),(182,841825826218405933858657837069),(186,29139004497942),(188,6936791021115155873940),(192,71335183677961896250147016),(194,454903697290559513),(207,15975303723791711158294),(214,8117540287063193231493),(219,68310876637340193592213667),(224,9224480048271284650147),(228,31435650307131915578294289),(231,21476155440),(238,123156108116120),(240,139104395952316),(242,10920940892388331905032),(244,72845197051654290124554376),(246,74357498236005667501834405),(249,1053968771944571045),(250,11476992167),(253,140203706245335),(254,5172623580115857989859008987938973),(258,13134568226422339739683),(265,107598235323386772274356229),(269,107598235323386771469148165),(277,125356406538405),(279,3383639),(281,574473397201542202150675054745),(285,8707908163812030062738),(288,117108861247637),(294,534854780406303417868022333576),(301,8523427203479959412882),(303,77077913371531361301897382),(306,27716395046),(324,140200551866512),(339,103916399665180),(342,8892362091552025682101),(344,27717328949),(345,15495760444266467639334),(349,1085496718383685796),(350,1148548761561784510),(354,72846562326919313809023134),(359,34156065519222651804172304),(361,8892326057257448579174),(375,124826092412243085357654066),(376,12544231877068844466196),(378,26374201348),(380,1085497266528657457),(388,110510650499112),(390,20804182054),(391,1148557008570065101),(392,1387164214124494868),(397,16845856894),(405,309511609325692407407106564116),(406,20804059158),(410,62129320009781),(416,3416421),(424,855787295844155546),(427,9408924972660920205502),(440,108203214782565496453390406),(447,8892375604550803497156),(450,33853465088905123471802384),(453,557138609320257806457203040281),(455,8302034750498034753696),(458,1148555359033999446),(475,6789122479188200300553),(481,74357535088955371766227094),(492,8449514108801221181593),(493,192971404951628),(501,3481901),(502,128452353245149422426816524),(508,20804182038),(514,815249400431583365),(515,959369537115160733),(532,14647120165776485146642),(537,9224480046622352752787),(538,224308761567322),(541,107598235323379625314517013),(558,5071211534515746555492944578134168),(568,999917878962077846),(571,140204712886460),(584,126447796953120),(594,227054990090265),(600,1387164214527172649),(606,130568489947322884614144026),(619,3514653),(623,1013430326977323167),(624,32040076413534074370097180),(625,13134568224770857787428),(645,32040113316027771239383056),(647,7221379652282700511306904238661652),(648,38085074460002242498494494),(652,140204713017564),(654,70426865801589313030660244),(660,8449455562006669197445),(680,3726688208735562776580),(682,3800475185030400983044),(694,172631513325594),(710,128454530078061854622277733),(715,544757999522279844321422475421),(718,1071984270166769830),(720,9408879932815282086040),(728,92366024007753),(735,128108473950310),(747,3547421),(757,13134590746069945851940),(760,9335183030712350187668),(762,139104999809221),(763,107599010100150317097787460),(767,72846082639502610793832584),(809,905319193217540233),(810,1835121),(811,619044377030187124733630783666),(819,12655015938597054988338),(844,8117540287063797440665),(879,140203706269886),(880,20669964329),(881,8892402628897749549232),(889,25390246441303525124358148),(890,49848240565023718453171671772742942724),(891,216056316706820),(892,68010194893607202471477392),(893,218255339962372),(894,1697253593662491852804),(895,12544182333624451440660),(897,224852409729028),(898,224853215133712),(901,217706389553168),(902,216061149134924),(903,3481897),(904,1062977070777671843),(905,213858098855952),(906,3547417),(910,982954919705807997295122317321),(912,129660319644891343849947155),(913,215507366297616),(914,15827729771202034745366),(916,846777897163399208),(918,15385134061506068627506),(919,15532708014095745040434),(921,3252503),(925,3449113),(926,4706088540011644592320335716614277),(927,3514649),(928,1607853794636169308),(930,3416349),(932,1062977070912282820),(934,12550824068),(935,70124745022643749386526856),(936,2531625),(937,15938536383717355175986),(938,13134590742770135670820),(939,8458014897930527936529354805551140),(945,3449129),(946,15384998937023700443156),(948,3547433),(950,3416365),(951,12819243169),(952,1535756613347213332),(953,3547437),(954,3481959),(956,20737032224),(957,2924885),(960,3547445),(961,11400556267445663858724),(966,3547447),(967,3383611),(968,3416379),(973,1139532766214004890),(977,3547457),(979,9076766475296261218454),(980,3252549),(983,3481969),(984,3514697),(985,131403519107230),(986,14056833363716612964420),(987,217710416576588),(988,170431215001641),(990,3514711),(992,1540282755446382617),(994,37782178872765184840245270),(995,3449173),(997,3514709),(1002,56628808589344),(1004,986391133604241540),(1005,8154447272264659714180),(1006,13208332683068834390054),(1007,9335083928428387672217),(1008,973123633484091255527666499604),(1015,990909029164671124),(1016,124826092412248034099478578),(1018,70124191579785292424700040),(1019,3449189),(1020,959382182840967301),(1023,3383655),(1025,3449191),(1026,120409141239955),(1029,7859128224799693914259),(1031,8523395679932774949014),(1034,1067470223769706644),(1035,9224480051571094864050),(1037,117108257234972),(1038,8191327264458147430550),(1039,8191345281055680061597),(1041,3556950036),(1042,9408852907918848647322),(1043,1148547663124029610),(1044,8892393620598513074321),(1045,1130524467246309524),(1047,3416445),(1048,1148547113166889158),(1050,170430141186073),(1053,8892402629997261103249),(1057,9408839395470833500310),(1058,9408852906269715611798),(1060,69219378967641615043338372),(1061,139105067049173),(1065,309521886043754414385807376404),(1066,990912329042010260),(1067,30528623955077411402825733),(1068,170432221634598),(1069,37782769240625442277589004),(1071,35666558688421991598465046),(1072,8560118009301034098824),(1073,9408924972659376513193),(1075,8560320698775009566884),(1077,860289793879400594),(1080,1085498367919587473),(1083,2064481),(1085,15436791927),(1088,139103926198300),(1096,65289853472984818926297241),(1097,139102986395805),(1098,70730720768154582065520804),(1099,8449599696438547857609),(1100,12618969113984770957334),(1101,626473226634530960670656823511),(1102,196266382737444),(1103,99517145063570),(1104,123706736386205),(1105,3416373),(1107,8892402627797767757969),(1108,3449141),(1109,1139548160517742805),(1110,3911115109376611991556),(1111,12819316881),(1113,3416405),(1114,170434436710450),(1115,139103926198485),(1116,20669964308),(1117,9076798003793328914582),(1118,3481957),(1119,2924853),(1120,4538385488073688784932),(1121,5760432126237656003282143872712720),(1122,2629913),(1123,3383607),(1124,391845606395740185),(1125,56628204609568),(1126,9224480046622621261971),(1127,8892344075504718184593),(1129,37783433354950488090910740),(1130,169331569106985),(1131,1085497268139327537),(1132,1711498158918287452),(1133,15436439719),(1134,169331569106994),(1135,169328347856937),(1136,21762362033678585266511876),(1137,15237560108916392214578),(1139,990910679572750483),(1140,8302034752697192112285),(1141,2109588490735310581555671108599816),(1142,631425288764845945698136006820),(1143,72846599242925462586622112),(1144,9076798002144061595846),(1145,9076798002144061595798),(1146,125906229436562),(1148,99517815996548),(1149,12148170884),(1150,1414215503333253170),(1151,1053966022695551133),(1153,139102516633757),(1154,8302007727800892760212),(1156,3911115109377417396240),(1158,2548009),(1160,119310501748822),(1161,101716973527080),(1163,106692057435979169445617686),(1164,74357719596934553090203814),(1165,31131537131188361877389316),(1166,93695551441253602592686084),(1169,170435510452274),(1171,8449581680390569140357),(1172,8707921674610912297129),(1173,119310501748820),(1174,1085496718383685828),(1175,8892344074404737130656),(1176,132503030800542),(1177,990912329042010308),(1178,119310501748832),(1179,101716168220724),(1180,11400574281844173340708),(1181,9076811514592278274246),(1182,9076883580983483097286),(1183,9335137999664885596368),(1184,9408979020804519690448),(1186,8560320691625230835845),(1187,1053968221517553861),(1189,1040457422299799716),(1190,1139531116543770772),(1191,8449599696438547857613),(1192,122607426191521),(1193,117110136389781),(1194,121506639339669),(1195,1139543212447015100),(1196,59488125444868289422899942028556886086),(1198,170431214927913),(1199,69218973125745250625986708),(1200,8375812720143709257879),(1201,940942028867007175288410570788),(1202,8560320698774203957381),(1205,8892393607402762928297),(1207,8707903660214080315556),(1208,30528955996465789566951449),(1209,8117526774615044055188),(1210,76473782548156669234938056),(1212,102762421346442267177754644),(1213,9408924974859943542985),(1214,107598567396306945705582628),(1215,16980598910),(1216,13134568225872584286281),(1217,2924841),(1219,3837386670532020477960),(1221,4624924243810295344893577338617988),(1222,12544339963460102823956),(1223,267426484283635823224025587732),(1224,37782916828106975730884644),(1225,1139531116745236628),(1226,9408947492308190380210),(1228,1112510068736827588),(1229,1396163717200519193),(1230,215423631687444204203330945044),(1231,26598323611591230288461832),(1232,3984960646211441074212),(1233,1085497818029531354),(1234,27808540860944495759736852),(1236,1139539913710534820),(1237,1139548160853246157),(1238,1139546511585804493),(1239,9408924972660920434886),(1240,70125113957525223174881433),(1243,16040419490),(1244,1148550411634647238),(1247,9408884439714182324393),(1248,103367511405016791560798230),(1249,99516675203221),(1250,131407546106060),(1251,8892375600152220139696),(1252,12544200349122673451028),(1253,9076798002144061104275),(1254,9298154428528259072029),(1255,9408924972109620912304),(1256,170431214952489),(1257,8560050449806849876005),(1258,1085498366912733360),(1259,65289410679062857581273236),(1260,1148557009711120606),(1261,8892344075504718635209),(1262,9408924968811891450057),(1263,1966205),(1264,8449410519962276364451),(1265,1112518865702125732),(1266,10920927395333814951944),(1267,8781695141208057897161),(1268,70126147164364328548991108),(1269,10920940922625371480072),(1270,2064497),(1271,74357571982444069276713110),(1273,169330495365145),(1275,11068532855527891509265),(1276,89464679944432381115793433),(1277,107598235323386772274618404),(1278,9224480046619869503635),(1279,12544222866021097381913),(1280,2393557092557860895820887300947988),(1281,13134568226422340206633),(1282,139104127590618),(1283,13134568225872584024105),(1284,9335178526562430001284),(1285,2190757759251544668352068463411268),(1286,2109620692289638907222691686940680),(1288,1139548159443640477),(1289,3969935580539473968679928356883916310154911780),(1290,1062976521022054601),(1292,10330573020586223763473),(1293,8892344075504718520480),(1294,8892344075504718553248),(1295,10920940888539705516040),(1296,1139548160853319900),(1297,89464348029139843910148101),(1298,596758434008537276407709204612),(1299,125909316288644),(1300,217706389577753),(1301,1333122667527872547),(1302,1148542164492017842),(1303,9408852908468738793632),(1304,1062976521022021796),(1305,1148553161084854494),(1306,257522661258232982506991566870),(1307,9224480046622621212819),(1308,423386199433297945),(1309,10330559527380601511961),(1310,309521885896220996392001904713),(1312,13134644787616005505065),(1313,9408965512754416304303),(1314,1022435876964696212),(1315,77078097811945552831226054),(1317,3800452665933491150889),(1318,59380540940329),(1319,62129320009769),(1320,26295833830209098598187012),(1322,3911101602428839280644),(1323,117659757953175),(1325,626473226154834541713504747720),(1327,2941239),(1328,4058752127206894747689),(1330,88520887820434),(1331,8486502191785355837590),(1333,1148555360443162791),(1335,14056968488198980911154),(1337,9335137994716478775460),(1338,5132068668962636007108238560764052),(1340,272378244514514779922241994774),(1341,10330613578271906013204),(1342,11400637341584805478450),(1343,93393688858179925933588505),(1344,255046176864330879080394727460),(1345,2190757759251544686370865824809028),(1346,46732801155094),(1347,2793783),(1348,292182262422707962826025648148),(1350,1026942225304035460),(1353,13134568224771864559652),(1354,12618036868861838139465),(1356,990910679707459780),(1357,103367511432038939215175750),(1358,534854781291756143354450206856),(1359,272378244514564324466885206041),(1360,6369295652669767745665013167644722),(1361,8707908163812835532964),(1362,89464680070535919931039782),(1364,122609909031058),(1365,14646867932857311076356),(1366,846844682976048207788157222934),(1367,105014636109986),(1368,10920981455021548027940),(1369,9408852906269715513496),(1370,12654934865555545702422),(1371,35667149065315288290213910),(1372,3837386685926860963865),(1373,1711489362825265260),(1374,1711436585126035539),(1375,126035128867282862048190532),(1376,13209264933140643504169),(1377,1148555360108077215),(1378,1148555359906701527),(1379,9076883580983483097254),(1380,1085496718316462281),(1381,107598382910851808959569961),(1382,1139543212379906244),(1383,9408852906269715611846),(1384,7969822189595405746312),(1385,8338788606713825362083),(1386,9335178533709859487901),(1387,139104396091610),(1388,12581233460404688822340),(1389,217706389577757),(1390,1148553160010981566),(1391,70125113957525223174865049),(1392,13134590746619634556964),(1393,9408965512754818957487),(1394,13134568225872584187940),(1396,1067478470241067140),(1397,139104999669853),(1398,124825944802264448179421222),(1399,70126146975193350909526149),(1400,1787958191607398404),(1401,812120101642945084477869203524),(1402,7859263336088862007444),(1403,8560118009301034123397),(1404,304564685535939171768556896278),(1405,68916741670855888258367620),(1406,75566165760667020611002522),(1407,631424986791645460172287713480),(1408,2924887),(1409,59546385810566066260443269),(1410,954875284611965077),(1411,32040260867454665727688722),(1412,564567156693471053444235296900),(1413,9076870068535265927331),(1414,1603343596663906357),(1416,1139548160450666684),(1417,109958210052137),(1418,1112518865903722660),(1419,14160674900),(1420,463918595274252313),(1421,128657961754837),(1422,534854781291756143354450165896),(1423,8449581680390569533588),(1424,534854781291724614308432330888),(1425,15975348768584749072420),(1426,74659729681894429093560452),(1428,31434026890058544154198052),(1429,4501446954582872047641),(1430,8892402627796627087535),(1431,1112518866104737967),(1432,1139548160517693653),(1433,1139540462795399294),(1434,71335183677956398759051412),(1435,1062977070777917636),(1436,3579060210200035606557),(1438,17114816570),(1439,132507057823962),(1440,1139548160853369020),(1441,8080529691580627828893),(1443,8449455562006669320340),(1444,9408924974310053511344),(1445,74357424408490929508909206),(1446,1085498367650930864),(1447,8449599694786998206597),(1448,1139534413400612990),(1449,29015916919841163728584713),(1450,139104999809212),(1451,170430141210649),(1452,74357719574409957548286118),(1454,3800484171886811750436),(1455,83568588398613),(1456,20804558886),(1458,2580791),(1459,3984960646212179370025),(1460,1351139265396162601),(1461,391845606395715609),(1462,69218973125745250625945753),(1463,9076798001593970114583),(1465,89464348038147043567673352),(1466,169328347783188),(1467,534845714089895152849112998036),(1468,9261373532570748764310),(1469,9335137994716478873769),(1470,117112149655684),(1471,1031441426817654949),(1472,14647039066893768007684),(1473,846786653983331405525146026057),(1474,47834460495897),(1475,574473697957081921931403608200),(1476,121504357056540),(1477,107598567396306946577735716),(1479,8302034752697527656605),(1482,8560230603689764896913),(1484,990910679573217413),(1486,1603350193733673001),(1487,8707894648615906992292),(1488,140204578652364),(1489,102762421292397422382063641),(1490,77078097884011944036024486),(1491,2804112281281264459785),(1492,1148550412170936464),(1493,9224444023324234522794),(1494,128657156366540),(1496,116554742833239),(1497,2064608),(1498,9335137999664684048585),(1499,1966177),(1500,169331569106964),(1502,119307279974472),(1503,414379549934395411),(1504,93694960978805109872001028),(1506,9335106460721517985940),(1508,169330495365149),(1509,8449455562006669197458),(1510,8191327264457341788313),(1511,10256772556582583205911),(1512,9335106469518751998149),(1513,1139548160517742797),(1514,828761848245551236),(1515,103366241099929),(1516,103357582999576),(1517,7932915196147468017815),(1518,1042378157802076468892043608100),(1519,132506788896870),(1520,8892402614600339890278),(1521,8744810653112195498132),(1522,828761848245592211),(1523,1022418282630906004),(1524,2080992),(1526,1333127619021185060),(1527,3837377684774584754212),(1529,69823915664425224804671636),(1530,1333121019938152456),(1531,1032478868801989584936373805106),(1533,132506788896868),(1535,215507366322201),(1539,9224484556820459643050),(1541,102762421305909871135793181),(1542,9335178533710732206298),(1550,108210298368316948605354022),(1551,139103321940125),(1553,12544240881519320178708),(1554,1067479570826682530),(1555,10330573044775748050966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2488221,get4 s2488221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2488221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12040bfc0fb0f89 0xc240494215883e 0x2ea2121c2c905a2 0xa4636e86db0a3e) (w 0x19a433980131695 0x13e446743098a36 0x18ac45045579142 0x1ff22f7c6df0a8a)) (q (w 0x16ac5ce820f1646 0x103427c85ee8bfb 0xf9448445ef8a36 0x1bb444143e587c6) (w 0x213c2f783e28c37 0x1aa4355888910fe 0x18d631183e28bdf 0x22341f1835f16a9))) (q (q (w 0x1b6c31186dd0a42 0x19a6434865d8d16 0x972340c4d302e1 0x2d4234bc5b5041e) (w 0x2b5423b469b86c6 0x10da363c3630d77 0x2c0fc867d098e 0x2d544e286c083f3)) (q (w 0x182c2818518886f 0x1260248882898f 0x1b2e2fa860d0e91 0x1fe03f82d111c1) (w 0x2eca366c001111d 0x220a372c87f006e 0x155c31a46e7806e 0x2b1445088cf09d2)))) (q (q (q (w 0x1bac44188890a36 0x213c43f82890dda 0x2872374c36b111a 0x188c1f1870189f2) (w 0x1ba437247078db2 0x122e24588828dd3 0x21b2384c3fb0a89 0xf8a374cb3d0dd2)) (q (w 0x2bf238bc3ab1176 0x6ac38083e30862 0x188c163836f1142 0x222438fc51b158a) (w 0x1c9e375884f10fe 0xcfe374833f072a 0x1ba619f86eb0bdd 0x1c04206876f0c99))) (q (q (w 0xc940ff80d48e57 0x61442e872904de 0xafc161864f110a 0x22843b788730c12) (w 0x276c206872b036a 0xf8c44484f90e02 0x1b44375884f10fe 0x1aac35486e90d9e)) (q (w 0x220c19f86710cea 0x1d206ac88d0dda 0xb041f186330aae 0x1b7436f86890bc6) (w 0xd541a98b43028e 0x12a42a141478d5a 0x1734453426f9436 0x1b4c190833d0583))))) (q (q (q (q (w 0x272438384a90162 0x13342748547067f 0xa2445088cf082e 0x1f04284814706d6) (w 0x20b4419822f0f8e 0x1ab422d8439021e 0x5c031435585f6 0x110c08b823f0d6e)) (q (w 0x2c444386ff0882 0x19434481bb038e 0x22cc19681fd01ce 0x1f4438a878d0ee6) (w 0x28e423082f70fae 0xd4c0a382810a12 0x116c0008439021e 0x213c3758481083e))) (q (q (w 0x3ec34386ed1106 0x1472031c2fb0d5a 0x1b5c500864f0162 0x17a417c40e78a12) (w 0x151c26684a90d72 0x217439480e7119e 0x43c1b982c905a2 0x120420f845b0872)) (q (w 0x2c401c40e7882e 0xcf442e8321046a 0x26044434039821e 0x170c43985e9110a) (w 0x229c160864d0b92 0xd0419680391262 0x1f5c3e887150f1a 0x142436b8a3908c2)))) (q (q (q (w 0x3ec3438481083e 0x171c4424039882e 0x17a42fc86d30c92 0x13a425486b90e0e) (w 0x105c4678547099a 0x1f5c3d180e6828f 0x142401c84610376 0x116c21c810f028e)) (q (w 0x3ec3438481083e 0x22cc274833e8073 0x14243c288cf0a8e 0x197c35a8a39106a) (w 0xa2445084170072 0xd54031836d06d6 0x10e408786ad05f6 0x1bb4441884f08b6))) (q (q (w 0x1f8201cc6eb1112 0x7ac28987e3016e 0xd1425c819b0bb2 0x1e143c888b3068e) (w 0x28e441a80639656 0x21b434a82f301cf 0x107c00086ed0072 0xe644680d50902)) (q (w 0x1bb444185ef0729 0x11e43c288b481ab 0x221c1d5868517ee 0x21cc161888504be) (w 0x1cac4ed88a10c12 0x1b3c1f184f90e02 0x1c7c33986ab0d52 0x21fc345851b01aa)))))) (q (q (q (q (q (w 0x1bac44482f3109e 0x21b434a86ed1106 0x2de05b86fe828f 0x51c20f848101cd) (w 0x21b434a82f30dda 0x4427885d06ba 0x22140c2887281cf 0x1c0430489db036a)) (q (w 0x1b3c1f1872b09f2 0x146c38f86ab0d52 0x2224427887f01aa 0x51e37688830dd6) (w 0x12e448480b717fd 0xd1c14382850506 0x71c3c888b3068a 0x28e446487850376))) (q (q (w 0x51c20f8481106a 0x21b434a82f305a2 0x223442780e706ba 0x18242e38648816f) (w 0xe605b803881cf 0xbcc19880631471 0x1a54240841f01f6 0x67428940638d0e)) (q (w 0x10401d801e816f 0x1ddc4cf88c70077 0xc06389f305d6 0x51e4348873110e) (w 0xeac0878ab308f6 0x2e3c31a8ac4833b 0x1c7a0f5c51b0d5a 0x2a1406a80f116f2)))) (q (q (q (w 0x6d438081eb10d2 0x116c345851b033a 0x21a206ac3ab0c6e 0x7f643f819d970a) (w 0x170c4df88a10e01 0x19c4354885d07c6 0x354313811103f6 0xb060fe884f0a36)) (q (w 0xbde439848d028d 0x7f2190c9f310d1 0x220c4ef884f01aa 0x1c7a06ac2f70396) (w 0x276c33984f903d6 0x146c24c801308e6 0x2a1443f80f10d16 0x4e4278869033a))) (q (q (w 0x7ec0da87011741 0x21fc4cf851b0222 0x21a40ce80c705d6 0xb0424680450c4e) (w 0x277c009887301aa 0x229a009c84f0c36 0x2b0c1b740d58dae 0x4e01c8012833b)) (q (w 0xe6208851b071d 0x22320f5c05307a1 0x1a6c42740138026 0x220a160c0010026) (w 0x44bf86c7176e 0x6941b742f78026 0xd5634380c4867f 0xb0642782c105ed))))) (q (q (q (q (w 0x21a217bc3f30835 0x148422e42c18582 0x1064326438f8862 0x151431e82f68887) (w 0x146c51788af13b2 0x276217bc68b006e 0x180c1f1851711de 0x117627d8519098e)) (q (w 0x6944ec82c706dd 0x1a2c01b851b05ee 0xdbc31589d885ef 0xf8c0e8851715ba) (w 0x307c263860308ba 0x21f222ec4fb0a32 0x5ec1374499970a 0x19b41f185170996))) (q (q (w 0x1264263860308ba 0x13ec60f851905ee 0x25fc21c810f16a2 0x1b740a4836e84df) (w 0x10c429084cb0c56 0x131c30183e303f6 0x117634588930a32 0xc1c000897f03fa)) (q (w 0x44bf86ba8933 0x147607888228a27 0x10641e083cb08ea 0xdbc15c864d0c96) (w 0x28cc36d8525115e 0x7f434583e30c46 0x1af417589a5083a 0x1334277851306c2)))) (q (q (q (w 0x122c44484c70932 0x4c4bf884f04de 0xb0406383070002 0xf2e10b897c84df) (w 0x307c28c82f703f9 0xc1c000897f09f6 0x4c137884f0caa 0x3c442f40138582)) (q (w 0x9be20e866508f2 0x17a42fc8bfb1051 0x3c41c588428583 0x1994137885f0756) (w 0x1a1428d868b083a 0x17c00f4475910e 0x1dc16088530cbe 0x11043e188c70d0a))) (q (q (w 0x175c0bb84dd0182 0x24c423a84410f9a 0x4441b68289110e 0x222406081bf006e) (w 0x5fa160c6ad09ba 0x5fe160887f083e 0x15d457480091849 0x4240548a2c8583)) (q (w 0xf5c26088430582 0x1dbc04389c70ca2 0x173428d836d0512 0x104401c85a113ba) (w 0x1204439887f072a 0x1ab40bf847b091a 0x22240098439021e 0x21cc01d811a8153))))))) (q (q (q (q (q (q (w 0x1f3401c88c70e2a 0x1a1422081a50f86 0x18ac443847506de 0x6fc1ca8ac50222) (w 0xbcc26e88890182 0x1c220bfc87f10da 0x2d3436f86490ede 0xb0620686270b86)) (q (w 0x11e4421838b0755 0x11d434287c501e2 0x1aac1f182c1110e 0x21b4179817f0ce6) (w 0x1a2c444851b1466 0x68c3d9417f90fe 0x2b7418486df138e 0x1734431833f0dca))) (q (q (w 0xe9c208803913ba 0x11ec2468ab310e6 0x21fc345851b02fe 0x43c054886d00c6) (w 0x222429580130002 0x96408d4063911a 0x1e8c38a8ac106e6 0x1f0c3e688c70ffe)) (q (w 0x3040df84750882 0x297c2c940a9910e 0x198c576879c82ff 0x1a1416888cb06e6) (w 0x11ec55983a30472 0x44430a88870152 0x13740df86ad158a 0x18c42e8013111a)))) (q (q (q (w 0x1102054c889021e 0x221c23a895d150e 0x231451d42598182 0x1684168887306e6) (w 0x13740df810f04b2 0x124212cc86d05e6 0x12345598873074e 0x2a4436825908f6)) (q (w 0x223400981bf021e 0x21fa031c06310ba 0x4c4468063042a 0x1ddc463801e80c7) (w 0xc8403b82eb002a 0x1a141af828910d2 0x27741d5838e802b 0x4445198c0d09ce))) (q (q (w 0x217a054c68b0a36 0x3ec343886d05e6 0x7f443f835f0902 0x18c4bf80490152) (w 0x4c000810f1112 0x182c5e940638a56 0x132c1a686c28153 0xf8c10ac4e70862)) (q (w 0x1a2c28d8a33006e 0x6bc38b42598152 0x96419f836f0072 0xb1c51981110152) (w 0xdc28d868b13b2 0x2a617b85188073 0x1de212cc603104d 0x10dc1af832105b2))))) (q (q (q (q (w 0x856000897f042a 0x1e400c803b11c1 0x5dc223811b047e 0x1d14459873b065e) (w 0x1e743cf87a1118e 0x6fc3ea82d906e6 0xee44382f30182 0x143c34f82df059d)) (q (w 0x22cc1a0872d06e6 0x162c40488010f46 0x2cdc44285a70a9a 0xe8c1e083b9083a) (w 0x2acc2a3884310e6 0x43c01d847b091a 0x276430a80c1037e 0xbcc345851b13da))) (q (q (w 0x18b44438685110e 0x6bc1f185d50bb6 0x133427b84e70326 0x21b4054833f06de) (w 0x276416381bf042a 0x25fc01b868b0a36 0x4009806313da 0xd7c57589c8806f)) (q (w 0xbcc39c886d1166 0x3ec343885f184e 0x3040fe887f0902 0xdc01dc00112fe) (w 0xde009806313da 0x18e23c83c30755 0xd34435815106dd 0x148431584cb0dba)))) (q (q (q (w 0x146456b81fb0862 0x7a0a8c68b0d86 0x640fec86d05e6 0x1d940bb84470cd2) (w 0x1ce446387451166 0x24c018811b0e6e 0x3040df83730592 0x57408781dd0916)) (q (w 0x25fc359888309a6 0x1dc34280011766 0x4432e81fc8033 0x1cec0bb83210236) (w 0x1e8446387451146 0x1dc00c879d0f3e 0x6fc36d862b00ea 0x220c269848b0182))) (q (q (w 0x45d9897f0d66 0x232a00cc6850d16 0x21741b780150cca 0x1b5c32689310572) (w 0x1b041f883fd0032 0x14842928ad70a0a 0x54424581bf0872 0x2ecc000897f0076)) (q (w 0x66009815d006e 0x9bc04983c7028d 0x6fc00a828906be 0x5644386850d16) (w 0x6bc17c84ad14cd 0xb24328801506de 0x43c0ee848b0872 0x1b6431586dd02ba)))))) (q (q (q (q (q (w 0x1a2c0008bb312fe 0x1e41af81fc802b 0x5dc190811b0022 0x231c3a288a30e76) (w 0xdcc3ce879f0f42 0x182c1f883fd002a 0x122c06081bf16aa 0xec0a8888309a6)) (q (w 0xdc5d9800112fe 0x64342801302ba 0x105417c4015910e 0x6fc360835f028e) (w 0x6436e82890916 0x1a2c000897f110e 0x4c01b8bb30076 0x240128b868127))) (q (q (w 0xeac1e2824300ce 0x42442e847908e6 0x18f431d880505a2 0xa241b680930d7a) (w 0x5740a8810f03ba 0x25fc36c862b0dba 0x541f184310002 0x1a2c44380191466)) (q (w 0x4c01b8bb30076 0x2f743a540258592 0x8f410c83871186 0x1a14060832f003e) (w 0x8f42c9406785e6 0x1e243a287751186 0xb5c2a680670f0a 0x17a430388850596)))) (q (q (q (w 0xe8c1d583bf0ca2 0x6bc23c806308e6 0xb24012886d06de 0x134c24580c1037e) (w 0x185436e86851106 0x44bf86d90c56 0x28cc00a83e30862 0xec34588870032)) (q (w 0x5600980371766 0x1e400f866513fd 0x1cec0bb811b0022 0x1e8446387451166) (w 0x541b9879d0f3e 0x3040df88870d0a 0xdc44184d30916 0x25c442e40118026))) (q (q (w 0x27544bd893110e6 0x221456b850507e2 0x189c561889b03f6 0x57421c81510022) (w 0xec000897f1106 0x2edc00980371766 0x25aa008c0371106 0x23fc4674013882a)) (q (w 0x2b8a00ac8a10aae 0xa2200cc0750512 0x1b6436e862b002a 0x8dc52840159466) (w 0x223a012c1e504c2 0x19f2008c0010022 0x63201bc55d083a 0x23a201dc18f010a))))) (q (q (q (q (w 0x52c01d40638a2e 0x101c032889f0512 0x13d4356835d01d6 0x211201dc6c91106) (w 0x3ec43f8b170926 0x2a7a032c87901e2 0x2b92033c5090c2a 0x17e410b88dd117e)) (q (w 0x17244398887110a 0x20a2049c5cd0b86 0xa4431182e31346 0x2412060c6db15ba) (w 0xc408c847b0202 0x221416482bb04fe 0x3dc46e83730402 0x231c451873f0f3a))) (q (q (w 0xfe405887850f16 0x220c27a80651046 0xbac049801110f2 0xec434833b13be) (w 0x444468879021e 0x40614c83728077 0xd043ce83450ad6 0xcc43c288c70f22)) (q (w 0x2214342854d0bf2 0x16942e185c9110e 0x118a084c69505e6 0xe94535824f006e) (w 0x1e2c44382790f7a 0x20d424389b90592 0x1641d488c90d0e 0x304457871f0e4e)))) (q (q (q (w 0x1944ef815d021e 0x21e44a2886d05e6 0x15f201bc8730022 0x19c433986ab17c6) (w 0x145c3c88aa080b3 0x15fc19889470f0a 0xdc335866d0cfe 0x251415d88fb00b2)) (q (w 0x1944ef8225055a 0x21b434a82f309ea 0xde008887901d6 0xb120a3c7270dc9) (w 0x221c3138ac3137e 0xf9c2b8854b0a9a 0xa1c14c84b509c2 0x20bc1a283470d72))) (q (q (w 0x20d43c287910682 0x1a5417981471192 0x220c032886d0212 0x22342fc89df0022) (w 0xfdc46b88c8831f 0x124c1f1887f081a 0x20ac35586a908ae 0xdc442818f0ce6)) (q (w 0x21e427a815d01d6 0x220c032886d0212 0xde44689df0022 0x1e7407b81010689) (w 0x1e1446388a30f22 0x1a5401b886907f2 0x19401d886d05e6 0x4442e888d1106)))))))) (q (q (q (q (q (q (q (w 0xee1ae8596806f 0x5406080d50511 0x124c52340158d5a 0x10b428b84ca8183) (w 0x172415d805907ca 0x18c4d140d5844a 0x5415d866d162a 0x3dc46e8201110a)) (q (w 0xfe404987851146 0x223401d886905d6 0x21e427a81b500ca 0x12e406a40158022) (w 0xa1c141813708ca 0x221c1a28347074a 0x1e2c4dc87910f7a 0x20d424383a90f0a))) (q (q (w 0x1640a3845b0d0e 0x6ec2e482250576 0x24bc4398065038e 0x1a5417981b513be) (w 0x4443c888d10da 0xa1c1428b068077 0x15a435c809d0966 0x20bc3968345068e)) (q (w 0xcc43c287910682 0x221c34280598a9a 0x1a5417985a50b86 0x16a402c40638bf2) (w 0x17e434a82f30d0a 0x21fc118825e80b3 0x2bfa049c835065a 0x115c22c86770ce6)))) (q (q (q (w 0xd1c09b818b004e 0x221c04987850f22 0xec442806300b2 0x21cc032815d01d6) (w 0x21e427a81b5125e 0x21b434a82f30022 0xee44689df002a 0x1e140c6879111f9)) (q (w 0xd9c41183f90162 0xbcc34a803b10d2 0x1944ef801510da 0x21e4446888309ea) (w 0xdc0da801110ba 0x17e410b8ae4802b 0x5643b8014806f 0xdcc1a182831451))) (q (q (w 0x145c26582d9026e 0x28845028889085a 0x81c10b86fb110a 0x208c07b80c3016a) (w 0x4443c88ab00ca 0x1e443ce82f30d42 0x2d5c3c288c71146 0x2a4436886910fe)) (q (w 0x2e2435089031422 0x4443c815d0d66 0x2e243508a108077 0x166008815d0d66) (w 0x2edc031c6a11441 0x57400886b31712 0x21b44cd887e8127 0x1bbc444890308ba))))) (q (q (q (q (w 0x2e243508777118e 0x4443c815d0d66 0x276434803b1106 0x221205ac21701ed) (w 0x21a404e80b50126 0x5401d888300b2 0xee2558a5a802b 0x15743048bad0cf9)) (q (w 0x93a02cc2fd0e22 0xc4164827914d6 0x1cdc3ce811906e6 0x21fc24383a506aa) (w 0x21e42c283ab0182 0x24e439801100ca 0x2764dc81110751 0x172415d80590125))) (q (q (w 0xab404e8887044a 0x164a02cc01110f2 0x1e343ba83330cc6 0x24e34287d70fa6) (w 0x1994330817f0665 0x24e118809308c6 0x1d42a2808704f2 0x1a1430a862b0c7a)) (q (w 0xa2436f40c19262 0x145c26f80c1114e 0xd1c5b288348183 0x30443682f30d2a) (w 0xe9428b84cb026e 0x15fc43f8947090e 0x19ac336868b162a 0x19404e888700b2)))) (q (q (q (w 0x8942e482bb1636 0x4443c82ad10e6 0x27633888ec80b3 0xaec04e80591105) (w 0x21e411288890b92 0x1bac0df86ed0022 0xcc202cc84f111a 0xc008888300ca)) (q (w 0x22e43bb88c705d6 0x16443486ed017e 0x16600a884f111a 0x21fc58b8493159d) (w 0x19c36e409d90f2 0x59435c40678db6 0x1f5c30e819f0d22 0xe943428465153e))) (q (q (w 0x233c04283fe8183 0x1b6458d83e30c76 0x19c1a688251466 0x1ab42d28019082e) (w 0x133433684568033 0x14240cd81730032 0x203439181930182 0xa841ba83250dee)) (q (w 0x2c405980410402 0x4641b98ae50ad2 0x1e743f9882d022a 0x6fc06287370e8e) (w 0x1b2444488790bf2 0xbec008888300ca 0xe942a6801d0d0a 0x169455c823d047e)))))) (q (q (q (q (q (w 0x21cc1d5809d090e 0x170c2e6886d110e 0x19444481bf0212 0x274a00cc0111106) (w 0x4641b98ae50062 0x31439b879d0fe6 0x8c41d284870d0a 0xeac04e85a91572)) (q (w 0x1942fc81bf075e 0x19e2c280111106 0x146c4ee8a331635 0x9b45ea409d8d16) (w 0x271c02682730183 0x17fc1e684e5089e 0x127c04e83ad012e 0x161403388730822))) (q (q (w 0x22240088879021e 0x13642780191106 0x7ec51982c107c5 0x19e31386890a36) (w 0xa243388a6b0339 0x1a241ab89af0b3a 0x1aa456140978c4e 0x218c37c80751636)) (q (w 0x25c1d48411093e 0x221c31388a700ce 0x43c4418019009a 0x2224427801110f2) (w 0x16444280150dda 0x1941fc4019911a 0x1bb43bb8883118e 0x1bac00c8869016a)))) (q (q (q (w 0x444468059110a 0x210405e8aaa8033 0xa1414d86f102de 0x1e143a287910686) (w 0x6fc5b582f30662 0x127c439404d8d0e 0x2fc31e899d0a82 0xd3443486df05d6)) (q (w 0x4dc026886d06be 0x21fc21685170996 0x22ac279803915ae 0x1b24441804900ca) (w 0x4443c86a10d66 0x110a01cc889037e 0x14941af88af1262 0x188c51986c10db6))) (q (q (w 0x13f427588b715ae 0x126350868b02a2 0x64c45b85271465 0x1bec56b870b0a32) (w 0x2c405e80b31326 0x21e41aa873714f6 0x8fc247852b0022 0xe940e48ab9047a)) (q (w 0x142a026c87f01f6 0x100429683b106f2 0xd5432687ab0fda 0xd7c4368b6b0592) (w 0x2b5c2ea86230d82 0xec26684eb116e 0x8fc0e4804d0cda 0x12ac07d8ab9074a))))) (q (q (q (q (w 0x21cc247804910fe 0x170c2e68885110e 0x1a8408785a50b92 0x213c0df801110f2) (w 0x149449840498a56 0x2b5c3118a330c96 0x1a2c0a884eb116e 0xaec45b404d8d42)) (q (w 0xea02cc22500c6 0x24201dc6bf02be 0x22dc56b89410c46 0x1a8401d84fd09d6) (w 0x143409c87248077 0x29ec08c80bd00fe 0xb2c198878b0e7e 0x1a1c0df8b6b05e6))) (q (q (w 0x5aa033c48501f6 0xebc033407f9682 0x164436887f0076 0x43c024835f009a) (w 0x1fc42780390a56 0x1a8400888791112 0x231c020801e8077 0x123c3bb801d133e)) (q (w 0x221c43980b50a9a 0x17242e185cd110a 0xbac00181bf0b4a 0x181c551401f817e) (w 0x2674442820110e6 0x1ce445180b50626 0x13443f80fb14f6 0x21a417580bf003e)))) (q (q (q (w 0x21e444480390076 0x7e42781bf0022 0x2a401ccb6b10fd 0x21e427986a110da) (w 0x5d4434403b8022 0x13cc361803b06be 0x4443c86a100ca 0x213c00f865505b2)) (q (w 0x5642e8019002a 0x194200cc94706fd 0x844131401f8c12 0x10635584ca8077) (w 0x2794024c9830ae5 0x16dc168820f0bf2 0x1665908130809b 0x1a5a032c0230e79))) (q (q (w 0x1dec611406785aa 0x8b4068812a8123 0x25e003800b0206 0x2761ee83e10c25) (w 0x183a054c6a70d85 0x2e9205ec3dd07c2 0xafc14940c38d12 0x5442640c58696)) (q (w 0x35617688dc81a3 0x2ca2080c61706e1 0x42610582eb0472 0x10ac33e82fd0069) (w 0x1abc33e41118d1a 0x51e20a864e826f 0x1ae2011c02300b1 0x171c4ab415194de))))))) (q (q (q (q (q (q (w 0x59623583a882bf 0x179a0b5c69511c5 0xe9451a416f857e 0x5fe00a888e82e7) (w 0x17ec15483e90ae5 0x5d607d8174831f 0x29920cdc6a91485 0x289208ec11d0142)) (q (w 0x17da0cec0090442 0x109c2128a55160e 0x11540038022833f 0x17e43a0402395f6) (w 0x784425807e838f 0x71e0e38b9c80ff 0xe6c1148be70b01 0x56e264815a8393))) (q (q (w 0x776101820d1159 0x11bc49d852117d1 0x15644b741e18862 0x1542e2827a83cb) (w 0xd04417896283f7 0x17a41ba857283fb 0x1bc0448b1c840f 0x2460488754842b)) (q (w 0xca116c2ff1015 0x128c11942378b8e 0x125c22942338722 0x12c57742438856) (w 0x1f603e83b484bf 0x9be225844f0269 0xe3a139c51d08e1 0x180432442918d16)))) (q (q (q (w 0xbac06589a48533 0xa8656c843e8537 0x221a156c5850ba5 0x16141d542c18b76) (w 0xb3e2c285ce858b 0x221a16fc5850759 0x157c44342f78ab2 0xc262c2856485f3)) (q (w 0x221a0f9c58503e5 0x166444343218c4e 0xd5e2cf88868667 0x221a1aec59b110d) (w 0x168c44343678b3a 0x93e2c2824e86e3 0x236a1bfc5850c65 0x1704443438b8b0a))) (q (q (w 0xe562de8886871f 0x221a1d5c5850ba1 0x1a3444343ad8b8a 0xf063448886877f) (w 0x221a1e1c561110d 0x18b444343c58c42 0xf363188886878f 0x221a1f2c629110d)) (q (w 0x91444343a7874e 0xf9e2ca8886848b 0x221a123c247110d 0x1a444342498492) (w 0xfa64a5888680d3 0x221a1fec9cf110d 0x209c44343ff9062 0x109e5098886880f))))) (q (q (q (q (w 0x221a218ca31110d 0x26e44434437942a 0x112e56688868887 0x221a22ecac7110d) (w 0x1d2444344659592 0x11c64f3888688d7 0x221a23ac80f110d 0x25ec44344799232)) (q (w 0x12362c2887a8917 0x221a0f6c1ed110d 0x2fcc443448f92ea 0x126658588868923) (w 0x221a056c5850159 0x50c44344ad927a 0x131e36588868287 0x19212cc259110d))) (q (q (w 0x30c44340658b0a 0x96e12d88868187 0x221a0fdc1fb110d 0x79444341118222) (w 0x13264c686b883cb 0x7ae2e6841503d5 0x92a26fc35f0151 0xefc33e44e1856e)) (q (w 0xa2c0db450b8856 0x2c044c041b78602 0xa2e1d286831382 0x2ac2286c0e50485) (w 0x143e11c895d121a 0x82c370875117d9 0x1de03b80748a27 0x6cc14482b906dd)))) (q (q (q (w 0x1b6c36c864b10e2 0xbe41e285e68a3b 0x125403445578d46 0x15665ef836680d3) (w 0x14a22afc3210db1 0x83c3aa452981c2 0x96c06c84908ac3 0x46639b81188923)) (q (w 0x1f2c4198abd0889 0x16dc2b987fb0fee 0xbdc33e456586fa 0xf0419086da8aeb) (w 0xb0417b80c28b0b 0xcae065832a8b27 0x25920b5c2f302d5 0x171c43345958b96))) (q (q (w 0x22cc26e84c88b2f 0x173456f4599905e 0x1676002861c8b37 0x167e1c884a31091) (w 0x21b22d0c40b0915 0x183421b45a39206 0x16ee3028032886f 0x220a24fc49f1105)) (q (w 0x128444144f389e6 0x14be29788828943 0x220a27dc4fb1105 0x75444141d783ae) (w 0x13d627a888283ab 0x220a204c4091105 0x13e444144f789ee 0x13c6278888289f3)))))) (q (q (q (q (q (w 0x220a206c40d1105 0x145c441451b8a36 0x147e28f88828a2f 0x220a298c5311105) (w 0x104444145338a66 0x104e20988828823 0x220a29bc5371105 0x14fc4414417882e)) (q (w 0x14e629c88828a7f 0x220a29ec53d1105 0x126c44145358a6a 0x124e24988828937) (w 0x220a29dc53b1105 0x139c44144e589ca 0x13a6274888289cf 0x220a28ac5151105))) (q (q (w 0x74444141d383a6 0x7660ec888283a3 0x220a2a4c5491105 0x150c44145418a82) (w 0x15162a288828a87 0x149a2a3c5471105 0x14ac20c45278a56 0x12ae29584aa8833)) (q (w 0x77a282c52b0a09 0x14ac25341df8a56 0x6b625181ac894f 0xf2a073c40b01cd) (w 0x1a0c5c143cb8be6 0x661ee80188a57 0x1b622dec4f30d85 0xfbc1f145c18a36)))) (q (q (q (w 0x1b622e1c3d507a6 0x181c31e8a5b0cda 0x171627985410822 0x173e345851b1465) (w 0x17462a1808f0a81 0xce1ca82f70065 0x1502248c49f0921 0x2f922e9c40d09e2)) (q (w 0xca42c745d9844a 0x29fc5ba43298cc6 0x25fa16ac2d50416 0x10342a445e38002) (w 0x17de5af88788bdf 0x17fe20f847f0881 0x1eda088c1430221 0x2f121c4c3890f52))) (q (q (w 0x157a300c3910b76 0xf1414c455f8782 0xb5605f82d48533 0x185e21684e5112d) (w 0xd1a30dc2bb1129 0x2e9c03c86f50282 0x2b2c0c780170506 0x22f401d82a50552)) (q (w 0x1df43c7870f07d6 0x230425882ed0eee 0x24c432740178422 0x506029827880f3) (w 0xda13cc69511a5 0x105c2a34037917e 0x189e20883d48c43 0x11ba314c5e31441))))) (q (q (q (q (w 0xfd4283462d8a36 0x141e1d4833287eb 0x18c609d813f1159 0x151a319c4f70d7d) (w 0x66a1f8c54307e2 0x66e15c82b5180e 0xf8a31ac5cd10c5 0x157a32ac4e709ee)) (q (w 0xd7c360465d8a2e 0x1a2630386698bc6 0x15ee2bd83ef0c91 0xf4a346c1d700e9) (w 0x1afa1f7c3d507de 0x6c4096469789e6 0x176619b85d88d37 0x97c13d82e1049d))) (q (q (w 0x89419b80090096 0x10ec10488ac84bf 0x111c21084230192 0x10ee4598341087e) (w 0xe7a223c2250575 0x36401a8457093e 0x249a01ac0070016 0xe0c45640d9892e)) (q (w 0xe1c17882128d5f 0x187c31c42138192 0x10ce17f843285e3 0xea30fc2db13d5) (w 0x242216dc04305b6 0x4d235bc2870506 0x165235dc0550946 0x128c44b4595844e)))) (q (q (q (w 0x1b2e20886488d8f 0x239a367c93513ad 0x1522368c4a109e6 0x1ba624f86e58822) (w 0x15142a184110951 0xb5c165870a8de3 0x1b1c20d85408deb 0x24d420d46c78942)) (q (w 0x81e10386be8df3 0x151a37fc4130a91 0xcfa380c1d90826 0x1b74383c289058e) (w 0x1c1c2a147098db2 0x126c37386d90ba2 0x74c03a47078d16 0x1a2c316471583b2))) (q (q (w 0x21e2316c4930856 0x12fc29347178482 0x15449a81328e3f 0x15342d489fa8e4b) (w 0xe944e08b010e4f 0xde42fd8a0a8e53 0xd0c32f83488e57 0x198c32d83468687)) (q (w 0xe6c113802e8693 0x15449a8626844f 0xe3c1d483708c4f 0x151232fc0c30642) (w 0x189a398c51709ce 0x253404e46278b9a 0xb60168b02813b 0x12a2088c4930221))))))))) (q (q (q (q (q (q (q (q (w 0x12a62a2854709e6 0x2bea0d4c1a90995 0x1843184735800e 0x1ce60bb817100be) (w 0x1cee1eb849505bd 0x1ae239ec5cb04fd 0x1e3c397882d0966 0x12ec0a844b38f26)) (q (w 0x5462598347096a 0x26e04d80fb0851 0x24ca214c4f314b5 0x6cc38f44b389d6) (w 0x4de17c8136896b 0x15d225dc4931531 0x178c36145758bc6 0x1a4434987b68e83))) (q (q (w 0x1b6c0d985268e87 0x101e0fa84068e8b 0xc062ae83010cf9 0x1cf619b80550e79) (w 0x1aee07283370d75 0x188c2f3834b0db5 0x1d2607284588e8f 0x114a30bc49f0c2d)) (q (w 0x67a3a5c42b0926 0x1a4c583419f8cc2 0x1d5627884508ea3 0x10623acc6a31621) (w 0x1c542a4475b9076 0x7460e8868c8ebb 0x108621084d1087d 0x14761e083210a39)))) (q (q (q (w 0x1a3631187451465 0x1c8e0de81cd0e45 0x16f23a2c49311e1 0x3fc385476586be) (w 0x12dc295476b8df6 0x1096117842511c6 0x193c15cc2b90db5 0xb442fe44b78c56)) (q (w 0x1c2c16680248bfb 0x9607a86fb01f2 0x8bc3ff89591529 0x307207cc683074a) (w 0x1dd634288c70ffe 0x1502247c5e3091d 0x1a2c28d88f10772 0x151a3bdc4f31532))) (q (q (w 0x10442a047878e2a 0x1f6041807c8f2b 0x20e0cb81951131 0x22c0cac861049d) (w 0x2d3420c8b9500e2 0x19c428e408b8c9e 0xfec2a441978186 0x145c32783e30ede)) (q (w 0x2f0228ec411126a 0x7340de872305ea 0xe1c12a8373046a 0x1e8c3c683410ae2) (w 0x11f454d87d70fa2 0x65c28485e90a3a 0x117412986db0db2 0x30c338854b0782))))) (q (q (q (q (w 0xe9c43f86870746 0x16d4444832106ce 0x16dc43982310b4a 0x157a0cbc239110a) (w 0x25cc5228163097e 0x65c43c87171256 0x19dc33883c108ba 0xc841b380c30786)) (q (w 0x8c42d285b51112 0x8e444285b710e6 0x72c1aa8118832f 0xf8a08cc0fb090a) (w 0x145c24f81630eaa 0x1b6400888790232 0xe9c43f8197109a 0x19c433b83670746))) (q (q (w 0x21cc061832108ba 0x22142da85b71112 0xf0412b85a50462 0x164c5db41198472) (w 0x65e11881190472 0x213438a89350a85 0x145c27388790022 0x1a8426383e30c2e)) (q (w 0x7364ef888c837b 0x16e44398197037a 0xf1c1e685931112 0xf0411882f706ba) (w 0x46608c82390b4a 0x125403482d312c1 0x1b32034c3c30cee 0x2f4424741198232)))) (q (q (q (w 0xc120cbc44b0c52 0x13f428c40a5814a 0x94e28d8706837b 0xf5a12ac4110f0d) (w 0x2c22028c41500a2 0x259212bc49f09e6 0x157a169c229072a 0x146c36f42f58a36)) (q (w 0x112e304857a860b 0x117a242c5c90301 0xbf45a3445f8cce 0x1b7c2988b48891f) (w 0x67414980c5056a 0x25fc31185e70d12 0x1fe42cf419d8ab6 0x171c328457b8cee))) (q (q (w 0x28409a45938822 0xa7412e40a18266 0x1c3c1a286b9053e 0x1e143c48791105e) (w 0x1a54179823912ba 0x1a2c28d8472853b 0x154167459f8926 0xc8a13bc27504ee)) (q (w 0x1512167c22505f6 0xb1c1bf46098df2 0x1be624d85428ccf 0x287a383c41b0a8d) (w 0x1a2c2e0403f807e 0x108c05c84408b83 0x113c0158a8c8173 0xaee2e482ba8057)))))) (q (q (q (q (q (w 0x108e1f086a90d19 0x16720cac19504f9 0x162c11e823f01fa 0x231c3ff87750662) (w 0x2d45f787770702 0x153400186c9042e 0xff21c0c3a505d6 0x21c04683d505be)) (q (w 0x2ccc0de83e28b17 0x3741b441bd8d92 0xac43bb459d8646 0x1a3607f83308563) (w 0x1e0445e84e30621 0x85c2fc87cd0f92 0x198449c831089c7 0x85c2718ba30cca))) (q (q (w 0x31e2fc837d018e 0x10d2188c2390bf9 0x103400f44358e0a 0x3d40598114803f) (w 0x861ba802081eb 0x45610785f903f9 0x1c52032c00900c9 0xb345b941fd858e)) (q (w 0x17f634e87f0859b 0x1996070804b0269 0x51a0e0c2fd0381 0x13d442741478b9a) (w 0x1c1610f87f48d3b 0xd641a881af14ad 0x75442740a7814e 0x856050821486a3)))) (q (q (q (w 0x170a38bc0cb1771 0x11941df83a703c2 0xe9e24e80550b9a 0xff21dfc65d111d) (w 0x23d419143fd8822 0x3744bc884e8b87 0x4e421a47558162 0xd1c35c8283027e)) (q (w 0x1a543c98833068a 0x10ac24a8b1e827f 0x249c0e0800c886b 0x8ca3bac42b0d16) (w 0x8ce0728b1f16fe 0x1e1e2a283f30c1d 0x2aa2075c0eb109d 0x1e5e09a812b08da))) (q (q (w 0x1e6635085c110fd 0x2a0c21285fb0a21 0x2a241be854d0f86 0x21b444282f30882) (w 0x289419b83230162 0x7bc1b2819305ca 0x13ec1b788af0012 0x12a41a58293099a)) (q (w 0x19bc3b785e70a32 0x1b0424683a50cd6 0x10e42af86d90dbe 0xebc20f85c10d92) (w 0x16942ea879908fe 0x180c326819b1282 0x14c428c41938d42 0x1d1c1b744258c06))))) (q (q (q (q (w 0x170630185188953 0x1d1e426801110f1 0x66c36d84a90d81 0x180c212864d0d42) (w 0x12a62f2851f0c46 0x7bc512898b0755 0x1a5c3a347a58012 0xce410a86030d42)) (q (w 0xb7c3d2829306be 0x179425483c10d82 0x250434b85cf07be 0x1d404489511262) (w 0x193428f86a10336 0x14bc3118603084a 0x4b43a342158b82 0x1c0158951021a))) (q (q (w 0x24c41d583cf151a 0x1d4044852f1282 0x1094326851f0336 0x1a5c2e7825905be) (w 0x188c10a85e70ab6 0xae2e086030d42 0x1eb20cdc0111099 0x16a439583b10876)) (q (w 0x674442837d0a9a 0x1754364829b10d2 0x146427d884f099a 0xe9423f841f0802) (w 0xcfc2a3841110e6 0xd2c43c8799165e 0x1b0436c866b0bce 0x188c30186970dbe)))) (q (q (q (w 0x676350802b0abe 0xb940c985cd10e5 0x250432688af10f2 0x14641a5819d0a72) (w 0x1b043358b2f0bce 0x1a5c01586d90dbe 0xae35086230c06 0x136c04080ff0709)) (q (w 0xa2c5408a0d1416 0x107c31b854d06fa 0x9d41008885074a 0x193c2f485a50756) (w 0xaac161884f0f32 0x4a409386d30c9a 0x1c243b7833f03aa 0xa2423d8a210a8a))) (q (q (w 0x44426893510e6 0xac32a86a10abe 0x5ec3cd83e2824f 0x151430581a503b6) (w 0x16f427986970942 0xac350812710f2 0x16f41a6879a824f 0x182c1f188af10f2)) (q (w 0x4a609386a10056 0xac09481bd10f1 0x64e32a85448253 0x4a4008884d03b2) (w 0x55a093c1270056 0x21ca01ac35f006a 0x4a642e887f1632 0x127c01a833b032a))))))) (q (q (q (q (q (q (w 0x18ec008804110f2 0x146423b884d07c6 0x2340438a21135a 0xac29d81d10e2a) (w 0x1b7c315866d0abe 0x1a8409386e70dba 0x106015819300de 0xf8a0c9c02b0325)) (q (w 0x14ec0d089ad0996 0x18ac02080750326 0x49c36e86df0cda 0xd2020c02b0d42) (w 0x4a201ac5bd1422 0xcec0be825715ee 0x1d4161803506ca 0x191436f82890356))) (q (q (w 0x1e6c216863d0c8e 0x157c37885bd0d2e 0x288420884170a7e 0xac1f186a10a72) (w 0xa444268041081a 0x14e4206802b07c6 0x157c0208411058a 0x18f428c40358d42)) (q (w 0x282a094c6df024f 0x64e2a685a906fa 0x1e642f483a5110a 0x28842af86d30a32) (w 0x49c36c419d8d42 0x21cc0948879033a 0x104429c80350942 0x11ec35080410802)))) (q (q (q (w 0xd42978518806b 0xd601a851715ae 0x1c243cc847f0339 0x21e443984010c7a) (w 0x15042a185d10252 0x145c27385c50f2a 0x10601a86a115ae 0x49e02084e70a31)) (q (w 0x4a631582b90c99 0xae093802b07c5 0x17bc09487150e8d 0xac27b840d135a) (w 0x1a8401a80410d2e 0x153c2f6856a8057 0x82c539885c806b 0x156c24240418402))) (q (q (w 0x5ba093c60307be 0x1d2c08541298c4a 0x1b3208ec1a3023a 0xe940c9402b8056) (w 0x5be442887f10e6 0x31e01580c71119 0x21fa0c9c6ab0cb9 0x64c129854d05de)) (q (w 0xbb4000888f0d56 0xc015888d0d2a 0xa6a0cec0c7109a 0x19b440f884f09ba) (w 0x21fc20f847f01f2 0x64c12985a90a9a 0x2234000888f0a2e 0x67443686b10056))))) (q (q (q (q (w 0x2a4a063c0c7109a 0x138c3be8445117a 0x32c2fc82170e2e 0x31c26684e9109e) (w 0x21cc1be802b111a 0x3e63bb8bb8818f 0x1b320cec5150df1 0x16a457941a38a2e)) (q (w 0x1004000888f0326 0x21fc23f81a30a8a 0x213c0ea84e9033a 0x1eac07c85f70196) (w 0x21cc1be8439018e 0x3e62728854818f 0x21fc4268b1901a1 0x31c43c82c50c5a))) (q (q (w 0x4447819310e6 0x38c1cf8998833b 0x150c2e880f90e12 0x21e4272819d0942) (w 0x1aac1ee8567018e 0x31e000888f0a2e 0x24d412a863502c1 0x444781930a2e)) (q (w 0x127c3ca41618822 0x2134008887909ca 0x223c28b80c702c2 0xdd45f740c78002) (w 0x15342d582df079e 0x1aa40b141618422 0xe3c1e084b707ae 0x1d4074805702c2)))) (q (q (q (w 0x21e4000888f03b6 0x3a6128884d0022 0xf3c18983750f05 0x213c2a682df017e) (w 0x75c04383fd0b4a 0x69c074808d0b16 0x127c37485410a36 0x844000888f0822)) (q (w 0x21e426801110f2 0x23543be870f17e9 0x21c439884d008a 0x444780d1018e) (w 0x1ddc4638b56810f 0x2fc2e7831310fe 0x13d4278884f07c6 0x441088879010e))) (q (q (w 0x4447884d01a2 0xbe432f4087818e 0x231c18681230462 0xf02046c8d50eee) (w 0x1ddc463808d13a2 0x2d2046c88f11aa 0xde3138873006e 0x217444783c105be)) (q (w 0x22340008087011a 0x16a41c040d18056 0x18dc16f862710e6 0x21fc046885d0baa) (w 0x3a6000888f010e 0x2f7c17c83fd0a0d 0x28cc28f893101d2 0x188c046885d01a2)))))) (q (q (q (q (q (w 0x2f02046c001111e 0x169442e821b05b6 0x21cc1d483670ab2 0xc175887f0d1a) (w 0x122a068c30d0462 0x1614068838f0a3a 0x197c2a586710abe 0x1c3c45e830d0462)) (q (w 0x2d43bb877d118e 0x444783c10642 0x2341f1840d010e 0xdc42e408d818e) (w 0x21c015888d0246 0xc1201bc08d05be 0xfec315864d0ede 0x10342a385410e2a))) (q (q (w 0x173c24d851b07c6 0x223c0638087006e 0x2364ef80378002 0x1a5a063c4f1129d) (w 0x13b442740d1940a 0x48e277884e81d3 0x58643985b71109 0xaa415280610d6d)) (q (w 0x68e0fa85e6833b 0x6ae43985b91111 0x18a2034c0690a15 0x88443341bd89d6) (w 0x1cec1e841d18aba 0x75e4fb819c83ab 0xf5a10ac9e10019 0x23d410a42218826)))) (q (q (q (w 0xb0c1b3421591f6 0x1b42a4425387ca 0x104449a87150916 0x57435986ed0326) (w 0x277c1e180c30492 0x1b621c86cd0b4a 0x95428f86530499 0x24ac07286ed0e2a)) (q (w 0x11c4124806d10f2 0x169400583c30186 0x1b636689df0642 0x30c22e81631489) (w 0xff407c84e10782 0x1bb443c892b1386 0x1b344ef806d04a2 0xfdc2d0406d8b4a))) (q (q (w 0x193c3b7854882c7 0xffc1dc84230b0a 0xfd41f184650d52 0xc840ae86b30782) (w 0x1bb40c942498872 0x30a0b1c1630492 0xb9425b82b70ce2 0xf0437683fd0822)) (q (w 0x944366816300a2 0x1464ef806d0b4a 0x14602886ed1269 0x1b634382f30e5d) (w 0xdba0b1c191109d 0x1440b0419195a6 0x139422940518b56 0x1922124c42d0942))))) (q (q (q (q (w 0x2fc5ba42578eb6 0xa2628d888e84b3 0xf8c00c8677018d 0x127c1c885c7125a) (w 0xbd41d442918c2e 0x2bc418542ab8886 0x2c4a15cc1210176 0x6216dc2f70af6)) (q (w 0x125c3ba401987be 0xf042218a370752 0x1b3435582db1626 0x10e4495823285df) (w 0xf8c59f84068467 0x94400c82ef0186 0x8cc58982db0d9a 0x169411981ab0b4a))) (q (q (w 0x18044ca861085b7 0x2df44a988fb102a 0xbdc1e082d30066 0x22240d585af03a2) (w 0x1b7a0d5c6cd0b4a 0x6bc02b81d50c7a 0x8b41e0810b00de 0x165c47a8229146e)) (q (w 0x12fc3558435046e 0xe442168457098a 0x21da02bc1d112a6 0xa441c88457116e) (w 0x15742ad89531626 0x42e0d5867705ee 0x15e11b8057167d 0x186c354843311e9)))) (q (q (q (w 0x2aba0eac01907c6 0x75435582bd0382 0xc8422183a90856 0x15c58980c30782) (w 0x169412881ab0216 0x9943bb40578d9a 0x15a061c8690dc2 0x15e08c80c305b6)) (q (w 0x5841be804904b9 0x2232024c88510e6 0x30e2f485f90d82 0x5c40bb805f0c61) (w 0x22145ae885c8217 0x6ae28b888e82e3 0xecc1da837b0709 0xe9416680250376))) (q (q (w 0x110c08d81171432 0x21cc1d48045090e 0x12ec02b829110fe 0x43c04384f5110a) (w 0x223c00a801110f2 0x1ec439f88890002 0x1bb43be870f0efe 0x4447801516ea)) (q (w 0x35c0f186eb0162 0x21a012c01110f2 0x35e08788850dda 0x21fa08bcb1910fd) (w 0xaac162862d02ea 0x167a08dc2910d5a 0x121c078887f162e 0x21b4176899f0226)))))))) (q (q (q (q (q (q (w 0xa4443980450236 0x213c0df80d70dda 0x4443c8889004a 0x2c4000888f002a) (w 0x18b408b40258dd6 0x21cc1558113858a 0x222404388850522 0x1bb437586ad021e)) (q (w 0x223c00a801110f2 0x5208dc86d0002 0xbb4000888f11be 0x1ee422141758236) (w 0x277c1d48087110a 0x43c22c849f0926 0x223c00a801110f2 0x1bb408d80250002))) (q (q (w 0x960ba8777118e 0x35c02b803f027d 0x1df438782ed13be 0x1bb427a884f0416) (w 0x5d44548025099a 0x444780150236 0x64a012c01110f2 0x35e14888730226)) (q (w 0x1aa42e781170555 0xa4443980d7128e 0x43c4ef8087110a 0x223c00a801110f2) (w 0x21dc44680250002 0x213c3bc8258804b 0x4447801505a2 0x12c444240878396)))) (q (q (q (w 0xb441b9879f1146 0x444781cb002a 0x21e4012890310da 0x222206bc0870022) (w 0x223c37780d700c6 0x9404385010002 0x2222031c01110f2 0x9403180878056)) (q (w 0x294409e872081af 0xe243798a550cc6 0x15ac102887f055e 0x2da40c78acb006a) (w 0x1dec511803f04ba 0x1c3c1f588bd093e 0xb543bf877d10e6 0xb4410580bf04b2))) (q (q (w 0x4443c86970bd2 0x16d403180250d42 0x44478015110a 0x5c2d1403f81ae) (w 0x22142da803f109e 0x17a400a82d101ae 0x21e435080630d2e 0x444780250022)) (q (w 0x115c23d8020802f 0x5f43d885430e62 0x27e4427876702f6 0x15c439804505aa) (w 0x16f4279820b1112 0x1e6c30b842d0d42 0xc3c30283e30a2e 0x18c0158697002e))))) (q (q (q (q (w 0x5401286a105a2 0x4443c8001111e 0x5e021861e802b 0x139413c80cb10f1) (w 0x19b434c4021899a 0xfe23f8728804b 0x10e49b83ad1361 0x18e0868a5713f9)) (q (w 0x2eaa05fc4a10e91 0x180c2ab40d78c0a 0x35e35180d6821b 0x722009c2e30025) (w 0x156c2dd40ed81da 0x45e2e484468227 0x1c0208dc2c10531 0x1a9c3b2413f926a))) (q (q (w 0x5f6112873c82eb 0x19920c7c2f705a5 0xb8c0a34193866e 0x6ee35888cc828f) (w 0xa2a0bfc00102fd 0x196419441c188fe 0x7562e4825e8393 0xfa105c67b1795)) (q (w 0x24d412a403f8d06 0x956343868c8453 0x29d2068c5e301a1 0x12243ab42598be2) (w 0x7de0fb81f884bf 0x542056c5630159 0x125447941518d26 0x996345888e83f3)))) (q (q (q (w 0x223a13cc6a9111d 0xf04447428b8d56 0xaae36b888e8533 0x223a15ec6d3111d) (w 0x188c44742cd8642 0xb56315888e85a7 0x223a16dc6d5111d 0x149444742e3879a)) (q (w 0xbd6290888e85df 0x223a182c36d111d 0x18bc447430b86d6 0xc4e291888e861f) (w 0x223a190c3c7111d 0x1b7c44743298a3e 0xd9e36d888e8673 0x223a1b5c6dd111d))) (q (q (w 0x52c427436d8db2 0x5360a6884e8297 0x213a0a4c149109d 0x53c427417b82f6) (w 0xdee281884e829f 0x213a1c0c4ff109d 0x33c42740dd81ba 0xd8e1b1884e819f)) (q (w 0x213a1b0c361109d 0x36c42743858a02 0x60e0c1884e81b7 0x213a0c3c187109d) (w 0x13e4427438989d2 0xec627d884e8757 0x213a0c6c18d109d 0x624427418b8316)))))) (q (q (q (q (q (w 0x55e0ae81568313 0x76a0acc15d02b1 0x57428241db82ba 0x77e0ae81de8767) (w 0xd921b4c15d06d1 0xb4c326415d82ba 0xed616a836686cb 0xdaa077c93101dd)) (q (w 0xea21dcc36d0cce 0xc841b683710512 0x14241b643c185f2 0x231c1178aac8787) (w 0x206c34e8458878f 0x3a60748854879b 0x92a1eec1ab0771 0x2274565424b8616))) (q (q (w 0x206c12143df8422 0xad615a82e48487 0x128440d869d08a5 0xfd61c786ca87cb) (w 0x6c14a81ef0281 0x7be24e82de8037 0x15c41ba81eb07ae 0xcec05a877d117a)) (q (w 0x1534029841510d2 0x7ac51b889e83d7 0xa562b3820103e6 0xcee1af87db09bd) (w 0xcec434821703d5 0xa540a0824f0012 0x181c00d8195110a 0x176c16685e915ae)))) (q (q (q (w 0x14c0a38013057a 0x24c418580750636 0x13045b7401b860a 0x2ce41f1882310fe) (w 0x21e4175840f0196 0x22dc1b088690ca2 0x18a44ab86890c0e 0xb4c16285a9110a)) (q (w 0x1d415e82cd0556 0xac2d2830b060a 0xac405a405390e6 0x137c1d488690ab2) (w 0xa641b684bf05ea 0x2b5c30388850b52 0x6c439805310e2 0x1d418d885d1262))) (q (q (w 0x14e2d2830b060a 0x99414481f91039 0x15620a0c42b0926 0x1dc44bc41eb859a) (w 0x25320fcc2170196 0x95a103c4eb040e 0x181c16084c7078a 0x65e01585e3032e)) (q (w 0x1354030837907d9 0x6c40d440618bf6 0xa2c13c83e28353 0x21fc240884c8363) (w 0x10441c783d6852b 0xac60d8836c8557 0xcee0d883bf07c5 0xd9c29881b300f1))))) (q (q (q (w 0xf165ef829906da 0x1e60e9853d00f1 0x27a21f6c2250c25 0x12845b643fd944e) (w 0x166c5f2804b07fa 0x18ec01583ed04fe 0x98213fc63f0bb6 0x20043b48599076e)) (q (w 0x29e42c880f11012 0x21742d8823905a2 0x126c43f83a504fe 0x1a142a3887308f6) (w 0xb5416687150452 0xe2443c80010336 0x22341f184bf09ca 0x184c31e86150bd2))) (q (q (w 0x9862ed802b07f6 0x1d1a13fc4e507c5 0x176c1fd83e309ca 0xddc34881dc876f) (w 0x20bc55f825d0d72 0x164440488010ed2 0x21fc53c83a501fa 0x21cc589847b0936)) (q (w 0x1c5411482390a8e 0x12fc16a82cd0d0a 0xf8c00082d1095e 0x17a426688791226) (w 0x18f42ed861507f6 0x9fc4468261076e 0x7762ed83fb0056 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,974901),(2,201762665545732),(8,696345),(9,1085497266058633361),(10,434201),(11,10920940922627049201681),(12,8892375604550803562701),(13,626470506219228779248977518718),(14,31435797993676145474871301),(15,8892375604549393973344),(16,547235690664934442420389978141),(17,4624924244414942749162676090511508),(18,9113682483092091478169),(19,125357748953229),(21,16980516960),(22,7268845924141365510277),(25,1062975420436652134),(26,1603340298196131876),(27,132497929928757),(28,963802759071768601),(29,89464348029142593159110664),(31,31133566489239492302766102),(32,9335137994716477825061),(33,60755016450748668550365236),(36,564561108189993689093356437540),(38,4612140922126490476552),(40,564555367452737661563838996509),(41,76473450281559164925583400),(43,125908376428585),(44,65289890294399977131229320),(48,128452095013250388629987357),(49,9224480046622285480087),(50,70124966383568784871956583),(51,1333127618886967334),(52,75566756024948882786369638),(54,15532708003099890565179),(59,11678236689),(60,596759038582105001575692050528),(61,29015916919841163728584717),(62,99135754527523827993550865),(63,139104395894972),(65,12618969110686168522783),(67,16979460192),(69,4888650044063829477219215298322529),(70,68726255517749),(72,34155881038276065239531540),(73,413507640491743258739032506390),(74,564565947767651419570452988041),(75,564556274589981885982011711624),(77,14647120164676905934871),(78,8744783632064186974356),(79,127242468005662085500534803),(80,7969822190145161552008),(81,9224371956933029175443),(82,837768498751226005),(83,9224335910541676855447),(84,139102986404027),(86,619041354936859380714661240935),(90,20670357557),(91,12913288357932669026327),(92,12544200349672429297683),(93,169330495365139),(94,131957302001883),(95,8117526766917120106592),(96,55617266220857677604528260),(97,137451570831461),(98,105016045428898),(99,8449581680390569566304),(103,84122639949852),(104,1139536614437593184),(106,169331569156149),(107,1139541563380900010),(108,8449577176790941769861),(109,84122639835164),(110,99516071190556),(111,68916741670850387210559620),(115,1085498367449604297),(116,986407079945338908),(117,117110136283164),(118,8707894644215914078341),(119,8892402614602017611934),(121,1387155418031357981),(122,84628054391811776824156179),(123,20669964324),(124,986407079945338976),(128,108203214796076295335501894),(132,468430989652525097),(133,5760466798533500922986044709904404),(134,1139543212647858278),(136,75565981261697785642401888),(137,9335110974768183681225),(138,15385147564608570753065),(139,1085496718181965993),(140,7046766631),(141,1085496718182187110),(142,8117526747673720447072),(144,169330495365125),(145,139103053766684),(146,8449599696438547464345),(147,76473450479740644046209193),(148,75566756119536571266883759),(155,9076856545638803193958),(159,999909628463685728),(160,968391027940376672),(161,8375812720143709413478),(162,125905424130194),(163,1085498365570261137),(164,120407194820636),(165,102814740275228),(166,120406926319644),(167,120409073868828),(168,37783285781001199096913970),(171,837756402512576541),(172,981871590588432413),(173,122608030015634),(174,103916332548125),(175,1139543212245459132),(176,125357748199465),(177,8117414157133011845148),(178,122610110759111),(181,15237573619715274326075),(182,841825826218405933858657837069),(183,564565342824666862889179193424),(184,8412471958977359773732),(185,257522661258232984156259008534),(186,1139527816263934048),(188,6936791021115155873940),(189,103914654621724),(190,8449514108801690968217),(191,327705),(192,71335183677961896250147016),(193,121508719763484),(194,454903697290559513),(195,121508719599644),(196,6936696432327499284508),(197,8117288053044910587932),(198,8117414157133414563868),(199,1031434827734229094),(200,68311356302230103652589726),(201,7969808684294551576709),(202,70124486732196820519288935),(203,1139543212245450854),(205,1245269),(206,6084990303346994642645983091204112),(207,59153181376103936929467167917585219588),(209,75566645439072129009385639),(212,9224362949183414722711),(213,122610244370528),(214,990909029500002437),(216,16845996158),(219,8338770590665645785251),(221,1108009767845453971),(222,1139543212245606613),(224,32644797613785568709779478),(227,4612235514213554683945),(228,13208337187766832357399),(230,2064624),(231,21476155440),(232,8560320691627378516131),(233,88521357598816),(234,72846230055811618306039911),(235,6084990303346994642648732272934941),(236,88520954880096),(237,725166411626971165),(238,8892407134145905860704),(239,725166411089715229),(240,1108005919353659590),(242,1062975417483559014),(244,72845197051654290124554376),(245,8892222449174096887910),(246,74357498213472274188902502),(247,977391633413906535),(249,1053967672365326439),(250,11476992167),(251,75566940528418967394771107),(252,30528955996465790372429853),(253,60755311598653848641806438),(254,1076465325107781728),(258,13134568226422339739683),(259,7221164292125817432511020087943204),(261,8449559148646590742674),(265,7221379649562506696173298448048133),(266,8449424030761158328452),(269,107598235323386771469148165),(272,70125667436419621632147552),(275,69218862247102630803341445),(276,8892330553157876916320),(277,125356406538405),(278,959366236768223379),(279,3383639),(281,8560320691627378516121),(283,8892393618949313044681),(285,8707908163812030062738),(288,117108861247637),(289,990910129816936476),(290,92919941062758),(291,96218610196582),(292,986405426651365472),(293,7047498501657552240766),(294,534854780406303417868022333576),(295,95668720124007),(297,8892375587506024210534),(298,170430141186079),(299,72846562344937562622722145),(300,626466878999102131233380147348),(301,8449568162992671047782),(303,1032472521720035146852045496356),(306,16577650814),(311,66801010733993954571919496),(313,8191327264457340919828),(315,4868342861151396752539189605769319),(316,16846250110),(319,1053963823135424608),(324,122609975935072),(325,16846119038),(328,1085493418573504608),(330,117657945448533),(332,16576921702),(333,3394597273064513642525),(334,4612154449419657764905),(336,2495003807733439070947687925432388),(339,103916399665180),(341,72845750530552536670978144),(342,1080992017096704103),(344,1108016365116686462),(345,15495760444266467639334),(346,97318256050320),(348,1788098382561452082),(349,1085496718181867684),(350,135805726613630),(352,132506789388390),(354,13423403111),(358,132507191197798),(359,8449451060056510767252),(361,132507192090750),(362,132507191599230),(365,135804652871806),(367,14362927207),(369,131403384602726),(375,122609976205438),(376,500956458844291995273170048441107347800110),(378,122610245099646),(379,15369789542),(380,15772442726),(384,9224480048271284723875),(386,105015911112830),(388,1053967672365301863),(389,105015911243902),(390,20804182054),(391,131407411535998),(392,68726389776425),(393,122610244640894),(397,16845856894),(400,131407411134566),(404,122606217838688),(405,37782178872765186451062813),(406,20804059158),(409,9076870068534930620518),(410,62129320009781),(412,130856783429758),(413,8892384597999451160672),(415,105015844126881),(416,3416421),(417,172627285327898),(420,172629969821722),(424,88520954478620),(426,1860035030454681625),(427,9076843043636752203878),(430,9076870068534930358374),(432,139100906020892),(433,139100905971740),(434,8892393622246639665278),(435,1126035162746306686),(436,138551150198813),(437,1126035161672564862),(438,1126035162746568830),(440,9076870065234516426854),(445,139103053651996),(447,1080995317913337959),(448,121510330736668),(450,139103053717532),(452,121510732496924),(453,11476983911),(455,132506789159014),(458,128108474212454),(467,8892299027960149778534),(469,121509792972828),(470,128106594902118),(472,139103052759068),(473,8154442781860312129565),(474,9224480054867012214910),(476,75566940604991156847100007),(479,9224457524769951891552),(480,619044377251466962980691558496),(481,1126035162745782367),(482,619042866204967486377922707552),(483,124825944703176458404937750),(485,13134590742770135670837),(486,7969952814325564178460),(492,8449514108801221181593),(493,192971404951628),(494,619044377436087555242175815776),(495,32644834507263268620746793),(498,959382179619274780),(499,128106460668006),(500,1031441426146426982),(501,3481901),(503,8560262140434176327816),(504,999917878290677856),(506,8892402629995179851872),(508,20804182038),(514,815249400431583365),(516,114912724066400),(518,132505178579040),(520,132505178546272),(523,132505178087520),(524,941364485729419361),(528,12544195846072802246685),(531,3969935580539473968642753740347806674101542948),(532,626473226154816525665526415456),(536,1062975419631042662),(539,1139536613565079654),(549,8892402627798036660429),(558,9076883580983482564710),(559,2474746155116926106275314494128178),(562,1085496717242605670),(565,1062977070777794662),(570,8191327264457543041126),(572,74357719574409954863661158),(582,14362271847),(583,1031427680908894356),(584,8449568162992670687328),(585,119311441764448),(588,9076870068531105128550),(589,119311441272928),(591,119311307448416),(592,119311307055200),(594,227054990090265),(595,977398781112287329),(597,977398780306587745),(598,9076883580983482826854),(600,1387164214527172649),(601,1139531116745236676),(602,1004424227301351521),(606,130568489947322884614144026),(612,940937193163728710173769506836),(619,3514653),(623,139102986395829),(626,121510733455456),(627,139103053766752),(632,121510330736736),(633,139103053717600),(635,139103053652064),(645,9224389968582357172326),(646,990910129817165977),(647,508963386097475620),(648,38085074460002242498494494),(649,62129319616553),(659,1004422578033639521),(660,8449455562006669238405),(661,103366958029716727928602697),(663,122610379333728),(665,122610378874976),(666,122610110832736),(667,122609573568608),(672,999920078052524128),(673,999920078052130912),(674,999920077515260000),(675,999917878492004448),(676,990910679237263456),(680,3726688208735562776580),(682,3800475185030400983044),(684,8892402609102311964774),(688,13134590742770135670825),(690,2535568626033715974157837093077012),(694,172631513325594),(698,9335160512713541959782),(710,128454530078061854622277733),(713,8892393618947635019872),(714,1031448572972048517),(717,72845197051658138817953945),(718,623978908407826007046801883289),(728,92366024007753),(734,1139548158973935712),(735,128108473950310),(737,8449437547608159715474),(744,999920078052008032),(745,8892330561406831796320),(747,3547421),(748,1031423831812808851),(753,2072827),(757,13134590746069945851940),(762,139104999809221),(766,124825944788752548711850034),(767,12544200349122673844244),(772,4868328016752770495144285256679520),(781,72846340952480183121256612),(784,8892330561403274535008),(787,8892235975916099149920),(788,139104396026076),(792,32039338390617948640468996),(793,1139548160517578848),(809,905319193217540233),(810,139103926198368),(811,619044377030187124733630783666),(820,139104060137653),(832,85837312243812533516058644),(836,1139543212245344437),(843,1139548160517644384),(845,67405584157618780838723720),(846,121510329843740),(855,262473817026242664836754456580),(861,7859218298442515480729),(867,39881485095058588641687785871246491744),(871,60755311598650549368684640),(872,1139527813981954144),(881,8892402628897749549232),(882,8892321554206771380320),(884,8892321552557503938656),(890,26575511582),(891,216056316706820),(893,218255339962372),(894,1697253593662491852804),(895,8117540280463371935840),(897,224852409729028),(898,70126146939164004134969480),(899,594278322209883427999187075168),(901,217706389553168),(902,216061149134924),(903,3481897),(904,1062977070777671843),(905,213858098855952),(906,95668317397088),(910,982954919705807997295122317321),(911,1004424227301081185),(913,215510788980769),(914,60755311598650549368701024),(915,13134545706773861965860),(918,15385134061506068627506),(921,3252503),(922,68916741670855888258367635),(924,703181982242782424450250022932),(928,16980345020),(929,217711691915340),(930,9076798001594171441248),(931,1736856),(933,990910129816895584),(934,12550824068),(935,70124745022643749386526856),(936,309522188201462865897497837586),(937,15938536383717355175986),(938,841853936252770927333008384073),(940,139103993372860),(942,8117540284312602222688),(945,3449129),(948,3547433),(949,26295833830207998751014916),(950,3416365),(951,12819243169),(953,3547437),(956,20737032224),(960,3547445),(963,594282856345897868001847541856),(966,3547447),(967,3383611),(968,3416379),(971,67404403565994764556976264),(977,3547457),(979,9076766475296261218454),(983,3481969),(985,131403519107230),(986,14056833363716612964420),(987,217710416576588),(988,170431215001641),(990,3514711),(997,3514709),(1002,56628808589344),(1004,986391133604241540),(1006,13208332683068834390054),(1007,9335083928428387672217),(1015,990909029164671124),(1019,3449189),(1023,3383655),(1025,3449191),(1035,9224480051571094864050),(1037,117108257234972),(1041,3556950036),(1045,1130524467246309524),(1047,3416445),(1050,170430141186073),(1066,990912329042010260),(1067,30528623955077411402825733),(1068,170432221634598),(1069,37782769240625442277589004),(1080,1085498367919587473),(1083,2064481),(1088,139103926198300),(1096,65289853472984818926297241),(1103,99517145063570),(1105,3416373),(1108,3449141),(1110,3911115109376611991556),(1111,12819316881),(1113,3416405),(1115,139103926198485),(1116,20669964308),(1118,3481957),(1123,3383607),(1124,391845606395740185),(1125,56628204609568),(1130,169331569106985),(1132,1711498158918287452),(1135,169328347856937),(1137,15237560108916392214578),(1139,990910679572750483),(1141,2109588490735310581555671108599816),(1146,125906229436562),(1148,99517815996548),(1149,12148170884),(1160,119310501748822),(1161,101716973527080),(1163,106692057435979169445617686),(1165,31131537131188361877389316),(1166,93695551441253602592686084),(1169,170435510452274),(1171,8449581680390569140357),(1172,8707921674610912297129),(1173,119310501748820),(1176,132503030800542),(1178,119310501748832),(1179,101716168220724),(1183,9335137999664885596368),(1187,1053968221517553861),(1190,1139531116543770772),(1192,122607426191521),(1193,117110136389781),(1194,121506639339669),(1198,170431214927913),(1199,69218973125745250625986708),(1215,16980598910),(1216,13134568225872584286281),(1219,3837386670532020477960),(1223,267426484283635823224025587732),(1224,37782916828106975730884644),(1225,1139531116745236628),(1232,3984960646211441074212),(1234,27808540860944495759736852),(1236,1139539913710534820),(1237,1139548160853246157),(1243,16040419490),(1248,103367511405016791560798230),(1249,99516675203221),(1253,9076798002144061104275),(1254,9298154428528259072029),(1263,1966205),(1265,1112518865702125732),(1266,10920927395333814951944),(1268,70126147164364328548991108),(1270,2064497),(1271,74357571982444069276713110),(1275,11068532855527891509265),(1280,2393557092557860895820887300947988),(1281,13134568226422340206633),(1282,139104127590618),(1283,13134568225872584024105),(1284,9335178526562430001284),(1299,125909316288644),(1300,217706389577753),(1301,1333122667527872547),(1310,309521885896220996392001904713),(1312,13134644787616005505065),(1314,1022435876964696212),(1317,3800452665933491150889),(1318,59380540940329),(1319,62129320009769),(1322,3911101602428839280644),(1328,4058752127206894747689),(1342,11400637341584805478450),(1344,255046176864330879080394727460),(1345,2190757759251544686370865824809028),(1354,12618036868861838139465),(1357,103367511432038939215175750),(1358,534854781291756143354450206856),(1359,272378244514564324466885206041),(1362,89464680070535919931039782),(1370,12654934865555545702422),(1371,35667149065315288290213910),(1372,3837386685926860963865),(1373,1711489362825265260),(1375,126035128867282862048190532),(1384,7969822189595405746312),(1387,139104396091610),(1389,217706389577757),(1392,13134590746619634556964),(1394,13134568225872584187940),(1396,1067478470241067140),(1402,7859263336088862007444),(1404,304564685535939171768556896278),(1410,954875284611965077),(1414,1603343596663906357),(1417,109958210052137),(1418,1112518865903722660),(1420,463918595274252313),(1426,74659729681894429093560452),(1430,8892402627796627087535),(1432,1139548160517693653),(1434,71335183677956398759051412),(1436,3579060210200035606557),(1439,132507057823962),(1446,1085498367650930864),(1447,8449599694786998206597),(1449,29015916919841163728584713),(1452,74357719574409957548286118),(1456,20804558886),(1459,3984960646212179370025),(1461,391845606395715609),(1467,534845714089895152849112998036),(1469,9335137994716478873769),(1470,117112149655684),(1472,14647039066893768007684),(1476,121504357056540),(1477,107598567396306946577735716),(1484,990910679573217413),(1487,8707894648615906992292),(1496,116554742833239),(1498,9335137999664684048585),(1499,1966177),(1502,119307279974472),(1503,414379549934395411),(1504,93694960978805109872001028),(1508,169330495365149),(1510,8191327264457341788313),(1511,10256772556582583205911),(1515,103366241099929),(1516,103357582999576),(1517,7932915196147468017815),(1519,132506788896870),(1520,8892402614600339890278),(1522,828761848245592211),(1530,1333121019938152456),(1541,102762421305909871135793181),(1550,108210298368316948605354022),(1553,12544240881519320178708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2488221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9863c288011839 0x1a4457c80ff0a21 0x20bc55f86b906ee 0x16c411c8a4b04c2) (w 0x3fe23f83a510ba 0x172411281d513d1 0xac446887301fe 0x171c59640ff90f2)) (q (w 0x21fc07f84110452 0xdb4335867f04ca 0x17a426681dd0672 0x21e40cd84bf095e) (w 0x184c00083bf09ca 0x130c1f0802b07f6 0xc2c114887281ff 0x8414d886d08fe))) (q (q (w 0x133407f88690336 0x12fc015888d0bd2 0x139443c841f0712 0x151c38a82948043) (w 0x21a4175832b08f6 0x223431e81dd05aa 0x116c1c484bf0056 0x3fe2728879083e)) (q (w 0x12fc07f80210671 0x11cc23d84c88043 0x22a407887cb1066 0x32c5e488230efe) (w 0x9941b681dd10d2 0x17a4266802110fe 0xe2426084c3097e 0xac44684e510f2)))) (q (q (q (w 0xdc44240218002 0xf0207fc021167e 0xb4414c825d0462 0x7760e38161041e) (w 0xcc404c83791159 0x15a4104821902a2 0x2b9434282f30ada 0x21741e285a90a9a)) (q (w 0x177c2ea887303ba 0x41fd83e30bb6 0x1da4416878f118e 0x1ae441987f7106e) (w 0x8459f88850d2a 0x17a4266802b111a 0x66c04d8a288133 0xcc411f8373109a))) (q (q (w 0xb240b5822902a2 0xca434282f310b2 0x3bc327854d00e6 0x177c42e85cd078a) (w 0x41fd83e30bb6 0x20dc3d1882d118e 0x2cfc44286950d72 0x1334015888d0042)) (q (w 0x26e04c84110bd2 0xadc0a8c32906dd 0x193c1b6836706ba 0x26c0e3838f0532) (w 0x21b434a80990822 0x17742ed85df099a 0x2cfc44283fb07c6 0xac44680210002))))) (q (q (q (q (w 0xe8422481368133 0xb9400480890556 0xd7415b852f0496 0xa64327836d06ce) (w 0x293420882fb071e 0xdb419480ef10ba 0x2cfc44285dd0bd2 0x404c80ff10d2)) (q (w 0x841f185df0bb6 0x2172044c41107f6 0x26e1828a4d01de 0xca4077831110b9) (w 0x22414c809b0672 0xac44685e90822 0x404c8b3f110a 0xfec01083e30bb6))) (q (q (w 0x273439a81588113 0x14bc1948955054e 0xbec19c835b06a6 0x1d4435c409b8cda) (w 0x1fcc41680f50ad2 0x2ae41aa823d0e6e 0x6d4426848701eb 0x15342d485471122)) (q (w 0x6fc07a4137874a 0x4dc23d84a1109a 0x15342d484cd0d3a 0x11fc54140f5874a) (w 0x3d443c837d083e 0x293403a885d082e 0x26c182830b05b6 0x9942d4854d10fe)))) (q (q (q (w 0x17542f484cd0532 0x223459f88850bc2 0x3fc43482fb0056 0x177c2ed80010132) (w 0x21cc1fd802107c6 0xc45fa409b8112 0x1d84097812d1226 0xa9c06e8abf014e)) (q (w 0x27341be819b08fe 0x21fc44684cd10f2 0xf043c28922814f 0x83c52681151322) (w 0x2cc00240f582c2 0x280411e823f0c3a 0x121c07d8ab9153e 0x153442681bf003a))) (q (q (w 0x21741e288910b52 0x1a7433e841d01ea 0xa2443f8687014e 0xdb428485330a5e) (w 0xbec04488730136 0x407f88690132 0x176c2ee85e1110a 0xf8c59f85d50bbe)) (q (w 0xac31b888d0042 0x161fd85e9099a 0x7614482650e89 0x86144826506d9) (w 0x37a044c0050c95 0xa9c1924099800e 0x29e01381628137 0x39402a86d100b1)))))) (q (q (q (q (q (w 0x1b0a059c49f066e 0x3d61c280df86c2 0x93a053c0a70799 0x841d440ff85fa) (w 0x68c1b841378666 0x56614c832104f2 0x21a20b1c2cd06cd 0xbd4255416b802a)) (q (w 0x176c30783e30056 0x19d4337836b06ce 0x22142d988728347 0xb341e141c79112) (w 0x15a40cf854d08c2 0xcca0cfc6750cde 0x67c2d285a9059a 0x1ef41a28285050e))) (q (q (w 0x1e143c587910682 0x17e4343883501f6 0x1a54442887f0752 0x21b4249888910e6) (w 0xba433c86ed0dd6 0x2d3c00782fb0cde 0xdd433d8b9908f6 0x344a987ef0726)) (q (w 0x21e40b582fd05fe 0xaa007c0010022 0xf020cfc88d0956 0x149c0bf88cb0586) (w 0x6fc1b681b306de 0x2f430783630bb6 0x223435f86c30346 0x19d433782e9033e)))) (q (q (q (w 0x2d3c33d8b9905f6 0x254c3f783990726 0x5ac17e82ff001a 0x40088879021e) (w 0x72c0c2400f801e 0x124c0bf888510e6 0x2d3c33d8b99001e 0x344a987ef0726)) (q (w 0x21e40b582fd05fe 0x3142f3400f8022 0x2b5c03f82d306ce 0x2edc33a866f0cf2) (w 0x13ac1f184f30002 0x21e400784fd05fa 0x21dc05ec16b0022 0x179c0948292833f))) (q (q (w 0x19e400282d306ce 0xd9a0d1c6750cde 0x19bc14989b7057e 0x77617e82fb0cea) (w 0x13c41f181a30399 0x4443c819f09ca 0xbec000800f05fa 0x179a007c0bd02d6)) (q (w 0xa241b540bd85a6 0x1862018060833f 0x2f320d1c2cd06d9 0xc220e6c49b0652) (w 0x82633e836705a6 0x2cc2011caf50045 0x2d641b8424b8d4a 0xec44bf80de850b))))) (q (q (q (q (w 0x9c0ad818a81bf 0x128440d80a6804f 0xca411440a78d3a 0xa4e1718714850f) (w 0xa5618d830b0769 0xb26163830500e9 0x20a16dc08d1109 0x1a3c55d408388fe)) (q (w 0xa2424d80210a86 0xdcc5a9808310fe 0xd4408789a1059a 0x1dcc41982a5055e) (w 0x1fdc463822f0f46 0x1342b987f30ffa 0x21cc024816106fa 0x277c168820f0bf2))) (q (q (w 0xfd2024c88510ba 0x141f182d31342 0x10442a483890756 0x83c2fc8351126a) (w 0x9a026c9df05a2 0x2fc04c8543054e 0x21e434e84a1014e 0x37442e804d0092)) (q (w 0xd4444282db10d2 0xa6413c83c0804f 0x1361d8888c8093 0xa2431c86150509) (w 0x1342a485430802 0x15ac503854b0532 0x2d2026c5b50422 0xf2c43940838f02)))) (q (q (q (w 0x20e44480830ffa 0xec404cc3630d85 0x21a4446897f014f 0x22242f9804c850b) (w 0x22f43d7825d0462 0x21b406a877d0e1e 0x20c49a888d01be 0x2214107828506a2)) (q (w 0x16d4444404d85a2 0xbb41ef4083910a 0x1a5c07a85e910da 0xf344158375111a) (w 0x21e434e881b0942 0x221401b8083009a 0x9e42e8027050a 0x5aa026c0151099))) (q (q (w 0x25fc1d8884d0132 0x5ae14c81a281ab 0x3ac426800f02f1 0x5e6013819b10f2) (w 0x1144f284a50ebd 0x68e168888510e6 0x68c37481b51191 0x21fc0bc82a710da)) (q (w 0x21e434e80eb0e96 0x21a44ef819b109a 0x22341688027009a 0x9e42e802701aa) (w 0xdaa0bcc9350dc9 0xa24010854303fa 0x1cc143419b92fe 0x7f616f83ce8347))))))) (q (q (q (q (q (q (w 0xa1e13c82d30041 0x6a42a185d103b5 0xa1c1f1828b09ca 0x50421584930ba6) (w 0x20417841a98512 0x1c6c406804700d6 0xdf41508a3c80d7 0x23443440818bf2)) (q (w 0x27dc38e870a8543 0xbac12a823507be 0x231c00888890be6 0x32c61183eb0eee) (w 0xec12e877f0f96 0x3cc3be870f05a2 0xdc041887f0422 0xee0138869110a))) (q (q (w 0x21e2079c21101e5 0xa84442403b8076 0x13340e7854285b7 0xdf42b78661088a) (w 0x1f2c065849b0512 0x84445487a10efe 0x3cc3be82dd117a 0x139c02483e2839f)) (q (w 0x21d40cd8b0d09ee 0x22f424d8265039e 0x1c3c16e8aa50462 0x73e43480f30efa) (w 0x1c9c01083210ca9 0x222c439897f0336 0xdc24d8265039e 0x3cc3be88bd0422)))) (q (q (q (w 0x5c423a40f390d2 0xdac1638075020e 0x994446897f0042 0x4fc44282110936) (w 0x3cc44482dd0512 0x221443480370106 0x21e401d82db004e 0x107c23f8080806f)) (q (w 0xfd41fb86128077 0xb341c782ab08ba 0x24d4040c2390532 0x8c4018803b10e6) (w 0x4543b0825d04c6 0x221410784dd0d66 0x146028888481e7 0x159442d816706e5))) (q (q (w 0x17e4168820f06fa 0x41e26e81150f3e 0xc4083808110e5 0x974131849b0462) (w 0x454079876110fe 0xb44375888900a2 0x13743598885041e 0x20601b8879004e)) (q (w 0x107c048847f02d9 0x10042a3409186fa 0x185416386390e2a 0xa2424d802106d6) (w 0xaa4048887f04ca 0x1fdc3b987cb1026 0x83c2b087fd0ff6 0x17c5c040918be6))))) (q (q (q (q (w 0xdcc4fb82a915b6 0x3ce16887a30ee6 0x1c3437b813d0979 0x15cc035865b0706) (w 0x206410985eb1716 0x8d407987cd0ffa 0x4403382631456 0x293c2f982d1041e)) (q (w 0x198c0dc8bc080cf 0x27dc1098b8b06e6 0x1db445983410f42 0x1d7c3b08763118e) (w 0x83c1b6850900ce 0xa6420f85f305a2 0x10243074067949e 0x1c5432a86bf0a92))) (q (q (w 0x293c03382e30642 0x22240488873126a 0x2214168897f0056 0x1d432a86fe80cf) (w 0x24d417183210e2a 0x1dcc12a81d680d7 0xb443f987fd118e 0x1e4c1a440f385e6)) (q (w 0x1bec31880fd013e 0x15cc3db8387087a 0x3cc10285eb1716 0x136c26f886d05e6) (w 0x107c03384cd09a2 0x22242f9820f10fe 0xc82033c8850056 0x66c0108655149e)))) (q (q (q (w 0x21cc49a806704ca 0xac44480830122 0x9c44682d112fe 0x20401b888510f2) (w 0x19e0d58540806f 0x21e400880371099 0x206278827e806f 0x12841b880490286)) (q (w 0x2d8452040838532 0x1d7c3b088c70682 0x20a048c20f04ba 0x140a140838752) (w 0x20c1c783f506ba 0xa6416680910462 0x17e410784a11342 0x143414380808107))) (q (q (w 0x14444482d10106 0x9c44286eb0542 0x13cc4464051806e 0xf7c1ba84a108b2) (w 0x20e2da82eb0be6 0x114433d81ff16f9 0x20c071888d09e6 0xf7c140854b06ea)) (q (w 0x8ac2f982a51406 0xfac45e825d0462 0x2354175877d0e1e 0x84416e85b50942) (w 0xdc028888510d2 0xdcc0da824c8107 0xdb413183290062 0x1ff42ed87a30ed2)))))) (q (q (q (q (q (w 0xdd42fa857307c6 0x1a5c28680bf004a 0x17cc4bf84f30da2 0x3944468249041e) (w 0x22142da82dd0106 0x9601b80510942 0x14401280871119 0xc60268868804b)) (q (w 0xcb433181191481 0x1e7c4638341106a 0x21fc1b980fb0f3a 0x6fc16888890352) (w 0x221401b86eb109a 0x21fa028c027004a 0x21b45b587d50222 0x22344bf84f302ea))) (q (q (w 0x14442682d1037e 0xdc01280270062 0x6bc392402590ba 0xb1c19f836f004f) (w 0x994144802106d6 0x84164836a806f 0x14614482650636 0xb1c19f88af0e0d)) (q (w 0x66c010836b09ee 0x25fc13282890936 0xb0c1b740838056 0x21e14c836708f2) (w 0xce2048c7870d7d 0x27e299830b061e 0x1882046c08d1119 0xb140e640bf83b2)))) (q (q (q (w 0x6340a5889e81e7 0x1c92083c2a7064e 0x44602a8935153a 0x1564006826717c9) (w 0xa641668bdf0932 0x4d409780f10382 0x1ed435c41158326 0x4f61668be0825f)) (q (w 0x4f42a683a508bd 0x41c43682f30d2a 0xca429a852f1262 0x5aa083c6870a12) (w 0xec09785a90d1e 0x11fc1be841f0bf2 0xa6416682b0825f 0x1514200840d02de))) (q (q (w 0x454083812f099a 0x1b3c43983a908fe 0x22142fc835101ba 0x1b8a083c87f083e) (w 0xa6416684ad1262 0x16942d483290356 0xebc01d812f0752 0xb7c166403b90fe)) (q (w 0x10440d1862701de 0x41c26e803b10e6 0x22240468869126e 0x223401288850dd6) (w 0xc6c2ce8bd68077 0x3cc1b741078cea 0xdac02882d5059a 0x1bac44480bf0042))))) (q (q (q (q (w 0x126c1448265075e 0x2fc028803681e7 0x3cc43986eb1112 0x21a449b889f020e) (w 0x94442888d011a 0x99424d82891396 0x4442688790076 0xa0c03d403b90f2)) (q (w 0x1e8406f886d06e6 0x1ee44280b51152 0xdac1b3832900d5 0x1bf206fc29912fe) (w 0xcc415781e701fa 0x1ec02f805d065e 0xfac12a82a50552 0xbac3bb877d118e))) (q (q (w 0x17cc0088217016a 0x1ee34382d9110a 0x15a407e80c90aa1 0xcc461184211816) (w 0x1e7c46388b30682 0xdf4343841f0f3a 0x5a44c740f388fe 0x11fc1be841f1506)) (q (w 0xc5c0fb81fe820f 0x13c09589c3063a 0xc84031829700ea 0xa64194808705c6) (w 0xc8432a809080c7 0x153414c806306da 0x25fc0da81070a96 0xa1449b88850be6)))) (q (q (q (w 0x2f64434835f0d66 0x944444887f00f6 0x4442681c710e6 0xec015802510f2) (w 0x18c079837280c7 0x22142f98873038e 0xbcc359828505b2 0x2f64434835f10da)) (q (w 0xac444887f00f6 0xec43c801104a2 0x7f40fd4063804a 0x4c4070831d15d2) (w 0xcbc198823101e2 0xdcc35f879d118e 0x4440da85330a6e 0x1a1c16c897f0652))) (q (q (w 0xd7c43682f3126e 0x21fc03d8bd910d2 0x24d4128802b1112 0x2134012806300aa) (w 0x21e43c80110076 0xdb403581d3004d 0x9e4bf829901be 0x8f407e82190d5d)) (q (w 0xcc434f8ae10ad2 0x17f44718341065e 0x17cc3ce879f118e 0x15341798687083e) (w 0x1e2430a858c8123 0xb9c198833904ee 0x1cc18e80f1035e 0x6d408886cf0e4a)))))))) (q (q (q (q (q (q (q (w 0x4fc013809106e6 0x1a1c16c8885010e 0xd7c43682f3126e 0x21fc03d8bd910d2) (w 0x2134128802b1112 0x9401d88790022 0x1dbc13e408780c6 0x1541d680df048e)) (q (w 0x38402c40918e2a 0x7f40484007800e 0x24d419481110a6e 0x169c043405980aa) (w 0x1c5048059004e 0x24dc031893500aa 0x221443f807b10d2 0x2134015888912fe))) (q (q (w 0x9401d88790022 0xd7c01b8082804f 0xcd4434893717b2 0x840cd86550642) (w 0x221401382650936 0xac444897f04a2 0xec43c8011109a 0x27c38a4027804a)) (q (w 0x254040826f06d2 0x2bd4229845507ca 0x21a449b80e517ae 0x9444284a1011a) (w 0x5fc4264037804e 0x9402cc2510077 0x56c2a14037806e 0xd4440d80f50316)))) (q (q (q (w 0x18e25086d109e6 0x183c17183f30eb9 0x904122804906e2 0x15cc33b837508b2) (w 0x22141d481c70852 0x25fc34b85e90056 0x128414c819b004a 0x1ee013803709e6)) (q (w 0x3424c830500d5 0x1ec0d683ad01be 0xaa402d806302ba 0x1df414c83eb117a) (w 0x21a410b80b5066a 0x1a5c2f484f3110a 0x222416c897f0b7a 0xdc01386d10056))) (q (q (w 0x2cc0114063804a 0x18c19b80e50a1a 0xdc27980250942 0x94128803b004e) (w 0x5841be83de8047 0x150a012c88510e6 0x9e1448141023a 0xf8c13c83210041)) (q (w 0x124c01384f109ca 0x3ec0a0887e804f 0x204415403781e2 0xee07284a104f2) (w 0xa6413c832106cd 0x28c0ab84ca80c7 0xa2c272842d01f2 0x1ee132819e80d7))))) (q (q (q (q (w 0x19f2041c8770045 0x4a41b7408783e6 0xbe4031836d0366 0xb4c43687b90532) (w 0x2d41b08777118e 0x222456b83e30d82 0x1bbc1bd812312fe 0x23604188850046)) (q (w 0x21641c78119084d 0xb4444482cd004a 0xa641768003041e 0x1c3c3bb88c716ce) (w 0x2214258877d117a 0x1b0c2f4836110da 0x1bbc4bf808d0d7e 0x9643c80830046))) (q (q (w 0x236166838f1769 0x582012c02510d1 0x2b5c10380e91256 0x12c43be88bd1112) (w 0x206c07a86bf10da 0x21340128439070a 0x25fc01188690dde 0x96442820f0106)) (q (w 0x2d2048c29902c5 0x221416888690ef2 0x960128023038a 0x222204ac6ef0045) (w 0x264360812315ae 0x25404cc36312fe 0xdb204fc083004a 0x28e1668091096a)))) (q (q (q (w 0x2684436835f0185 0x2ce10782d10faa 0x137c1d1825306dd 0x28c23e86871536) (w 0x142404881b310fe 0xa644bf82cd06da 0xbd423283e28147 0x21cc1c7808d0146)) (q (w 0x1e743cf822f04be 0xa64166836d06e6 0x83c168897f0166 0x221443c888909a6) (w 0x27c01181c5004a 0x672046c083012a 0x21fc4fb84af04aa 0x1afc28685e915ae))) (q (q (w 0x1db415f810d116e 0xdb40d9836f118e 0xb34048879d0f3e 0x1f5417983730532) (w 0xd7c43682d112fe 0x83c046888900fe 0x27c0e28025110a 0x20c04a884d0046)) (q (w 0x2362448a80804b 0x21fc0c2806910e5 0xb440078b6b0faa 0x1fc1af886d1112) (w 0x21e404a80991112 0x5400881cb10d2 0x20c4bf8023110a 0x149a012c85d004a)))))) (q (q (q (q (q (w 0x1a61b3833904ca 0x27e06d80cf0019 0xd6a051c26510fd 0x25444440b3860a) (w 0x594027812c812b 0x2d340f58419011e 0x24c40788231027a 0x27c0d983f9061a)) (q (w 0xb34048849906da 0x21cc393829917be 0x2a6c1d18252809f 0x14240d980751762) (w 0xe9c1b6814710fe 0xc14c82cd0122 0x2a2047c5cd10f2 0x2ec454d409f9102))) (q (q (w 0x15ac17a858910fe 0x24c432585e915ae 0xd9c1b685090366 0xdca061c54d12fe) (w 0x1bec37b86f50e46 0x107c12a80fd10ae 0x22a43d082eb1762 0x2d43bb88c707f2)) (q (w 0x2b5c0098074819f 0x27ba06dc2f505de 0xb4c44080db1356 0x2ef413280c305aa) (w 0x8fc11e80cf10fe 0x13c1d785cd011e 0x85c001897f10f2 0xc343be88bd045e)))) (q (q (q (w 0x1ddc46383f901e2 0x15340f5404f816a 0xdd449585710752 0x17a456b809d10aa) (w 0xe1440d86bf0486 0xc34118804f0872 0x1ddc3be88c7117a 0x940118095016a)) (q (w 0x21a410b808312fe 0x21a400a884d110a 0x13c3778098809f 0xdaa027c0830046) (w 0x25fc00d829501b6 0x246a041c2650b9a 0x216409c813b0596 0x174041886d06e6))) (q (q (w 0x21fc340817700be 0x231c26b87a110e6 0x1dfc45481f91672 0x3dc17588890eee) (w 0x85c00181c5066a 0x17643480cb09a6 0x21cc43f83a7176d 0x17417581f91672)) (q (w 0x254434d405d90d2 0x192c19c82e11262 0x1afc1f1844f05a6 0xdd42b885e90496) (w 0x6c16f83d307de 0x15425185cd0106 0x1e9a00dc54d12fe 0xc141fc871f01e2))))) (q (q (q (q (w 0x14aa02fc36706da 0xce411e850914aa 0x21fc1a584830fba 0x17c33582650bce) (w 0x17a435f88b705a6 0x2b9410d8061006a 0x6c43982c50b52 0x8bc463897f0a9a)) (q (w 0x1df445e87770ffe 0x222403f821701ee 0x24c410386e28037 0xd2c1828241021a) (w 0xb34048849900a6 0x57400d829917be 0x22f44bf888900fe 0x17443c80f70efa))) (q (q (w 0x1bbc434821704a2 0x8c012804f10ee 0x21a400a884d110a 0x2bc336836a802b) (w 0x25c0d081a7034a 0x24c418e889f062a 0x1542e6827d04f6 0xd9a00dc025066e)) (q (w 0x4ac13a876f0c82 0x19bc47d804b04f6 0x222419b897f0646 0x91c0218418806b) (w 0x24c403a813d169a 0x2441b688af0366 0x10e14c8bdf059a 0xd92029c74f0329)))) (q (q (q (w 0x1afc27e88b70832 0xb4c034405d92fe 0x17445b806f115e 0x17e4bf86bf0496) (w 0xd9a034c2551239 0x19bc31d824f0586 0x88c2028065005a 0x2b5c4a6839f0012)) (q (w 0x10c19b805f0c16 0x25fc4448bd706be 0x3940118025060e 0x17f42eb8738805b) (w 0x78c22087c30f9a 0x244412780b1083e 0x4cc00d812b08f6 0xb84498876f035e))) (q (q (w 0x5419b81c500a6 0x173402a868505e6 0x8c2698885004a 0x245c2964053809e) (w 0x142423d891101e2 0xce4050812b0802 0x1cc16a81df01de 0x65418e889f00e2)) (q (w 0x15434283370b36 0x227a02fc4d30b9a 0xcdc00d827b0206 0x6e01285cd00aa) (w 0x1961eb81ef07a1 0xce435f83130765 0x19420586430c8e 0x6c12780091412))))))) (q (q (q (q (q (q (w 0x14c02f82e11262 0x21b402781c50872 0x25fc5eb835f0086 0x1540118015060e) (w 0x6e01288890b9a 0x2b4456b801303bd 0x24ac07286bb1326 0x8c02a801b10f2)) (q (w 0x222400a8337009e 0x6940954013804a 0x2f6c13a401b835e 0x4ac09a82c3094e) (w 0xcdc00d81df06de 0xaf40434053915e 0x234045841d05a6 0x23ec191820104e2))) (q (q (w 0xcdc44280530096 0x25fc5eb835f0086 0x134c21c8025060e 0x42a029c04f0046) (w 0x22f403089810bda 0x78c3e687c90bae 0x134c05889c30eaa 0x9a4136803480bf)) (q (w 0x24c401ac1af0036 0x94444833700a6 0xbbc1b5405390e6 0x18656884a704ca) (w 0x227c01f810510fd 0x9d201fc0f10402 0x1c401f832301fe 0xcdc09a813103be)))) (q (q (q (w 0x87418a8208807f 0xbc47c406592fe 0x17d40328be50646 0x1d41f1812b010a) (w 0xb4c17a846908da 0x9941b3836b05aa 0x2214030803f094e 0xd7c0218337009e)) (q (w 0x94183897f17ae 0x192017c4390046 0x23420e841f0146 0xfe01188850402) (w 0xb543cb8951005d 0x23ec1b3836b0096 0xfc5f283230cde 0x2214269805f00a6))) (q (q (w 0x21b419b804f038a 0x22245eb835f0086 0x9400a830712fe 0xbe00988730046) (w 0x222449883370069 0x40c0d080ae806b 0xcdc44f8315012e 0xdac4a88796807f)) (q (w 0xfc5f283230cde 0x945eb833712fe 0xfc02580c0807f 0xb41708931006a) (w 0xbc43c80e515ea 0x9419b88890026 0x16401186ef002a 0x4e0118877004a))))) (q (q (q (q (w 0x5633c81dd0bcd 0xd72011c38108ad 0x9614c82f90642 0x1daa009c0010025) (w 0x106c2a2402d81fa 0xbec18d850a805f 0x184201ac01305ee 0xccc1cb82cd0642)) (q (w 0x16fc11281e50afe 0xfe009829905ee 0xb0400c84ad0675 0x10e009829905ee) (w 0xea41cb81b10a15 0x89401f857f07d2 0xfe00982f70b7e 0x9e40d889470045))) (q (q (w 0x23d4217867d0516 0x8e00980eb0646 0xd41d4804313bd 0x1bb4248831f06d2) (w 0x3c17b82990046 0x21fa01ac0130002 0x8044758487004e 0xdc4398045006a)) (q (w 0x8c0df86ed0922 0x217419e805705a2 0x21a414c800f007e 0x4c08782f70002) (w 0xea4217825a8047 0x6c4199850b0cfa 0xbdc16082cd0032 0x2232013c0130532)))) (q (q (q (w 0x36400640238046 0x19ec17f82fd0752 0xb3401382330666 0x4c14c82f70582) (w 0x21a4426800113be 0x4a011c88d0046 0xe4400940278b96 0xfe1c68012806b)) (q (w 0x4a022c2250025 0x1724009404f8c0e 0x17e2ad801280a7 0x4a030c55d0025) (w 0x160400940658b06 0x2162be801280e7 0x4a043c39b0025 0x15e4009408b8aee))) (q (q (w 0x23e3068012811b 0x4a048c5c70025 0x15fc0094095843e 0x2763028012812f) (w 0x4a057c3d90025 0x278c00940b5902e 0x30e50280128183 0x4a067c6290025)) (q (w 0x2dec00940d984b2 0x386494801281b7 0x4a074cb150025 0x2c9400940ef966a) (w 0x3d64a3801281e7 0x4a07dcb9f0025 0x26a400940ff924e 0x4164f480128207)))))) (q (q (q (q (q (w 0x4a083c7110025 0x1f7c009410b91ea 0x4460928012821b 0x4a08ac23b0025) (w 0x39c00941198302 0x47632b801281cf 0x4a091c25b0025 0xb0400940ed81da)) (q (w 0x4a61f48012824b 0x4a095c3950025 0x11ac009412d8862 0x4ce17b8012825f) (w 0x4a09ac1e50025 0x10dc00941398b7e 0x5060af8012827b 0x4a0a1c2370025))) (q (q (w 0x165400941478a52 0x44e089801282b7 0x4a0afc5d90025 0x45c00941618d8e) (w 0x46e08d8012822f 0x4a0b1c61b0025 0x1a24009416583aa 0x5a6225801282cf)) (q (w 0x4a0b5c2270025 0xcc009416d8eb2 0x5be2ba80128067 0x4a0b8c17d0025) (w 0xc0400941778416 0x5160a2801282fb 0x4a0bfc18f0025 0x164c0094181859e)))) (q (q (q (w 0x62e59f8012830b 0x4a0c6c95f0025 0x7c009418f8e0a 0x64e2e18012803f) (w 0x4a0cac48f0025 0x744009419b8576 0x15e02b8012833b 0x4a0cfc2150025)) (q (w 0x35c00941a5969e 0x106020801281af 0x4a0d3c2910025 0x34400941ad837a) (w 0x31e063801281a3 0x4a00cc0190025 0x289c0094127824e 0x4e0cb8012835f))) (q (q (w 0x8a0bec6b102f9 0xa1c1d44023809a 0x4cc00c80430676 0x10e02988888033) (w 0x292011c6b30045 0x5bc01481f10e9a 0xd4061842d129a 0x48a014c1290066)) (q (w 0x6745be816f05fe 0xa6095802902fe 0x10b437780c30d2d 0x4c444800f02de) (w 0x213400082990052 0x8e011888d0bc6 0x150a00cc1a70031 0x32014c1ab09ca))))) (q (q (q (q (w 0x10b40dd817d01fe 0x6609280188067 0x126024812b0049 0x443b801913bd) (w 0x12cc1f14019911a 0x128c095813d0226 0xd600c8023006a 0x562026c02901a1)) (q (w 0x32029c133013a 0x1ac1a840a5834a 0xa40d5803303a6 0x4c5db403381a2) (w 0xd600c803500d7 0x128400082990065 0x640118133006a 0x8e02281348033))) (q (q (w 0x4cc166812506b9 0x50400940338532 0xcc118830c8027 0xce3bb88c7176e) (w 0xcc07b8041176d 0x21a400088770266 0xd60278bb68067 0x1061b0816d013d)) (q (w 0x2eda009c013176d 0xcc43b813301b6 0x4e0098876813f 0x2ac1de83bb0261) (w 0x45418e81ed0632 0x2134099812d025e 0x6443c809f0022 0x5fc47d816f0256)))) (q (q (q (w 0x414c88770066 0x1ac43b80350026 0xb3409b401390ee 0x6c2019c2990266) (w 0xcc09982cd02d2 0x39c08d833a8067 0xb3409280330822 0x18c0d583e28067)) (q (w 0xd614c85e306d6 0x18e2f1808f0c65 0x1ae1d883610151 0x137c047c4e70185) (w 0x29e2f180a6813f 0x35a04fc09f0cd1 0x96190802503ea 0x6ac2a1829306d9))) (q (q (w 0x2a614c85e309ce 0x14c02483e70049 0x6ac1c485428093 0x401989de80a7) (w 0x1822055c88d0026 0x22bc05483510356 0x1afc01a87470186 0xcc00c83b100d6)) (q (w 0x2ac00080630bc6 0x31406b40358026 0x4b41908025012a 0x2a406183e30d82) (w 0x178c095893501be 0x4c055800100c6 0x8c42d28356804b 0x231c3d7832f0c72))))))))) (q (q (q (q (q (q (q (w 0xb645e487770efa 0xea438a85450802 0x126c2f4861505c6 0x6ac05486bf06da) (w 0x6443c813309ce 0x178c01988890532 0xd400980010156 0x9443482eb0006)) (q (w 0x4e402440358062 0xd406183e30232 0x640998031004a 0x4c055800100c6) (w 0x106c38a8544806b 0xdac1b688af05c6 0xcc14c84e70356 0x122019c0630bc6))) (q (q (w 0xcc06183e30046 0x27c008884d004a 0x40558063006a 0x4600c801310f2) (w 0x1d2009c0b71381 0x6649a86530442 0x178c360808f0e81 0x9602f83e28047)) (q (w 0x192019c42f02ed 0x298201ac18b01ea 0x132024c0110c32 0x19cc03d404d8942) (w 0xa24132849b08de 0x4e0098a9a80d7 0x134426d822f07b6 0xc5e489a50eee)))) (q (q (q (w 0x1d620f80cb05d6 0x1ee00883e107b9 0x26a047c4e50995 0x23422b409b81d6) (w 0xe1419286c50066 0x2361b185e301d6 0x21204dc2fb0135 0x178c03d80c3004a)) (q (w 0x6c405a402580c6 0x99421580c707c6 0x1f5443640a98002 0x72c018804f0cd2) (w 0x1bb44468bb70022 0x166426805910ba 0x164055c1a713bd 0x64431e8338816b))) (q (q (w 0x6bc0068545010a 0x26c0a6814902f6 0x414581ab011e 0x139422b8087064a) (w 0x45c01a842d00b2 0x217402280431112 0x1854049409b8062 0x5541a78339033e)) (q (w 0x21c04d8369069a 0x23c272832508ae 0x164000828b0356 0x222408b8035085a) (w 0xc442e80450086 0x6840ed40878022 0x25c22680290ba2 0x21c4a980eb00c2))))) (q (q (q (q (w 0x10b40d584e5011e 0x45c01b80350516 0xc442e80450086 0x1640008889001e) (w 0xe9424686b31632 0x164162801d10fe 0x4405a88730002 0x47422a40358dd6)) (q (w 0xd601a884c806f 0x21fc24380ab10e5 0xd423d80f90152 0x21fa007c059001e) (w 0x69c0d48873090e 0x1bac02c80011112 0xc400780eb006a 0x99401c400f909a))) (q (q (w 0x21b406182d900f6 0x5d406a86971112 0x444685e30056 0x164007884d0062) (w 0xc6087800f8e8e 0x64a01ac5130021 0x57c0b2833711f2 0xe6008800f1112)) (q (w 0x12c0d2818702d5 0x604191836911f6 0x21744898bd7008a 0x17202cc00f01ca) (w 0x994293806f05ca 0xd2c14783670672 0x179c12b804302ba 0x13f402f82d30286)))) (q (q (q (w 0x13c0d68b89116e 0x10e4444807f019e 0x1bb444685e30002 0xbfc052405d8dde) (w 0x394046838505fa 0x1bb4446800f00ba 0x1fe19b818c80c3 0x23ec07686bd0349)) (q (w 0x244c5ec815f0326 0x174072830710ba 0x21e018800f10ee 0xcc06c816d116d) (w 0x21b417d835f064a 0x21dc0e280870faa 0x4402e80e500c2 0x3d45224033801e))) (q (q (w 0x924250819b02c6 0x58202ec00f0066 0x34402681ab03b2 0x3c01984f30056) (w 0x1360688063085a 0x39401984a100fd 0x9ac5bb4061801e 0x239c169808900f2)) (q (w 0x174077814501ea 0x62c00084a10086 0x3c01982491112 0x16c4168810880bb) (w 0x69c439805d10ba 0x4401988691112 0x98202ec88d0dd6 0xc45c82391146)))))) (q (q (q (q (q (w 0xb1400e887f074a 0x22240d388730002 0x63a03cc0110066 0x150438a811f0c8e) (w 0x21427281ab0052 0x1284021814502c6 0x38c06981af0482 0x3c44480330002)) (q (w 0x2c403c88688053 0x17401485b110ba 0xcc44481a710e6 0xa644686eb0022) (w 0x13600080330099 0x3405683690649 0x31c07f83e311f6 0x401d84a107ca))) (q (q (w 0x39403080330492 0x4402680290216 0xa340a8405d801e 0x2f4056836706da) (w 0x1cc08880f505a6 0x17433b866d01f6 0x18401d84a10216 0x924444818b0002)) (q (w 0xcc026802901ca 0x119a02ec00f0022 0x14240788ab5156e 0x3141a78339045a) (w 0x8e4342805706d2 0x7443f83a500b2 0x2c0d38873058a 0x20405e82d307ca)))) (q (q (q (w 0xbfc01b866b11ce 0xec250805d085e 0xa407282490316 0x44448033009a) (w 0xad2005c00f0022 0xc94045864b10e2 0x19ac16980bd0016 0x239c01b84550102)) (q (w 0x62c02e82ff085e 0xec03084a11112 0xa407282490002 0x1bac0078033009a) (w 0x21e4005c04d111a 0x150414482de803b 0x4420889350c4e 0x140c24029801e))) (q (q (w 0x3c0d180291262 0xce34280108053 0x7201bc2ad0021 0x137400e403b8196) (w 0x15e2d68010809b 0x4202cc3a50021 0xb14008405d8472 0x1e62d7801080c3)) (q (w 0x7203fc58f0021 0x111400e4081887e 0x226220801c810f 0x72045c0cd0039) (w 0xc4023408d8192 0x15602a800e808f 0xe72047c47f0039 0x12c00740938016))))) (q (q (q (q (w 0x25e244801c8097 0x4204dc5910021 0x8f400840a58b0e 0x2ae20f801c8153) (w 0x72056c4cf0039 0x154c00840b189b2 0x2de1bb801c816b 0x3a05ec7d50021)) (q (w 0x2bc00740c59226 0x31e4ae8010815f 0x42064c9870021 0x269400e40cb8aaa) (w 0x34600580f2819b 0x3a069c9c3001d 0x2a5400e40d58ca6 0x2f5c00740d78022))) (q (q (w 0x37e5df801c81b3 0xc60188bcf0039 0x72071c10d001d 0x2ec00e40e59536) (w 0x39e340801c8177 0x42075c1730021 0xa6c00e40ed8202 0x3c61bf801081df)) (q (w 0x42079c2df0021 0x2c4c00840f58716 0x3ee0a3800e81f3 0x3a07fc935001d) (w 0x724008410183a6 0x42e5e4801c8213 0x3a086c50f0021 0x1ee4008410f8936)))) (q (q (q (w 0x44e2ff801c8223 0x3a08bc15f001d 0x5940084119827e 0x48400e411b801e) (w 0x47e0b8800e823b 0x42090c715001d 0x8a40074123853a 0x286050800e824b)) (q (w 0x72094cb390039 0xae400e40b98172 0x4b61a8800e8257 0x2732097c3b90021) (w 0x5c00841318016 0x37606e800e802f 0x3a093c00b024d 0x1c00740bf817e))) (q (q (w 0x4ce0bc800e800f 0x3a082c00b0209 0x68c0074135839a 0x4e61308010826f) (w 0x3a008c0690021 0x2c582401b8036 0x6600c800e8017 0x72007c06b001d)) (q (w 0x1d400e40138026 0xa2405f8050803b 0x46c0d780da80a3 0xbd40974069822e) (w 0x413281b107c6 0x14c1f883e280d7 0x22240878289050e 0xd6a03ac001025a))))))) (q (q (q (q (q (q (w 0x3a44db818b029e 0xc6c1b583390cde 0x1dc00840bf8002 0x1de00083050616) (w 0x26dc0a2814b06b5 0xdac19c80bf0cde 0x2fe000831b00ee 0xdac004809501a1)) (q (w 0x4740654009817e 0xc451872d0176 0x4aa04ac86905d6 0x14443f280b514fa) (w 0x1f4412a80d70026 0x2b435a80950f0a 0x21a417580030162 0x402c808f0156))) (q (q (w 0x1943a188d8812b 0x2041008375016e 0x22cc41780f70256 0x19643482eb1146) (w 0x418d80770011 0x1b43c983468013 0x1f400980a50972 0xb5c38183730fd6)) (q (w 0x1a5442c80110152 0x35c284800910da 0x1e7c3c287d10f5a 0x33406f808b00ca) (w 0x2ac0478059012a 0xbac001807510fe 0xa4439804310d2 0x7a004c0011112)))) (q (q (q (w 0x4d40f083e31262 0x21fc0878265050e 0x1343bf87cb0226 0x21cc004803b0216) (w 0x21a4021802900c2 0x44448877111a 0x1ddc46380c68013 0x24008c85d11be)) (q (w 0x2234375886905d6 0xf2413580a08013 0x15449f864b028a 0x49c169819b01c2) (w 0x1b0406788810306 0x10c2f18889009e 0x1ccc37a40138002 0x208c1b981990062))) (q (q (w 0x39c439809701de 0x21fc26b87a10106 0x7140ae877f1152 0x4c01d810b0252) (w 0x1334015886905d6 0x222402786c1019e 0x4400080090bc6 0x1bbc008c86905d6)) (q (w 0x1f640a281b68027 0x132c0ad812102aa 0x6ac335866d0a86 0x178c35f80c300f6) (w 0x19f200fc00101fe 0xc0c20e80ab0146 0x2141ba8145010e 0x195435e805f01c2))))) (q (q (q (q (w 0x178c013801f099a 0xd442e80230c6e 0x1dfc3e5803b0022 0x2400980410216) (w 0x7200fc00110d2 0xc047805901da 0x10408587770ffe 0x15c43480090026)) (q (w 0x4008801f10e6 0x43c14482728007 0x7c030800310fe 0x4c43480410076) (w 0xce2001c0010012 0x106c03888af01e2 0x6ac029854501fe 0xec435f80c3013a))) (q (q (w 0x18c001815d025a 0x4431b80130046 0xe00080090bc6 0x1406a82d50c91) (w 0x3fc099813707aa 0x2600080910822 0x46001803910b9 0x4001809910ed)) (q (w 0x54c05940138dde 0x2bc02a81e901ea 0x6bc08381050316 0x114021811b01a6) (w 0x21740628011022e 0x418d82fb1112 0x59c446401d8006 0x7e00188890dda)))) (q (q (q (w 0x1a4011c36901b1 0x7c43680bd10ba 0xc4448013038a 0x1db415140138dde) (w 0x6243b0828100b6 0x8040a5825d06b2 0x3ec0ca8325001a 0x37417d831b054e)) (q (w 0x400182d1025a 0x2b4065400d8026 0x48c3a980fd0162 0x1a543c6803d01d6) (w 0x21b408880c905e6 0x21cc07c808f001a 0xb4402e80090156 0x1d400880f310fe))) (q (q (w 0x223401980dd025a 0xc00988890056 0x217400e80228013 0xc00488890056) (w 0x14033400d8026 0x3fc44484110316 0x4c2002c0010026 0x494099803f0356)) (q (w 0x192416a87b30032 0x104409b8005030a 0x4c444802b0122 0x43c02840058002) (w 0x4600080131112 0x17401988b30271 0xa7c159401980b2 0x1d0c1b686b90c2a)))))) (q (q (q (q (q (w 0x39401686fb0a12 0x28ac12e801708c6 0x200c3b4882f0f7a 0x1fc4048801100e) (w 0xcc06080730a96 0x23c055805d05a2 0x22b200bc00100b2 0x20bc51586b90d22)) (q (w 0x1fc40488010ed2 0x17a40c584af0196 0xb44015888d0066 0xce200ec01300ba) (w 0x424284861500ee 0x1ffc1e380e50136 0x9743af88c7045e 0x2dc00e80170402))) (q (q (w 0x224040808d06ea 0x23c02c80190172 0xc6c008887f0156 0xac446804d0066) (w 0x21cc02e82d11112 0x4c000800501f2 0x44091886c8023 0x134006800501f2)) (q (w 0x2224015888d0012 0x29c44640058026 0xc00980050dd6 0x1407189ec8013) (w 0x462006c003018a 0xadc17380c30356 0x9c057811f022a 0xc0008013022e)))) (q (q (q (w 0x1ac187836e8023 0x178c0108135001e 0xda4008806100c6 0x217406c8009001a) (w 0x4c00080050c6e 0x6c1b7400f8006 0x54297836b061e 0x64c02580070cde)) (q (w 0x1954081800b0126 0x11408b80c50d7e 0xda400880630bc6 0x217406c8009001a) (w 0x400780050c6e 0xba003c0030026 0x132c0ab806f0202 0x1af403d81ab0cda))) (q (q (w 0x18c00880070186 0x36400683690bc6 0x1431b885d022e 0xc00080130012) (w 0xc009809e800f 0x2e37580048007 0x1c4c09d82830685 0x6e438d87190dee)) (q (w 0x1e4400480bd0386 0x80c10681110f0a 0x21b41798005021a 0x1c005888d0006) (w 0x8041328024801b 0x3402383af006e 0x83403c82d90192 0x2f40e182f3021a))))) (q (q (w 0x2c446800310da 0x18dc00382510012 0x60098001000a 0x16407580490059) (w 0x11c000887f011e 0x4341068203001a 0x2f417980c90386 0x2c446800310da)) (q (w 0x24003807900ba 0x505b2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h28 h30 h31 h32 h33 h58 h60 h64 h91 h122 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488221 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,Z2011,Z2780⟩,⟨⟨(R u7 Z341 7),Z4146,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,Z2227,(R u57 (R u27 Z3012 27) 57)⟩,⟨(R Z515 u3 3),(R u121 Z1279 121),Z2374,Z3325⟩,⟨Z690,Z1728,(R Z2592 u122 122),Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,(R u57 Z2070 57),Z2833⟩,⟨(R u65 Z415 65),(R u22 Z1088 22),Z2262,(R u121 Z3132 121)⟩,⟨Z584,(R Z1337 u122 122),Z2420,Z3382⟩,⟨(R u71 Z733 71),(R Z1763 u97 97),Z2645,Z3616⟩⟩,⟨⟨⟨Z159,Z3889,Z159,Z159⟩,(R Z940 u3 3),(R Z2140 u58 58),Z2892⟩,⟨Z453,(R u71 Z1171 71),(R u101 Z2307 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z615,Z1467,(R Z2482 u128 128),Z3439⟩,⟨Z771,Z1850,Z2679,Z3701⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4025,(R u22 Z267 22),(R u22 Z267 22)⟩,(R Z995 u28 28),Z2193,(R u57 Z2926 57)⟩,⟨Z480,Z1215,Z2351,(R Z3262 u128 128)⟩,⟨Z654,Z1536,(R u121 Z2529 121),Z3509⟩,⟨(R Z810 u96 96),(R u101 Z1901 101),(R u101 Z2736 101),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z871 22),Z2048,Z2791⟩,⟨⟨(R u71 Z366 71),(R (R Z4162 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),Z2234,(R u121 Z3036 121)⟩,⟨(R (R Z540 u67 67) u91 91),(R (R Z1309 u28 28) u30 30),Z2382,Z3331⟩,⟨Z699,(R Z1734 u33 33),Z2604,Z3577⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,Z910,(R Z2086 u33 33),Z2839⟩,⟨(R u65 Z427 65),(R (R u22 Z1102 22) u30 30),(R Z2273 u124 124),(R u121 Z3142 121)⟩,⟨Z591,(R u27 Z1355 27),(R Z2434 u103 103),Z3388⟩,⟨(R u71 Z742 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2650,Z3635⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3951,(R Z164 u3 3),(R Z164 u3 3)⟩,Z956,Z2148,(R Z2906 u128 128)⟩,⟨Z458,Z1182,(R u101 Z2317 101),Z3211⟩,⟨Z629,(R (R Z1471 u30 30) u31 31),(R Z2487 u128 128),Z3452⟩,⟨Z776,Z1855,Z2686,Z3712⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4031 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1002,Z2197,(R u121 Z2935 121)⟩,⟨Z484,Z1235,Z2359,(R u64 (R u32 Z3274 32) 64)⟩,⟨Z665,(R (R Z1550 u86 86) u96 96),(R Z2562 u58 58),Z3515⟩,⟨(R u1 Z827 1),(R u37 Z1912 37),Z2753,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,Z2054,(R Z2803 u86 86)⟩,⟨(R u71 Z370 71),Z1067,(R Z2248 u60 60),(R u57 Z3110 57)⟩,⟨Z564,(R (R Z1313 u30 30) u58 58),(R Z2404 u39 39),Z3337⟩,⟨Z704,Z1752,Z2619,Z3591⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z917,(R u121 Z2102 121),Z2850⟩,⟨Z440,(R u7 Z1148 7),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨Z596,(R (R (R u27 Z1364 27) u28 28) u31 31),Z2463,Z3424⟩,⟨(R u71 Z749 71),Z1839,Z2657,Z3658⟩⟩,⟨⟨⟨Z185,Z3981,Z185,Z185⟩,Z970,(R Z2164 u122 122),(R Z2911 u128 128)⟩,⟨Z469,(R u32 (R u22 Z1193 22) 32),Z2336,Z3253⟩,⟨Z638,Z1494,(R u57 Z2497 57),Z3458⟩,⟨Z788,Z1867,(R Z2697 u124 124),Z3718⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4110,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1012,Z2218,(R u121 Z2939 121)⟩,⟨Z493,(R u57 Z1245 57),Z2366,(R u64 (R Z3285 u60 60) 64)⟩,⟨(R Z675 u30 30),(R u64 (R u32 Z1626 32) 64),(R Z2566 u58 58),Z3531⟩,⟨(R u65 Z845 65),(R u101 Z1933 101),Z2765,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z883 22),(R Z2059 u103 103),Z2813⟩,⟨(R u1 Z398 1),(R u22 Z1077 22),Z2254,(R u57 Z3117 57)⟩,⟨(R Z571 u28 28),Z1325,Z2412,Z3351⟩,⟨(R u7 Z716 7),Z1756,Z2641,Z3596⟩⟩,⟨⟨⟨Z155,Z3880,Z155,Z155⟩,(R u27 Z926 27),Z2117,Z2882⟩,⟨Z447,(R u71 Z1163 71),(R u37 Z2291 37),(R (R Z3183 u30 30) u58 58)⟩,⟨Z602,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2472,Z3433⟩,⟨(R u32 Z761 32),Z1845,Z2666,Z3666⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3993,(R Z189 u67 67),(R Z189 u67 67)⟩,Z989,(R Z2169 u122 122),(R u57 Z2922 57)⟩,⟨Z476,(R u32 (R u22 Z1197 22) 32),Z2346,(R Z3258 u128 128)⟩,⟨(R Z647 u69 69),Z1498,(R u121 Z2516 121),Z3500⟩,⟨Z802,(R u37 Z1885 37),(R u37 Z2719 37),Z3727⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4137 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1019,Z2222,(R u121 Z2943 121)⟩,⟨Z500,(R u57 Z1253 57),Z2370,Z3320⟩,⟨Z679,Z1724,Z2586,Z3564⟩,⟨(R u65 Z853 65),(R u101 Z1938 101),(R u22 Z2771 22),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u22 Z865 22),Z2022,Z2781⟩,⟨⟨(R u7 Z343 7),(R (R Z4150 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u22 Z1025 22),Z2228,(R u57 Z3013 57)⟩,⟨Z520,(R u121 Z1280 121),Z2375,Z3327⟩,⟨Z694,Z1729,(R Z2593 u122 122),Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,(R u57 Z2074 57),Z2834⟩,⟨(R u65 Z418 65),(R (R u22 Z1097 22) u30 30),Z2264,(R u121 Z3136 121)⟩,⟨Z586,(R Z1338 u122 122),Z2424,Z3384⟩,⟨(R u71 Z736 71),Z1765,Z2646,Z3619⟩⟩,⟨⟨⟨Z160,Z3940,Z160,Z160⟩,Z944,(R Z2141 u58 58),Z2895⟩,⟨Z454,(R u71 Z1172 71),(R u101 Z2310 101),(R (R Z3207 u122 122) u128 128)⟩,⟨(R Z621 u5 5),(R (R Z1468 u30 30) u31 31),(R Z2484 u128 128),Z3443⟩,⟨(R u32 Z772 32),Z1852,Z2680,Z3707⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4027,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z996 u28 28),Z2194,(R u57 Z2927 57)⟩,⟨Z481,Z1227,Z2353,Z3263⟩,⟨Z656,Z1545,(R u121 Z2532 121),Z3510⟩,⟨Z811,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z875 22),Z2049,Z2793⟩,⟨⟨(R u71 Z367 71),Z4163,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1060,Z2236,(R u121 Z3037 121)⟩,⟨(R (R Z544 u67 67) u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2383,Z3332⟩,⟨Z700,Z1749,Z2615,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z912 u86 86),(R u121 Z2093 121),Z2841⟩,⟨(R u65 Z428 65),Z1129,(R Z2274 u124 124),(R u121 Z3143 121)⟩,⟨Z593,(R u27 Z1361 27),Z2435,Z3390⟩,⟨(R u71 Z745 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2651,Z3652⟩⟩,⟨⟨⟨Z181,Z3954,Z181,Z181⟩,(R (R Z964 u67 67) u91 91),Z2154,(R Z2907 u128 128)⟩,⟨Z459,(R u32 (R u22 Z1184 22) 32),Z2325,(R u64 Z3219 64)⟩,⟨Z631,Z1475,Z2488,Z3454⟩,⟨(R u32 Z777 32),Z1861,Z2689,Z3713⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4032,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1007,Z2201,(R u121 Z2936 121)⟩,⟨Z485,(R u57 (R u27 Z1239 27) 57),Z2361,(R u64 (R u32 Z3279 32) 64)⟩,⟨Z667,Z1594,(R Z2563 u58 58),Z3519⟩,⟨(R u1 Z830 1),(R u37 Z1913 37),Z2754,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z2055,(R Z2804 u86 86)⟩,⟨Z386,(R (R Z1070 u69 69) u86 86),Z2250,(R u57 Z3111 57)⟩,⟨(R Z567 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2406 u39 39),Z3338⟩,⟨Z705,Z1753,Z2620,Z3593⟩⟩,⟨⟨⟨Z152,Z3876,Z152,Z152⟩,(R u27 Z919 27),(R u121 Z2106 121),(R Z2855 u103 103)⟩,⟨Z441,(R Z1151 u31 31),(R u37 Z2281 37),Z3158⟩,⟨Z597,(R (R u27 Z1365 27) u28 28),Z2465,Z3425⟩,⟨(R u71 Z751 71),Z1842,Z2659,Z3661⟩⟩,⟨⟨⟨Z186,Z3987,Z186,Z186⟩,Z974,(R Z2166 u122 122),(R u57 Z2919 57)⟩,⟨Z470,(R u22 Z1194 22),Z2342,Z3255⟩,⟨Z641,Z1495,(R u57 Z2499 57),Z3465⟩,⟨Z791,Z1868,(R Z2698 u124 124),Z3721⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4111 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1013,Z2219,(R u121 Z2940 121)⟩,⟨(R u27 Z496 27),(R u57 (R u27 Z1248 27) 57),Z2367,Z3317⟩,⟨(R Z676 u30 30),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z2567 u58 58),Z3534⟩,⟨(R u65 Z847 65),(R u101 Z1934 101),(R u22 Z2766 22),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z884,(R Z2060 u103 103),(R Z2829 u39 39)⟩,⟨(R u1 Z402 1),(R u22 Z1079 22),Z2256,(R u57 Z3118 57)⟩,⟨(R Z572 u28 28),Z1326,Z2414,Z3352⟩,⟨(R u7 Z720 7),Z1758,Z2642,Z3613⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,(R u27 Z928 27),Z2126,Z2886⟩,⟨Z450,(R u71 Z1165 71),(R u37 Z2294 37),Z3193⟩,⟨Z605,(R (R (R Z1443 u91 91) u96 96) u124 124),Z2474,Z3434⟩,⟨(R u32 Z764 32),Z1846,Z2674,Z3670⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,(R Z991 u28 28),Z2170,(R u57 Z2923 57)⟩,⟨Z477,(R u32 Z1199 32),Z2347,(R Z3259 u128 128)⟩,⟨(R Z651 u69 69),Z1499,(R u121 Z2519 121),Z3501⟩,⟨(R Z805 u96 96),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2729 101),Z3739⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4142,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1020,Z2223,(R u121 Z2944 121)⟩,⟨(R u27 Z503 27),(R u121 Z1268 121),Z2371,Z3321⟩,⟨Z681,Z1725,(R Z2588 u122 122),Z3566⟩,⟨(R u65 Z854 65),(R u101 Z1939 101),(R u22 Z2772 22),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3789,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z868,Z2029,Z2784⟩,⟨⟨(R u71 Z362 71),(R (R Z4155 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u22 Z1028 22),Z2230,(R u57 (R u27 Z3014 27) 57)⟩,⟨Z523,(R Z1282 u91 91),Z2377,Z3328⟩,⟨Z695,Z1730,Z2594,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,(R u57 Z2076 57),Z2836⟩,⟨(R u65 Z421 65),(R (R u22 Z1098 22) u30 30),Z2267,(R u121 Z3137 121)⟩,⟨Z587,(R Z1339 u122 122),Z2427,Z3385⟩,⟨(R u71 Z739 71),Z1773,Z2647,Z3620⟩⟩,⟨⟨⟨Z161,Z3942,Z161,Z161⟩,Z947,(R Z2142 u58 58),Z2897⟩,⟨Z455,(R u71 Z1174 71),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨(R Z625 u5 5),(R (R Z1469 u30 30) u31 31),(R Z2485 u128 128),Z3446⟩,⟨(R u32 Z774 32),Z1853,Z2683,Z3708⟩⟩,⟨⟨⟨Z288,Z4028,Z288,Z288⟩,Z997,Z2195,(R u57 Z2928 57)⟩,⟨Z482,(R (R Z1229 u86 86) u96 96),Z2356,(R u64 (R u32 Z3268 32) 64)⟩,⟨Z659,(R (R Z1547 u86 86) u96 96),(R Z2537 u97 97),Z3512⟩,⟨(R u1 Z814 1),Z1905,(R u101 Z2745 101),Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3820,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u22 Z876 22),Z2051,Z2796⟩,⟨⟨(R u71 Z368 71),(R (R Z4165 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1062,Z2238,(R u121 Z3039 121)⟩,⟨(R (R Z545 u67 67) u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2389,Z3333⟩,⟨Z701,Z1750,Z2616,Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z915 u86 86),(R u121 Z2096 121),Z2843⟩,⟨(R u65 Z430 65),(R u7 Z1139 7),(R Z2275 u124 124),(R u121 Z3144 121)⟩,⟨Z594,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2457,Z3405⟩,⟨(R u71 Z746 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2653,Z3653⟩⟩,⟨⟨⟨Z183,(R (R Z3957 u60 60) u124 124),Z183,Z183⟩,(R (R Z968 u67 67) u91 91),Z2158,(R Z2909 u128 128)⟩,⟨Z460,(R u32 Z1187 32),Z2329,(R Z3237 u31 31)⟩,⟨Z632,Z1476,(R u57 Z2490 57),Z3455⟩,⟨(R u32 Z778 32),Z1865,Z2692,Z3715⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4062 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1008,Z2203,(R u121 Z2937 121)⟩,⟨Z486,(R u57 Z1242 57),Z2362,(R u64 (R u32 Z3280 32) 64)⟩,⟨Z670,Z1595,Z2564,Z3528⟩,⟨(R u65 Z840 65),Z1931,(R u22 Z2760 22),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z881 22),Z2056,Z2806⟩,⟨Z387,(R (R Z1072 u69 69) u86 86),Z2251,(R u57 Z3112 57)⟩,⟨(R Z569 u28 28),Z1319,Z2409,Z3339⟩,⟨(R u7 Z710 7),Z1754,Z2630,Z3594⟩⟩,⟨⟨⟨Z153,Z3877,Z153,Z153⟩,(R u27 Z922 27),(R u121 Z2109 121),(R Z2858 u103 103)⟩,⟨Z443,(R u71 Z1158 71),(R u37 Z2285 37),(R u64 Z3161 64)⟩,⟨Z598,(R (R (R u27 Z1366 27) u28 28) u31 31),Z2466,Z3427⟩,⟨Z758,Z1843,Z2660,Z3663⟩⟩,⟨⟨⟨Z187,Z3990,Z187,Z187⟩,Z977,(R Z2167 u122 122),(R u57 Z2920 57)⟩,⟨Z472,(R u22 Z1195 22),Z2344,Z3256⟩,⟨Z644,Z1496,(R u57 Z2503 57),Z3467⟩,⟨Z797,Z1869,Z2700,Z3722⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4112,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1017,Z2220,(R u121 Z2941 121)⟩,⟨Z497,(R u57 (R u27 Z1250 27) 57),Z2368,Z3318⟩,⟨(R Z677 u30 30),Z1712,Z2573,Z3539⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),(R u22 Z2768 22),Z3776⟩⟩⟩,⟨⟨⟨⟨Z61,Z3835,Z61,Z61⟩,Z892,Z2064,(R Z2830 u39 39)⟩,⟨(R u1 Z405 1),(R u22 Z1080 22),Z2258,(R u57 Z3123 57)⟩,⟨Z573,Z1331,Z2415,Z3353⟩,⟨(R u7 Z723 7),(R Z1760 u97 97),Z2643,Z3614⟩⟩,⟨⟨⟨Z157,Z3882,Z157,Z157⟩,(R u27 Z932 27),Z2135,Z2888⟩,⟨Z451,(R u71 Z1167 71),Z2299,Z3204⟩,⟨Z606,(R (R (R Z1445 u91 91) u96 96) u124 124),Z2476,Z3436⟩,⟨(R u32 Z768 32),Z1848,Z2676,Z3675⟩⟩,⟨⟨⟨(R u22 Z261 22),(R (R Z3996 u60 60) u124 124),(R u22 Z261 22),(R u22 Z261 22)⟩,(R Z992 u28 28),Z2177,(R u57 Z2924 57)⟩,⟨Z478,(R u32 Z1200 32),Z2348,(R Z3260 u128 128)⟩,⟨Z652,Z1532,(R u121 Z2523 121),Z3505⟩,⟨(R Z807 u96 96),(R u101 Z1891 101),(R u101 Z2732 101),Z3741⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4143,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1021,Z2224,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u27 Z509 27),(R u121 Z1270 121),Z2372,Z3322⟩,⟨Z684,Z1726,(R Z2589 u122 122),Z3568⟩,⟨(R u65 Z856 65),(R u101 Z1940 101),(R u22 Z2773 22),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u22 Z869 22),(R Z2035 u39 39),Z2790⟩,⟨⟨(R u71 Z365 71),(R (R Z4159 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u22 Z1032 22),Z2232,(R u57 (R u27 Z3015 27) 57)⟩,⟨Z526,Z1288,Z2380,Z3330⟩,⟨Z698,Z1732,Z2598,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,(R u57 Z2080 57),Z2837⟩,⟨(R u65 Z424 65),(R (R u22 Z1101 22) u30 30),(R Z2270 u124 124),(R u121 Z3138 121)⟩,⟨Z590,(R Z1340 u122 122),(R Z2430 u103 103),Z3386⟩,⟨(R u71 Z740 71),Z1799,Z2648,Z3632⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3948,(R Z163 u3 3),(R Z163 u3 3)⟩,Z950,(R Z2143 u58 58),Z2901⟩,⟨Z456,(R u71 Z1175 71),(R u101 Z2313 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z628,(R (R Z1470 u30 30) u31 31),(R Z2486 u128 128),Z3451⟩,⟨(R u32 Z775 32),Z1854,Z2685,Z3710⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),Z4030,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z999,Z2196,(R (R u57 Z2929 57) u58 58)⟩,⟨Z483,(R (R Z1232 u86 86) u96 96),Z2358,(R u64 (R u32 Z3273 32) 64)⟩,⟨Z663,(R (R Z1548 u86 86) u96 96),Z2541,Z3514⟩,⟨(R u1 Z823 1),(R u37 Z1910 37),Z2748,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,(R u22 Z877 22),Z2053,(R Z2802 u86 86)⟩,⟨⟨(R u71 Z369 71),(R (R Z4166 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1064,Z2241,Z3105⟩,⟨Z546,(R (R Z1312 u28 28) u58 58),Z2394,Z3335⟩,⟨Z703,Z1751,Z2618,Z3589⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,(R Z916 u86 86),(R u121 Z2100 121),Z2847⟩,⟨Z436,(R u7 Z1141 7),Z2276,(R u121 Z3149 121)⟩,⟨Z595,(R (R (R u27 Z1363 27) u28 28) u31 31),Z2462,Z3408⟩,⟨(R u71 Z748 71),Z1818,Z2654,Z3656⟩⟩,⟨⟨⟨Z184,(R (R Z3977 u60 60) u124 124),Z184,Z184⟩,(R (R Z969 u67 67) u91 91),Z2161,(R Z2910 u128 128)⟩,⟨Z467,(R u32 Z1191 32),Z2335,Z3252⟩,⟨Z635,Z1481,(R u57 Z2493 57),Z3456⟩,⟨Z780,Z1866,(R Z2694 u124 124),Z3716⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4108,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1011,Z2217,(R u121 Z2938 121)⟩,⟨Z487,(R u57 Z1244 57),Z2365,(R u64 (R u32 Z3284 32) 64)⟩,⟨(R Z673 u30 30),(R (R Z1600 u91 91) u96 96),(R Z2565 u58 58),Z3530⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R u22 Z2762 22),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z882 22),Z2057,Z2807⟩,⟨(R u1 Z392 1),(R (R Z1073 u69 69) u86 86),Z2253,(R u57 Z3116 57)⟩,⟨(R Z570 u28 28),Z1320,Z2411,Z3341⟩,⟨(R u7 Z714 7),Z1755,Z2639,Z3595⟩⟩,⟨⟨⟨Z154,Z3879,Z154,Z154⟩,Z924,(R Z2112 u97 97),Z2859⟩,⟨Z444,(R u71 Z1161 71),(R u37 Z2290 37),(R u64 Z3172 64)⟩,⟨Z599,Z1434,Z2470,Z3432⟩,⟨Z759,Z1844,Z2663,Z3665⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3992,(R Z188 u67 67),(R Z188 u67 67)⟩,Z980,(R Z2168 u122 122),(R u57 Z2921 57)⟩,⟨Z473,(R u32 (R u22 Z1196 22) 32),Z2345,Z3257⟩,⟨(R Z646 u69 69),Z1497,(R Z2511 u33 33),Z3469⟩,⟨Z799,Z1870,(R u37 Z2710 37),Z3724⟩⟩,⟨⟨⟨Z334,Z4134,Z334,Z334⟩,Z1018,Z2221,(R u121 Z2942 121)⟩,⟨(R u27 Z499 27),(R u57 (R u27 Z1251 27) 57),Z2369,Z3319⟩,⟨(R Z678 u30 30),Z1723,Z2583,Z3563⟩,⟨(R u65 Z851 65),(R u101 Z1937 101),Z2770,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,(R u57 Z2067 57),(R Z2832 u39 39)⟩,⟨Z410,(R u22 Z1083 22),Z2260,(R u57 Z3124 57)⟩,⟨Z583,(R Z1336 u122 122),Z2418,Z3372⟩,⟨(R Z728 u31 31),(R Z1761 u97 97),Z2644,Z3615⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,(R u27 Z935 27),(R Z2138 u58 58),Z2889⟩,⟨Z452,(R u71 Z1169 71),(R u101 Z2304 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z609,Z1447,Z2479,Z3437⟩,⟨(R u32 Z770 32),Z1849,Z2677,Z3689⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4022,(R u22 Z264 22),(R u22 Z264 22)⟩,(R Z994 u28 28),Z2191,(R u57 Z2925 57)⟩,⟨Z479,(R u32 Z1202 32),Z2350,(R Z3261 u128 128)⟩,⟨Z653,Z1533,(R u121 Z2525 121),Z3508⟩,⟨(R Z808 u96 96),(R u101 Z1892 101),(R u101 Z2734 101),Z3742⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4144 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1022,Z2225,Z2999⟩,⟨(R u27 Z512 27),(R u121 Z1271 121),Z2373,Z3324⟩,⟨Z685,Z1727,(R Z2591 u122 122),Z3569⟩,⟨Z859,Z1957,Z2774,Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
