import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2285153 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1278052) (lf 155653) (lf 155653)) (lf 59926403964965) (lf 62128917192781) (lf 1720444884831944766)) (node (node (lf 927837191354318982) (lf 131954281152576) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751766673) (lf 69825498701911) (lf 3326241)) (node (node (lf 102815008792731) (lf 1015928) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956079) (lf 66527500755017) (lf 3293515)) (node (lf 55528357437477) (lf 112713432342661) (lf 132507192090855) (lf 3416479))) (node (node (node (lf 4630618117) (lf 11275108392) (lf 4630618117) (lf 4630618117)) (lf 129753983303820) (lf 5704933395) (lf 141304291786944)) (node (node (lf 7674638256168252833928) (lf 1597560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 9371950412022486253726) (lf 3195179)) (node (lf 6375612447) (lf 140200686117047) (lf 132506789159081) (lf 3539287)) (node (lf 96218610196643) (lf 57729796874311) (lf 13577312604388730732592) (lf 11543830572))) (node (node (node (lf 13745036271621) (lf 11543740460) (lf 13745036271621) (lf 13745036271621)) (lf 12819226795) (lf 122060287959238) (lf 3547567)) (node (node (lf 47830433718291) (lf 1695844) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023607) (lf 6913024035) (lf 3522871)) (node (lf 1318945) (lf 35738356228145) (lf 62129722712165) (lf 3457381)) (node (lf 57728185999399) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 17046757502))) (node (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 6107586587) (lf 3490067)) (node (node (lf 18143619768329) (lf 14362280022) (lf 18143619768329) (lf 18143619768329)) (lf 12752216218) (lf 13208337187768711561254) (lf 3547567)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 131957302051020) (lf 3375473)) (node (lf 32438747488291) (lf 14832771277) (lf 8389615675) (lf 131951596797976)))) (node (node (node (node (lf 1335429) (lf 1278076) (lf 1335429) (lf 1335429)) (lf 59927477723173) (lf 62128917192721) (lf 141304358756543)) (node (node (lf 2214731785) (lf 13423370312) (lf 2214731785) (lf 2214731785)) (lf 132504104607913) (lf 105784551419033653416149022) (lf 3227941)) (node (lf 981871590655615122) (lf 69823216705591) (lf 62129454227529) (lf 3244369)) (node (lf 10773348921001831055364) (lf 1630279) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 13221568645) (lf 11275305000) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 186922681647172) (lf 3187075)) (node (node (lf 1237139) (lf 13422420040) (lf 1237139) (lf 1237139)) (lf 11437233557518980268054) (lf 1585320401457250336) (lf 3375405)) (node (lf 6375596055) (lf 105015911309471) (lf 1925227) (lf 3244383)) (node (lf 127005338443943) (lf 12101532526851584983048) (lf 132507192107185) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 13087719478) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 123709622509769) (lf 3178765)) (node (node (lf 84023517438318590189256710) (lf 983119) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 57731139018789) (lf 3522875)) (node (lf 53328528744465) (lf 35738222010401) (lf 68726792478765) (lf 3408231)) (node (lf 89464347826474012186542088) (lf 1794255) (lf 811091) (lf 100065759117336))) (node (node (node (lf 918820095555379332) (lf 126456320278586) (lf 918820095555379332) (lf 918820095555379332)) (lf 91880723694654925561987088) (lf 122060556427418) (lf 3408153)) (node (node (lf 1261038683667218440) (lf 15033368672) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 68723839311931) (lf 130857454854310) (lf 3227975)) (node (lf 123705863905425) (lf 581699) (lf 1957999) (lf 3482023)) (node (lf 96218878664867) (lf 15906480269) (lf 8255266875) (lf 11275567144)))) (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 90673421238059478307651596) (lf 132506252353741) (lf 140754602934462)) (node (node (lf 9731940489) (lf 14362894422) (lf 9731940489) (lf 9731940489)) (lf 3959873587) (lf 123710025195735) (lf 3309863)) (node (lf 14832345243) (lf 69823216672799) (lf 57731139051561) (lf 3424597)) (node (lf 30239724216359) (lf 98531217821735768159698950) (lf 9372026984762365821102) (lf 3441023))) (node (node (node (lf 188423) (lf 105564659515436) (lf 188423) (lf 188423)) (lf 4228243495) (lf 52232641372183) (lf 3285391)) (node (node (lf 1286291) (lf 13422592072) (lf 1286291) (lf 1286291)) (lf 104465886920854) (lf 8302034753247350751392) (lf 3522861)) (node (lf 12819112095) (lf 140200551833775) (lf 7449960547) (lf 3375457)) (node (lf 127005875364007) (lf 8560262142083443769540) (lf 141303419347177) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 12214501430) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622121) (lf 123159866687688) (lf 3162383)) (node (node (lf 118209782161559) (lf 17046683727) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 13134550210374361710628) (lf 3326271)) (node (lf 10625756967207516225552) (lf 11806208975238779502624) (lf 68727060930605) (lf 3539303)) (node (lf 127555161366694) (lf 1053962173398220994) (lf 991336) (lf 109961363914776))) (node (node (node (lf 647199) (lf 13087801408) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 68725718605909) (lf 3522841)) (node (node (lf 10268893321) (lf 983140) (lf 10268893321) (lf 10268893321)) (lf 1564735) (lf 1908841) (lf 3424585)) (node (lf 2886000675) (lf 1630403) (lf 69826572574823) (lf 3424627)) (node (lf 102816082649251) (lf 778319) (lf 1711436586065559612) (lf 1278019)))) (node (node (node (node (lf 1089541) (lf 13892911144) (lf 1089541) (lf 1089541)) (lf 96768634470540) (lf 132505178546321) (lf 141304358904001)) (node (node (lf 14026940553) (lf 1597540) (lf 14026940553) (lf 14026940553)) (lf 3959840787) (lf 140202833862815) (lf 3424553)) (node (lf 990879889489084556) (lf 106115691405471) (lf 66527500509225) (lf 3359063)) (node (lf 56628540203047) (lf 8486466157489704943750) (lf 13577312605488510992464) (lf 10200743943))) (node (node (node (lf 1237127) (lf 11543412780) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 1540282755446259734) (lf 3391749)) (node (node (lf 85772108710020) (lf 139651399532616) (lf 85772108710020) (lf 85772108710020)) (lf 104465886920854) (lf 9445746396616225063072) (lf 3408183)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 16040960235) (lf 3539297)) (node (lf 8486322024707295297670) (lf 647245) (lf 9445818464107210014928) (lf 15436144742))) (node (node (node (lf 7379382255801213173892) (lf 126456051843126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695672361) (lf 6376104027) (lf 3293455)) (node (node (lf 118209782210711) (lf 983124) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550600218) (lf 57731273482311) (lf 3440961)) (node (lf 123705863954585) (lf 141300197744801) (lf 68726792233005) (lf 3244399)) (node (lf 1400875) (lf 5436448781) (lf 8121024568) (lf 117657945423896))) (node (node (node (lf 1433745) (lf 12885590080) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 123709890863261) (lf 3326235)) (node (node (lf 10805780617) (lf 15436021862) (lf 10805780617) (lf 10805780617)) (lf 69823350956091) (lf 57731273498665) (lf 3162443)) (node (lf 24741763391523) (lf 55531042086981) (lf 69826438324271) (lf 3187075)) (node (lf 1053944579064422562) (lf 1827023) (lf 69827243663455) (lf 1695900))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436316774) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 33538393350181) (lf 62128917192777) (lf 1720444884026638398)) (node (node (lf 1187857) (lf 12885884992) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 69825498701855) (lf 3359011)) (node (node (lf 120407194837147) (lf 17046683768) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956063) (lf 66527500754985) (lf 3342667)) (node (lf 55528088969221) (lf 112163609419970) (lf 140203907735787) (lf 3441021))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 129754184654988) (lf 51132995625029) (lf 141304291655872)) (node (node (lf 1812127763) (lf 1597564) (lf 1812127763) (lf 1812127763)) (lf 93694038668630720082395158) (lf 1843297) (lf 3244331)) (node (lf 2080595991) (lf 140200686117039) (lf 131957033582792) (lf 3490139)) (node (lf 100616656707747) (lf 57729796874309) (lf 132507192107241) (lf 12214919222))) (node (node (node (lf 22541666164741) (lf 139649520484396) (lf 22541666164741) (lf 22541666164741)) (lf 16040452267) (lf 122060287959190) (lf 3383707)) (node (node (lf 30238650343447) (lf 15436734566) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 7181459491) (lf 3359035)) (node (lf 35736342749209) (lf 35738356228129) (lf 68727060930667) (lf 3506533)) (node (lf 26940786647049) (lf 1695949) (lf 1007715) (lf 10470227992))) (node (node (node (lf 112710479126669) (lf 105565599039546) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 31338296188951) (lf 15033204832) (lf 31338296188951) (lf 31338296188951)) (lf 104466155389082) (lf 13208364209916567142438) (lf 3178821)) (node (lf 123705863938193) (lf 140750441808032) (lf 131957302050988) (lf 3408241)) (node (lf 58827831894059) (lf 14832738501) (lf 8523833451) (lf 10201530392)))) (node (node (node (node (lf 1597573) (lf 17046929534) (lf 1597573) (lf 1597573)) (lf 90671650296583557193433100) (lf 101553310987325458780586000) (lf 140203773386943)) (node (node (lf 3288604689) (lf 1597519) (lf 3288604689) (lf 3288604689)) (lf 132503030800529) (lf 105785658228184424664121374) (lf 3309861)) (node (lf 981886983952621714) (lf 69823216705583) (lf 62129454227497) (lf 3342673)) (node (lf 1368103) (lf 56630687899719) (lf 140203773485287) (lf 3359103))) (node (node (node (lf 1155205) (lf 139649252048936) (lf 1155205) (lf 1155205)) (lf 7449485359) (lf 1531274456545771588) (lf 3195139)) (node (node (lf 1269907) (lf 13893173320) (lf 1269907) (lf 1269907)) (lf 11437260579666835849238) (lf 1585320401323032608) (lf 3391789)) (node (lf 6375858207) (lf 140200551866551) (lf 7449976939) (lf 3277151)) (node (lf 127005875314855) (lf 12101532530700077006856) (lf 141303419363561) (lf 1105999))) (node (node (node (lf 79791760605864921497911300) (lf 109963377180726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 123709622509721) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 1695864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023593) (lf 59930162274341) (lf 3195197)) (node (lf 53330676293657) (lf 96716463925156082222497824) (lf 68727060930661) (lf 3424615)) (node (lf 89464347826477860678582280) (lf 1925327) (lf 811059) (lf 102264782405656))) (node (node (node (lf 253969) (lf 12483231802) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 1810525) (lf 3424537)) (node (node (lf 10330428900450345598984) (lf 15033401440) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570860077) (lf 1071984270166769830) (lf 3342663)) (node (lf 123708011454609) (lf 680003) (lf 62129856929895) (lf 3539313)) (node (lf 102816082665643) (lf 8707854109071898083468) (lf 68726792364093) (lf 11544002604)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 90673421238057828838834188) (lf 123709085556881) (lf 1153061708313116862)) (node (node (lf 10805715085) (lf 15033172035) (lf 10805715085) (lf 10805715085)) (lf 3691405347) (lf 140202833862875) (lf 3326247)) (node (lf 10805813389) (lf 96114251522628260181950494) (lf 66528037642313) (lf 3473749)) (node (lf 56628003282983) (lf 127008023060679) (lf 1974385) (lf 3473791))) (node (node (node (lf 319495) (lf 13087637548) (lf 319495) (lf 319495)) (lf 7449468967) (lf 1540282755446358086) (lf 3293443)) (node (node (lf 1286297) (lf 131954818023496) (lf 1286297) (lf 1286297)) (lf 12752183462) (lf 9445746397716005191840) (lf 3178801)) (node (lf 14966595743) (lf 140200551833759) (lf 7449960491) (lf 3408225)) (node (lf 6715398561535624495238) (lf 7969930299079227113608) (lf 132507057856689) (lf 15033491552))) (node (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 123159866687640) (lf 3211535)) (node (node (lf 100615985488019) (lf 819284) (lf 100615985488019) (lf 100615985488019)) (lf 34638710399019) (lf 13134568224772871192612) (lf 3350935)) (node (lf 106113677910173) (lf 11806208975238511067168) (lf 68726792429645) (lf 3359083)) (node (lf 127554691580040) (lf 5436448837) (lf 8121024568) (lf 10201194520))) (node (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 68725987057749) (lf 3195163)) (node (node (lf 14563877015) (lf 1015908) (lf 14563877015) (lf 14563877015)) (lf 35738356244535) (lf 62129454243941) (lf 3457353)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 62129856897071) (lf 3539315)) (node (lf 129205167022243) (lf 909391) (lf 14020088513050138345532) (lf 1597596)))) (node (node (node (node (lf 872488965) (lf 11274977320) (lf 872488965) (lf 872488965)) (lf 129754184655018) (lf 132506252353681) (lf 141304358772929)) (node (node (lf 11879587985) (lf 15436636262) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 140202699612375) (lf 3457321)) (node (lf 1302559) (lf 140200686117051) (lf 132506789404873) (lf 3408215)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 13577312605488510992432) (lf 10201653272))) (node (node (node (lf 1368199) (lf 11543543852) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 122610110881943) (lf 3482023)) (node (node (lf 1237015) (lf 688207) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 6913040483) (lf 3424567)) (node (lf 12819095703) (lf 1581121) (lf 15906726059) (lf 3375461)) (node (lf 1384489) (lf 745551) (lf 8892402629997261095088) (lf 983047))) (node (node (node (lf 24740152582149) (lf 131953610063926) (lf 24740152582149) (lf 24740152582149)) (lf 35737416605713) (lf 6241869907) (lf 3326223)) (node (node (lf 6715326495144419672198) (lf 1015892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124557991190806554) (lf 61029808136231) (lf 3473729)) (node (lf 123708011454623) (lf 106115624206496) (lf 110016382146554406048989228) (lf 3285391)) (node (lf 32438613270563) (lf 6241755205) (lf 8523849851) (lf 123155503644696))) (node (node (node (lf 1695889) (lf 123158187999296) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 123160135155916) (lf 3522847)) (node (node (lf 972865490711134344) (lf 16107110512) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356211759) (lf 66528037642343) (lf 3195211)) (node (lf 55528088969251) (lf 46734412128261) (lf 69826438291503) (lf 3219847)) (node (lf 1417261) (lf 1958095) (lf 69826438225983) (lf 1278036))))) (node (node (node (node (node (lf 1106053) (lf 16107405424) (lf 1106053) (lf 1106053)) (lf 59926672416805) (lf 53331750363153) (lf 14093884496544365527102)) (node (node (lf 1140957193) (lf 12885917760) (lf 1140957193) (lf 1140957193)) (lf 132503030833297) (lf 69825364451415) (lf 3391779)) (node (node (lf 102814874558611) (lf 17046683772) (lf 102814874558611) (lf 102814874558611)) (lf 34638576148527) (lf 57731273269289) (lf 3178833)) (node (lf 55528357404677) (lf 109964384813188) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 9592613182895642705925) (lf 131952670539816) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 3288719403) (lf 1531274456545771588) (lf 141303352131776)) (node (node (lf 3422740499) (lf 17046683715) (lf 3422740499) (lf 3422740499)) (lf 11437260579666835947558) (lf 1585320401457348688) (lf 3309867)) (node (lf 6375596059) (lf 140200686117023) (lf 128108541313192) (lf 3162463)) (node (lf 127004935774371) (lf 57729796874249) (lf 141303419363565) (lf 12886007872))) (node (node (node (lf 22541666230281) (lf 102266795671606) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 118761685827734) (lf 3178761)) (node (node (lf 47830836387863) (lf 16107044943) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 57731139264581) (lf 3391803)) (node (lf 53328528793625) (lf 35738356162593) (lf 68726792478821) (lf 3539301)) (node (lf 89462576903014139050622984) (lf 1794253) (lf 1007699) (lf 92369177608216))) (node (node (node (lf 95118293049477) (lf 12482936890) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 14832853147) (lf 3227927)) (node (node (lf 10330428900450345598984) (lf 126458870415456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550750362) (lf 13208364209366475784230) (lf 3227973)) (node (lf 123708011454621) (lf 1597507) (lf 130307833036972) (lf 3441009)) (node (lf 10994736874783114616866) (lf 15906480325) (lf 8523833435) (lf 10201563160)))) (node (node (node (node (lf 1204359) (lf 94569274638376) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 101553901283135817486237712) (lf 140754603065566)) (node (node (lf 5436088337) (lf 1597524) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 105785658228184424395685918) (lf 3227943)) (node (lf 10805813403) (lf 69823216705567) (lf 66527500738633) (lf 3375445)) (node (lf 30239321546787) (lf 98530627489893313900199942) (lf 140203773452463) (lf 3383707))) (node (node (node (lf 1613957) (lf 100067101294636) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 186923151433796) (lf 3227907)) (node (node (lf 10403111059) (lf 13422461000) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 123710025212113) (lf 3440941)) (node (lf 86441664369572614550798358) (lf 140200551866543) (lf 7315742819) (lf 3318163)) (node (lf 100617059360931) (lf 128107668906183) (lf 141303419363537) (lf 1106004))) (node (node (node (lf 92918464454789) (lf 12214460470) (lf 92918464454789) (lf 92918464454789)) (lf 26941189365801) (lf 119311441666201) (lf 3244301)) (node (node (lf 100615582834835) (lf 1015887) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 13134568226422340206660) (lf 3326269)) (node (lf 53330676293649) (lf 11806208975238779568176) (lf 62129722662957) (lf 3457383)) (node (lf 89464347826477860678565896) (lf 1925315) (lf 679987) (lf 105563317338136))) (node (node (node (lf 385041) (lf 12483264570) (lf 385041) (lf 385041)) (lf 91882494649641645491191824) (lf 53332555817045) (lf 3473689)) (node (node (lf 1261038684137005064) (lf 15435874404) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 68723839311917) (lf 127558852591782) (lf 3375433)) (node (lf 1335331) (lf 811075) (lf 69826572574827) (lf 3359091)) (node (lf 102815948431523) (lf 663631) (lf 1711436586065690716) (lf 12215091254)))) (node (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (lf 90673421238059478307602444) (lf 132506252353737) (lf 140203706269886)) (node (node (lf 10805715081) (lf 15033983072) (lf 10805715081) (lf 10805715081)) (lf 3691405331) (lf 140202833862871) (lf 3375401)) (node (lf 14832378013) (lf 106115691405495) (lf 66528037642281) (lf 3490133)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 62129856716849) (lf 3506559))) (node (node (node (lf 581639) (lf 109962706092076) (lf 581639) (lf 581639)) (lf 7449600047) (lf 1540282755446358038) (lf 3326211)) (node (node (lf 1253509) (lf 13422755912) (lf 1253509) (lf 1253509)) (lf 12752183446) (lf 9445746397716005126304) (lf 3309873)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 7181459499) (lf 3490145)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 132507057660081) (lf 819207))) (node (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 119311374549144) (lf 3244303)) (node (node (lf 118208171532435) (lf 15435874388) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665770) (lf 13134568226422339960868) (lf 3375425)) (node (lf 123705863954589) (lf 11806208974138999439392) (lf 68726792429613) (lf 3309933)) (node (lf 1044931881915957384) (lf 6241787981) (lf 991288) (lf 13892780056))) (node (node (node (lf 9961593105864873607174) (lf 12885549120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 68725718556749) (lf 3244315)) (node (node (lf 88520954929289) (lf 17046683748) (lf 88520954929289) (lf 88520954929289)) (lf 35738356244527) (lf 66527500755045) (lf 3490121)) (node (lf 11476983971) (lf 55530505183301) (lf 69826572574767) (lf 3252619)) (node (lf 1053937981860438178) (lf 1712335) (lf 1711436585126035516) (lf 13423050824)))) (node (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 1062946280693907596) (lf 5839167571) (lf 141303419248833)) (node (node (lf 14027071633) (lf 16107044931) (lf 14027071633) (lf 14027071633)) (lf 31339772796951) (lf 140202699612319) (lf 3506473)) (node (lf 2214846487) (lf 106115691372719) (lf 132506789404841) (lf 3424599)) (node (lf 88859811084653856798556166) (lf 44535120453701) (lf 13577312605488510795824) (lf 1278087))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 119311441649815) (lf 3514795)) (node (node (lf 17044108140563) (lf 14362001487) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558569) (lf 7181475939) (lf 3473719)) (node (lf 14966579351) (lf 35738356260921) (lf 16040943787) (lf 3391845)) (node (lf 26940786663461) (lf 876623) (lf 9445818464107209818288) (lf 1106040))) (node (node (node (lf 1207006482650996740) (lf 12214796342) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 62126769446957) (lf 6241869851) (lf 3358995)) (node (node (lf 7895918115861830975622) (lf 17046683732) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911211163) (lf 13208364209916567371846) (lf 3506497)) (node (lf 106113677893785) (lf 140750441922736) (lf 132507057873069) (lf 3309935)) (node (lf 58826892337187) (lf 7315497029) (lf 8389615723) (lf 10201366552))) (node (node (node (lf 1433759) (lf 12885721152) (lf 1433759) (lf 1433759)) (lf 97318390276241) (lf 1826911) (lf 3178785)) (node (node (lf 1269787) (lf 16107143280) (lf 1269787) (lf 1269787)) (lf 35738356211743) (lf 62129454243913) (lf 3244363)) (node (lf 55528357404707) (lf 55531042021381) (lf 110620845065368920025317422) (lf 3375485)) (node (lf 26941055131685) (lf 1712209) (lf 1720444884832075870) (lf 14362574934))))) (node (node (node (node (node (lf 1204357) (lf 1278072) (lf 1204357) (lf 1204357)) (lf 59926672416781) (lf 62127843385361) (lf 141304358887615)) (node (node (lf 5435957261) (lf 139650862661696) (lf 5435957261) (lf 5435957261)) (lf 106114751733905) (lf 69825364418591) (lf 3424547)) (node (lf 120409073885339) (lf 34638576148511) (lf 66528037642341) (lf 3211601)) (node (lf 10773096719422698307588) (lf 112163408068740) (lf 132507192058031) (lf 3506557))) (node (node (node (lf 1122437) (lf 11275272232) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 186923151433810) (lf 3162371)) (node (node (lf 10109185075051814371347) (lf 17047249022) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 11437260579666835947542) (lf 1585320401457348640) (lf 3326251)) (node (lf 4228112407) (lf 105015911309487) (lf 131957033337000) (lf 3211615)) (node (lf 100617059377319) (lf 12101532530700077023300) (lf 132507192107217) (lf 1105987))) (node (node (node (lf 40134926082057) (lf 105565330604086) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 122060220711062) (lf 3227913)) (node (node (lf 47832447000599) (lf 16107823216) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 59930430971973) (lf 3440955)) (node (lf 35736342700049) (lf 35738222010417) (lf 59930565189677) (lf 3359079)) (node (lf 89464347826477860678582308) (lf 1925325) (lf 1007667) (lf 94568200896536))) (node (node (node (lf 112711552966797) (lf 12483067962) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 14967070875) (lf 3375385)) (node (node (lf 1261038684137005078) (lf 131956428636256) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 35738222026797) (lf 130857454854342) (lf 3211591)) (node (lf 106113677861009) (lf 565315) (lf 131957301805228) (lf 3457393)) (node (lf 10994736881380318601250) (lf 15906611405) (lf 8523833403) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 90673421184014633310388236) (lf 132505178579145) (lf 140754603065534)) (node (node (lf 5436219409) (lf 14362001475) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497287824) (lf 105785658223678075989245982) (lf 3260711)) (node (lf 10537361549) (lf 69823216672815) (lf 66527500738601) (lf 3391829)) (node (lf 56627600613411) (lf 98531217785703672605851654) (lf 8855513644349823500462) (lf 3408255))) (node (node (node (lf 73735) (lf 102266124582956) (lf 73735) (lf 73735)) (lf 7449468971) (lf 1761367) (lf 3252619)) (node (node (lf 1253523) (lf 123158724870216) (lf 1253523) (lf 1253523)) (lf 105015642742935) (lf 9445746397716005191888) (lf 3457325)) (node (lf 10805829783) (lf 140200551866527) (lf 7315742763) (lf 3342687)) (node (lf 127005875298467) (lf 119310502125705) (lf 141303419363505) (lf 14362001415))) (node (node (node (lf 92919001325701) (lf 13893025846) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622125) (lf 123709622395033) (lf 3326221)) (node (node (lf 100615985504407) (lf 1695868) (lf 100615985504407) (lf 100615985504407)) (lf 66524279021593) (lf 13134568226422340206628) (lf 3277119)) (node (lf 10625756950164884619280) (lf 11806208975238779568160) (lf 68727060930637) (lf 3506535)) (node (lf 96768366002312) (lf 1925339) (lf 1666398938913718322) (lf 13087473688))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 68725987057755) (lf 3490073)) (node (node (lf 10805780631) (lf 16107044964) (lf 10805780631) (lf 10805780631)) (lf 1423172670715281452) (lf 130857387475110) (lf 3408201)) (node (lf 2617548835) (lf 1614019) (lf 62129856929839) (lf 3391859)) (node (lf 129204227498147) (lf 647239) (lf 1711436586065690684) (lf 12886179904)))) (node (node (node (node (lf 873787397950718084) (lf 11274936360) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304007577771) (lf 123709085524113) (lf 141304358904033)) (node (node (lf 11879456905) (lf 819267) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 123710025162911) (lf 3408169)) (node (lf 14832345229) (lf 106115691405487) (lf 62129453998121) (lf 3539285)) (node (lf 56628540137507) (lf 8486430125394151096454) (lf 62129722499121) (lf 3539327))) (node (node (node (lf 1122439) (lf 11543371820) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 1540278906820018198) (lf 3350935)) (node (node (lf 1286277) (lf 13422788680) (lf 1286277) (lf 1286277)) (lf 12282282134) (lf 9445746397715736690848) (lf 3359031)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 109412288176133265261609002) (lf 3514795)) (node (lf 8486322024707362447494) (lf 8560262142083443769480) (lf 141303419314385) (lf 1106020))) (node (node (node (lf 6198790635083801870468) (lf 12214632502) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26941055115281) (lf 123159866572952) (lf 3260687)) (node (node (lf 118209782145171) (lf 16107044948) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665754) (lf 1892455) (lf 3408193)) (node (lf 106113677910169) (lf 141300197744817) (lf 59930162339885) (lf 3211631)) (node (lf 127555161366664) (lf 7315529805) (lf 8121024568) (lf 10201235480))) (node (node (node (lf 1302673) (lf 13893107776) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 123709890977949) (lf 3277083)) (node (node (lf 119307817394327) (lf 131956831289446) (lf 119307817394327) (lf 119307817394327)) (lf 35738356244511) (lf 57731273498697) (lf 3539273)) (node (lf 11409866915) (lf 55531042054213) (lf 69826438324327) (lf 3449251)) (node (lf 1053944579064430763) (lf 1695943) (lf 2089087) (lf 1278031)))) (node (node (node (node (lf 2483134469) (lf 123156577386536) (lf 2483134469) (lf 2483134469)) (lf 1062946280693907596) (lf 6107603027) (lf 141304291786976)) (node (node (lf 14027202705) (lf 983107) (lf 14027202705) (lf 14027202705)) (lf 34638441930775) (lf 140202699579551) (lf 3522857)) (node (lf 4228128799) (lf 106115691372703) (lf 128108608430249) (lf 3490135)) (node (lf 88859811120685952352403462) (lf 57729259987013) (lf 13577312605488242360368) (lf 11275395112))) (node (node (node (lf 1122313) (lf 11543707692) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 122609976533143) (lf 3522821)) (node (node (lf 30238247673875) (lf 819279) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558553) (lf 6778806307) (lf 3506487)) (node (lf 14966841503) (lf 35738356260897) (lf 1941613) (lf 3424613)) (node (lf 22542605918217) (lf 876635) (lf 9445818464106941382832) (lf 1106044))) (node (node (node (lf 95117487743109) (lf 12214829110) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672337) (lf 6376087579) (lf 3424531)) (node (node (lf 1253401) (lf 14362116182) (lf 1253401) (lf 1253401)) (lf 12752216234) (lf 13208364209916567371814) (lf 3522881)) (node (lf 123705863938201) (lf 140750441922720) (lf 132507057627309) (lf 3342703)) (node (lf 58827831877675) (lf 5167947789) (lf 8389615707) (lf 126454038577176))) (node (node (node (lf 1695919) (lf 126456722931776) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 69825498701915) (lf 3244321)) (node (node (lf 1270064574955216914) (lf 139654083887216) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 69823350956087) (lf 62129454243881) (lf 3260747)) (node (lf 24741763391493) (lf 97926681079912863791333380) (lf 110621361574202983892762670) (lf 3391869)) (node (lf 59926672416811) (lf 62127843418185) (lf 1720444884832075838) (lf 15033663584))))))
set_option maxRecDepth 524288 in
private def p2285153 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa542c04d039d2a0e1bb83a8950306540e44a7f8a1e14544774a7d83de086a364c6e10d911b0e3c686c292ef026c4bb4a7b81ae0ad249fc5010ba10a163c6893e84e70a1413980808eaf07b416f467583de05da316c0ff000618b433a46fb878215f437d877b0ead29e606c82b494ef125430a4a1f943e17c253ac08114e700e401d82b094cf13ec2e844ad895a184c4cb828d083616f22ebc50d0bad24f649e8a6694e304241704a6f890e12144ad493d863624f437c4a6d94da01d21cec4a5073a10ca536c6510ef219f2535c07900ee0ce2534c58b0c1d24663c689188eb7176c2f846578eb6195a1c3c36f070d299e18d836094cb146c2c285be94c7160c2ae85bc94c30e4c2204a5f85e20b7a52ec41d084d296e20e8a2093230ad415980cf1321296617885690bfd295e09d808087c30f8c1f083b094ab0c7c18e8080895b186c25684990df216f24b8c28712e1294e19883330101294620b84b6949f01440504a4d8be2292e2e284249493107421b4a478aaa15444774a458a2a174a521c53d03e929060f68218947f07b40bb4a3d851628ee02981d49473161428d84e8946f1e0c2f64a358bb61802313c7790c4e000a372c7750dc928ce05d8436946302fc07446478eea191a07cc095004e03e402c47038e060f02517c18b0575277e25d84f913be28142674975856e0ad41228974945b110c1d78446945728a44dc85f08ce314fc2aa867092f310a44bc84cc945311cc2134927924e2852513c5c5084d289606180bf1245288e0c582b694070ddc5014a218be6287e4dc8426943b063c2704a1b8e7e133250cc5ef12a2168250bc1a312ad285606382a694270e2c27046b3850209c4040426984d21acc03a4981899a1d064c087408d37152c2f7466b8eee19aa338c2231085190632086708ca7194c03a41398272042a321c643018e246231dc63b0d35284603a87050ef2194211bc23703ed283e0d582b28d331ddc34c4a0d92a612aa492c353124a1a62201c4030955282e06b82b68dfb1bf41e04a098166202a503c69b0ed219b2502c73d0d2d280e25d84cc9403034422249ff86ee142426a49fd8296039a4fdc4d113f3172421449f786ee25b24fac377085927ce17882b293e3011c07649ef81a20ad207ac0f5039d27b60d182b28dff05fc0e64631878218c437f49eb80ce088a4f4c191060a0a924f3c23f02ea07e2337c7370cdd05a6492866a82b305640b449e5832a0a924cdc99b0bdd278e499834c93c3133c2e185ee93bf13e40ca81c68e331e3438c49dd862a0b82232c0ab08ca0422367c0750626195c3ad86ce93b7141c2e849d98266026c04049d7827e02024eac4910881274e17f834c9283250436149d184ee02024e7c39309cd1be61468279010108f604d823d010118a631486f9078127362b884810c05272e20485a093930e6428f8394938f176c2f7490f85fe15c427f890e938b14ac29884cc9387107421a49c1831606ac47c89bf8976137a4dec5e705a926ee2e3860093731e0c388c7770e2126de18482a6935726ac04089b582020ca417049ab83d626aa4d9c0b30fd126c620f8471085526be1c98446935b1bec1e049ab864e0b7a173c2e710d926a616085d4934f0cb41978080934b1254308431983da0b9218bc3170631268e2408600934309bc040499f86560ad24cec7e901661f124cdc60113331e2c3be499786460c94040499588e612aa4c9c315056926460d3808082bf113c0af80fa931f14fc2dd498d84fe075a4c5c333056926260d581d2930f0e4c22249858bb615542f74929925213824c1c5c50be11abe10a86af0bdd26063b4878492ff09ec0eb497d83460ada4bdc3210c1d01a610c821b07d201a218cc319010125e63a087690e2525ce0d3897292ef08ec4bac131010125ce18e82b08d5f1e143b486ae92e309d4040496f8ec61cf63c0873c92db107421446738ef619ca355c7810d5525ae13d81ce92d325a413d827f110125a6418828910791a863bd86a092cf13d42e9488d911a005a4b2c415076d1cfe3bb873e92c70a242df468f8eb61a3a4b0c78b0e61257e09c810892bb0c24300495b80ea0f0432989598ef61bea4abc2b3056e04ec06e495592660d524a9c6dd0e6b1cdc39a477f894e1dfc3c0873292a324c43b1494f8f161d823a5c7770e951b0632086c08f171e343c5494d85920d4a4a5c74b0eee1e424a4c7910d771ddc35d4947835613b24a2c43512871e4438ec7770e391db62e785f10eda25063c6877c82d305a4040493f8eda173a025c075009619443bc8644927b0404170493b88d617b249cc0610445196e375863780ea18dc32d41b982ea06e238ac28b00a2075231ec63d0e2924d60a58934926f24cc1a74935869e17c4499c6d712631e043bf492f81661fd2496c41b096924ae25d8181032a133c26f89298e761d1e3c68746924f1b5435bc78d0d6d24963bb86d89247000c03a862b0ef6194a317c0030c5b18bc31649218ed21d0236fc6410dbd1c3e3c0870e923f000c1e0862d0eea1bf248ec5e10bdd246e20d828b0b7d18d600186370c69246635b82a6922f01d413586b38ca21de4359491585ba087a489c16302aa0202488c51d035607521e6c3cd002d243e0ca82bd09be24362e582a4921706642b984de9213242447684fb11dd242628384f511ed241e42b850710b5) (ReplayFast.packedGroup 6 0x2bbe1b5836708492bb620f8426959312fc5644aeb95362afc4ad4897917e225c3da895a95d315ac26e4aaf86c62abc1af46ff95d218bc02186fe95d305e40c681c68f5b0a943d682a695cf051c31c4ae58086060c0e64ae3816e1dca570c1cd02de072a56fc53303c92b76022819f03952a7654e81ca95b70b3c2ec4ad9860e0a9a56bc59b0b4208cc467ca110815002e46780150016004c3b94ad588fa1802569c14b069d2b4612b81cc959f01741074acd84960d82565c311061e194a564c17b099d28be1788a2e958f01140a380ec958b071c00e81ca958702c405b87708adf18ac31786530ade1bf2236c46d094d2b06018802f01d5167e1f683f30b3d1e061ea83d308591b8e38186290c6a1b8c14b878106fd198e37a83db884e0f6c21440cb8146032c331867301fd2afe1b5836708512af60a182f7069d2a962f38121154a039a55dc1430252039a22cc41f08b2109a552c5e702522a92090c11f024218020a8ca6d02a12ae61f983f10bf92ade2f3830b0aea17fa55ac42906fa18aa559c56909d12ac605b87228d1f179c1798291069e1b5435b86c30f16163c15289bd05ae2ac430085ff017e030c119817108be03fc0ce868f0ced2ac617c8a3c955f0c7c37c4aad85e20d6a555c68d033d2aa62b885fc954f107c23684268a8315b42a0859a954b0c343004aa386e60faa550c1c7031613a203ec07d00ee0a3a4a7c94f0b352a7e4248806953b062c05d82ba911321dc44447b380161eca54dc031005e03a254cc301060618e254bc5e705f2268a54ac181099d2a4e29c838295230acc15b813b151f02a406e4a8d909e005400580130ed12a2e38c866695071c3c216496f92de166a521c5e7134528f62f389ac944b139c27682470b2126de2fe8943086526b62b885fe8cfb031c20e82c30d721afc387866f0de6109c07480e7150e1164022812102a2122c370867c927b18e4374838e914f065427c88a091471bc43b248a1897613823d8c00b0f611a9603a86570d4a19dc0f280ff05b5226e23f848312b52266022814901d9225602385170399224616180ed01ce01144ec417383b613040b941c980860722446c421017e029a445c421084d222600a801300161d9a438c1910aea0a944a485fe909302dc058876e906715344ff47a18f420d4a409c0b10ee91fce200895a8f9f144454147c1823202c408547bf8f1617fa3dbc30905220b0c2c787ad05491ece00a80130e6d1eb60c887ac8f630054009876e8f5b06344ec47ab8d7e1bcc21b47a984b216823d3c18d02f207223d2c3ef0cb60e423d0c16901d91e7e0c081cc8f3b018410c479b84a6150c4ad432982020ca4171477b86560b7a138c27105021dea3c6c4bd05091e0625f82848ef70c5c040810105c51de62ae80150e591dde30c893c802f1ecc00b47738f7e1dca3b8c79b0ee11dbe3de876e8ed31e8c3b447678f4a1d9a3bac7ad11191d4e3d887528e9b1ee43a647378f3a1cda396c7b70e591c963e087248e471e7c391471f8f421c7a380c7a90e011b4e1fb89b687a31eac3694371807a0dc21b2c7a706c906e601d81b887330fdc1cc439587ee0e521cbc3f7072d0e461f78390871f0fbc1c7438d87de0e321c8c36907210e3e1b4838e871b0da41c64015802a0f42005c00b07a1004e00983d0802f225400b47739146005a3b8c7cf002d1dbe45080168ed3212400b476790e2005a3a9c891002d1d3644d80168e6f1fcc00b472d9132005a392c8a7002d1c8e40980168e3f20cc00b47019112005a369c88b002d0dc61b8801686cb0d9400b46d18da61b42366c6d30d991a9e36986a68d271b4c34946818da61a0233cc6d30cf1193e369864e87831cb41e040758e5a01d2001c72d00051a363ba868c8d131dd434446658eea1992374c7750dd11bd63bd89ac8c571dec31546cb8ef61b2a325c77b0c9518fe3bc863e8dc31de4392412d8dc204b2012c6e100491a7e370869e8d631b8435846618eee198232ec7770cb919563bb86548de31ddc378465f8f02197a32cc7810cb118ce3c086328d8b1e0436244638e6e118a328c7370ca11bce39b871e8d0f1cdc37a46858ed21d9a341c7690e9919ee3b486f28a6f1e3429b41738f1a05ca053c78d014d173e3b985ce8cc31dc42e7465f8ede173a29bc7530a6d118e391846287831c041e041738d0605ca32ec68702e519663428172825b19ec09640a78cba029a32ac65f014d194633080a680eb196403a463f8ca201d231cc65500e9009631f80248c6718e401240038c66000a4ecc03114491bee1f986fa925713e4495404b805e012a4e4c521147926de1b889c88b1f0a444db419f8066067a0cdc03303350676019819c881b0fb4206437f86ce0dfa2bec3f30af915fe1f9857e891f0fc4247448987e21222245c3f1091501260178048872300d41c8438f806a0e3a1c6c0350719102e1f6840a891b0fc424640cb8062032a064c031019108f61fd823c87f30fe44ec4057806e015a02cc03700b1037601c80dc81b700e406d41b9847e06e20dbc03b036d06d601d81b487070fec2c741b3807606ca1b7c36f07050e161b783848b230fec2c844a187f212821ccc37107310e561b88394872f0dc41cb44658486290a07cc03701f104460888464951315c44df4a87883a031c21a46578cae01d24acc48907822564393462b8c56)) (q (ReplayFast.packedGroup 6 0x28f24abcc0b12ad0e5601e83949847295453c8080864f069c19382b28cf719ec2124c21809a075a60fc35d06be09d45e844dd89fa15c426e4c1d933228f260dc1a509d130661bb89f897e32fc43c748a189ee228250bc011142d305e06b8446942713dc25d8a1298270e2c1bb84f70976304c2704c15856e04ec1594c13964e1d22608c13f088d17f62ed85fc8e5b200405b872c981f0d8c1ae832317a12d262f987830e221cfc5a44c0d88e630345014a4d8e1e24c45264c0d8e8217d2605c03900760ada604c1a706620aca5a8c54b16a22fda603c0a9056930160d582b681bb15444e340ad815a03724e6c315056a0acc0d389cd050e020409a89dc980715c42a584f3177e166c178876105661d1c0c58bee98030c042bd85fe977f176c2a58bbe97fb13cc4a240e38902038a4a2c54b16ad1cb639680b11001038e20e894501c62ff45144bff86861dfa5bbc2ed1309251623984a716ee1cca3a7c41d09021d3c2b8818b12892eee2a58bbb17ed27365e8835a8e9f15c45f7874f0e9602ec3c882b505e227325fecb7113852fee3b380b10fdd2fe618a835c97ef152c5fac4bb09e6133a5f9c4810e321e2c4e1829f13452dd62a585db16ea17b25f8c93113092dd62b8877d0e8e2fba3a7c4810ae22fbc3a7874b0de61e445ba8434855b0a4418482ac97df12ec27984de8a5f14bc4e34bed80aa075a5f5c05303ad1fce3f985950a6d19de32b867712b603fc2f482d681bb04d406e47bf892618421c3c1af056d03ee01380fa8683176c2b889c716ae1df41a087be805300a41c347f983a2025c0e947b38ff21eca26ec38b090213742e185c9136d2fa62e28ad508d12f9e120824502ed004e009801506e21d4c24a84470882112c06d4a7d8aba29f25f2c5dd0a8a17ba5f1c18b039d2c2e25e8b0a97c30a1c13a8a5501020ae606782b897bf171c2f74bdd819e03ea5edc22b044e137a5e8c16117a12f662c089ce97af0a240e84bd58b0213a25e9c27f13d52f460a9808097331754435423d86420d7c1ae8b9904792f3e24a86170c192f362c2860d027e183a5e5c5030ba5040e0818468979327940ca85cb09bd2f1e4cc85fe978b062c0e94bc38bba15242f74bc18e56123a5d2cba50f112efe2798b9e977b152c4e34bbb8e82271a4c1c9310e1e11cc4c18a2897732e943904bb78e4e122a491c191031a248a09ec13d01b52ed605d838908892ece553848e96f70b0c5bd4bb182962ebe23984a6975b173421b49618c0225842534bab8a8a05ec48f4ba98bfe25241554ba7818e0e2c5244ba58c8203a24a7c94f0bfd2e8e238895a9147168445183aa97432d6c1544b9f935a15c44a74b9d85e205041ad414d84c205341aa4b9b8d061c4a5ccc12f05692e260b0815314aa2e225cbc4cd172b170c2f6443b8c2210ec15a4b938a862e4a3cdc2530f36256c5c9c5dd0bdd2e462ba856d12b51dfe3bf85f0971f0d3c0b480ea8cf719ec1d544e39296138a515c41d08e628aa544c4f3151124de4e382ff126d2e3616085d297171c3c5144b6d85da0d3221ccb6d08712e26359835c92a711144a98440970f0f8c1c34953827a02a406d45e38b2a1fcc2f185fe8953254c254494585660adc17880bb128a180a5c2c63f0c9201725c1c41d08652e062f285fc8fe710243f94b7f8b92134a5bec38908712dee2e687ac96f315342cd494d829625325bbc70f14b9137626e874f0e961bcc3c8843316eb17145a74b7382c20a1c1b14b718e1e1c6a545c4351516039a5b7c90b13b12db6379874e912b0b24131889496d719843c14b6984ba15441a889330bdd2d9e11f8b66968728545a18a8696cf05d40fa49d1851627424f9c18b13e5196e26f84dd0326196c1c64b65825e036a5b1c6830d792d862e385fe963f151c58f4b5f83e605da5aec0c50182248a5adc293052a18aa5acc9550be92d5e4e38b5592a2166a5a9ca950aaa2d4649087850bdd2d3e24085fc969b17bc4a8859896730b0c59c49f588e617c43c1871113e92a562aa8a9496970ddc2888b49899a1724212467985ae028c297c2d505ae14bc07f86790e052d1e20f8471164a17c25a2c55104b228625a1c6f30d7d2c8640180b716412d063f680b70ed1261e06b8986965311cc59485ec8cf719ec3894b3f85860b244234b3d881205244ca4b3b883a28a259cc3090522290c4a48a14966f1bc43c14b358a960ddc2f78b338f062cc6388873f13f327e4266493588e624d2597c291061227944a48a3c965b0c1c1828638965724c42f84b298f061c44216472581621c92593c70f12d92c963c1871108492c8e2e8850f12721f72590c80301621d3249cc2cf0ba90a061408938963f12f454a4b1d858a174a58dc11d0252129a58cc28306c5204e05b8812897f0a5c25f865e962f0a64210865e962b08cc11581c6962704740744b11897a13324f4c29113d12b6614880c315b12c3e2c1860c961b02c405b83d096171bf425f862e944f289c2f64b0984aa2c1e0a58354960b0944180834c8d431a843294b03835e13a2580c04706fd27ee39e870f06fa060c4fd4aff8596176257ec22300c229541ad4755861217fa136c6b504d9156e2ad83c10ea92bee130814706a905160a280c301d52be61ad8a790d652bde09182d6802f1ffc05880b7002d2bd623a854f0bd92bce132808d0b412bc61f683f10949) (q (ReplayFast.packedGroup 6 0x7b43ce801505ca040448a855d02ee0a3c412856f035e23dc5e588fa8adf07b43ce82e3002a0b9408089150aba0a3c477882510b60a8c28788fa85472e3447d428f85c600542ae879d03da0b9408089150eae002c14782a314fa203c41088270a0e2e32256c507104d0a8e17881ed043205dc5f3824b036e1dec47f428f851e0b8c00a879d03da0b9408089150eae002c2ae876904c607b40bb8be7036e1dec57f88f11206300c47c428f8eae053e178804980161de42a582630a16164c08a896f03da1e740bb828f031630341728c0f01fa236402482bd01661f8c11b86d70d721a5c1a982ab01c2072a024c18b0106152c0b6847508e201241bb82bd04c6142c44f87bb01661f8c0238a070f422cc40e5811d017e1d9434b859b13f615ba024c08302da062c44f847308ea0af42a582630a16012439d87450e7e1adc34f876503962b142d082a308150126239847108ea0af42a582630a16108c024892503961a5434c86b70eca0aac2d0859b00620474205856f0e162234340814e8847142c0c1837d0959012601784230ed6168420587090e0e0a8c323862f16b61afc0248421017e1942211c02f0dbe1b041a9890d099a108c151840b0b421d843b286550c4e191402480e10555195614a888d0caa012408e86470cfe053a151c02f0e121c1c323862f16b6012405f82a2981f142c5c64c0d8ef2142c53e885d01661f2416485d8851f08640bb8239051d2aae19b8756940f011c0e58a0701d12a3634f81ca8ef329f400482e303da1e74008885704421de44788a7f171929f60f681af02ed28fe40d88d30a1e2362005c00b1201275e1f3811880170b8c4eb8a3f001623f251fc1ed0f3a0882513caab1531275e4eb81ed0f3a23cc5138829122a04041724a278a0e2bfa4ebc885022b003c08a49ab84e208624d0c0c709111e763ce875692df069451f4915801e290413e89a0920f23c447d854b120123fe410882510562efc411485591fe23f4429c5db134521161ca84ee8f3b07b40078061062e269c172813713562f9c19b47698ed21e7447684ff11dd1e7627c850b11ed1da6410882509e6208a256c54b09a911a648188e90c2e23ea18cc30905490b8e08383188477217403389070ba104560f682710f3a30aa06dc57112dd019e3d1884f00ce2f4406d82410476217206dc115108a019c0b2885502ba213c3d181530df22f440a084ad10c2179c42f885d047608fc058885101b62d0423981e910ae20b42aa82eb181a2ca41ce877f101e0ddc429847d039e28b4425423b80ce05743e480b118722d0208ac7a3109e019c5e8811505c607c46074115821a019e11d828306b6019c11d8283022a1e8c427831700c2046448a81070abe1574546406784760a0c3d1884f00ce12b41ad8a6b026e020408782410431019e11d811505061e8c42781190056019c03080b10ed229f4546835b17ce275c234423b84760a3441687a3109e217c256836310c218742ed885510ba1754513880f10a2215c2aa8b2906ee174442584f1185130ee23e82f11469303e0588b408eef11cc216423b8f46213c11d8845062e1ddc170423b909e1e8c2568861105a303c606885f10ba203c17588570aaa26143c1873f016602c45a088510f9230e40ba823b03a1303e1448c0d101d1abe2aa81810d5d303642e85d5144f0b3c05987c88eef0c5c08086f906b512b630c8c0f08f6054c37c447b86c60d7c1468996878f15541bb8b48846f1c3c4988a26822b30ec606882d022a11ac3d1884f016e02cc05888510f921da442f817510ba08dc43085db10ae15542f685d50f060b3c39f880f04762f5a11bc6190eee08dc1e383cf0a7614f4256847a846f07dc11b824106c130ee05b80b301621f243b4885d187317542e882cf101e215c27a8177034a2162606c117050602dc10c8283016602c43e4876910ba05d42ea85d1059e13c40e8880e94af041c170423b8a4214744258a0310b1025e01b836306be08ec04b8a5696d33054159817704820cd2536ca6d029d1e86131804705921e824ffca0513fd2b5e4dd89e48f3f14443cf4925924a072a559c71708511a3e0c58ab28017157c2ae800a8bc70fb42f1459f8066167a31fc2bf0d1d159e1768b68873b11cc2ed85f10efa1e2c5a78719083a120421987830e2210943c38735073a268c11a89c3024e0fcc01884a7094a023431c86e9071e0f4c31f87050ae210322b1c563078e159a371c3670dc51e6e133879a8b2f0fb42cb459f8b3e2b5a37fc2c30dfd15be1f9856e8f5b0b0c3d64b9189ee30325bdc3f31721248e019892286d70dac5bd4b5d80622d72537c3f114dd226e1f8889a986f0b2c52247798abe1de24bacc0b12e90b6e14b82da942f003c50b4bd38abe2f4a5a3c5df168d2bee1648afa958f0b245634173852e05ca446c29511192a1613e8a84940713dc50147a5806a1e925ecc51b17b12b0e0598ac28f63232c3d846d3807a1b4a1ccc03d07310e5e01e839685b717840ed82da95d3107c210863515d130d60ba81b495d31bac381838d15d130ce50a86c10b9d2e6e25d841d07160ddc2708b9b085130c634f81c6985f05a40734c2d8c6e1cbc2454c2b862e0b7a3f9c8b109ba237a2cbc5970fe530a61438bea809b1ef4029804d072e305c3b74c27862a0aca1d6c447075a110a612cc1f16e629523a5c74b0f22) (ReplayFast.packedGroup 6 0x11141c38c23815e0dc605a8370983f2cfc4d982cb0ba9303e25d84f9152911b623f846c981b1984363421f843e28225fcc1cf04de09f40404a97952e0e2c3ca86f31279053e0a788ee948723dc0eb421f8ffe2f8410f8b3e8ffb02cc401421f9486087c2408b8c843f175405987fd0ff620242ed8473043e0e72521ca43089a02cc40185d10a021fd256ac5c515aa111a2fcc5c30bf2137a5f0c0b30fdd1ffe05987fe97a302cc3fd4b9d816620225c6c0b30ff92e2611f8c3496af09243694b55815e1a8605a873683cb1a840f2493d89022e0a3d7c3ef127900c6018803514921eba59fc0b3100d2c9605780b50edd290e0598b2492871204521894313852c9605780b501e60adc0d7873695ef1d0426a467995ee19e257fc1ab16d1265e00889969317033c4c54929835624a257ec16702ae020257cc83f0abe15743d8449b89361832562c2fb04a60d32009c65500252abe47b8910955709f40e74a7d835e13b253ac081115629e2531cc0b11562062530cb550bdd28be1a68a2f03892956592875a94a729ec3b746d389de1b4c2744a418a3a16142754a078b1613ba492c12b0d9d032e09180ca8077249401d8c268a27144c477850d1165275e19582ba8a27144c28388b093a3112425b45198a32143c45844a5881a12924e6c585179d26ae2248a60934f298c3d84997835e255a4c8c5850a3616e2151c473054500f601c803d0889127e45586110c1e127c4bdc589010125de1cb8440847b08f44bd4975824e03aa254c58509d104f60a584a9069d045609e844080d301a408a407d80d201f2005c0690015025e034809692e301a44b8447b80d211ea4b7c06915f924a60348be0802701a4009492580d22732490c069184524560348c24922701a45c448ff80d22f4247bc06913a1232e0348af8918f01a455746b380d21aca00ac0690029230e0348a54918301a44bb48ab80d2294a43bc069134d213e0348996903301a44c847f380d229d23eac06912e91be603486f882b301a40ac431780d20c5a040c06901011ece03489128f432a140bb876e8f3b06ac28f839309d91dee49084cc85470a8c51441d58132027c0ea47798a16133a345c2c105e60d320c3c68d1531000e001868b030d0fd612e83f480d3230403489db11951c261c584328d03153c2fa467f82de0aa232ac0b70f65191e131834c8c8b248c15443d587aa256a2ddc5510bdd0fee05887b287eb15445ab43cb86ee152c21282a3937217b20d9c175036508861768b52843f0d2419e896080d3232c03488c707ea0fec10f85bb05461f5411082cf059a206414488768793033415b42e3832a0aaa10fc8cb118e0b8c40c851d0a42087c461431985220c62171c8cb05c619121e1c48113462e7425342a387920f2c1e182a28c8b13c42e9462783f61592171c3c907960f0c1714069919601a446084e78a1e17421fbc50f0ba501fe25d838b1252280a034c8cb118e01fc40c83f709ce09fc03485b103a101ee13f81d080d309fc1fa83fb0b7e148403d81cf004e0164059806889cf231c1fb881909ce09fc1fd83f50b7e15be27885d089cf206446383f7118216c4273884f0ba2175428682c71156263402a87d489cf23040d58217118512b612d895a87ef0f2c1e185648653274c49989c6843f24fc455407f80fe232c460821789ea174207cc295017e0aa203fc8c700fe0f2c1e188c30aca085c10f80f90b6214744658819058a0b2c194884e843f230c07c84f1043d0ca65fc8876843f174c46540f987f60fdc273407f80fe0f2c0fc81f702ea087c43b83c907960f0c07c88190442232c171c2cf0faa0a8e05987b28443175446540f997ae25ac29085b101f22c6210fc8c107920f2c1e1821f11861ecc11088ca84e31b1435c422189ea174c16680b30fa9087e1fb83fb09dd053e47687f311c504565b98317183d01f660a8327010101261768b6d12662612005c00b14fa04544b7804900fa204440782c1104d01f6024800b14fa0454138879d03da2cfc11080b30abe0b7c3f0814f0f9901260058a7d022a003c0f6879d04e201f416f832f043e0b8c024885b05462202024c1ed001625bc08a8a7d00fa0b7c171832905e212b40248882895b002c4b7811514fa01f41718a45065320444078b8d104d0b8e00781ed0f3a09c416f832f043e002c4b781b705c612b441042e3801e07b43ce800b12de09c416f832f043e06dc17880490add01f60058a7d022a25bc13881ed0f3a086411081770abe08e403e8aaa836f209453f88fa8017003c0f6879d04e206dc194821f00160bc43ab42738ba6209a06dc0db17e9087e139855f043d002e3ce81ed036e0ca448a877b0016003c3b481150432088412582e30a7e191432386270ca3174c47d46478c8e2bfc48146478bb62e7c57f88f88c8b21f443f8887177e22020dbc271001e07b43ce8757148225dc0db8915044204044eb42e3849609cc47f41b783da1e7410c81b702ed0a3e23e8a86836f08e40db427183da1e74110879d03da0b940808915051e09c408a881084e31e740f6800f043209c40f681770f3a0864125828f05c6002c43e8645108e220c1628a448c8b1dec0d78887180621fa2b7c50b022a21f2171c28f001e0b8c00a855d0f3a07b44d58880851f0b8c00a855d0f3a07b41728101122a0a3c412856f0c4f0b2c47d456f85c6)))) (q (q (ReplayFast.packedGroup 6 0x2ac409a89ed056a1cb405d89fd0cd21c3c11b84cb085904de17c8b9881d70bfc17885f706760b8416f80ab026a0acc0758175161a1fda09acb41026e20b2075c2f108e60acc15a823f02ea02ec09a87f306ca1cb44fe8083030605ec3348a990e1e222c317404f86060c0417f82f10296176c2ea875b0efe013c46488f10efa1e243c385fb05660ad43a386df0c821cd405d8b07095603ac047801d0386209c02583a5138108ae026833b0bee00dc5dc404d88e6006426082cd057e0b24071889f0f7623241a4885d104e2384241847f11e2013411584fb85da09ae174846c8457052c23985db0eb61df43c487830f0e1e2c36f87110e6a17fc1a8888b095608ac047826b0ca606144a4404d88fa1ef4178833d0bf60acc4f68a790eb6062c0d581a70efa23e43f987470976137c5ba804d09e2290c47d44c188e60cec2fb80370fc60b0416587c906921f142408ac2803317dc19d801887a7089c1158ba88783002c39643378bb61b5436b878b126217fc2f68569131d006601b83c1066e0bc417f82f906060c041a1833d07a60b3416488c9113e1eec480885d10d6209c2ed847301c61dfc3ad88e10bf61df43c1878714f20acc4f683270e8e1c4439a87f3031606ac529888b0956020c47c8019153218bc37484c109ca137c1d0838c87a71f4c3cc87e50fc61f243e58473073a0b2c3ad87d90f8a1e0c3c38a790e221cd415983270fe6174425581ab01061f7c31b84fb0a021c2c1e9433791ca2b8c0a582cd1192227c3dd89010bb611cc17689610ace1d6c24187890f0e1b7c39a8351049e096c19b4ae391ca00dc3f287e305da0b2c160839d0f8a1f24561c7d90ba2180e30187dc91cb2b0c0a582cd0592232444f87bb1202176c239896108fe120c56b88e510d52b5e4aa883e958700dc3f187c705960b043e287c90f862b0c0058ad383462da2472c2e90eb61df43c487870f161b7c39a85ff11ca0d42301c4f50a1a1f7c3ce87d0878300dc1e08ad30c050cde19b88f095a70bfc17885d510ba27b454f4a3781622b8a301ca370c062ee251bcbb915ae176c49a898985d226224aacbcb100d0f0601b83c1177228dc506814b04aa156c23982ed12aa1d6a51bc2f913131754236c807081b20fc5e5886a866f18dc38584730bb611b4255833712b610342a2894d86ee188e4c485ec866f154c19b8a36878300dc3118bb90782180e1eb855b8baa24021ebc5db05da24d21e0ca0d129a052c44d8ad30daa1b5c36c86dd0f161c3c49886990e6a180c2ea846d113e240447d85db08e617fc2f6888b095615a4295853f07fa0f5c2de85b907821c0c2ad824b09e21d745728b15038e15f40c7863495a72b4c5eec5d5100d2b4e5698bdd15ae0ba45cc4be18baa23ea5eec5d5107e2f2e005884895af2d5c480494d929a28362ea8826929b052c44d8c3704c6227c480894d0bb611cc36a86d712c228343c5893108fe2bd456b4bb98baa1f8a5cdcbb914912dfe61783528fe3305447b81ce86cb1fc405880b706c92ac63f4880d001602c45584a0d84ce102450683529233171c48c4b6d96b61eb200dc01b17092d5e16685d487a71e04206433787a60f5c19b489b8baa1eea252c63711361c2c2524ad78bfe2b5c30044ad978612b2595c04301d92b5e2418b7a94db2fa421345e58bca11fc3004a138aaa24da4dfc9a9100d262619b8782929305f431547578b9a28a219bc73f0e222dfc2124037806e25245f0413783da1d5c1728be7026e0cda4a4cb3f13521d4a4a1c0b30fd5243e05a88e781661cda472c4ab045609aa457c2c1167d1fd62e684268c070fcc1f88602857b0af4131854b065117e615e82ff0bf21fd2420c2bd179520be42082e9105d17e62fc88af0b8e2792457c57109fe26b42fc894b179121a62f38319129218022fcc6bb0f221af4341819509fe17e44d647f585fe15c430187970f261b04341890e8693176c1a4833d17fd0d262ed8a3512c21e3c1a48b2a8fab06544df477b832a0c6235ac2270456178e5b082a484d7023c03a85e30d6a09aa10fc183043d1d4e05987ec8e9f095402445eb8bd610923a6c5db15ea2dea389c25516d902360468a6c870f1c4c2e1877a843f0df4268414f8d6e1e2c56b404f8baa217201bca0917c2307c10f814f006e014402783870356206460a8b570101013e057821f183e053c02a83971402013c47488e50517085c471404f80aa0144027803705161d3447c8a130ede068c03e474d8e9a235449f88ac8e9b2064178874f0e9a068c4be807d0176250c434474f927e24ba145c04f0ea603c44be414f983e087c0a7828b0a3e262226ec8e911c6276c47343718e1e27da145c387072a251c27885d1167d053e0a7821f183e02bc60583710516137447388e914ce239226ecb8d0ffa13743a788d914ce235a3a7c74f11f624242e844dd91e2299c477428b8a420a2a1b8c0d1140225f41b844398a1a17420a7c14f11d2239449f88ae829f087c60f83971402302c21c814f171a1ff426e88ad0e9e22ca26ec4dd127e23ea21cc4390517075c47b828b019e1f545ee443989e210e42e888f8887313c46128b8d090202cc3fa80b5015e2e6c05d80cf087223dc5f14b9b856e25f40c58b9b0ee93096478893f11612a5e2908c24942722d446c8a9710d510e6509838b0871309620c83b6983f307c5f0438781a2) (ReplayFast.packedGroup 6 0x4d40ac80db04e504d61e0886681b7152c2b8815904c62efc2cd80db067e1d843b587470c8204d4544479982b21e642e988f08683228c4208829068223f2420c4d70ed20564467893f104a23ec420885a927f24fc1318272927f2efc17f85d910b9233e47888211082215a451c4d70ed2056445188b38ba62402451c26b1146300c53388f09147098c53388268f3315c44a2826302dd1d363fe87de8bf710744fb85fb0e19188617f85db02b20f4c36a86d70d6e1e2c4988a4d055617fc5f284750e990f4e17f85db13a60d3c1e9879882bf15540af8143126d17ee1c58719146618821b2c3770a1227e20c3c14306c905be27985710a96176c4e38bbb0bf62d343be826704a60fb43a3878b151217fc019816f05fe061a44ac8e50fb91e660a389168a5722f420e83ef07e60fc44db415f818e0bfc2ed804916ee0f4c12d877d0c721adc3468a1505560a4c0ce408b85fe176c0ac8ba70e421c6c38e86df12621e441a6834f138e1d6c51a85ff1802022c295815e8f27050c4ad46a38c5e18b435182d9045e2b7a218c6f70f2e0ea42188a348e9b08cc37d46f18d060f522f5c377083a0e2c1d486ef0e1e1cf42f543d5808e1b54376877d15f62af458283ab0eb62f941ea46a582862b9a348ca371011134e17f85db02b217bc49b83290efa1e0c0a1814704a21adc3c5873f0c6e194c5b685ff0ebe0df40c1857d0a62134a341c2910bb61adc361878b13d20b5c2ff8a3508be1bea1ffc2d502e206720cfc94f06a615d40a18147033e1d3423885ec878320041e0883a817b098c28586db0d0a168436b873d1592108c36c86990bb6253c2ba819f0bda11c457a856d02b2006425180bd0e061bd437e86930e0e1a0c56e840a833f142c13181590032128c3c487830f0a1b7c34f87110e7e1a141a98ac90b42050c0a383d7039600cc03a8691033e0ffc1b3c36706da1332341c50b0daa1b5c35b873d08462b2431780bf052a0a9a1ffc77d0f121adc36f869f06a62b940a1814716da194a05ec5db04c6142c4a785750ada056402383770d06228c0bd83ff080e1a942f684710dfa256c317814301791a963be87890f061e2c36f86f1146a0d4c1d48a6f02861e92341c9ff112917e62a582630bb617bc3c486df15f61e0c39f87110d3e0c0c18082ff0a162b2450c83d7039600cc51343d7805e1e041eb452d808e072a272c40b0b390fd62ed8af505fe274c562834f0be22e4c13381431745053e0ca82ff0bb6056400c84a307ea2c141a78afb028618dc375872f09fe053c3be89c70be211d44ad852b0a5a17fc3cb87930d821a0c1718bc909ca031c282838c829f1adc0a789a105c513fe238841f143d0fd62ed86d50dae1adc3c5814f12620b8c2ff85f1018e030c2bb847508e225621ebc045008e233a1a0c5f910bd09ae3cc87e0844312ec11041ed89fe0f5a0cdc2ed07e9061e0c3819a82b30564166834111f60afc42e82c9104e1ef40f6851d03561a920f6c1ed04d522be29088f71142069c0e848a18a4223dc5f580809137068c54f44fd834607421a3c9ed14a509ae0ac82cd068223ec45a82c9104e148415f885d0f7a201c42481a30d4907b60ac82cd11f223c41a088fb01be013c16488270fee20fc13f8159059a23c43fb826b02b20b3415f885d11e20b2441387f7107e176c27b85f70676258429f821b068e068c0f68b68868f05641668a9e8683056416684fd116a164c06f804f057e2174164882711e2241c1a088f903561e74548434189e60d1c19e834089fb056415f82cd10ba13f447c82c9104e037c02785db0bee23c440385090676212459a8aff0ea70bb456b44fd89fa164c0ac80df009e176c16688f1120e0d1c19e89608da72cfc3f1415982b21b4c45787528fef2ddc2aa87830e7e280a369c1590d431f2416087e28d1f09745bc46218e8e288c450415f88ea29ba0acc68f003217dc19d815f0fee226c350893f0ffa06ac60582b3182a1b4c1248159010201445578591079e128431089491162276c4594949889e294249fc6a111f206ac60582b3182a1b4c1248081116a147c3fc47f7967e0e6c00c87f70d420e543fe81ab0ade13b2497cb770aaa060457b46a181a21a844be8c228d43112c500415f8d1e252444d893f09ae0064497844f00aa02bc3cc8965073203444be815f0d4125962908964927f24fc59f868e9137226c34749618bde1e0c39f8a030ba223c24a4ca67167d0d1e279854b068d2396059880081bb0bb406e489b967e1fde16589b2868f176c1a08347173d1fce23a86f48e131074384479981662012347c7e3009a1f143cc87df0356302c60a87f30fc2147434747f393b61f723ccc7e3042e1f722f5c5eb14051a9660a868f91ee074233cc4710be117ee2b88bfc89830f3c53843d78302153406d43a588e2287a01bcb5711d1006600c85f7067623a401b8b570fb50d960a3865286931754474422b8d6e1e2c18c868f0bfd06fe164877d037e1adc0c6831883871b5435b86c30cf2163a0dfc29105d2176c164877d0f121adc361878b0dbe163c4f48ad9137a0b5c51a85ff15f6028c09bc53308be1a9205ec0bd16fd04d60df80ec803300642fb833b006e03ae2ad804f8fca0b34480404d85920b2c3f140198bb60064026822b009e24d41eb8988809f226c23985f706760bc417f804f05da04dc17080eb0156)) (q (ReplayFast.packedGroup 6 0x121c36a83d282bf1b4c06382ff11921eec176898502be1df435b87990d06136c15540cb82b2217417f8807104e1d3c065840c83871b4c06f81c3044f209c50b8a9e8387070c0ac84a30e9e2b5c43580cb85d20564470816f0bb6227c11382330daa1b5c36c878b12621a6451a85ff026a271c5f2848501961bec26384cb162908ce0ac88e102de176c46487bb113e02141cd86d315f62c1455e86370c72099c397875f046604d45f2833e84671df43c187190f161c4452483ff01820a5c317837d12d9089e0ac86d311c210742ed88c90f76227c042839b044e2bec5828abd0c6e287c23884750e062f942bb8bc6844f12ec27c841d0bb61b5436b86df0f1624c44fd8b17156628d409a8be5090a1b8a110c5db11921eec44f86d3026a0cfa0e1c15911c21b4c2ed808507360be4181830110d61d4c56b8255044226140c0877d0f121c6436f869f15f60d541338a490176038451741418bb624d41a7834d0286051c12786570c6e1cac0468489133503764d68c01122d02962fa808d8ab21524381408b8c821a7c54e80e8810b021400c88d8810b23c4251808d10d6029446c81bb12020ba417c85db116a23243dd889f0da605bc1bb8b4701ba217415f808b0252050c0a380850652274c2a985450daa256c3c58c01046502160b782e905f2176c0a082330efa261409a8be5122e18c4113872b09120212094c29105d20be42ed8937069e154c0e1408b857e0ba41bb8b4702de031c04580cb02be2af431040dd81ba10bc0ac8901116a1b4c1bb82e9168e05bc47d81bb05f223243dd8129157a0d3c1a681470496050447c81ab0a3a07420a0c16f0bb612ec27b87f7122e30044a58bda8253176c464889f0da61b5436b86d90f1624c43358a35026a2f94318872b1576122206ec159120222d4369837705d206ec17c88c90f76037c47080cb157a0d3c1a68147103205bc2ed84f70fee0e2c48b857b044e138a065cb270dad029645a8901011a21ac41386d3113e1eec46488f1014a217446c82e9057a144416482f906ee053c2698b470aa6151437840a585362364046886b05f223c448086d3059222d4023851105d2128c2ed88c90f76227c1bb8b4707aa1b0c3c580dd025210bc0528143028e176c51a85ff09121ca439586e90cae0e442bc83750c61029616482e9069e2e3c36b80cb126227ec16b813517ca029414b891e82531b4c16488b512020ba4464851106ee1eec44f8b4707aa1e2c02382f90bb6037c4708455083a28d42ff8a5508fa121c23584750252050425883fd07561bdc37786df0e7a24c458289c5067d04a617482f9069e2e3c36f843081bb0ddc5a380470a220b242ed8961180228d42a985450dea1c9c0c3834f171e1b7c21881290911023645a83a9011a21740dd84a3120223c456b82ff0da60afc2ed88c90f760bb45bb853301ba01243be8143028e093c3c580750cae28d42ff875d0e561a4c0af857d077e1222349c7f711b102361d488f1120222d404688d9064e05bc47d88410d2623e2420cc05035614743fc80d8811b22d41ca808d11b1206647c81ab15210236480808d0d2623e428e89468d271fdc56b43a9904e22d4478869311b10dd61ba855307522cdc2f747f18bb6088456b46938a2224041bb892f15ad1a0e06386b70e322eb450a453385da284a271c4e30bfd079612a826103c914c61a683290daa154c2a28682844313e411045018a0213d4458403581b61b4a019c035006613821ffc5ff0c0215f41df85330a6212244de841d181908ce14886b70d861e2c18c89bd0bfe08cc29983ff0afa1a4c3af47d588ee1ec23d7c55309991e6635b878b16c228523b4c449072d178e2a5836482df164c0b7411d823a04842e382a687ff0a442f383ff06310dee1bd842c83231e2c35b85750322178a091c78b0d6e049409189bb054d118e20f8462895b107457441ed849e12b2017c25903d9006e017801a894b2bc425244ad85da12b22f5c4f70bd5194660587f08c7f29cc46545f9861e21c2042c30910d1006e042801a88f70db4585407d981601f203fc4f700fd0fd627c87d48783003c5fc43538c3211ea133c0350f5d08fe0298a96836708fc0d9419f80a2073a06cc03901b202020b8cb5b054d05be04680db1201023604680db11f502360ac85d5011904de55d845915d502fe0a3826706a502360ac819f02de037404681bb0bee0cec44f87bb1192201c1e0886b05d217e442e82910c7e050c0a381370d6e1b0c05f831902e226f209bc6d50efa0fd205fc2910bb61adc361878b0b1e0b5c4de8a350bfe2adc05f81368bf32b4c42443c182b205bc06e8ad682df023406d82ff05f20bc40dd886b10ba283c47c8ad705da05bc478419f87821b4c0cf850711c90376176825d13c603721e0c6d3033e141c3ee419f82b2174c36940db82b2175205eca73103102360ac808d1052240452288fc811b05645f08159141a023406d8159148a098c2ed81590032128c44f87bb119223c4483850b078202f40cf43c191920be42fc875310d502364ce8159011a0d0653f85d2811b056400c84a311e2241c27d850b11921eec13185db128a271c50c85750f121b7c1a683550606023219fcafb17461d6a0cdcb9d0fc9036e1a080db09ae1da40ac88b281b7135c3b4815901b6194209ac4750aa617b206dc4d70ed215c40cd879905d2) (q (ReplayFast.packedGroup 6 0x10bc0a3814305c20b7c07e81d9006215642aa854901ca076c44b40e585f60d0c0a3877d0f121e0c38c86410e2204dc5434031913e051c0a1803103b62f0c2fa84750f76256a018c77d0f121adc38c86b10062084410686a5030e007c0728b5b0cfd02360cb814b028e050c3dd86a5030e1eec31b86570e5612343dd889f05c20b7c54f80fd03b205b4076808d03b6099c3c340ed81ca076c5e187f30be903963be8789111a1ac43178211003e083200dc2f100360b3403680a585be0acc0ba8a9e80db0b3415f885c804701b411a84e4803b01b411a859d0b360e8c205401b85ce175400e83550dae24c40ed8bc3014a008c2a8801a80d70b4417882df03b2227c108820d0e06007c035401b832e0d5436b86ab05e20b7c0ec8211041a007c168801b113e1c0c035c64f0da201ac02e401b86aa1b5c35582f10db219ac17d82fd0035029e4748a7711c1006e16f81d90422006c07640a588ea15645ac406b80da01ac18940a188d22694470402385ce00741aa86d712622f0c36a87190baa008c4c1842f1262076c178819701be028417e8a87018e122c52487270e560da437a84750465008e00e83550dae24c40ed86dd0e6a1754178819701be008c01f8473175e08cc0958bc0807f240c47480a108d22692011c01d06aa1b5c49881db0dba1cd40cb82fd004611cc5d782331781008e17e82fb032e1754173801d06aa1b5c4988bc303b61c3c35586d90daa0bc43dd822105c20b7c07e81d9111a2a7c0b6803f16b217c405285590b8a247c02d842b0046082a01fc2f105be2a7c0f8800f05c219ac194808301020404403401d8baa0bc40cb80df003a00fc21780a185c20b7c0568903153e05d44eb885c807f0074173822904b6097412585d505a2065c053803f014207b409582da81431e243c386410e6a2b044928bae807f0b4417880df0f7623a417082df0d9e046c093811101562a7c004800f03e207cc05c8081020e043c08680150826028401f80e50cd21c3c49885f10bea171429f8aa30855029e11482d105e211ac239847108ea1eec48182210d9e046c093830111d22f0c17080ab05be076407e824b03f6037c07386670cd21aac38780a70a7e081410382f908ca090c29e8009001e05b404080b914ae043c086801508260fac0508373007e10a43198421123d029e5e185ef0b8e1714053842906060084011821286070c0c48f430186021e2200ec2e70452096c12e85d5032e0bf419b81ed0f061c4452e87870e6a1e0c38887890c8200745608baf0c6e1cbc5d941ed83b607b42ac85f4814b0bc43dd801d044218dc0ed80a4803b1e1c17887bb044218dc170872f01fa1234133808d05e20b7c11087830e221e2400e837b0efa0bc417080fd111a1eec3298221060618aa00ec6b10c82007219bc2fd05ce08a412d825d0baa065c239847108ea07b43be87890e3219043588329150e2b0461643298f7618dc23a847108e60bc411082df011a00760ec80e701da006c109801d13b20c0e0b68a9e83db227c3dd81ec8603190407342f98aaa291c47186170c1d088644988a5111e088444e42e784a20b3456b42db93061ccc5d742bd83b62f944ad84750aa617d2133c5df08e2118a130c4ff07b6256a128c5d515ad05a6563816915f508ce49881db0e1e17c42fa8a4d15de17741ee86308443185c4d241e588ea1a020edc5df0cf1070e55c85db119906fe14b81db137906860d08176832f2d5c00c416f936211ec2688bab0999057e41782ed05cd056605987d6806b00d4065414f80aa1484059898d0fd5050629085be82530034002877081bb036c00c40cb97a21f5a042c2a5054e06640cb89d88093068c3b7401991b2006446c816f11f6021420a88f11202032c21784490386056442e88070252209c024883f15ae21ac5e980dd11f20e4c5ec89d50f61037614882e9104e05bc47d883f04fe021429086d3057e176c464889f0976037436a86d7066e1adc3618931162e11c423a8ad90a5d037614882e90da60afc2ed88c90f76274c1a78abd028e037448b8797044a1b2416a40498da60afc0b785db11921eec44f82ed0a662614024824f0286051c0c3877d0f121e0c31b878b0dbe1c443af85ff02820efc238841f0afa12ec3b6823316b504a6369885d057e05bc2ed88c90f76227c3a78ad710d60ba40df814f026a1d6c5f2853108e209441308793025105660e18085089210bc46c816f11f61054478815f11f212ec40381e5104e1484110886b02b220fc13f81d1034621220acc2e902b2176c46487bb113e1b4c4c28049049e1df43c487830d861e2c36f8711146a0d3c0a0818708e2107c22f876d05b60a64315823386fa26c2110c8270f7a26d445741e582b212ec25185db11921eec44f808507361d3c27c8ad710d60ba40f286d50dae1d1c39e8931162e087c09a875b17ca11c437e86e90c5e0e3450e41e585d213e40ac84bb0da62bec582834d157a07943be8be504410796042839b0f76232431b86eb071a1cbc17485db0d861d1c3c5865b09c228d42bb818f0912079422f82d88387021422488d902de23ec20a88f10f7a0bc417c82ff10d621740af88f90fe2209c53c88ae82bf0e4c4c3851b14fa0ec41db876f070200a2065c9010946070c0ac86d310ba0bfc47080c702de23243dd80cb0376057c56b886b05d20a442c78b430d6e) (ReplayFast.packedGroup 6 0x2a1c39086c10556062c00e88f90b0a28e4422401d8f76004c470801b100e065c251818f10d600e423e88f1113e232400e40398f7a185c587860d0c22162401c8876803b031c20e801b150e2d0c54587210e360a5414986c10e1e2ad41558199030d004e2ad8013003a1754025c01b120e23a40a58473069e24cc2fa401d80261254025811b13560072025c49500261eec464889f11e2241c47d80bf009623e44d588b506ee142426685c30d3626e42f1404b80261eec464889f11f602fc48388f1092a128c50188b5089211042218389017613cc25d87bb1192227c05f84cd06fa0de450180c30286051c02586d50dae1b6c3a389310d0a05342cf84e08097227c46487bb00360d343238253029a012c5d240c3803630bc1a740bf80361d1439f86df0f0605e2009c5d5022217540098617179e162424a8b0f0f7a127c046c80700731ef43d9808d0faa24b2009c0390692156c24a8013018626ac00e87bb1192227c478890710ba23ec45a801b06ee142409e86d7069e2b1405f814316660af209ec70f0e7a0d92061c0130236004c24a801b0f76232444f88f1120e217447c88fb09e612ec0618449088602ec09e834f069a2b140a18187029a1df43c186b70e7e05c41be84cc827b1b5436b86b712620a9c2e3869a818723e44788397116a111c50189610176246439d403d903e23a427388e2802700e4009803d11d5004e4e68012807300e42ad403d869200e62ea80c310b9004e30b8bcf134a16240098449027a00f43d989bf0fd9004e2c484950c2e10bc1cb8447007204ec040801317b907562c2851d11ee07542df406591560192105c20b088d083611282d484171da422142078bc217c43c187110efa1b0c27f8a1f0f02173416b81250ced08161f487b082e711f45a1413d8c2e105424a89d0818705cc00d80c307da0fc409e41f393ca2d8c45341ed86560aca0c7c5e1083a031c14882a7168630cc35c83f106da063a0f2c4bb1865076e12e8551069a1b5436b86b712622f7c50a41c582960d3c4c186d681db178400d85ef0efa1e243c186c30dbe1c441a7834d157a051c12781870ce603b416c83a501fd028612580a104aa16f43d8855d107d06d61a68713049602844d3883e8223006c474814b069e044436b418f8d8a1c3c16b82d508be049429a848b0cc61c9a0c4c521123505e61a7834d028605320b9c01b029624d41a785c7124d05a600d86d50efa0d3455e814c8187006c0cb814b08e624d41a785c70bbe1b5436b86dd0d6e08cc39a82a70e562ec4061848e80271ecc4968477011a160c009414d83ca076c3cd4137907e097423441119202260c474401b81be006c0278110824f05e40c7817280bf017c10e411b92121762088c01b0ab5022e1f8808a81cb27dc5b8870881a713e4607818118621d12050c24b04aa16f42af883e80d701ac47c408d8f6611e4496408b87de2e0c45e40658c2e1844307849912f5006e5ab801b032e240a01fc0df151d006e00d886b05e60bdc17a82f1100e21743de88c90f76227c43585e105d20cec06f803f11d2052c239877f0be211f43be87890f06184430a87190dbe19043888625111616b42d585a50b5e16142c4808b104e0b240a68b2b011a18e441f862f02da088c0da806500c20aec3b780d30101022e47c808b056a238422983990176107421b842507160dcc1d888b4811b0b24584408b8f7a0d1c6108a74807f2174464886b0bc20ba40cb80df0946028401f822701ca023416482630bde1e243c1871114320f5c04540e591921eec44f854f0a8605a427f895a807f128c23488fb0c22183c3df8499007d02862518197085e269403180a10c2e098c48385ef12a20392083ca0f11f213cc47840ed8bc2077c13040e5885e029c2b4859b00c6023628588f080d706bc54f4063904e02dc1a3403f8f7a16242c187b301021ec423c80630f81006e00d8b57119100c6233895e8047002c00fc0b70e49006e00d833d05da094200ec5130bb1006e00e801b0686175200ecad700360d0c1a2814b028e050c0cb801d0062007c011855511e1008e44f82d10f761b3c1168231083a008c0ed8bc30bea11d437a86fd00d61c9c37286a90d5a122c38c86990e2210d421980e112da072c0e284c9073e05fc1bf4023883a1e243c186410d621c44108820d030205fc0bc802308ea0f7c212402380ba1934372862f018225b458080e8803f0b443dd86cf045a08d4178889f11d2240c0508551003e076c5e181e50dea1c0c383864f01ca1aac3b1859b0a2e008a00fc7850d0a1e243588211003e166c2ce851707b2102c072864f0e15007e05088e8803b006c1a2814b028e050c16882f1032e037c018803f0aa2023420e87bb0d9e00740ed8bc303ca227c11682350e0618a4318864f0e0a1cac072848b0d521aac38c8763086616742cd83a10045007611682350aa21e243c187850d621c443428211041a167400f83d900ba192c383801d12d9023606f82f1007e154416887bb113e1b3c170822d01fa02340ed8bc303ca17bc37a86290b8a1c1c32480e50d5a1aac3888763003a10a2072c211041a007c02e408d845a08d42a8877d0f121e0c3c287870d621c4439f8685042208342ce801f07b2017432686490c961a243708707091a008c13383650c5206242ee84c30a6d00c6178801b068a0d0c17d808d018e))))) (q (q (q (ReplayFast.packedGroup 6 0xe212dcbd5007109565e6803884a72c0c01c4251954200e2127ca65007106c60d88038835306a401c41a5834a00e20d7c1af0071090e1c98038847f161c01c42358b1a00e2119c58b007108c62c08038835706ac01c422f8a3a00e2116c51f007108a626b8524844f146c01c41b989ae06e2112c4ef007108862758038843b13a401c421589da00e2109c4d7121108462c28038841b135c1cc420b89ae148a0fcc4d7072d04a64888038801f0ddc23983cb070e1092006c47115d90016002800d001e1cdc059800f0252067c0fc4207808e2a020fccc0b0f4504e600a81f8815702ac09c41b58bc206d20fbc31505bd07d620481e384ca168200dc7870e86006a07bcafd01ee25ca0ccc1db02c223fc18b819883b70d7c1b1828d062d07562ef846f0bd9074e2a887a883230c3c0c841c58bce25720dac2eb0b7500e647c803910b21d340cfc2c70ba9066613c835c83270b1c2e94109858a175206cc36306be0c7c4b8403991da23e43fe87df0072208c025c2cf07ed00e60c989ed164100c615a80d914f225c41ad816b13da29ec4ee82df0982042401881f5078a012c01c822283271ee40c9831f0332208c4b888f91642068c2b781d0833323e427388ec8327064c43f41878e7e061a0cbc1a3033e298a0c9c8030166235400987de83130b5c4a085ee830f152c28484cc82f302cc0dd808d0ba905260a480450956023c0e6417180aa147c0e941698a1a220a09cc4670271057e1b1835d02ce0c5a0a6cbf110a503be07780a916c9052e2ab821507be13520a3c2650395050e2f38754824b12ec0ca8124827b0a4456c8644826f141429641258b9e1b04154411b890210745438b8b0e35044636582ee820f2dac2f94103930217b2076c5dd0a8a17b2072c4190b7d03860fb817681af0c3416b81250c0103162aa894c81870c2c16a822f0bfd030628e84a8817f0f141e78564814f068c1e040a590fa221441888630aaa2472050c15f110a20c41758862811b023440882cf0f99023616682cb0f89019608f8974809f175400e40238356290200ec8d90027008c0098197003a21bc1748904803b008c0cb880b032e008c48281970046004c176801c8047004c06f8023059a01b4032886b05d2013a032c32b0149018e11180610101017e24e8102807322842b040238baa004c27d8900803717b42e187788027065c009801b059a240a00dc5d50035007601188428037065c481801380360cec00982c9059a01b4605890111e2209c00e890711f600e44748625029611cc2fa877d0f121e1c3a386df0e6a0d445d889950806092c23e8595116a18444558053039e062c0d58bef11f100e600982cd01be0b2401c842f044e01b201cc4a300260b3400e88fb1202241c03682c9104e302446487bb11e2302c00d819711c229d424a80830072017c195886b0bc21a6c03187830f0a22d439f868508921e74029844311f20abc25d84f31556133441f813706f2159c34785a10816050c2b98a1080bf238447d8c09014e283c1a38569020e0e0c549853d05be21ac2f08a610496017c09b4039892a004c03682c9059a209c6048c0b14ea007447d890111e22694306832b10d6178434d87850d0a00e447c89ab116a018e2848b34807315a447d882709ae13cc1c1820b0d1e14f406b82af0f4220fa00ec013059a01b416480df044e004c166801d059201b44138c091816037c53a884100ee00e440380630c122284025403f8aaa2e4201cc013059a01b416488271812302c53a80831202007447484730296227c46487bb003600e4195886b0bc21dfc2f887890f061e1c36f87110e6a0d44445803f0955012e22b8976807f17842f887830e221df43618427040e17341064039802601b416482cd104e30246058a7512020074474847311e20ad4308843b087e11f411f8bb1116a1ccc1bb8a4c803b01b416482cd104e30244788c0b0c2e019403b801d007223e40d581d4807300e42fd88b4807301dc450401d904e302c03286171812238424a803e80271754480801d00960074009801b01be1eec464889f11f623c448380bf011a00e4050832b10d6178434d87890dbe191c11340a191e2283c41386470a161b5c49885ef13c217840c0846c811b0074483801311c2107444f87bb119223ec05f88f101be23e425d84f317ea13341be8039011a21ac56b8c0f044d023600d85e102d21a6c142878905320a5c36f80ed0c8e000a01cc01311c2201c251801b032e21740ed818f0819007600e801b038a23a200ec6170072161430684930f7a007442e8065083623c400988e1011a13c428e851b104e0e5445a80a109de27dc023818b151a1c5a046c01d10ba00e42c28b03153d00e63de801d10ba019403c8617007200fe587808c8073004c3de801d10ba019403b80390c1600fc15a40398026238447888f908fa039445a84930f7a007442e80650836020c44f88c90f76185c00d860f065621ac0c48827014200e44e187210dbe06d201cc4f9003600e41a580e101821c5c34f8ae50185030606280c109f2178420e8a5d12da0f6c238837d01861a5434b86c30dc612fc3168b5d03c60b62061cae10396064c5ae4039818a030427c85e10976107436a86d70d861d1c387873d097e27ec52e8c0f16ba11c40c986a309bd007600988e10946006c0cb818f018e201c435803908fa) (ReplayFast.packedGroup 6 0x542037c06f023d05be037816e86ab01bc48f408580de02121a8c06f08f50cde03784ac84d301bc134431780de248a17cc06f06d50bce0378b8485d301bc5b742af80de196a14cc06f16590546037815084ff01bc3d6427d80de2b2a137c06f12b5097603786f484ab01bc381425180de194a03ac06f00e9093e03786fc847701bc31c41ef80de22420abc06f0f6d04e603789d882172afc20e83db14dd018e0ab830a8017002c19b835b063e0bf4030821903de15841e283e700c5029e18b805f86be0d8c18f8302809b02cc026805f102221f4441808d07ed018e085811880bf013405880b70ece21f444189db110625a4440805f045e06940e8405f8ba213d443e404d816601cc00987e500be14fc0598013016e02c43b8800b0f96018c3e287e3009a1752031c5e105d2004c01a87e70fc617bc3c187110e7e018c045c9a90f91018e3f181a313da285c60a82f90c061f740538c1900a61f4202fc0b3002602dc058877100161f2c01a87e700be092c3f282e90bc2018c137827f0fc21f8c3ee869b0f121b7c13e87c9066627b2031c01301661f8c59187c480bf02cc00980b701621dc400580350fce086c11189eb03d207bc08b813900be018a039c7c7002620c2038c23b0fd901be037807100e60ee41dd83bd1192022c1ee84f5112d070e19582fd034e0aca0c4c39302d6005a06dc1a313da305417e833f00a6073a045c8c9117e022c4ed88c4811722fc46488bb07de0fb40c488a90a1a0ddc1d386ed0f16022c0e188d081170fb446488bf031222a428688bb06ee0fbc1d386ed0e32022c127829906f6084406d408b811622ea06dc0db06fe126c58783548313093c06d88bb119a0fc41f9840f07160d4439887190f16022c2fe825d03122342127c8bf119222ec4668251055e0f6445483dd0a1e205c12788d10bb6070c295879507621cd41a8424f81b6093c12a830c855f22fc11388a908722322128c37305320944113802d07090a6646688bb08e60d44541873284a30dcc45f80db119222ec1f883ef05e60dbc014829907be16fc12582af07320e7c3e988bd00262e0c43a872105120a0c34f8817106e143c0c082cf04a10abe06d88bb07e20fbc1db8243117a10745c1871b0e3a1c3c3c88425038611ac46883bf07520e0417d82af06a90f7e45d88cd042214e41ef429981b622ec46685b9053208c41efc8d106aa176c29583a504860e7c22042f3917e036c46488bb119a0f8c1f285b90b82084411f88d10bb614ac21c88a9073e0ea417983be87bb174446443b184860e7c1d840db91920ef41dd83b900e601c403783df01b60f721efc3d91152232446688bb06a2175439887190f16022c0e188d107be21d45ab82c10fa621344f780d1089a182422143df919222ec46683510e621e2c0e188d1077a0eec1dc807300e201bc30c83dd918a276c44b40db919222ec1b6836911a2036c43a43d991920ef41dd83b900e601c40378439112d0626108849b06a904f604082f5047e16fa08fc2c30279006e2a5801a81af17840c440c38bce030a052c5e701ad028605080a4823b047c08e42078a0a081a1ebc4a30c3d0f56251845087a7128c22b4017896e005a1e8c4b1002d0f3e25a8016879b12cc00b43bf895e005a1d4c4b9002d05ae0b5801682ab055400b415b82b6005a1d2c491002d0e8e23b80168743112c00b439f8892005a1ccc44f002d0e5e20d80168727105c00b438b882a005a1c3c497002d0e0e24c80168703124c00b437f892a005a1bdc411002d0dd623c801686db185c00b416382c6005a1b4c61d002d0d9630d801682cb059400b4355802a0fec32a83d086a7090c10a435188e62bc2115c309045509f6174868a82cf18640b3426f84fa09bc04040f58686069c07a897282530824094428b84f60d72066c0cd133d00f60288a62806f14845f640178ffe1f6c00b803710f5005e01e828b09ba0cf400b428b851623a21a7c50315b50cf60d2822f17ad03060d280c085ef002400880b882cf0cf41ae816705ed008e01182bb00aa0e521a6c1ab13920bf4168434b85861dea18ec1811065055e18e815705e90d2617682e0863b0c2c1ae831d06850826168805105f9080e10482030b350ae61ab82b9067d08e620387a483e306bc1298a590565026e1af8239025e026c04041a183e2068206cc1fb0ac5001600280d881ef001407b4199800a06620edc00503b500c6002803082bf00140af4063800a018a1a3c00511410d1600288ae857f001415f4343800a2bf215dc005057508f6002823c80d30014034433f800a25c219ec00506a50cde002896e865700144904329800a245218bc00512250c4e00288fe861b001447b430b800a231a181c0050d650c0600283cc85fb001446142fb800a230217cc00511550bde002884e85eb001437c42f3800a0fe2176c005062d0206002808082e30b142eb4067908e1fb4033885a8243120c09084a6822b1dc4009877482070454222400f88e614241bb854b001e17142e48102800b00143de403189ae00c201cc17100710306060803885cf12a401c4023804600e2115c22b00710b6e60d803885b3301401c42d1941e00e215fc92900710af64cb803885772abc01c42af94d200e214cc99100710a5e503803884f329f401c426789ae2e22132c9af0071098e4e7803884c3289401c425d97b2)) (q (ReplayFast.packedGroup 6 0x301c06d409b81360d72073c12f010103860ad82f481b720fc41d87eb016e1c7c4f680cd89ce203204fc83f0ba2143441d4055835608b402a408f811e09a204cc1af044e0d4a04bc22d043d01ce03f80df00e620e203fc9430f8d00861758bbd0efa1e243c186b10e7e0082024c04905ae1174230810680931b1c36186610efa116c2f9403f8626201a004c8271136002201bcc1d036900260048a9e801711f400b400980fe209c04b8049006e00240e7890103a2036c613805910d60254048800b107e0bac45a890105ee2dcc478820b06d200fc46c400b8022039c5b982230b62002a04bc82700fe0cfc44d8c1480ff00dc00e4049806e012400ec7e3003a220a024c82700f2012445a4079835608b41598055863e0bf419f8a3a809323c401b88d9104e012402a883f02be21ac1688321120601e4175890080f301fc39f807880ff0ddc284854d13f21c4403cc783177a240202ac1ab00aa0bf415940558b2606ac03c8a85056e0acc190805514161dbc5558675012a02642c88225087e10f403f80970ac20f5c1f383d080ff0a04403405583562a42028c1ab03a1012641388fb007308bc0d58c15061a074201bc827007223ec01b81ab045e012201bc827007223ec02888b5006e220c00c890313160d12028c827007223ec06888f1006e220c00c890300aa069c4c5830d0102014407a88d880ab209c01b88830032240c01c88fb14c601443284049806e220c00c89030e2a298a01ec52100a900e601e8827006e220c00c890301a210bc07b8c09009201fc0d5803907920e54070876e80ff23c4068842f041a20fc01b888311b2107400c890314c601442a684bb09e601fc592897d032e027c07983b306e625e2024c0371106006448180cd009207b2070c29701c101fe45a859311e2082c2a68bc500fd03de0048b24807b209c592803711060064481803d03462aac53140f597c6304a078c3db08b209745db405580aa0e641b740d1815e2e34068897d121d033e1ce88f2806f00dc002819d01e900de07b81a3164a00dc06780f1067e15bc0eb403781ee069c1a1803701f6068c12d40f78572073c02882fd01e20ac205ec36911f500de07b8209006e0da41cc80bd06b60bf4028820b03ad02f61438357017900de01b823d050e070c1ea423d847a03dc14481c905fa01440e781d7034616dc527802b04b702bc4734037806e08f41438a6307ad08f607b835b06420f5a104c1ab057e08240e7421f834a0d4a0efc3cf079a0e2c22a418d823e0f3a05ac38b0b7101a605a830905fe0bc424085f7070a10740cf85d5053e06344e1871b17161f94442886d10120574034417982f21fba0e4c28906b5067613a834280d301a41ad828907ad064e0c582a116fa088205ac3850ba202d427a81930bb623ca0c9c41d016a175424089a30f1e1e5437989c3127a0a7426c865e831b0b1c162899c816b02d40c685db116e10e4479418d870a17541638bf30e1a2974239819a816b0e1420e85d50582064c05a887d031a22120c9c41d058a2084414818d8bb611cc5f9870d0efa10940c685d0816b0e1420e85d5058e174405a87dd0fca176c2398bf30e1a1df4212818d898e17b205ac22d070a17dc01b80b50e3a1e44429885513b623ca05ac5f7127a0e2410a8261034a02bc05a8300806f0a2401b41838512060c1b4835c83070da411e40e785ee068c4be80f1019e0f02044c0e7011203a20b3c2c30302303c502820682bf06ac613414b8c5e0d440bd8293031a19620a3c0ed159217b42e184cd043e0de41aa412983060722064c045028d007e50487e7003e004c46e401f81922824443880b11ba240c194803b120a23d443785e1003e02c450b80db13da068c0e188b906ae0d640e783770a1a02443388b2916620da43c1800b0296210a064ca090fce21840cf890281830da458c40a78356305415d40a5845e06ac12d408782c60202031c2ed05bd013e04388d90182018c43c82cb17a2013c3eb40a38096206a031c8d90baa234c06088d9010e0b643eb80a310360b1403188508147029c41c88d3010e236406088db05b21f5c0dd822f051204a40af885110ca028c0b388dc8147178417582910aaa164c184898501ae1df435b86c30f16030c0df82d5038a050c05281df0ad215f42df87590cca1a340ce82ad0146032421c848103250b6616382cf10a2206c1a6843911590b2e16582cd0582206c3eb803510a22374011c98b05b20344011438197a21f5c5ab88d885e70bf41ae424187a6254a0a5c2eb12390306469821711b1021e06088d880431e2c36182eb0bb615340c082590a162d145a986af029613542e58087156e008405282f2847b0bf40b5800480f706ac117807a83270e2c45640c18182235a098c2230436024c098415987022142098c131048103064ed88d2814f236446980c111ae141c0ac88790ff6029c42880b303261f5a0acc0c111a6056400e80ca82b3276c46b40c191b20e9c42888d3076e237411e88790ff605641fb881b1026259c06043b78ff6029c43c83b196ae00d21d3c8d9070b1fec0598381833e1f5a1bdc15b02d602020acc2cd02b10dbe1c583b686d706540238207026e1e9c0bf824d04ae04e2120c24101010c2e27388f4827b059418540298716089c1cf8243023e0ec41d483b707c200a208fc36902d6056c09e40898112) (q (ReplayFast.packedGroup 6 0x62067c36d003d02ce1bf801e80770cec01188d30166075a018c0dd0fba04f42fb88d30f6a033c2ea88df059e20840e180ff10ce00ec018815e81ff020c23985db0be21e0c388888b0f0e1cd43be878b02421b0c011816103920bc42f287f50187030c07f82d6823f070408f42a188e6178417588b505060f1a14fc317038d09161488660844308fc122822080530da4014429d80d6309a14bc47312010a4e02387e282a7054c011428f873e0e9400b413d86d204f2145c2eb10d50a0e45a851111e10a061e7827b8746008a13ac1e90382279c08f40eb81d62212138c5c10b7a08a411f41b18356255a073c2b3056a06c407340dd90fa0374469426d89ea140c410426b897a151c2674087810e008a12dc88302f305e4408423d8032220a0fec1fd102102de05b8022816302c401141fd8026206a095c1fd0906165a03fc12b00fd08ee321877c83b70bf41ad416582ca008a00fc01f120504f609e802282b702cc011c0230ff501461b481db013d008e0ad80510fde004c3e1823d100a09ac3f4880701ba202c011825a80a3201411e826b0fd20cf40288b550f850146028823b0fd9014613587e9100a0a2411e822f00a109ae40384e7100109a6498873d152a15545ca42618bd21e3212dc9a90fd9095e17782518d9a095211ec807042e200211dc19f100d019602382c314620192088c11104f905be39e870f13f628c40b7422b87520f3c1d28454803f007c185882a81ff03fc339825083b70bb40b581da819f033c47a42238fa2004c456411580aa209200ac0150229086e27a850700e602b210cc84710a2004c3e4419786fa065a08ac3fb0caa0452104c377008e1a5c34e870f0e7a08244fd866f13622b24588847514620d520ebc23d10f901ee1bb81d680e701ec0394131826201ca02fc05f00e507ee1458072817f07ec05f40a183f6028210ac1fb16cd081e58c8072840b18fc0394201860601ca0ffc1fb08c907ae4bf807283d325ac039406180c201ca0e0c27b00e5064e111807282ff15740394137815a23ea09ac70f0eed02b6056826a8173011456840ad80aa2094167834080cb0654023820706d604dc3d3817f05c6095c126862f00ca08ea018c315180e02e44c9832713ba00ac01880ac80ab201405987e1026a23ec47780b30fc2085c2ea82c710b6174416880550a25053610d8072826b220400988d6825b1d2c544412383d601ca08fc21900e5013602687ee823b0bac2f08291032a279435c86bd0d8a24c431d82d50be608040ff81c681830304039407580ea09b207ec25916f100d601a87cc8137026c15a40d5844e098a057c9310e1e0de4525813480af1e2c35b848306222c6c091811d0259001e0e085d5000d00fe178835c800f0534478850b11f6096c4818019110603f403982830a2222d40e084f1032a062c14d81bb15ae064c05787e3000e23841218221047e00fc1b0833901aa304201fc019007e220a003c007120621ac2f383090522006444182830536037c50a86bb0f2207a411085690c0a11f4240838b023e0d841e78a6b170e015c1da41e98712066446c419384b6065427881c111e2142c47d8511116a03f40a68ad700e6062c481886b06120a4400c888303261dbc0bb835303d2238410a88d9071206643f183431631066620e80c70f5628520c9c0b7100d053607e807312aa096c48188f10a1623ec28888b509e20064441886b06d206540c5880706a6238459c80b30fc503f64788511116a142c47d825b038213c40ca818b032603f459f87e304d2240c00c888312020da408d88d881fb201c480890301660d4c47081fb11e2006444187e3018e03f40cc886b06120bac2c7814d0d7e05940ef86f3051e23620ccc34905ca0a3420c81610b82046405f853b040903f600c888301fa08ac0cc886a8457176c148830905d6163c13882d6832723c428888b50a1623ec12d81c109e20654403890112060064441846b11e2062c2ed855504560c24435826106d217b43be87190f16064c134c35311c1064e2408b4f0ad2064a115c8f10aaa11ac1348261045621aa134c5db0032220c1b485ed0efa1e2c42985ff11c215a4121822084c300640cc8882845723c4175825f0efa176c115423184621ec212fc5db0aaa17ca12dc19509e2062c478850b05ce23ea11ec0130fb908e61c983d0843f11cc2f6420b862209f418b8ba0830f0ddc2ed854b079617b42e481870f05082628883770e1e1cf44fd8208811f011c28883770cf60eac377870f0e7a27ec0474209811e10920f6c28300e5075e02385090f9e08e41d541a38f221e0c1848a350bda11f423583cc828f11cc387873d1262222c0ea8146818b176c23981810189067612a816d0c69056e0ad8806832f12ec1bb8379066d056e4ed8800806f0c2401b412f88fe2e02043c155010d041e12f89ca81f7002442e40f78bce08aa06dc62b01b503d62878b1c81e703b42f6855304a903862ee85df049d023e2e484210f5e05ba03fc59b011e1662039c07300fd036e13e827e80e701cc416819f107d033617a8360813f0da41af80e106b901ce06d809f00e60bf40b087ea813f01cc06d831f107e03d4079807301b60c8441f83d710760334039831f068a027c41a40f580e620fc07a8369107a276c41d40f580e6036c18f883f01e70d8c00282f5101a20f428a85d081b7) (ReplayFast.packedGroup 6 0x2ce1618005120215540c087bb113e007c16b88b50386011c1bb816703ae13540e6874304960964343836111f60eac17882b704220ff4435828b019a063c05988e08063007c16b803100e62172045c0b305ae0e7c0c4820d05d900c6369801f05ae013c018886b0522022c05982ed003e0b5c16082010635022e413801f11c2059416b808b05e20d8410082d905d9022e16181c9142900c615b8030802f142c47080df116a1154023837706e21c6c3778a87075611f400b401f803e056c002815f03ee072c21c82230116276c02a80cf0716085c0d58211182a05020b1c4390445055610d85d08117004c045401f83ee007c067825700a9007e12381f704ae22040aa80b3003e047404381db01020e5c0b141db857229e20aac15b04ae220412381f7047e14841c581db068a055416c81de84af220c124c9db0009091e0ad80d1048d076e0ed827b0616034c44482af0b71091e2ea8882847f220c00281a7887221ca08ec1a70239084e15585cb000e2a520e3c181038e1a5434b86b70e7a243454a401787fa005a103c2b90101007e157801e83ef056c0fb81fd0f8907de0ad8b230039076e026815e836f24c40db85f48397004c3f141b792621cf45cb85ed01da0de42ef85e104ad046616a811881cb0824072809a835f040419f417182ca0b5c15b835e82bb0e7c17b4111856e0b9a002c00511e503660ae835f06c60b0417a4005800a2252066c3cf002a16f203cc317007a072a03ac8991452055c08882f8807b06dc03a403b820205940664031807a0364100808102c20d82002c8f1007621f4002803106d205c442b85d50ba20b3c109851300f22082018c17110ae001406f88f1007621f40d7830300621cb40ed82eb10ce309c0ba81f683b707b41038193022601840ed42078b4a16c42e884fd04da094a0d7c17110ae00ec43e82b50566001410488ef11e21cb453381ae83070d240808080800b23c40cf88f1000a24e44104005830600ec43e885705fa0584002418391e200ec43e835d06be1754167882102a60cfa02fc05f02a6058410082f282ff0584040417191e2037c190412382ca0d7a08ec2bb0565036616580d8807b0b5401e40d982020b8204dc20d0135034e00a80d8813f144c07f88f10a1222d204dc21104120b9a039c2b5013500f609182de802b00f42ea801480a30b8c16c82f4803f02cc00f4015803a027c4808369007a00540b880510306209c478813d10ba065413d8af901a605945664051802a060c0b8813d00a209b441384f911e1014601e8015030609cc178836900a207b418d405180a200540c18171067600f40ad807308d6164c0bf8067023a0d3c3e5407380e624020bfc32710b9027e1b4809e82e30da40b8809f813e16cc18d417186d200541c582270b7e00a40bf831e813f08ec1b4804f0676005401e846b0b26014410385bf03da0a3409e8067013e083411f8901105223cc0b888b6847f176c2ea882711e222d414581c3078d081e1b485b5063500561f385390c4e005200ec15b003901ce4b388f2802b16a429c85a307ce056c10381d1048e01cc00a420782b6169401e820700e6013c2ea87e30026220a103c249047e0ac4103809f0479081e13685d2807b00f4103815b01a208ee1b482890635083616082bf0101060e290838b06d2258a068c06d0d421f32039c37b018100f610383e7007a01ca00ac27b002900f610381bb001200f406882170fba0b3443e40d18306081a00ac015111100f610383e7007a01ce03980a50c4d00f606881bb001210bc106803d0a021742103c15b0589023611d820701190b1612f87e30476023409e807084bf097c0fe88270476081a12fc2c9059e0b0c441813d10b9081e167813d101d05fe09e805106d2013c29f846b0b260cec033816506c6081c144815b02fe08ec48088e10516176c52d423b858a0b1c3e2417f87ce09ec11d817f064908ee235859300ce175448088f110d6238414587e304be0c24148823a864f2404435811d104d0c962ea87b08647227c3dd88f1116a209c04787e28643067c3ee431f8422082417a82c105cd0c6e0b2836285170a2c48040e5844e039218ac061004509960258882817711f405d8264816b089c05a407f8ae21df43c287470f161a144858aa900fe26b2189c047162627c2186c30f062219040444281816e2fea0b1c163079e0c2c444416382c60a020a0c30d0281046615882e680fb272403e40238232008a0aac1550045058e0b1802286170dd4011406180c2008a08bc1170045043608680228227044c011416182c2008a0aec15d0045043e0878022820304040114105820a008a181c5f707ad0c062fb833485ff17dc19c42fb8bee164217bc5f70941007e306801e85db184400f42e78c1e007a171c613003d0b661c1801e85af0d9400f42338466007a16ac32d003d0b2e197801e85830c9400f42bf8646007a15dc331003d0ae6199801e846b08d400f42b78636007a15ac321003d0ac62c4801e855f160c00f42118422007a141c607003d082630c801e83af0b0c10441a38bc2068a078cabf01e1022654d8088806700cc15741c9802619f2024c5df009106de18786b4831b0da40c640af88ea02ba07ec50b01f904c617d813081ff01540db406d80da03fa0e1c5190505057e1c0887881ff211c16388828137026c15940dd8762)))) (q (q (ReplayFast.packedGroup 6 0xc01d800500020074009826503fa01241c583d108fa015416881ab05e201f451a899901410156000823d01be067c10c40498002001410b823c803b1b4c002801d02b6139c3e2401d800608ec00e403b920202b40cd8901000a00ec001800101ba08ec442400380060124056405384420c02025caa703390126024804b000628fc2e8404b8096000c0248005016202dc3ba82170679012e0af8049800201242ed80050aaa000c2e885d5043e037427384f109ea14343be878b0096056c05880b700a20b1c03381f10e460d3438040518f8a0cf43b8404b800203740bc88730502056c058809703620342024c08b0092000c0cd80050d220cf401d40498006010610b8004804b1e2c35b81c50176163a00ec00102b600d2001c8fb11b2000c00089010bb600142aa821f018a1e0c45a87110e7e303c59d822711c2090c00e885d003f09e454f401d8002001400189010aaa176c10f87830e7e1c440ad87e30efa1e1c39a829711161e2434f86b70302188c1be87bb113e0b0c3ab801d1592052406d401d800a155400085db043e1df40ad87e30f0e1cd43c482c300ae19040c0862306fa0de43c180c50f76227c00384c505861adc15282a9061e2264252813903ba1972001c0010032220c48085db000a15540ad87e30f76227c41388d9052e087c3be87890f061e1c361878b0e221cfc39a81211116000c00dc33d153d000e46c80fb000a155425d8a03116a000c2908bd718522a7c0ba8062800700042ed80050aaa21ac14582910612035c02481bf018618b40c2837d0082016c012400180e6000449c80028003012c0018073003a000400d801f000a015446c806b08da0cec285854b08e6014c3998b3d0d721eec44f85e1043e1e0c388873f00a101563dd889f03760cec02a806f00e20acc13382df10d6178446c850b0a9611cc10f80530f061d2439f8b311592065c151406f91b2065416184bb0a16152c19d847300a61ae43a48697025203240ca82c301f2227c54f8ad702da21ac174806e80ab0cec17882b7056a0834435885d0106015446c40519116108c564862f0532014202ac5e10a16152c239821f00a61e0c35c873f0846014617c82a28097000447d804b0039000e00e800300020152001c01d0002006c00f8005104e014446c820911f6241c00788b508e61eec44f882715ae2a7c435816d0bc217b459482a30f060df420e84210e7e23840018bf7012d02061bb813480e70004369801d00ab012c02e40538e7a0d9c0db404b841207b402a401b800a006c0cd804b120101460e081fb06c60adc10681310126025408f853b04e9006e414815b0fca007448080810d220824028801b10be0b1c459401b856a27b2000c05300020014039850b0ba1000600e8073003e2404002805304b2142c2a681810002227c3dd88d908e609a400d87630c7a074c07e840102b61f8c445808500d7217415a806b0565021623982690d2e060416186ff162a1d64070857f043e1d0458f4073810a02b4042800500a6007410480f5067601cc033408591f6240400e8001000a007c02988d904120844088886b05420c7c0724053803a014c042805d041201cc407819f01b21f12042c01d00a60204104805d80a21742029c053003a000400f8005104e045446c8901001e22d4116805d104e045446c8901001e22d4042822d046a08cc04e82df042a1fe40c1409d91b2240400788b510d60a2c2f0809d1456238204ec8270137025c54f4085845a0204141805d85b62a7a029c01d104e00041048211045e0a242df809b013a0d8a000c0050002139c000801d02b6014c533811480a7082404080730f8a067c407400182b6007400f800500a602140dd818109f2227c3dd87e31202241c47d8c0f04b21d1439f86b10d3e1e0c3b281b503aa03f408385a110d615ac20082b705be095412781d904ce193c107805d00021bfc159885c810b0454413889f0f76240407d88d908e6021443582b705c2040419f810d06b50216279854d09760bac0da85e1052202cc3be8b51050a1d1c0be819681030154143833f041a054c1af405382b6007400287e3120215540428c0f0e761d1434f86b709f206043dd889f041201cc42e82c3032a277c05c80f90252092c029886b024e18bc0404085803a0824413828900a902061488299010901561ae836302c20832029c209056e04641b082ed026605fa00ec1f7000a007406780550102056c4d481630432174408e84f5014e0b440298206810307dc0678055003a00140ad87cd033e211c08e85d109ea05a405381ab10e6014c60a8080819f092400e40b38bea2d243c185c3143502ae0a781a68117056c0754051800a141c07f404f82e62382018c0ab0629007e018801f05ae048a018c031003e0b5c160833f063500ee0258828806300ec018801f05ae013c0cf8073101d013e0188939007700ec00f82d702b601cc3e4403b933a0424018c01f05ae00c40398070806300c400f816505ae001402788271202056c3f182c30166022c47080c7083a033c47d803b10d60a2c14885e1031e0494178821100a20d8201dc2d7056e00ec17040cf85ae013c470841d018e0b0c480855503021eec44f833b0a1605c4435828b0bc2063c1828307019e09ac26a837914420224238866d04de18ec05c40cf8522107439d87430e32098431e80f1150d) (q (ReplayFast.packedGroup 6 0xac09f82f6805f1f8c45a8047000a0ddc0e181bb0f76227c19183ab08ea1bdc377864102dd00ae00080dd0042220c00181ed079e09c41c382fe802f00a4010889f0fc6000401385db026e241c597801707360044470802300561df449d40118522000418480108057009c09b80170052001428580010042241c1488309113e1f8c06e888302ca008c1cf873b0ec20ea40d1842307fa1aec0f1827e802f0a440008029004e176c2fc8b2f000a06ec01087e301ba220c0b288b50a4e005c217802b00f62b6435c802d8e1e1cf42f1402b80022cbc07b86ec8053000406e802111060594001882703820d8a013c0211201009620e81e480471adc01086d300020d2c012402182b62c8c010815f0006206c0e0816506c60da402e402182b62c8c00080210006037402640218006059412480c1022900760008005031604b40d2401b871616f42e0856907ea089a00cc20502d6039a009c2a905560a54105400f801e045400580130032056c3e2801b101e01042e88001003a207407185d4803b00140008439102a000c1218023003a0082011c2430132089c0f68723004e00b401583b50326169c06a402194f630ec60b401d8002176c002878f0e1e24c410f84c70eed006e0cf87c48033002c002843900020374005801302b6045400280030032006c0aa884a803701041a68066803300640cf87d0803304540cf8521000201a400181ed0fb207ac0138bd7008201440d480a90031004e0058001022a03744088003000203740098035000a067c0aa88468027000c0558004801f002c00080dd1052001421c800312d2045400788850fca22dc29081eb004e30a40cf885f09fa0bf46038772801f053c45b400b904e000406e88830006070448085db02b600143dd88d901f600243f1811b11c2004c2c9854b001e002c181821f116a1df4121878b06c600fc15180ef15a9004e00080dd11060454009801a80330d1c5168133027e0d6a009c00111b2056c3f1890101f6046c470800900260e6c0fc82408027045446c890108e6002400080dd1106000c0e085db116a14845eb81b9023e053429f8af9043e08dc3c1878f0226043c08b8711155a29b2005c005097600042ed80030a9613cc03f821e8007002c12480028017002c45a80030b26027c3dd889f0002006444180050a9a236448085db001e004c0dd802f04b20c74293873b0e861cfc3c586870f061d940b28af50bda074c07e854108d611c41fe84070ad22dec127825d0dd20074010885d04a62a7a010c27d14690076000800508fa121c1e888e107220e8414987ce8027240441380fb000a000c00588b511b2000400783770b26027c00c88830a9a05940098187166211ac3c189c705162a7c0d281a102ee060c143835b039e0b740488022802310740008005142a2d0c0cc8c330d7212141c784bd0e1e1b9c1ed825c80171eec0008019110624040018005003a00bc010886b00160a74038400b8002006400588d9003a24043dd8003000a00840ad87e30a16060401785db0736153400888e1058600dc2ba856d018e0b0c3dd889f0bb62a7c0b6803880230a6c48087bb00060004002801d004221ac2858259005e002c0ad87e3058600a41cf824302060894008810503fe0b9201bc0c7006d00e601c877d0f121e0c38c869f0e222a1c05c810a8073096457a85ed08e2097412a86e70c9e1a9c1c781e714922e6c390804500861ac456740378002000c002850b04b2153407e894f061a1daa014c1bb031606cc52f81c6803b000400c88830016059448080030b26209c07d815b0fc6004c116801d10d62a7c0d282db03422d7c17d401d8002000c2ed81b506121df435b878b0bfe15a410e82630316238406382ac8027000400c88830006176c01b886b00261e2c4d682f1155a06bc1704013800a000c27980010ae2153439d87610efa2fdc10189c68017000c48080010bb600142a688d9043e1e0c39f800b0a162a542e482a28017000400280030a9a24042ed88d9043e1e0c38887bb113e209c07d800b1676026c470400b80021e1434287830e7e1df43c587470006176c002854d0ae212ec2798bf71552242c2cd8599025e04aa001c137003a002c06f8003002608ec04685d4801723640028003007600740098029116a037c01c83770f76227c1b48555027a059411d825f10ba209c0c081c3008e13540eb879f0e761d143a180b9049a1c64320868707561f3c1fe8049085e2a1c22a800a80930c4c3d240398f76227c2aa84f714061cec3a2813d04761adc320869f10ba019441340298052000c009833b003a04f40cf806680532364001838b0026007406f803b0002001409e816510ba08ec413825f0072089c01488e1018e01240c6847d150e1c8438d86410d821cf40298213054d014e19d830f06220222024c00300260da4069830b04f608c405a4039800a0604001838b00260da401d8555000224ac4ef8569049616f41b080cd002a02fc09f815d0751004e0af8001047a012400e8041000a004c132887303fa175c01c806c8093057c024801d00020014009826503fa148402d805505a206ac0538c1500fa0ebc029405580aa007202dc0010006001400e801304ca07f4024806b00c6016a035c013047a0c2c13d85d51112029403640638006001400e801304ca07f40248521010e09dc0d481d080b7) (ReplayFast.packedGroup 5 0x5c00787310e721ccc35b86410029005e00582c30012000406e8003000a1e5c3c786410d82005638789fb00e9003e002800f0aa6151400582c30002002408d84730bb603740018121002a1c3c49889fb111628a455380f30b9a097412783550d9a1b9c0a582ef071a0b4c0f0814303e61bea00ac2c30002002400186b90cd2226425289e9061e0bbc2f2825080231a5c35c82c3000200240018149007a0a7a007c00b00120014006c1470d7219a400480010bb6087c3c1871100160b0c06e8003000a2ca41be807480170024002800b13b6003a004c02111b200844808021001a209c001815b0012000406e8883038203ec2ed800502ca2b5c18d80b7153e2ab41ad886b017a00745f381e903a20bfc03b813b027e0164516822d11c212ec51e841d048a1e42006c0210022056c3f182c310ba000c56b8015001900460ad80210022000c56b40118042004442e80fb004e006c006c02110d6227c00085db01ba220c0b28003000a04f447d89070a1617b40db87830ec61c4439f8019169622d400b830b04f61ec429480050e221cfc2858ac908461eec44f888b166218d41bc800d04a9006e010801110ba03ec013801588d60084435800101ba220c0b28003000a04f447d89070a160054386873b0ec2006400b8c1911690066002850b000215c45fb859b049606f41ad82f102590056001800101ba0084441813d11f611ac435878b0032005c00a40198f161d1c0008005147a27cc5444017802e0af454f401782ca00641cf82fd006208e200ac0050042000406e8883000604f447d850b120e06ec3f18165116a149c1bb8047005a2cc437787830f9e2ef41c4801f0bd628f447082f104090046010800315ae00844358027000203744418015017a227c3f185db002e2cbc00d88b50022238401186670e761d8400080dd0042220c00a80bd000a009c211850b06d2241c56482910bb617e43dd889f0fc607bc579815702a21aec3c88aa48037000414885db0bf22cbc1848005005a1ae43778ad9142a01ea00bc02110d60a44000830901ba220c00a80bd05361f8c01385db02ca000c0028827038202dc54f835b17ce007417f81e903a201dc09d813f00b20eb4116802511c10056010800315ae00843f1800101ba220c0b2800310d60c2414880170036005457c802907160f3c147804e8053008443580170006006c57c80150052009c00080dd1106059411583fd005d006e010886b0052000406e8883000600140f6802b0716006c2e08751044e1b043bd402b80020374010888302ca000c0f68361005206ec14d8027005e0ff42de85c1005608a4185827b046100ae000822b079e))) (q (ReplayFast.packedGroup 4 0x1a1439f86b70f76227c47d89070a16064421181f515920c5c09c8012801b000c00d805f0012056c3f187bb113e002c239800510ba0b0c00685930032002c1618001001211cc06e8003000a003c00b8081008e023c20286b90cd21a5c00e400d8016056c3f180090f76227c00288fb120e142c006401b800600240ad87e30f76227c00584730002176c002830303da006c012802301c6238454f801f004e020c03081930a7e051c59487490e660ddc3c78020804f0bf419581ad056500960ad800b000a070c27c8a9f01320af2011c0090f76227c0058473000a008c012878e804700243dd889f001611cc0028023004b1c3c49880af13f6222c076804b153d008e00480010606000c0f6815b0fc6002c23985db000a1d2433486ef0e660f0c4708a9f1132007c010839b008e1f3c1e98bb501d1008647085930f76227c0048001000a22d404c84bb024200cc2bb857b0949007e00480010bb600142a983791651006e00480010606164c0ad87e30f76227c005847301ba000c002885d0586006c2888081008e023c20286b90cd21a5c3c7801d828a28c401e8ae500f1006e00480010606164c3dd889f02b61f8c42e800b058611cc002800f0033001c00a86b90e1e08dc263842c802b000c000831908d9003e00582c30012000406e8003000a) (q (ReplayFast.packedGroup 3 0x3e005800d01be001c0ac400d800e2362005c0cb000f0034480800b0376000406e825b000e003600284e70015001e004800b08e600042ed8005001a0e744fa85f111c21df43c387470f161cd4003800f004a2a7c00f802701060082007c00700060024000830300bd001e00484730002176c00685f10efa1adc44f800b0f76056c3f1885d0586003c0088007002900462c9800908e600042ed80050be21e243be87870e6a002c16180570f061c4444586410f161adc49880dd143e226421685cd06fa09fc008830f041605ec09c400f80121e243be815b0fc600043c3873500160b0c2398057000a1e0c388888b0f0a) (ReplayFast.packedGroup 1 0x1c0af800d0016001400380a3001e002c06f80030012000402f83030006017c0e08007016e02c43ba84fd142e009c2d880610325))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2285153 : (runProg 6 (evenMask 217) (s2285153,get4 s2285153 0) p2285153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h44 h58 h59 h64 h74 h90 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u122 (R u90 (R u74 Z1330 74) 90) 122)
  have u94 := (R u122 (R u90 (R u74 Z1333 74) 90) 122)
  have u82 := (R u122 (R u90 (R u74 Z1334 74) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2285153 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u14 14) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1083,Z2025,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4075,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1222,Z2388,Z3475⟩,⟨⟨Z628,(R (R Z4165 u124 124) u126 126),Z628,Z628⟩,Z1562,Z2655,Z3668⟩,⟨Z877,Z1751,Z2833,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3993 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1127 u82 82) u94 94),(R u57 Z2074 57),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z386,(R Z4098 u124 124),Z386,Z386⟩,Z1358,Z2434,Z3519⟩,⟨(R u7 Z714 7),Z1586,Z2692,Z3724⟩,⟨Z944,Z1824,(R Z2885 u64 64),Z3902⟩⟩,⟨⟨⟨Z152,(R Z4015 u126 126),Z152,Z152⟩,(R u71 Z1169 71),(R (R Z2217 u105 105) u123 123),Z3339⟩,⟨⟨Z497,(R Z4121 u114 114),Z497,Z497⟩,Z1401,(R u57 Z2503 57),Z3579⟩,⟨Z758,Z1611,Z2754,Z3780⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),Z2911,Z3938⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,Z1199,(R u37 Z2294 37),Z3408⟩,⟨⟨Z551,(R Z4144 u124 124),Z551,Z551⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2618 u59 59),Z3620⟩,⟨Z798,(R Z1656 u94 94),(R (R Z2800 u114 114) u126 126),Z3826⟩,⟨Z1034,(R u101 Z1933 101),(R u57 Z3112 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u14 14) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1094,Z2031,Z3247⟩,⟨⟨(R u7 Z339 7),Z4080,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1226,Z2404,Z3491⟩,⟨(R Z647 u69 69),Z1566,Z2659,Z3691⟩,⟨(R Z888 u26 26),Z1765,Z2841,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3997 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3318⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4103,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1365 u59 59),(R (R Z2460 u44 44) u64 64),Z3527⟩,⟨(R u7 Z723 7),Z1591,Z2700,Z3753⟩,⟨Z950,(R Z1842 u44 44),Z2889,Z3916⟩⟩,⟨⟨⟨Z163,Z4037,Z163,Z163⟩,(R u71 Z1175 71),Z2254,Z3372⟩,⟨⟨Z515,(R Z4126 u124 124),Z515,Z515⟩,Z1411,Z2557,Z3596⟩,⟨Z776,Z1618,Z2762,Z3786⟩,⟨Z994,(R u101 Z1895 101),(R u57 Z2926 57),Z3943⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4060,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1203,(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨⟨(R (R Z570 u10 10) u44 44),(R Z4150 u124 124),(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,Z1504,(R (R Z2642 u113 113) u123 123),Z3645⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),Z2806,Z3830⟩,⟨Z1050,(R u101 Z1941 101),(R u57 Z3123 57),(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1100,Z2051,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4088,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1248 57),Z2409,Z3505⟩,⟨(R u74 Z685 74),Z1572,Z2663,Z3710⟩,⟨Z922,Z1791,Z2856,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1146 7),Z2188,Z3324⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4108 u114 114),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R Z1388 u89 89) u92 92),Z2483,Z3534⟩,⟨(R u71 Z739 71),Z1597,(R u37 Z2712 37),Z3758⟩,⟨Z961,Z1865,Z2896,Z3924⟩⟩,⟨⟨⟨Z184,(R Z4041 u106 106),Z184,Z184⟩,Z1187,(R (R Z2270 u106 106) u124 124),Z3382⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,Z1447,(R Z2565 u58 58),Z3612⟩,⟨(R Z782 u14 14),(R Z1630 u64 64),Z2768,Z3792⟩,⟨(R (R Z1018 u82 82) u92 92),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z3948⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4066,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1210,Z2335,Z3439⟩,⟨⟨(R u74 Z574 74),(R (R Z4155 u114 114) u124 124),(R u74 Z574 74),(R u74 Z574 74)⟩,Z1553,Z2647,Z3654⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),Z2811,Z3837⟩,⟨Z1060,(R u37 (R u7 Z1973 7) 37),(R (R Z3181 u58 58) u64 64),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3989,Z35,Z35⟩,(R (R Z1123 u82 82) u94 94),Z2056,Z3299⟩,⟨⟨(R u71 Z367 71),(R Z4092 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1254 57),Z2418,Z3510⟩,⟨(R Z702 u94 94),Z1582,Z2667,Z3716⟩,⟨Z935,Z1817,(R Z2880 u64 64),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4008 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1161 71),(R (R Z2195 u44 44) u59 59),Z3330⟩,⟨⟨(R (R u74 Z488 74) u106 106),Z4113,(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,(R (R Z1392 u92 92) u123 123),Z2487,Z3574⟩,⟨(R u71 Z746 71),Z1605,(R u101 Z2729 101),Z3764⟩,⟨Z969,(R u37 Z1873 37),Z2906,Z3930⟩⟩,⟨⟨⟨Z189,Z4045,Z189,Z189⟩,Z1195,(R u37 Z2278 37),Z3388⟩,⟨⟨Z538,(R (R Z4137 u106 106) u124 124),Z538,Z538⟩,Z1471,Z2597,Z3616⟩,⟨Z791,Z1642,Z2773,Z3821⟩,⟨Z1023,(R u37 Z1909 37),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),Z3952⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4070 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1217,Z2370,Z3449⟩,⟨⟨(R u74 Z583 74),(R Z4159 u124 124),(R u74 Z583 74),(R u74 Z583 74)⟩,Z1557,Z2651,Z3661⟩,⟨Z865,Z1729,Z2821,Z3866⟩,⟨(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z3225,(R Z3970 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3975 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1087,Z2028,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z334,(R Z4076 u124 124),Z334,Z334⟩,Z1223,Z2392,Z3477⟩,⟨⟨Z629,(R Z4166 u124 124),Z629,Z629⟩,Z1563,Z2656,Z3670⟩,⟨Z880,(R (R Z1759 u106 106) u114 114),Z2834,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1128 u82 82) u94 94),Z2122,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u1 Z398 1),(R Z4100 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1362,Z2435,Z3521⟩,⟨(R u7 Z716 7),Z1588,(R (R Z2694 u114 114) u124 124),Z3739⟩,⟨Z945,Z1830,Z2886,Z3906⟩⟩,⟨⟨⟨Z155,Z4016,Z155,Z155⟩,(R u71 Z1171 71),(R (R Z2219 u105 105) u123 123),Z3341⟩,⟨⟨Z499,Z4123,Z499,Z499⟩,Z1402,(R u57 Z2506 57),Z3589⟩,⟨Z764,Z1612,Z2755,Z3782⟩,⟨Z982,(R u101 Z1889 101),(R u57 Z2923 57),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z288,Z4050,Z288,Z288⟩,Z1200,Z2299,Z3424⟩,⟨⟨Z552,(R Z4147 u114 114),Z552,Z552⟩,(R (R Z1497 u94 94) u125 125),(R Z2619 u59 59),Z3632⟩,⟨Z799,(R (R Z1658 u92 92) u94 94),(R (R Z2801 u114 114) u126 126),Z3827⟩,⟨Z1038,(R u101 Z1936 101),(R u57 Z3116 57),(R Z3957 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3979 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1097,Z2033,Z3257⟩,⟨⟨(R u7 Z342 7),Z4083,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1227,Z2406,Z3495⟩,⟨(R Z651 u69 69),Z1568,Z2660,Z3696⟩,⟨Z917,Z1773,Z2843,Z3880⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3998,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u7 Z1139 7),(R (R Z2142 u10 10) u58 58),Z3319⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4104,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R Z1366 u59 59),(R (R Z2461 u44 44) u64 64),Z3528⟩,⟨(R u7 Z725 7),Z1592,(R u37 Z2703 37),Z3754⟩,⟨Z952,(R Z1844 u44 44),Z2890,Z3919⟩⟩,⟨⟨⟨Z164,Z4038,Z164,Z164⟩,Z1182,Z2256,Z3373⟩,⟨⟨Z519,(R Z4127 u124 124),Z519,Z519⟩,Z1412,Z2560,Z3599⟩,⟨Z777,Z1627,Z2764,Z3787⟩,⟨Z995,(R u101 Z1896 101),(R u57 Z2927 57),Z3944⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4062 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1205,Z2329,Z3434⟩,⟨⟨(R Z571 u44 44),(R Z4151 u126 126),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1509,(R Z2643 u113 113),Z3651⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),Z2807,Z3832⟩,⟨Z1051,Z1957,Z3178,(R Z3961 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1101,Z2052,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z362 71),Z4089,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1250 57),Z2411,Z3506⟩,⟨(R u74 Z689 74),Z1579,Z2664,Z3712⟩,⟨Z924,Z1799,Z2859,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4004,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1148 7),(R (R Z2191 u44 44) u59 59),Z3325⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4110,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2484,Z3545⟩,⟨(R u71 Z740 71),Z1598,(R u37 Z2716 37),Z3759⟩,⟨Z964,Z1866,Z2898,Z3926⟩⟩,⟨⟨⟨Z186,Z4042,Z186,Z186⟩,Z1191,(R (R Z2272 u106 106) u124 124),Z3384⟩,⟨⟨Z531,(R (R Z4134 u106 106) u114 114),Z531,Z531⟩,Z1449,(R Z2566 u58 58),Z3613⟩,⟨Z787,(R Z1631 u64 64),Z2770,Z3801⟩,⟨(R (R Z1020 u82 82) u92 92),(R u37 Z1906 37),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z3949⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4067,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1212,Z2341,Z3443⟩,⟨⟨(R u74 Z576 74),(R (R Z4156 u114 114) u126 126),(R u74 Z576 74),(R u74 Z576 74)⟩,Z1554,Z2648,Z3656⟩,⟨Z833,Z1712,Z2813,Z3841⟩,⟨Z1067,(R u37 (R u7 Z1974 7) 37),(R Z3183 u58 58),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3990 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1124 u82 82) u94 94),Z2057,Z3300⟩,⟨⟨(R u71 Z368 71),Z4094,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,Z2420,Z3512⟩,⟨Z705,Z1583,Z2679,Z3718⟩,⟨Z938,Z1818,(R Z2881 u64 64),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4011 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1163 71),Z2203,Z3335⟩,⟨⟨Z493,(R Z4114 u106 106),Z493,Z493⟩,(R (R Z1393 u89 89) u123 123),(R u57 Z2490 57),Z3575⟩,⟨(R u71 Z748 71),Z1606,(R u101 Z2736 101),Z3775⟩,⟨Z970,(R u37 Z1879 37),Z2908,(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z259,Z4046,Z259,Z259⟩,Z1196,(R u37 Z2281 37),Z3390⟩,⟨⟨Z540,(R (R Z4138 u106 106) u126 126),Z540,Z540⟩,Z1473,Z2613,Z3617⟩,⟨Z794,(R (R Z1653 u92 92) u94 94),Z2776,Z3823⟩,⟨Z1028,(R u37 Z1910 37),(R u57 Z3106 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4072,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1219,(R (R Z2376 u106 106) u126 126),Z3467⟩,⟨⟨(R Z597 u92 92),(R Z4162 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1558,Z2652,Z3663⟩,⟨Z868,Z1730,Z2824,Z3868⟩,⟨Z1076,(R u101 (R u71 Z2000 71) 101),Z3231,(R (R Z3971 u14 14) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1089,Z2029,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z335 7),(R Z4077 u126 126),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1224,Z2394,Z3479⟩,⟨⟨Z631,(R Z4167 u126 126),Z631,Z631⟩,Z1564,Z2657,Z3689⟩,⟨Z883,(R (R Z1762 u106 106) u114 114),Z2837,Z3877⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3995,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u7 Z1132 7),(R (R Z2138 u44 44) u58 58),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u1 Z401 1),Z4101,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1363 u59 59),(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨(R u7 Z720 7),Z1589,(R (R Z2697 u114 114) u124 124),Z3750⟩,⟨Z947,Z1837,Z2887,Z3910⟩⟩,⟨⟨⟨Z158,Z4034,Z158,Z158⟩,(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨⟨Z500,Z4124,Z500,Z500⟩,Z1403,Z2544,Z3591⟩,⟨Z765,Z1614,Z2758,Z3783⟩,⟨Z991,(R u101 Z1891 101),(R u57 Z2924 57),Z3940⟩⟩,⟨⟨⟨Z290,(R Z4056 u106 106),Z290,Z290⟩,Z1201,(R u101 Z2311 101),Z3425⟩,⟨⟨(R Z567 u10 10),Z4148,(R Z567 u10 10),(R Z567 u10 10)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2620 u59 59),Z3635⟩,⟨Z800,Z1659,(R (R Z2804 u114 114) u126 126),Z3828⟩,⟨(R Z1046 u5 5),(R u101 Z1937 101),(R u57 Z3117 57),(R Z3958 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2034,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z4086 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2407,Z3501⟩,⟨(R u74 Z679 74),Z1569,Z2661,Z3707⟩,⟨Z919,Z1787,Z2850,Z3881⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4000,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u7 Z1143 7),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3321⟩,⟨⟨(R u65 Z424 65),(R Z4105 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1367 u59 59),Z2463,Z3530⟩,⟨Z728,Z1594,(R u37 Z2706 37),Z3756⟩,⟨Z954,Z1852,Z2893,(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z179,Z4039,Z179,Z179⟩,Z1183,Z2258,Z3375⟩,⟨⟨Z522,(R Z4128 u126 126),Z522,Z522⟩,Z1413,(R Z2562 u58 58),Z3604⟩,⟨Z778,(R Z1628 u64 64),Z2766,Z3789⟩,⟨Z996,(R u101 Z1899 101),(R u57 Z2928 57),Z3945⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4063 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1206,Z2330,Z3436⟩,⟨⟨(R (R Z572 u10 10) u44 44),(R Z4153 u114 114),(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1515,(R (R Z2644 u113 113) u123 123),Z3652⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),Z2808,Z3833⟩,⟨Z1054,(R u37 (R u7 Z1962 7) 37),(R (R Z3179 u58 58) u64 64),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1102,Z2054,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4090,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1251 57),Z2414,Z3508⟩,⟨(R u74 Z691 74),Z1580,Z2665,Z3713⟩,⟨Z926,Z1813,Z2869,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4005,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z4111 u124 124),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2485,Z3550⟩,⟨(R u71 Z742 71),Z1603,(R u37 Z2719 37),Z3762⟩,⟨Z966,Z1867,Z2901,(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,Z1193,(R (R Z2273 u106 106) u124 124),Z3385⟩,⟨⟨Z532,(R Z4135 u106 106),Z532,Z532⟩,Z1469,(R Z2567 u58 58),Z3614⟩,⟨Z788,(R Z1632 u64 64),Z2771,Z3816⟩,⟨(R Z1021 u92 92),(R u37 Z1907 37),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z3950⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4068,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1213,Z2346,Z3445⟩,⟨⟨Z577,(R Z4157 u114 114),Z577,Z577⟩,Z1555,Z2649,Z3658⟩,⟨(R u65 Z849 65),Z1724,Z2815,Z3854⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R (R Z3184 u58 58) u64 64),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3991,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1125 u82 82),(R u57 Z2067 57),Z3310⟩,⟨⟨(R u71 Z369 71),Z4095,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1344,Z2424,Z3514⟩,⟨(R u7 Z710 7),Z1584,Z2680,Z3719⟩,⟨Z940,Z1819,(R Z2883 u64 64),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4013,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1165 71),Z2205,Z3337⟩,⟨⟨Z494,Z4116,Z494,Z494⟩,Z1399,(R u57 Z2493 57),Z3577⟩,⟨(R u71 Z749 71),Z1607,(R u101 Z2742 101),Z3776⟩,⟨Z971,(R u37 Z1880 37),Z2909,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4047 u124 124),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1197,(R u37 Z2285 37),Z3401⟩,⟨⟨Z541,(R Z4139 u106 106),Z541,Z541⟩,Z1487,(R Z2615 u59 59),Z3618⟩,⟨Z796,(R (R Z1654 u92 92) u94 94),Z2783,Z3824⟩,⟨Z1030,(R u37 Z1911 37),(R u57 Z3110 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4073 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1220,Z2382,Z3469⟩,⟨⟨Z599,(R Z4163 u126 126),Z599,Z599⟩,Z1559,Z2653,Z3665⟩,⟨Z871,Z1732,Z2829,Z3873⟩,⟨Z1077,Z2011,(R (R Z3232 u59 59) u64 64),(R Z3972 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3977 u14 14) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1092,Z2030,Z3246⟩,⟨⟨(R u7 Z338 7),Z4078,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1225,Z2401,Z3481⟩,⟨Z635,Z1565,Z2658,Z3690⟩,⟨(R Z885 u26 26),(R (R Z1763 u106 106) u114 114),Z2839,Z3878⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3996 u124 124),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u7 Z1135 7),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3317⟩,⟨⟨(R Z410 u10 10),Z4102,(R Z410 u10 10),(R Z410 u10 10)⟩,(R Z1364 u59 59),(R (R Z2458 u44 44) u64 64),Z3525⟩,⟨(R u7 Z722 7),Z1590,(R (R Z2699 u114 114) u124 124),Z3752⟩,⟨Z948,(R Z1839 u44 44),Z2888,Z3913⟩⟩,⟨⟨⟨Z161,Z4035,Z161,Z161⟩,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨⟨Z503,Z4125,Z503,Z503⟩,Z1404,Z2553,Z3593⟩,⟨Z775,Z1617,Z2760,Z3784⟩,⟨Z992,(R u101 Z1892 101),(R u57 Z2925 57),Z3941⟩⟩,⟨⟨⟨Z293,(R Z4059 u114 114),Z293,Z293⟩,Z1202,(R u101 Z2317 101),Z3432⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4149,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,Z1502,(R (R Z2641 u113 113) u123 123),Z3644⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),(R (R Z2805 u114 114) u126 126),Z3829⟩,⟨(R Z1049 u5 5),(R u101 Z1939 101),(R u57 Z3118 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1099,Z2049,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4087,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1233,Z2408,Z3503⟩,⟨(R u74 Z683 74),Z1571,Z2662,Z3708⟩,⟨Z921,Z1788,Z2855,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4001,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1145 7),Z2170,Z3322⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4107,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1384,Z2482,Z3531⟩,⟨(R u71 Z736 71),Z1595,(R u37 Z2710 37),Z3757⟩,⟨Z958,Z1853,Z2894,Z3923⟩⟩,⟨⟨⟨Z181,Z4040,Z181,Z181⟩,Z1184,Z2267,Z3380⟩,⟨⟨Z525,(R Z4129 u126 126),Z525,Z525⟩,Z1414,(R Z2563 u58 58),Z3610⟩,⟨(R Z780 u14 14),(R Z1629 u64 64),Z2767,Z3791⟩,⟨(R (R Z1017 u82 82) u92 92),(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3947⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4064,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1209,Z2332,Z3437⟩,⟨⟨(R u74 Z573 74),(R Z4154 u114 114),(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R Z1521 u14 14) u26 26),(R (R Z2646 u113 113) u123 123),Z3653⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),Z2810,Z3835⟩,⟨Z1056,(R u37 (R u7 Z1971 7) 37),(R (R Z3180 u58 58) u64 64),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1106,Z2055,Z3298⟩,⟨⟨(R u71 Z366 71),(R Z4091 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),Z2415,Z3509⟩,⟨(R u74 Z696 74),Z1581,Z2666,Z3715⟩,⟨Z932,Z1814,Z2875,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4006,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1158 71),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4112 u126 126),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2486,Z3572⟩,⟨(R u71 Z745 71),Z1604,Z2722,Z3763⟩,⟨Z968,Z1869,Z2902,(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z188,(R Z4044 u114 114),Z188,Z188⟩,Z1194,(R (R Z2275 u106 106) u124 124),Z3386⟩,⟨⟨Z535,(R Z4136 u106 106),Z535,Z535⟩,Z1470,Z2594,Z3615⟩,⟨Z790,Z1641,Z2772,Z3820⟩,⟨(R (R Z1022 u82 82) u92 92),(R u37 Z1908 37),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4069,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1215,Z2359,Z3446⟩,⟨⟨Z579,Z4158,Z579,Z579⟩,Z1556,Z2650,Z3660⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1726,Z2817,Z3861⟩,⟨(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),Z3211,(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1126 u94 94),(R u57 Z2070 57),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u71 Z370 71),(R Z4097 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1347,Z2427,Z3515⟩,⟨(R u7 Z713 7),Z1585,Z2683,Z3722⟩,⟨Z943,Z1821,(R Z2884 u64 64),Z3900⟩⟩,⟨⟨⟨Z141,(R Z4014 u124 124),Z141,Z141⟩,(R u71 Z1167 71),Z2214,Z3338⟩,⟨⟨Z496,(R Z4120 u114 114),Z496,Z496⟩,Z1400,(R u57 Z2497 57),Z3578⟩,⟨(R u71 Z751 71),Z1609,Z2753,Z3778⟩,⟨Z973,(R u37 Z1885 37),Z2910,(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z285,(R Z4048 u126 126),Z285,Z285⟩,Z1198,(R u37 Z2291 37),Z3405⟩,⟨⟨Z546,(R Z4141 u114 114),Z546,Z546⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2616 u59 59),Z3619⟩,⟨Z797,(R (R Z1655 u92 92) u94 94),Z2795,Z3825⟩,⟨Z1032,(R u37 Z1912 37),(R u57 Z3111 57),Z3955⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4074,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1221,Z2385,Z3471⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4164,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1560,Z2654,Z3666⟩,⟨Z876,Z1735,Z2832,Z3874⟩,⟨Z1080,Z2023,(R (R Z3233 u59 59) u64 64),(R Z3973 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2285153 ok2285153)
