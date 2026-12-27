import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033876576) (lf 155653) (lf 155653)) (lf 8560118009301034123428) (lf 136903761928345) (lf 3211535)) (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (lf 103366643761306) (lf 141302345441441) (lf 3178833)) (node (lf 6715326495144419672198) (lf 110514274869385) (lf 136904835915977) (lf 3391869)) (node (lf 88521223381137) (lf 51132995624981) (lf 974935) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 16912957564) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 68725987057749) (lf 3244315)) (node (lf 1812127763) (lf 565315) (lf 13134568226422340206628) (lf 3277149)) (node (lf 101715094446217) (lf 1925325) (lf 8389501035) (lf 10470088732)) (node (lf 55528357437477) (lf 103367511432038939215151126) (lf 136904768684216) (lf 94569274638376))) (node (node (node (lf 1237127) (lf 13422420040) (lf 1237127) (lf 1237127)) (lf 1499317) (lf 123709890928845) (lf 3375413)) (node (lf 46732801155093) (lf 97926681115943859833552900) (lf 108203214755541699262988326) (lf 3539301)) (node (lf 51129505521685) (lf 14832771277) (lf 139104127639725) (lf 1105999)) (node (lf 125905692598437) (lf 66526963769431) (lf 139104127525053) (lf 98967589650476))) (node (node (node (lf 92919001391241) (lf 16913129596) (lf 92919001391241) (lf 92919001391241)) (lf 846777897163456660) (lf 123710025162911) (lf 3342661)) (node (lf 117110136316053) (lf 98531217821735768159698950) (lf 66527500755017) (lf 3539313)) (node (lf 14966579351) (lf 6510223437) (lf 1657385143260479568) (lf 94568200896536)) (node (lf 127005875314855) (lf 123709622509781) (lf 3195139) (lf 13893009460)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912924796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 104576584825608357357961242) (lf 3178773)) (node (node (lf 3288473613) (lf 138553901154406) (lf 3288473613) (lf 3288473613)) (lf 103916399599773) (lf 9445746396616225063072) (lf 3424597)) (node (lf 18143619768341) (lf 8560226109437932765320) (lf 136904835899561) (lf 3506557)) (node (lf 1335331) (lf 51132995510293) (lf 206716307161192) (lf 10469531676))) (node (node (node (lf 13221568645) (lf 14227767363) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 68725987057693) (lf 3178785)) (node (lf 1269907) (lf 1614019) (lf 128108474179749) (lf 3375457)) (node (lf 7969714099905612644488) (lf 1925315) (lf 68726792478765) (lf 12080021511)) (node (lf 29140078338053) (lf 122060287959238) (lf 8389615707) (lf 11274838056))) (node (node (node (lf 22541666164741) (lf 125357748158536) (lf 22541666164741) (lf 22541666164741)) (lf 1532087) (lf 139103322218653) (lf 3506485)) (node (lf 46732801122309) (lf 117111478853765) (lf 130857454854310) (lf 3457383)) (node (lf 10478164982626875768844) (lf 15906611405) (lf 139104127393965) (lf 14362001415)) (node (lf 125906229502117) (lf 66526426882073) (lf 139104060407996) (lf 11543371820))) (node (node (node (lf 42333143965709) (lf 126458065109076) (lf 42333143965709) (lf 42333143965709)) (lf 101167352037526) (lf 53332690018385) (lf 3342663)) (node (lf 6641530511650192507012) (lf 8486466157489704943750) (lf 7047258185) (lf 3473779)) (node (lf 53328528777241) (lf 5436416017) (lf 1657384043480219696) (lf 10201096216)) (node (lf 8486322024707295297670) (lf 136904298930391) (lf 3326211) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 1523791) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 1810525) (lf 3326231)) (node (lf 3288604689) (lf 139100905971885) (lf 7181492323) (lf 3359063)) (node (lf 48929945329673) (lf 630851) (lf 1925227) (lf 3408255)) (node (lf 1351843) (lf 12544200349672429617172) (lf 206716307046488) (lf 13892812828))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 3288702993) (lf 105180088500219139439820828) (lf 3227943)) (node (lf 29139004465171) (lf 55530505183301) (lf 1062977070777794724) (lf 3490145)) (node (lf 7969822190145161560200) (lf 6241787981) (lf 8389501005) (lf 1523719)) (node (lf 88255274414894044026257412) (lf 999917878962077846) (lf 1711436586065690716) (lf 13892911144))) (node (node (node (lf 40134926016521) (lf 14227767375) (lf 40134926016521) (lf 40134926016521)) (lf 1532051) (lf 139103053652125) (lf 3408193)) (node (lf 99516339626131) (lf 8412670172896167502018) (lf 1908841) (lf 3195245)) (node (lf 8117414157133615939732) (lf 909391) (lf 909415) (lf 15301927012)) (node (lf 1368103) (lf 66526426865737) (lf 974943) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 101717107875993) (lf 12986944728738600517712) (lf 3457353)) (node (lf 1252047976952643590) (lf 48933703852101) (lf 57731139051561) (lf 3424633)) (node (lf 2214797329) (lf 1008921229322190992) (lf 1007715) (lf 116558433779736)) (node (lf 26940786647049) (lf 123709622493385) (lf 3482023) (lf 1523894)))) (node (node (node (node (lf 1409359877) (lf 15033909344) (lf 1409359877) (lf 1409359877)) (lf 130304812884133) (lf 68725718605909) (lf 3473689)) (node (lf 11879587985) (lf 1135011022027194524) (lf 57731139264549) (lf 3539287)) (node (lf 10330573011789929414664) (lf 12175328519692063703106) (lf 16040960235) (lf 3539327)) (node (lf 55528088969251) (lf 120960574849172) (lf 136904835801273) (lf 125354795368476))) (node (node (node (lf 188423) (lf 16643981379) (lf 188423) (lf 188423)) (lf 401425) (lf 139103322218715) (lf 3457321)) (node (lf 29139004497941) (lf 55531042086981) (lf 1892455) (lf 3391845)) (node (lf 120409073885339) (lf 7315497029) (lf 68726792429613) (lf 1105987)) (node (lf 125905692565667) (lf 48934106603593) (lf 1711436586065690716) (lf 125355600674856))) (node (node (node (lf 79791760605864921497911300) (lf 15435874383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 169328347742228) (lf 6510338135) (lf 3522881)) (node (lf 99516339658901) (lf 1630279) (lf 57731273498665) (lf 3441009)) (node (lf 10805829783) (lf 1958095) (lf 7449976913) (lf 16912449543)) (node (lf 100616656707747) (lf 53332287234073) (lf 17249042656) (lf 12080144436))) (node (node (node (lf 1187975) (lf 125359358771296) (lf 1187975) (lf 1187975)) (lf 136901614280873) (lf 12986944727638820388896) (lf 3195211)) (node (lf 118208171548823) (lf 99135754527527676485877768) (lf 66527500509225) (lf 3539321)) (node (lf 10625756950164750401552) (lf 6107619411) (lf 991351) (lf 126454038577176)) (node (lf 10920940892388331913224) (lf 119311307448473) (lf 3227913) (lf 1491023))))) (node (node (node (node (node (lf 286725) (lf 15302312036) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 9150593986187843240136) (lf 3244303)) (node (node (lf 1433759) (lf 136354743648356) (lf 1433759) (lf 1433759)) (lf 103916399665325) (lf 9445746397716005191888) (lf 3342673)) (node (lf 7895918115861830975622) (lf 119310502125705) (lf 136904835915945) (lf 3416479)) (node (lf 123705863938201) (lf 46734814781461) (lf 7986798679) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 53332555767837) (lf 3277083)) (node (lf 10134659219) (lf 581699) (lf 13134550210374361710628) (lf 3211615)) (node (lf 119309428007061) (lf 1794255) (lf 7315742765) (lf 11274616839)) (node (lf 29139809902597) (lf 103367511405016791359471638) (lf 1153058409375531192) (lf 98967321215016))) (node (node (node (lf 1368199) (lf 116561655005256) (lf 1368199) (lf 1368199)) (lf 1532085) (lf 139103322218709) (lf 3391797)) (node (lf 29139004465157) (lf 117111747322053) (lf 108203214782563847118569510) (lf 3359079)) (node (lf 10477894764999764770828) (lf 15906513101) (lf 139104127590605) (lf 1695879)) (node (lf 99517145063557) (lf 53332287348761) (lf 140754468831452) (lf 12215222316))) (node (node (node (lf 110512261177481) (lf 117661971955796) (lf 110512261177481) (lf 110512261177481)) (lf 12416639143) (lf 1008928926708908190) (lf 3211591)) (node (lf 99516339626117) (lf 127008023060679) (lf 66527500754985) (lf 3359091)) (node (lf 1318945) (lf 5436448785) (lf 1657385143260479536) (lf 98966247473176)) (node (lf 127005875298467) (lf 119311441764553) (lf 3227907) (lf 116560312827956)))) (node (node (node (node (lf 1106053) (lf 1523779) (lf 1106053) (lf 1106053)) (lf 163830185680930) (lf 14967087323) (lf 3211543)) (node (node (lf 2214731785) (lf 138555109113976) (lf 2214731785) (lf 2214731785)) (lf 139100906021037) (lf 6913040483) (lf 3473749)) (node (lf 13745439023113) (lf 8560262138234951729288) (lf 128108474212521) (lf 3539325)) (node (lf 2617548835) (lf 12544200349672429731908) (lf 206716307161176) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 68725718556749) (lf 3178789)) (node (lf 1220629) (lf 1630403) (lf 130307497435301) (lf 3408225)) (node (lf 7969822190145161576596) (lf 1925339) (lf 8389501029) (lf 12080701492)) (node (lf 55528894341157) (lf 999917878962077846) (lf 1007723) (lf 13087604776))) (node (node (node (lf 40133852209157) (lf 126457259802696) (lf 40133852209157) (lf 40133852209157)) (lf 1499299) (lf 139103053717709) (lf 3522869)) (node (lf 83418980732527781374738436) (lf 125907571875973) (lf 1071984270166769830) (lf 3506535)) (node (lf 121506840682651) (lf 663631) (lf 1957999) (lf 14362402902)) (node (lf 125905692565637) (lf 53332287332425) (lf 1153060608667254972) (lf 116559775957036))) (node (node (node (lf 24740957888517) (lf 136353669906516) (lf 24740957888517) (lf 24740957888517)) (lf 101717107974313) (lf 53332689952801) (lf 3375433)) (node (lf 1237015) (lf 1646665) (lf 7047258153) (lf 3252619)) (node (lf 2214830097) (lf 6510223377) (lf 1007735) (lf 13087473688)) (node (lf 1384489) (lf 136903762043081) (lf 3350935) (lf 126455917625396)))) (node (node (node (node (lf 1597603) (lf 1695930) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 53332555817045) (lf 3375385)) (node (lf 5436088337) (lf 139100905971869) (lf 6913024035) (lf 3408215)) (node (lf 48930482233353) (lf 745549) (lf 7449976939) (lf 3441023)) (node (lf 11476983971) (lf 120960776315076) (lf 141303956185305) (lf 116558702215196))) (node (node (node (lf 7231862348606289805445) (lf 15301640259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 401453) (lf 105181121531399715726917660) (lf 3375401)) (node (lf 46731190509587) (lf 55531042054213) (lf 127558718357668) (lf 3514795)) (node (lf 155033018785810) (lf 7315529805) (lf 8389500973) (lf 1523847)) (node (lf 95119098552483) (lf 122060220711062) (lf 208915598884972) (lf 116559507521576))) (node (node (node (lf 40134926082057) (lf 14362001487) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 1826911) (lf 3440961)) (node (lf 117108525670547) (lf 7822338331541218279556) (lf 7047274597) (lf 3285391)) (node (lf 8117414157133615939724) (lf 1712335) (lf 7449960551) (lf 15435874311)) (node (lf 56627600613411) (lf 48933972287513) (lf 909407) (lf 138550008840236))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 136901614297257) (lf 12986944728738600517664) (lf 3490121)) (node (lf 100615582834835) (lf 44535120437257) (lf 8121032777) (lf 3449251)) (node (lf 53328528744465) (lf 5839167571) (lf 1007699) (lf 117657945423896)) (node (lf 10920688686960707141640) (lf 136904298930389) (lf 3514795) (lf 1491011)))) (node (node (node (node (lf 2483101701) (lf 15302344804) (lf 2483101701) (lf 2483101701)) (lf 6936768500368374268044) (lf 51133398294557) (lf 3490073)) (node (lf 14027202705) (lf 401441) (lf 59930162520133) (lf 3227993)) (node (lf 10330573015638421454856) (lf 1695949) (lf 16040943787) (lf 10200743943)) (node (lf 29140078338083) (lf 990910679573102740) (lf 140754200363224) (lf 126454307012636))) (node (node (node (lf 319495) (lf 16644595832) (lf 319495) (lf 319495)) (lf 97318524526761) (lf 139103053766869) (lf 3522857)) (node (lf 46731190542357) (lf 55531042021381) (lf 61029808136231) (lf 3424613)) (node (lf 837756402579759250) (lf 5167947789) (lf 110016824868412175078228012) (lf 1597575)) (node (lf 125906229436579) (lf 66526426882133) (lf 208915598770268) (lf 126455112319016))) (node (node (node (lf 92919001325701) (lf 16643981391) (lf 92919001325701) (lf 92919001325701)) (lf 169328347742228) (lf 6376087639) (lf 3547567)) (node (lf 117108525703317) (lf 56630687899719) (lf 8121032807) (lf 3457393)) (node (lf 14966595743) (lf 1712209) (lf 7449944145) (lf 16912539772)) (node (lf 127004935774371) (lf 66526963769369) (lf 17249009888) (lf 13087703092))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 136901614280857) (lf 141302345490653) (lf 3244363)) (node (lf 118209782161559) (lf 99135754527527676485861384) (lf 136904835916005) (lf 3187075)) (node (lf 88521357631641) (lf 5839151123) (lf 8121147495) (lf 136349643374616)) (node (lf 101716168335525) (lf 136903762026649) (lf 3178765) (lf 1695926))))) (node (node (node (node (node (lf 548869) (lf 15436529766) (lf 548869) (lf 548869)) (lf 8560118005452542083208) (lf 1794139) (lf 3260687)) (node (node (lf 927837191354318982) (lf 138553766936676) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916399665309) (lf 8302034753247350751392) (lf 3375445)) (node (lf 7896026205551422750854) (lf 128107132035269) (lf 128108608430249) (lf 3441021)) (node (lf 123705863938193) (lf 51133264076821) (lf 2039929) (lf 12215091228))) (node (node (node (lf 10000343173) (lf 13423370312) (lf 10000343173) (lf 10000343173)) (lf 11745452199) (lf 68725987057741) (lf 3490077)) (node (lf 1220755) (lf 680003) (lf 13134568226422339960868) (lf 3277151)) (node (lf 119309428072601) (lf 1925327) (lf 68726792478821) (lf 11275395112)) (node (lf 55528894308389) (lf 103367511432038939215052822) (lf 1024123) (lf 12215189544))) (node (node (node (lf 1630343) (lf 117661166649416) (lf 1630343) (lf 1630343)) (lf 1482915) (lf 123709890928797) (lf 3424565)) (node (lf 46731190509573) (lf 125907840344261) (lf 128108608413863) (lf 3408231)) (node (lf 10478164982626875818004) (lf 14832738501) (lf 139104127590573) (lf 14227767303)) (node (lf 125906229469349) (lf 66526426882121) (lf 140754468831420) (lf 12483657772))) (node (node (node (lf 110512261243017) (lf 123159530176596) (lf 110512261243017) (lf 110512261243017)) (lf 12416639127) (lf 1008928926440472734) (lf 3227975)) (node (lf 117108525670533) (lf 7896134315035445444742) (lf 57731273269289) (lf 3391859)) (node (lf 18143888220177) (lf 6510223433) (lf 1657385143260282928) (lf 12215058456)) (node (lf 6715398561535624495238) (lf 136903762043093) (lf 3252619) (lf 117659824472116)))) (node (node (node (node (lf 1204357) (lf 1597626) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 14967070875) (lf 3227927)) (node (lf 3288473609) (lf 139100906021021) (lf 7181475939) (lf 3490133)) (node (lf 18143619751945) (lf 8560262142083443769480) (lf 136904835670185) (lf 3359103)) (node (lf 6644080675) (lf 12544200349672429731860) (lf 1693419988264484952) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 3288703017) (lf 68725718556701) (lf 3195173)) (node (lf 29138736029715) (lf 1613893) (lf 129757943210180) (lf 3440993)) (node (lf 7969822186296669536392) (lf 1053962173398220994) (lf 7315693645) (lf 1490951)) (node (lf 55528894275589) (lf 122060287959190) (lf 1007707) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 136352864600136) (lf 22541666230281) (lf 22541666230281)) (lf 1499283) (lf 121510330736797) (lf 3350935)) (node (lf 86321931657363) (lf 117111747289221) (lf 127558852591782) (lf 3539303)) (node (lf 103914654638229) (lf 647239) (lf 7449960551) (lf 15033491552)) (node (lf 125906229436549) (lf 66526963769429) (lf 1007711) (lf 117659287601196))) (node (node (node (lf 9887797121270329483268) (lf 138552693194836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101717107974297) (lf 53332555800609) (lf 3408201)) (node (lf 47830433718291) (lf 44535120453701) (lf 66527500738633) (lf 3375481)) (node (lf 53328528777233) (lf 101553310987325458780586000) (lf 974947) (lf 109961363914776)) (node (lf 22542605918217) (lf 119311441666201) (lf 3416479) (lf 136351522422836)))) (node (node (node (node (lf 873787397950718084) (lf 14228602964) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055082509) (lf 68725987057755) (lf 3408153)) (node (lf 5436219409) (lf 139100905906333) (lf 1876069) (lf 3424599)) (node (lf 10330320810210796666888) (lf 745539) (lf 7449960547) (lf 3473791)) (node (lf 1351717) (lf 120960776315028) (lf 141303956185273) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 3288670225) (lf 105181121517887267174711324) (lf 3408169)) (node (lf 46732801122323) (lf 46734143692805) (lf 129757741613220) (lf 3539297)) (node (lf 155037179535378) (lf 5436448781) (lf 7315497005) (lf 548871)) (node (lf 99517145063587) (lf 1777753) (lf 208915598884956) (lf 117659019165736))) (node (node (node (lf 79790579942186610048679940) (lf 15033172047) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 20669964324) (lf 53332690034775) (lf 3473729)) (node (lf 117110136283283) (lf 8412634141899923931268) (lf 66527500755045) (lf 3375473)) (node (lf 8117414155484147122316) (lf 1695943) (lf 131407344681134) (lf 16643981319)) (node (lf 1324080283297005574) (lf 66526426865689) (lf 1720442135784570974) (lf 12215287860))) (node (node (node (lf 918828891648401540) (lf 136353804124246) (lf 918828891648401540) (lf 918828891648401540)) (lf 136901614297241) (lf 12986944728738600452128) (lf 3539273)) (node (lf 118207768879251) (lf 99135754527527676485877828) (lf 8121032745) (lf 3473785)) (node (lf 6509830169) (lf 6107603027) (lf 811091) (lf 123155503644696)) (node (lf 10920940892388331929636) (lf 123709622493337) (lf 3547567) (lf 1597622)))) (node (node (node (node (lf 4630585349) (lf 15436562534) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488486564) (lf 68725718605853) (lf 3522841)) (node (lf 1204243) (lf 21475229728) (lf 59930162520101) (lf 3359067)) (node (lf 10330573015638421438472) (lf 1679555) (lf 1941613) (lf 10201653272)) (node (lf 55528894275619) (lf 1761367) (lf 140754200363192) (lf 136349911810076))) (node (node (node (lf 581639) (lf 16912449603) (lf 581639) (lf 581639)) (lf 97318390276241) (lf 121510733455517) (lf 3195179)) (node (lf 29138736029701) (lf 97926090784102505085681668) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 1286173) (lf 7315628109) (lf 139104127639781) (lf 13422362631)) (node (lf 99517413531813) (lf 48934106603545) (lf 141304224653533) (lf 136350717116456))) (node (node (node (lf 110511187370117) (lf 16644694136) (lf 110511187370117) (lf 110511187370117)) (lf 103916265447589) (lf 12913153249393756520526) (lf 3178821)) (node (lf 99516071190661) (lf 98530627489893313900199942) (lf 7047274569) (lf 3482023)) (node (lf 10671579287) (lf 53331750395977) (lf 7449747505) (lf 85772107743256)) (node (lf 100617059377319) (lf 66526426767385) (lf 3162371) (lf 109963242962996))) (node (node (node (lf 1433745) (lf 136354475212896) (lf 1433745) (lf 1433745)) (lf 136901614182553) (lf 141302345490593) (lf 3260747)) (node (lf 118209782145171) (lf 114912455614661) (lf 128108608659657) (lf 3219847)) (node (lf 123705863954589) (lf 1744981) (lf 8121147479) (lf 138548666662936)) (node (lf 101716168319113) (lf 136904298930377) (lf 3195149) (lf 14228570196))))) (node (node (node (node (node (lf 548899) (lf 16644489336) (lf 548899) (lf 548899)) (lf 8560118009301034123400) (lf 6376104027) (lf 3326223)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 139100906021045) (lf 9445746397715736690848) (lf 3391829)) (node (lf 1253401) (lf 8560262142083443769540) (lf 136904835899593) (lf 3473789)) (node (lf 123705863905425) (lf 48933972254741) (lf 1693419988264484952) (lf 12483526684))) (node (node (node (lf 11074084997) (lf 1597519) (lf 11074084997) (lf 11074084997)) (lf 16040452267) (lf 53332555702301) (lf 3522845)) (node (lf 10403111059) (lf 811075) (lf 130307766132933) (lf 3342687)) (node (lf 6789122479188201341064) (lf 1794243) (lf 59930565189677) (lf 11543085063)) (node (lf 55528088969221) (lf 119311441649815) (lf 8389615723) (lf 12483625000))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 1482899) (lf 139103322218701) (lf 3473717)) (node (lf 46732801187861) (lf 125908377215173) (lf 130857454854342) (lf 3424615)) (node (lf 10478164982626875817996) (lf 15906480325) (lf 130307497500845) (lf 14228185172)) (node (lf 125905424130181) (lf 48934106505241) (lf 140754468700348) (lf 11543273516))) (node (node (node (lf 6198790635083801870468) (lf 125358553464916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101717107859607) (lf 1843297) (lf 3260743)) (node (lf 117110136348821) (lf 8486430125394151096454) (lf 8121032805) (lf 3424627)) (node (lf 2214830105) (lf 53331750363153) (lf 1657385142991847472) (lf 12483493912)) (node (lf 8486285992611741450374) (lf 119311441764505) (lf 3285391) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 13423296584) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 122060556427418) (lf 3277079)) (node (lf 5435957257) (lf 103915996946589) (lf 6778806307) (lf 3539285)) (node (lf 48930482233365) (lf 8560262142083443753096) (lf 1117020816129196200) (lf 3383707)) (node (lf 11208532131) (lf 12544182333624451366932) (lf 1693419988264484952) (lf 10469629980))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 3288703017) (lf 68725718491165) (lf 3211559)) (node (lf 46730922074131) (lf 46734412161093) (lf 129757943210148) (lf 3473761)) (node (lf 7969822190145161576584) (lf 5436448837) (lf 7315693613) (lf 1491079)) (node (lf 88255274378863047984037892) (lf 118761685827734) (lf 2072701) (lf 11274936360))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 1532067) (lf 139103053717661) (lf 3375425)) (node (lf 117108257235091) (lf 125908377182341) (lf 130857387475110) (lf 3359083)) (node (lf 6936696433977169445004) (lf 778319) (lf 909419) (lf 15301640199)) (node (lf 6641602578041397330052) (lf 53332287332377) (lf 974959) (lf 125355869110316))) (node (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 136901614297269) (lf 53332555735073) (lf 3424585)) (node (lf 1252013892092182534) (lf 44535120453641) (lf 66527500738601) (lf 3408249)) (node (lf 6509830173) (lf 123709085524113) (lf 974931) (lf 10201194520)) (node (lf 26940786663433) (lf 136903762043033) (lf 3449251) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 14362820694) (lf 1089541) (lf 1089541)) (lf 11068532859376786243596) (lf 53332555816989) (lf 3424537)) (node (lf 14026940553) (lf 851282596235411612) (lf 59930430972003) (lf 3490135)) (node (lf 10330573015638421454868) (lf 876611) (lf 109412288176133265261609002) (lf 3506559)) (node (lf 29139809902627) (lf 118761551593620) (lf 141303956054201) (lf 123155772080156))) (node (node (node (lf 73735) (lf 15435874371) (lf 73735) (lf 73735)) (lf 401449) (lf 123709890978005) (lf 3424553)) (node (lf 15944596496389) (lf 55530236715013) (lf 1062977070777794724) (lf 3375461)) (node (lf 102814874558611) (lf 6241755205) (lf 68726792429645) (lf 1597447)) (node (lf 125905424130211) (lf 53332287348821) (lf 1711436586065690716) (lf 123156577386536))) (node (node (node (lf 79791760533807327459983364) (lf 15301640271) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 20669964308) (lf 6510338139) (lf 3506497)) (node (lf 86321931657349) (lf 8412670172895966150788) (lf 57731273498697) (lf 3408241)) (node (lf 8117414157133615890572) (lf 1827023) (lf 7449976937) (lf 16644104312)) (node (lf 1324114368157466630) (lf 66526963769417) (lf 141304224751841) (lf 12483723316))) (node (node (node (lf 148439304372230) (lf 138552827412566) (lf 148439304372230) (lf 148439304372230)) (lf 101716973658265) (lf 12986944728738332016672) (lf 3162443)) (node (lf 100615985504407) (lf 99135754527523827993837576) (lf 7047028777) (lf 3506553)) (node (lf 6509830161) (lf 5704933395) (lf 1666398940256026706) (lf 125354526933016)) (node (lf 10920940892388331929608) (lf 136903762026697) (lf 3178761) (lf 13423263816)))) (node (node (node (node (lf 2483134469) (lf 16644522104) (lf 2483134469) (lf 2483134469)) (lf 8707709974640019669132) (lf 53332555767885) (lf 3195163)) (node (lf 1543675923) (lf 1597507) (lf 13134568226422340206660) (lf 3178845)) (node (lf 101715094462613) (lf 1794253) (lf 7315742821) (lf 10469212167)) (node (lf 29140078370853) (lf 103367511432038939215151174) (lf 140754200232120) (lf 138548935098396))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 97318457409680) (lf 139103053766813) (lf 3457325)) (node (lf 46730922074117) (lf 97926681079912863791333380) (lf 108203214782563847118798886) (lf 3506533)) (node (lf 18143888187405) (lf 14027432133) (lf 130307900350637) (lf 13422878792)) (node (lf 95119098552453) (lf 53332287348809) (lf 141304224522429) (lf 138549740404776))) (node (node (node (lf 110512261111941) (lf 16912449615) (lf 110512261111941) (lf 110512261111941)) (lf 101716973625493) (lf 123710025195735) (lf 3227973)) (node (lf 117108257235077) (lf 98531217785703672605851654) (lf 7047274537) (lf 3506545)) (node (lf 14966579355) (lf 5436448841) (lf 7315529777) (lf 92369177608216)) (node (lf 127005338443943) (lf 103972048137830297584173128) (lf 3187075) (lf 12080242740))) (node (node (node (lf 1302663) (lf 138553498501216) (lf 1302663) (lf 1302663)) (lf 833265998702641304) (lf 141302345474257) (lf 3342667)) (node (lf 118209782210711) (lf 128106595147973) (lf 128108608659625) (lf 3375485)) (node (lf 123705863954585) (lf 48933972369429) (lf 974951) (lf 92369446043676)) (node (lf 6789194545579406164104) (lf 136904298930329) (lf 3162383) (lf 14362787926))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11cc49d8694947709e41304a39917a1bfa51bc8bd0c6528d612b88dd91ba0e32519c0c70cf919fe21485b4863319fc18c4a3184f21682517c5d90b3d28b60d284eb03f128ae4e7829c9453047446fc8df04ad289e28e85c88e030d9c17c45ed8bda1c024d9c4e70a5626cc2c8493d86ca164449e86f0944b0dcc1dc82b3071e288e35e849e944310042868a1f80ca0c2a50ec491092622ba50dc421071928661fe85a293ef0acc4fb4947937218e64a386388b7316e44c2c9850719285e1f4859e942b07440fb4a138b6623fc2b4461d8a5616ca30bc6f30c2d17d62fa861c8c03180403b4a1191be0472507c2db141b122c25e4a0b84fa2302504c22d1315281e4df858c91a3234412b4a058a02166a501c3fd0b3d17c62f886388d0301dc34086fb0bfd28060b785ef8bde1642495c57d06e61634495838c93ff22ec0fc46378de618da4c5c5ef131522ee45d86368cf719ec18c4901920227924fec175046e014c0fc89fb823a18e436e861893f31ae431a49f78916127a4fac0fb075d27ce15984e9094927c602381f893df0f3c0ba811693db031c4f5c42313c927a62518575071d27961e589e493cf0acc49b49e585660e424f1c23305392786156839093bf0ff44eec5070b35276e1e980530239276613a89d787fe167a4eac0c1071d274e2bd83d109c2163233ec9c50b15179e35083190bce19f24e8c6f70c371acc30d49cf9176185a10fc28b041e087a4d4c4ff1351061e4d681c7040a12bc259834700520b4a0bfc17f030d27361eb8590939713dc1b282f893930b8c27e84cc938f134424f84a5091606ac0d287d10a061e824e2c8a504ad270e25085710b6527060ba89090b6526fe4528254937b10ec1cc49bb88860fcc1cd49b98182096a4dbc5830aa211642b3839f0daa1a4638786908bbf024c0fc80770bfe177c314868102f2014c1b649b589ce14ac2c389b3914e16ca304c1c7040902660ad80990109032e00480cb0bba1bec30449b1858e13f425949af819e03d41ca847b075926b60e382cf096526ae22f83a8935306dc25749a785c6078426649a581be0e5a4d1c5790b1119de2ef86770631268624584a0933f1bf42f0499d84720dac2b4499b85d21414172440d8de61c120afc15f081a118a4ccc3730741265e17b808f05e9265606082569327122c2bf84be932315e42c5498f8ae2128c4c6c8b704a9262e27c859093131fb40d28882930f08a41118206930b1c14344c6f30d11260e2a985d4930315442b0497f927e15a233cc679063118962d285b28be717cc312497d879a162a4bdc5db0b8d25e606d8977889e0e522f5c611063217ac33f49758aa2159a4b3c28d0b8d233e13e850d12cd196614e8659119e162a4b9c3c10b1525c638686fe92df122c251496d840e063c1044917884211e2361c9170d8525ae46e838e92d3006412d49678802168a4b2c1b70409258e452858892c3151425745ed8bda1bbc2c5495f868e0d142e1495d83c208124adc3ff1249255e12d864392ae190a333c60f0da6199a4acc551097d255e2f686510539255617183ae8bdf1bc42f789538ca60a7229cc5a50a7216ca464c29d119212924a8c0cf072d253e26d8935926a0a724a2c217128a16ca4a6c01512970aa4155830a9293096445b84a28d7b1af436e868a928f17c432346278bea189a4a2c7070c7f1b7431f4943858e12ca4a0c569094a24fe36b86b98e061ae219fc30d06160cfc16b493d88f224ee2f786ac92730eec49bc373071d24d632c88cf0b1124ce17184cc8c3f1bf430f490188f21a1e48086869193232435c49318a8a1712497c8a30ca124b61fc80cf025918f637e863c925722c4377492989aa1622415c82b0029163e26d858e924f0eec2c549258bae168a491c40107f221aa490c4db0b11247e16384ac8d771bcc35d480d901a1ccc00a491d84de167a48dc4fb0b3524661f2859e922f1c3c36a49158a9a244e03b83190c021bf433c4911888a0e52487c44f0b8d24362218394921713ec2ce4909918e0a72358c6b30d6112a62c984a9072d241e1fd85a0920b11cc481c70112031c0c35548ff918a1b5a47ec5630baa23ee38686d48d8f1bcc36348f9884605bc239470d8e1e1c3247bc6f30de123d627f84c891e722f437648f18aa2158a477c45908e523b60b3829c91d7114c2ea48e98cb217542fa871891cf113c2e448e58e26238e379869491c3095c325c5f50c95237e32187030c292376346864891b7033c1ca46e3885a16d20c3c187010917de371857680b301dc02c85ff0df617da46cc6690c0f01dc2f5860691af10a423948d5833e0952469c1ab04a92346325858d119f17d437c48cd834a0952465c8ab0e091a362f9868c91931c0c32848c78ca223163818700918709d4460c3fb0b3d22fe137859c917b1c3c36148bb8de6194a45cc00900ee178437e86008bcb00242f1c5e50bc522de32388b58dba1af2459c5f50cb122c63818686915f002418c85e30dd619ea456c4430b8522ae2f78644915316cc2c488a78e021c0c37748a58dde228e38186429143203c40d881505660e2a194c3290029227e1b0842708f1227620b845508e5226e44d83c107ae211244dc86f078a211a44cc8630782219244bc4db100922561da83c107ae21144318893858e0e4a448c7ff07822002447c4e709b62202446c4e71005) (q (ReplayFast.packedGroup 6 0xc3c40e835b12e927ee4fd8a2c959715142e44ac9891613642504ac78d7219b2562c55105b6160c1b986750d321b3417c82f7073e0e8c25e835f056a116c076894a907705d414e47e18fc220ea561c1a109412b060ba81670f2d2afe3fd8013001e00443744abd8fe22aee12087d695630a743c3865111622ac255cc373079e27bc1d08ab78d22184a412c3650ace1b8436c86df0bea20923fac7f505392ad649f856281ff03fc23183a895671ac436f4ab1879e02ec211838c955f13ec2574aad84de1682555c50707d616823fac6570d62194c33786170fe92aa654983eb1392099c4aa4aa7898e13341148358954b07d40e884cc95470b8c4e484c704520d640f28519031e12ba550c0b5019222ba472c5d511ca0e7a4a0c22f0a5e0d944a04a9f8566128a54ec413083e0c6254dc6b90dae23c254cc36706ba273a54bc54f0cf12a5633886c90ad2159c28e854b095a131c15682d905e92a4e1f58a918a02168253bc5e90cca0b7a535c66f0db1296e1f589dc947f13c415989e88f57003c3d54a1d876a0f4c2cd8501101d1dae007876a939f115c489499b809a05cc08e493d80a613dc0fc483f86ee0e3241dc0130022003c37348358a5e27ca418c501105f0fac2cd482b88ce1762413c36112251fd60ba87f4904b19bc35887f5879e014c27b836513b61f6e17d838908f11eae009801110191e2e00980110db51dae00980110dd51d5e0d089a085c30d3446c82e0840714043cd415d939e0472053c15d014e0412090c203024208023a6c52112251d2e30386a68e8f08f411d8a468e871bcc1e486dc8e8300541ed86f28e7f094412783268e7714ac3dc47378b7616cc20e842f0b4e19ea390c77f034a1e6238ec24f0e1f0aa41cc462b947e1794315867b0a6e06ba381c3d913351bf61eb893c802b1d3400a46fb8eb61bea379c71d0de51bae3ab86ea8dd31cbc37446e78e561b9a372c74710551b763a586e48db71c8436e46d18ea21b6a367c7250da10db639f86ce86ab0d541b6432d8e860cb2359c7410d65193601a864c85570114155429f8e720a7a174c35505d10b961aa82e485cf0d5417342e1869a0b8216fc34d05bd0b761a682dc85c30a8c17042df85460b7a16ec2a305b90cb639d832c8027004c196400f801e0cb2008c0110659005641880148df720fc00a46f38ed60052375c83b00291ba63fa80148dcf1f6c00a46e5905e005236ec78b00291b6e41a80148da31eac00a46cf904a0052359c8270029193639b8014864f0c9c00a42ab8556005214fc29f00290c7618e801485530aa400a40098c9a0022308c64d0c211a6e375869a8c631bac318460d8dd61832332c6eb0cc919e637e86788bc31bf42f0465b8dfa1b422fec6fd0bf901de37d80768c77196c31d46038de6180a337c6f30cdd17fe38185fe8d2f1acc34b46738d6619ca364c6dd0db51a7636e86c88ce31b7433845178e1e145a204c70f081115de37485768c071b9c2bb45ff8dca15da28bc6cf0a2d102634e840880ef17fc03b45e98c0601da004c5e90011177e1a585de93fb0efc53b49af89fa296a4cdc4f713f924ee2c1893a830f003c0c3494b854e2872495c3bb125524f6279893c92530fd44d7433f92960cfa02cc03700b122561e68894924f15f449348998af624822aac57b125111761f58954843f150410f436d8556266a0ebc03b03ad075601d81d481df00e407742bf85420afa1abc34f08b90b0615082c0857b0a8415e4057806e015a02ac03700a90b8601e82e085bf00f416f42dd807a0b721a9c34b06d903c601c80f086830d4c1a0409986ae0262169c2a905a5019e01f806686e30d4c1b841038082040a082c04102090406020810083cf010c0f341e5808607920f4c04303d1146e535889888c70d5c23142d185520b4216ac2a905a90d661ac855488cb0d5c23242e985560ba2172c2ab05c90b9e15582e6844f089c28d415f86ae057a547c551091612fa546c81d09c2203a545c1c110352a2617184c6943f0b8c50f46058c0a01da4cfc009133e182a2f0c5e10011188645a84a48bbb00240d785dd0df618aa2fbc70f0bed178e00485e30c412a1e38686ec950b1754541c45307512a061dd83d50ee529fe465825a930b26142da4a478492204c5234a7d89ea268a53dc75f034a1dda2c7c57b0b1d29e622d891287070e0c1c546298c5201da53bc47105da0e7a314c5ff0df618a253ac5511039118607c8461075529ce2d285b48c5b1bf431643b185c60ec2538c6770cb91b4e02381288c0b1b4c302434186820dc2537c3cd07aa1dd2536c1a50f9d29ae1e683bb10dd29a640c8459102d0b5e15482d6940f06945034a6784b218e40fa4a65855a12da1c1c5750706128a258c1c10961298e1b9838c881b16942064a6189b613cc4254a5f88160ea252ec1e113921dda52dc2e3098e0ec42a588ea94b306ac0cf87b894af295c27c84e10f75295e3d684e31095295634886ec94a70dcc1d14a5186ca15a2527c4f50b11182602f8608949b15bc51a46458c8a19f2525c40d04ad29262d285790bdb17b42da4a478e660212322c2570ad61036322840d0b6929160758a4388a60eb228dc51b042129061bc8455073d01c6038818102ad28fe37d85dd0011197e375865e947b159c378c6f10de61b622fcc6eb0bf124ee26e82db05ea0e7c348866a8d2b) (ReplayFast.packedGroup 6 0x17142e3854116c92e060ba823700a60d9427b811d0c32185c36486ad0ace174c23b4b7f8a961544592881c96fb175c5a54b65902610ec5b24b7b8d2e1b2a412c4df046e05d441249b785b626da5bcc27b13ad2dde2e385c508722daa5bac44316e7175c2e34ab388f22acc2b44b718ce21aba5b7c23712792db633a829c96d7204c29e85430f552da62ec891a91ff0e5c123824511fd27fe4ff829c96cf0f5c5004b6588961eaa531ca6908e528c61fc839691ff0b3c15445b78b6e23fc2b246858a1a28c233ac6c90ca905761f283a8803702f44ab829d003605720c9c2250325184e128824f0df5064e0c982108ab30acc24583d30b060b6c51289370d0a1a2c45e8671097a156417a441b9146265215acb650cae23b2076c6151162184c34885f507a602ec2c1837305b6298c49b833714a6106c15a80ed129619d25b2c61b168d2d8e0d28b630aea25ae4b582588bfb052403685fd0c012d8e0d2894896c32d8425e4a458c361ac408b8a4508e52d8646c82dc96bf227433d4b5d92c6095a598c393072a02de01782d48093012405b811c8a4f149c59848af86f20dec4574b5b849609341544b5981da22e25abc9090b752b1626888151022202c3988b5715f61f5c34c881b0a0e13ec407881d0b4a014c40c823715fa15fc2a883d310221cc45628b5907d2205a591c62511fe158a34cc52b034a26e445188ab0ca21c14591467585b60f4c02986750d321b3417b82f914a6130415a836901da074c45c4b598dc21c642b385d506b612125abc81502ea108411b87f5053a203c3288507118a206c29585ba96ab22d438385b296a7160422c85d496a316cc47f8560969f14ac0d285b3169b232c12a47038b021a44386839f0e061752114c22903c92d2e1f4859a96930acc278849f0aea0e2a5a3c0bb02ce276a50cc50714312d1628383fd15592d0e3c280e30dd12d0607e8954926f0ef449b4391879e10841c885b091db08dc4764a63877a298a59fc5690ac60dac1b08914967b1f7428087ea967708dc4e04b3589ea2cd2216c42d14910e46382868907212ce61e684210bd92cde42382e310dd2cd610b85a5042e20543b383d50b221bbc46285b5085610642d986f91166204440587310a422cce2f38912966312345614b2f903627244074b2d81c603443724b2b8aea1302594c71f0f12244a593c07302ad2c960f184c89647179c2d985bb0b4e16a42158912960b098412382451609121622984848bcf08d40b8829c8863179c2184b21885614c42d84b1f86960d3c2384b1d848e1ba258dc2a505420e2a58cc1c90f852c1e2478b0695d313f425747c795722ba448947278f921c9c3e38912962f15e433e4b1584661e82589c04f02392c460b885e8961f01cc0194b0d83f2062c0fb4b0b83ae07da15ccacd057214b433c46818d020d4a430c8610026003c00886fa842f085c40a4b0986b612120b2c04d02ca0472581c57d1331085e5818216960f06642504b0581c62032581c76715f61f5c580c3d513222bfe37c8afd8c96265257dc2410fe12a5e2b48a9706d6180257cc0d101c61bca57bc10d03f12bd6209847295e7119c2c285da95e300e401b811a95df0d2c1a8856695db0cc4197839095d70d2c1a7847692730afc49c46a586c2107c2384337871a0cdc1c7443395c601dc302869f0d4a0d5c1b98939071a0cdc2194ae9854a0a841c74ae789fa2a8a572c04d02e20472571c375080e0e32570c4670bb52b7e1ba841308ae10224cfc37306ee267c0784add86a20d3c2ea4ad7845e2a5c29185350cf12a5e2b4856306c22a5a15ccacd094a0ae433c4217842e1e9a3d8c7b115ad2b6e38a869d09792b66301871295af003c00980110d9d085e10b88208feb08dc0ba87f495ab2acc2b34ad387fa2a42568c63103ad085e10b881e959f15442bf85d4959b147c24684a094e3153c28f856294db0b1427e84ac91fb137c2a888fc945707d40e884c893f714f42e44217842e20523c5c92f04a90af653882bc842f1d9c10b8abc8c7f1404245881c8bbf003c3c5445d833e29b219dc6490d1a275210bc45d018208dc4fd84d114562b340ba81670e62206c3c381a515621f144dc852f0c8e17c431f88b50d92085c4e385690676177a55cc039006e0462515c4d1046e0304283880f00a62ae4558878702ce28ac4ed49fb846e117406089fb159a05d40b3881910361e1c0d28ab10b361f141fe89b90a5e203c32388b513e52b3640d81a512ad27ee11b845d018227ec0ba816710321e1c2cd83fd101e014c27b8ab115731f140cf89b90c7207e2558c2950b8d27ee4f485450b8503fe07f83ae8e070b642a584c688bb175c06082370e62202c408881902ea0f3c4f4845d14d2205c2c08ab906e603b44f087031596206a381c58102ea08dc0d284eb13f61c0c024804d0bd219942f2825914ce19040e9869105be0e7a4f0c175052a2ac222ec3cf02ea2044398823701820e7422e84d113c2206c0d289fb0e0601344078501103a122c2a8857f0bd2199416e8259097a1a7432349e189a2141c27d880f103a20962a8882488bb030411b817513d20f3c22e881b1596151414a8957053a1e1c0ca8651084612dc45889e093d31f144bac19f12ad1176060823702ea0f3c4fd8047034a1c0c40783eb09d6096432486470c361a3445a86c913de27a407582ad08ba))) (q (q (ReplayFast.packedGroup 6 0x3b440c830509a213ac26f84f7117e166c2ce881b103a203c3eb8275029a0fdc3b3881502ea03044ab448391620e32182c3050ece09d446088150b3e0fbc40b837301da2064200880f06ca0ed42ce84830a3a08dc49b85671192172c2e084110d561544458881d09f62282464c0ed103208dc46486b51166192c48048c981da206440b89ab119229a423b48c98ca2228c07688c9103126ae0768819046e1cc44058811053a05bc0bb87870c020a5422c87c508e2104c56b49378b3e0ed407688190dc21b7c459864b0d621704480c29d119305bc3c3829505261b0e3e288d50fad17062e5841108b211c2182c23701da20640ba8b6d01da20640ba8483046e170414e86510ca6195445186370cde1b0c40d8757117e166c2ce87d7076a22dc40783f714b6205440b830506e627843e248b786ca014c2b38a9503ee272c25d881c8eaf141c27d880f103a0d941ec80530ace07dc25d89ca8d8714bc3e28291052a1f5c3c381a50172096a2e0c4830a3a1712241c23701da206424188bf0b3616743eb83b504ea1d9c0ba8757101e20bc1fb8817102a0dcc06089e913c2171c208838d0d121ab45314483846e03b440c86c30f8a22dc3b382750b3e230420083ef102a203c40b8ab306ca1e1c2b4829515621b5c2e08411090522de11b80ed103205d43ab880f0a0220745b688f08eaf05d411b836516da15a2365c8b305391b0e36586c3101d1b2e11b85070a02206c40e848b15362b0a361c23701da20641b285690dc21b5c31d86b90d86206c27d86cb0ece2dbc120819f0fad1b2e40e836504ea167c46083b507de205440b8373136d1b0e0d089f3102a2dbc46187668d7b1b0c25e463f897a1b2c36386970e260e7c2b98b528c430f641b280bb02d2108c48045c18b8e10fc5b585c48b33053440d4559834a128a253c81509130fec3b3448391622e720a6c195033e2abc2a287c481db175c076814d102a0fcc2cd414d81da175c0a6881d0b3616741ff83fd0ece203c3f88273117e1e9c3eb8483103613c41598a1c8907175c0768b4b029a20742cd873307fa0b942ac853d154d05362eb80ed0b3a05341fe880f0ab2175c28e80ed1696205c19d881b09ba15143e28b7709122e7a19dc4d70905053607685d70b3503b62ac851d0bae13440a68a17102e129c40a80ed16ee206c19d881d1732120e24583730772120c1598411093e1af41c5433b8bae2ddc40d84d10a02140c2cf880f0f4e0ffc1598767143a2af2076c5d7029a285c40b84a7102a0dcc26880ed103a140427d85030b3e203c40d87a7076a0ffc1598767143a1f5c19d82910f0e1f140d08b9a81db15642e084a7102a175c0a68a17102e134428e8a03101e120c40d85450a121f143d380ed13ae1d9a076c2330e62202c40880ed0f0e0a4c3eb819f137218e449e448387720b6c2c1837309160acc512849f0d6e1afc348867307460e7c17a82f708a60d6c085848307fe1d9a253c14d0bae2e1a0a6c4d10ab2175c3998599029a2ddc5b5854509f6141c25385090b821f1440e82e7101e1e9c4d5881709120e4c40a44898466175c398880b102212243eb829316f21e1c3b380ed81da2d1a244c19f060a191c2f8893d171d0c160cf8620829b156428e881b029a2054182848905220a543eb8787018e1d5c3d381a504b622dc31f47578a062e5440e463f89a227cc250863f101d12260a688151036156428e87c509121b043258ba5035618864dc8b8e89131f1426884890566203c28685010f4e1d5c40e4305860a2dca244c7c509a21882182c14d102a206c26885590a3a204c223844908721e1c3d585410f8a0c1440782b309121b04310c4a5138e06843eb82790f4d122632584890f4e09e413e87d70ece03040d5825a891317d432581a1168e1d9c13d87d7018e096a182c4d10a1a14043d3881d0342122c5c684a10ece1fc436080bb04de192c12d87d6829b2e445c785d70886171c5d187a710361f5c0d284430b3213442ac851d029a0a543c380b90726096c15686210c8d053640d87d7034a110c2cc84d10ab214742eb87c5052e08b40a68489072613441568305094a203c360863b127905362ac851d02c605344dd82ad119115662eb8559115a20522accb8b103624dc2ac8b97174b1f5c5d1c26f0fe12e5e26885d70b8a2e5440e85010a06203c3d382b3171e287650e8b6381822d8a5cacb9f09a2122c5c781a50182096c32388ab116a194c250852f0f8a0a5447687868ab324dc2eb859f07fe0ff43b385c3101e175c50b881709a2206c2088449173a1e1c34780bb0bea2e5c2ac881c926f206c5ca85d70b8a24dc4078ba187fa166a49bc5d71696205c5c783b905660dcc19d8787017624dc34785f5168e2e7e5c887a686770a4c14a87d70f8a06ac19d4b9b942e205c1b98b9b01760e3a5cec37306fa203c1dc88a097371344347868b0bea22d45cb881d0916128c1598b999406203a5cbc5010a06167c40787a707fe2d1c3b34b958bae16725c7cb8d0ecd2e2e2eb8b77171e20545c587a70a1212bc0e281c1052e11242e14b938b3a2e4613987f0971f175c456433b867626e25c5cb8b0ece175c1ff859f171b09d43f84b8b8bae2e2c4ef880e9717041c1be81eb0b5e0ad43c38449042d2e2606f80cf10192e1e1f9859e970b0f645c04ab388460d941e5816f15652e0e16d88e496cb) (ReplayFast.packedGroup 6 0x20541b985cd0d5211cc20986030c33160446c891305be16ac2a788e48c070dcc2c08731101620442ff8713122616ac24886028bff15445a985ab122517361b2880f07d6205c1b0836b0e62202c40886910e1a0e0446c82df0aa22d4c2bbc5ab1449080623b86b5116608042a58551103a132415c87a7096308dc14e438187d60fdc40b88150b020ce61b9839e857307843f8420188ee1ad435786c90d5a19bc2fa86a90e1a22f41588567045608dc11987f10f4e1f1410080470572203c20083f70ece205408e80c115750ae62b382370f4e1584398880b10220bec156833903220ae440a881b07ca147c40b89130b5a2d4a100c207041207440f081c1103a264c40d41918ace08dc3d382ad05660ae440d40a9829a082c2c983ab01da2064398880b1022114c53483ef07d60f943b3880f102a05d41b285ff0c7a080415682b3103612b4259851d16d616f42b0840f0b9a014c05481910f4e071c40642b98ace1584119851d09621f12100c81110161cc40768819029a0eac1058a6907d6203c1f2881507de1d9c0ba85930bfe18f41b284570fb620943d382010ce222d436482fb0ace011c115823304121f14300819503820ae440d42018f4e15fc1b281750e62202c40886af08f2180420f86790b5612443f8820105f6011c1c084bf117a1b542b38561045608cc28f8a0304110e0630c81d104d203ac2bb8381022d0806248866b0cde22f436c84bf0ace15840e8822b0466147c1008a0395161f124c0c8bd0cd51f6e408880b0e6218f41b28459103a1f6c3578479083e0b844e782f50cde1b642b38561046e08cc28e851f0f4e1f1440d88fd83822aba3edc67105c20bd231ec36508b215442a782e1139e107c157847916e20bd22ffc36502ea08e402785cd0ba6159a2e6c6e10db21b7c2fa866f0d621f6c08e420b81da2064398880b10221684268820b101e141c280850d103620743d38551046e173422c845705ba05dc1b58b6d0acd0b7611b857f0aa2122c2f48b610cca22f416e86d50d7a29c441345cd81da1684105880f0a1a1e9c11b8501103a15fc2a885071036122c3f884d107562064398880b10220ac42e685ff104e16ac28f88fc8bff15fc2d685d50e221c5434e8b6106f217fa2e6c0ed10320ac411b8731101620442b389810dae175435c85ab0b5a280c2e642b186d6298a105c0ed10320eac2d084d10562207427d881b0a061e9c105823706ca18f435586d708ee11c42b4816f0822147429787870f8a2a5614a85c88c7b228c31e4a7588ee27a636586b48c7b1684158881d0a061e9c27d881b0fe2090446687d68b9b1284293c1a51575082e11b8731101620442e685d3136e1b5437086d70db222cc35c866f0416145e0bb829c84170d943008a1d0c7a1234293851f0a2e2c1c10542b185d61fc407685a10756206439984b905ce0ac422983a914d10ac6175873309720b9c2bf855106ca1344398880b102226042ea85ab0b5a298c2b889130562206c28487a7046e26dc35e86df05b61ac440b847702ea27a2531c17704722b5423b49818e2e1c5435886c908ee0a6c2b342b186ca122c29682b1130224fc24f4a258b5a244a50ec459139e0b8415882f4940714b448949c78aea12f21d5c0ed076a16841d589c693af037c1cb80290259131621d8394875720643f884c5103a154440c87f1098a20742bf84d10e661cc4405881113ae1b541d582d905ce2784283850d0d8e206c3d38713091608dc35e8a7108d2209c2d685d4875715fc1ce84d10e62202c40883ab08a6280c40785070a1a206c3d3848b046e159c538836b104e2d842d686c70e261752501c3b507b227a64fa876693af20643f884c5103a15fc26887311016204445e870d13c20eac22985d50ae216ac2d684bf104e07444eb8269046e03ec3d387670a1a0f6440749e1903a134439982d905ce12f4283848b10350eae1da83ab02ba03ec40a83cf0ecd13161da8501101e0f643b380fb13ea131413449d78ae215ac1da88190d7a12fc16c81d104d2093412580fb01fe0ea4406876708160f3c1ec8815101e0b241c949c7876a206440b83b707860efc40a8767101e1fc4126824b101a26ee16489a4904f0dac413493b834a2b22310c413083e2a82169c03105a505360768819029a1e9c4dd880f06ca27844e5859d0b3e207428483b5103618843b388c107de205440b82b306e627a449d4621829a1e9c4f0859d0a12206c4dd880f138e08cc3e280ed1032275c3eb81bd05222c145b287870c4220524ebc0ed103205d44f0859f076a26ec4078365138e08cc3e289d7102a0f945b28817052a1e1c05c845913e711dc47086b493d303b422c881893af03b440c817513c2167c1da89bb101e0d944e382330f8a106c35589d693c305345cf49d788f210442118ab10f0d237e46f8116938f03b440c89bb101e0d940a687a7138e1d9c13e89cb103a13744eb85670daa22f413e89cb103a16742cf850907de206c40b848b0b060b6c25e49d7829a1e9c13e8a751397140c2ce49c781da20644dd880f06ca05343d3817516da271c268850314ea159a4e3c14d17261e9a35ec6bd0acd26ee0a687a70a1a2e4a0a6c14d0fe126de1b284f70acd26ae0b780c7126f0a74497c92f04ad0c161b28304920314bc2b1475789a21d5a464c43b0b8d17061fb8a04860b0f2c23c414d846e)) (q (ReplayFast.packedGroup 6 0x154450642b989a62a3a087c0a910421c4c40c85a507be1d9c08783b50b421d5c40782b9102a0ee446cc81701f620ae1d780a910421ccc412c2e709f6140c120881b09531e9c5a787d68573043c3898819076a0f7c3b382b9102e24a407d89d705e3092c40642b9821e1c4c40c83b50b421d5c40780a910420f7c3b382b90a5614cc40d87c505e20abc06784a885e3043c1da85a10152208438988190eae203c39982b90a56206c28e84b5059e2d6a15cc4d101522084178881b0a1213ec3d3881d046e0ae2178c0a91042189438286bb0dfe22f426885a50fb6207428187a7046e284c17885278a4e12923edc5810aa2283a3abc0a910422b4c283850d103a206c3d382d38a560b4a389c0a910550f7e08783b50152208439983df0a56206c2d084fb0a0e0b9c40783d3078e0f6440a881710320ea423d86cb872a1b1e1c9802f16b51abe14e856902e20d4a34dc1750961156e2f481f7161a2b421efcabb021e0ed405488210e62202c40886250dfe18f438687a70b4202a441085a5076a1ccc2868503101e0b9c40e83c70afe15445428816853702a42ec411184ae02ac1ca410f8152208413a876704de1f5c13987a7076a1cc440588110b4a156c40d863d0b6a10443578237053602ac0608111021e20544ff839b09ee0b1c407429b815220842d2881110161cc431e85b50b66096c4ab88ab0ca6179c39888110bd21a6c32385f10c821c3419e80a9104216942c2880b08da044c14d81f916de14842ab8b33080e10642ea858107bd1abe05488210b4a2044405873104e61e9c13787d704ea1d9c31e85b30a3a156c40d8595032a12ba31ec70b0c3322cc32585e704aa068c0cb85cd84ae02b445c455b834a2d342ad45998c9609522adc0a91042169430e44a78b4a0b1c4498397082202ac525448991c21c2a1d5c6550d92194c33786370a121e9c11b8756874f19543648651118a193c3868237015220840f587330e62202c40885a50c4a17642da851d067a1484295846710362abc40e84df0afe15442b385d506b6101c4898679010e0da4351880f06ae141c1fe839d096e168417482cb04ea019c1864381885229ca169c23709a20ae62a88b22855f06e40e5880c829b0d9423b40a981521fc2076c3af075205840518100815303b40a680a9055e165c40c827304de09d43d387d70ece0f645c080ab018202e440a89770f0d0abe0548b9f05a6203c0a680a90b2a07ac26f84eb103a206c15c82af15522a8a157c237015203b440c82af0e3222cc14e8175171d0abe07688190152205c5348731101620445a985ab0b5a1fc441382ae8573053416984df103a13ac40d880f0152165407688190e62202c408854b0ab6131c16c82e3102e29a42c082b90a8a12b415682c7102a0edc1b9839f0d261a4445886a9071611dc352841302ee1862169c0a901da20641c082370fe209d43b3817512a603b440c80a90fe209d43b38175101e0b4c1c08237073a1cc440588110c6e1b1c1d3881d0aa20a7432786550e1a1b242b3857f0aa20dac1b08b610ae212444e785d4874f053411b80a90b2a0b8c2448aa487032e7c05442d381520e04407881701da29a416983a705b202a440c8731101620443f882750ece05d41d58952891302a413787d704e61e9c0d28598875705d42c088e3073e29042b983ab0baa153c4138a7487571b2c38c43a7815203b440c83c3171d0b4e0a6881701da29a405485970b2a16bc5c682d3070308dc5cf42d390321d9c0ba829d0ece0f0c32986570c6e1ac423b847306b6104418680470fe209cc13787a70fae07e45168195042e250c40d42b98f8a08cc3f882af84ea1d9c0ba83c314e9082e190853d04032abc16984ac81530e0410080a9029a082c2c980ed055e0e9c53442af81da20641b0820b07560abc3528477102a05d424442af8152053410585930e660abc40a83e507ee203c17284dd09ee20743d382b909990abe35588b1015205341058593075603b440c83a7102e0dcc1578337101e10043b380c115790e9e1f5880f09ba13dc40e83a70f4d0e06054814d0416164c1d580ed1032101422b8381094e1aa435585cd1162205c1f583e5101e2054274841306ea206c1c58b6b055a12b2253c47708e205d420984a68b9b0de422b85ad0e1a2d4c2a8870310390e0622b83650b9a203c354840107ee1d9c40a817515e9080610583ab01da2064100880f08020fac1fb8767102e29a440a858106e60e042a8863d0b56124456c8b528c7b05d4398880b102219e431e84770d6a22cc300866b84720a7231ec731101620444134381901e0fdc40a83eb102e0dcc200876702ea1cc440588110c7a19ec33282df07021a44354882708ed18f62c085ab0a9e2d4c472871705be1ac4332847706d617a2100c0a9029a082c2c984dd09ee08043d346038a8a23f2100c81d05d608021d3c7f103c209a41d384cc84031ccc15c84cd05ca1fc40c8c3a704d102a60a6820b0b260eac07688190e62202c40880a9040205d40b781770ece10041f783fb101e205c40a836506e60abc2f486010bf2187c0c886030cf10abe20f82af0d4a1a1c1c546038b0216b420984710d521a4456f8999014204ca0c8c37306ca16ac2a78b530e221c5c38a88b10ce61b242b38191046e0bec1c7801900a90806398880b102208041b2836b06c2203c1f583f7102e) (ReplayFast.packedGroup 6 0x65c0d18ae516b124a613985090b3923763ab880f07be0ed4054892910411d5e1ef83b50152208420083fd0d331d9c40c839188421c4a19dc3df076a02a4410852b0676203c1f5840107fa205c3b38819141a108434487050b750cee05488210a560f7c1da82b306760fbc1f48767103203043ab857307210cee27480a9104214ac1ef83b5021e205c1b9875710320ffc3b386990f4e0cec450c27313951d5e15984e905d614ac24a837d084222843458689116a1c1424f85710b611c4e0608489018216d44ca857311b91a661598b6287bf043c2cd83df04ea1d9c06080a9104209cc3d3810f0e62202c4088699103a1c4c40d89dd101e245c0cb81a312d61d5c4b8cafd0d1d25ae30a8617118a194c4b8475780a60f4c054882106fa1cc440589db0232058c562899f08220e32389c4d1015220840d2848b1372191c45a852b09411a6627d85011036203c2dcc1a5122d0f7e087859e874f1aec17643798e1a22f440e857f015220842d285510baa2784541433b86762072176c7050c490a6e0d284a5131e2d520b2c4eb07bd043e389881906f2203c08785950ead043e4b5871310320de440783fd05da059440a83730b0202a441085a505361d9c0878731101620442d08aad04e61f5c3d386990182206c2dc851d0a621484293881d0aa22a144b88651074e228c0ca89b8950b1bfc38587050e1a22cc34485d515c62cca2dcc2370b4a18942dc8b230e161064215854f11662cca4b5c71310320de440783fd05da059440a83730152208414d8767021e13442d08aad04e61f5c3d380c109d6137c40d881d0a4e1474547452795d212b40ca82ad12d50de617680a910420de43d3852702ca205414d876704821f5c5428a8f8c4a2a2e57e870a950b02a4410851d0a6614ac3e2881b038212ba1bccabb09ee059440a80a910420a6c3b387311016204448b8a8b032a1c2c1d3897082cb02a441087130b4a0a6c3b3810f0e62202c408837d06f22a144078a8f04e609bc3d387d709ee0592547c71310320fcc2d08abb0e262a1440782ed0152208429387a709a20de41be85a505361d9c0878731101620440b2ca8b0e1628e42da86250a622ccc48984310ca602e430b81648a4f134405488210a06142440e852710352a2e31d85f511660bb414d8767021e1cc44058811046e014c2f38b6f161a18040d18b590bc202b408c4a858e2620641f98a850eae1682542c71310320fcc05488210b4a0a6c3b3827304de16543d387d715161c2c45988ed0f0e11145a78893103529d616389b107360654535c0ab04b50de6389881907e60bb42c080a91042169414d8767021e116c1bc8a6b04e616543d38a85101e2a2c37f870d0baa154453a881c9517189428e852b123e206a542c37908b602a441085a514ca207453a86250a3a14ac40d8aaf0e0606543198b6e94eb1c0c37f4a6b8152208438988190b4a0bb414d8767021e16843ab880f14ca207427d881b0a5618943858a6b0a061e9a535c63b046e014c1208a2d0fad29961bc845b0b0215445c14a258a1a289251cc5211471298e3a689131473169c2d94a2587ee1682507c54f122528361b980c11435241648285b4805b0094016820493e70d940a689f30d521ab4348866f074a042c17c4a0389a61282481c1d109850bb617688168907120c35547f58a5613a450944a987d6129e28685a085db0a6c3b380a910421cc4405881105da12a440d87f510320fa42d08aad04e61f5c3d3890311da1e1c2538815018212244b8c5a5128f18942da8b210a4210645994917928e2dba253c2371222129c07280d3101e203427b8b7f1646147429984af055f0abc3e2490385da1fd440c83e90b4209cc3d38aad0fae02a441085a50952206c14d87670ca2194c1d388a3118a18dc0ca85b516de26e4208880f112620523fac4a910360bb414d8767021e05d43fa85a1155a09cc3eb87a7046e0a7432886530caa195c45186370cde22dc4078903132a2052481c2c711260e5c20880ab148922de36484f7116d1fd60ba80a910420fac1f2880f102a0d9421087f5122e1e9c35588b1118a16ec2da851d0a6615cc3e2838b03822992254c2ed0152208414d8767021e14ac254881902ea25c41f583e5101e20541b28421122e240c2dd497182ea168455682730fae1e9c46cc237034a20ae3c5829c904b228c12a44a98152208417683e90b422ab42d282730951164e0ca8b6e85db165405485d90eae20842d28733104a0a6c3b385930b2a02a441085a50bb21d5c41580fd0482092c1d487d7101a114c23e847b05da1e9c2818509103a206c2a8857f0a5617544b8862485db02a44108ac5169e0e4c167881a853702a4410827505360ffc2d085a50eae236413a829b07fe16843ab880f09a202a441085a5021e1cc440588110b020bb440e82db0aa2149c40d85090f4e08dc59185210a62254c53c88e50baa15d456d495380a20da44a98a6b0acd149e29587db14721892176c29b0b0209d41ff85a10eae203c26880a91042169408787311016204427d850310361e9c29582370c4a2c8c50986ff0e0a153c1b4835f0d221aec53c891306f20e7c17685269327027c077495389ba0b6c17c4929902e0dcc40c842114d216942c085b50dfe1c1438486910d121ac44fe838a91fb16c4481847091c7183407743df834a07d21dcc4d30afe)))) (q (q (ReplayFast.packedGroup 6 0x982486c90d12c621941e1886292c70f3c1de886e921b1dc43ba83b70ee51e4611987c288fb05d44b1430381b60fe41cd420587c22432095c47d02560094097419184960aaa081cb370eea21943db85b910f101ee0f085030b420644126879104d2092c02084cd05560b941818401040a081c4c3807b020528ce2d2823f8852241203dc1bf00f608fa3c8c1e10a0613220c8c5030b4207840c881e10a061332181c30305c9177e3c885de91cb140c2d0463f85b616041df84590c7e15c42ba88e4937f0f842218b30934f217429e85430ed5258e02983d9023925763e1819f0f49256616483968b4f169c29285b2882f105c22b847291730d94238474781f60f9c1d74633883a18ca088c8a70c49043e054881f021e2054088881d0af613540638b5c8223043c40a80c70152207c08887a709de069412d88a30dde268a088c1110a0a02a440f87470afa205c4d387f08e8f043c40a80c70e8d12661e68a32821f22e40ca81a50f4e043c40e81110a0a12643b380650fe22386138895c8933126405c87478152207c12b88a30dde05fe2738588821f22e40d587c5034a1e9c0ca81110152207c2bd84d5021e20642c486f90c9605fc3b387338172095a0bfc06507e2204c39987f104e225640ff823b0e8e05fc470495984e2204c39981dd03b205fc5c48130929305ac335410f8152207c26a88b9034a1e9c0d6819d032a04440878731101620440b785550dda1be445e88b30c9617d414e89490ece01940b780a9103e0a74115857b0fe209c40ff81d112b125260b780b907b6047404685cc9173095445c80a909ce207a470c27101ee04ba0acc13102b204b245cc8a30dde2b0a39bc3950c570e4c05582ad1291126e23c80950bd10446054881f0af202a440f880f09da044424d82548b1b05ac2f4449b8152258c40f41118152207c40784ed021e1ccc0d2819d022212e4173849b102a18ac39b80a9103e2d9c40c857b0e6220442c686ed117a19640b3816b0ece0fd43f889f5102e0b6c26081d583aa18c42f4462b8152207c2bd84ed1172163431586ee917302a440f8737876a0f141ee88170ece27d43f8462b8152207c24d88150af606b40ce84ed0e62202c2c686f70ce6127405580b1017217843b3862b012a023417d82f9055a0b6c40b83e7072d18ae39888110c01127645182568937274c0a0c0c7138904460d280a9103e203c2768111028202e440e87a70ece08ac0ca87f103c209c413481ff01e6092c02d880c8283271456141118152207c27681111042050447086f9093216220a0c1a5035606b40ce87311016204405885e515861be437788b3118a0a7439b81410a4a18cc31541118152207c2768b67103206b40ce873110162044088816b0932162437c864b04ae02c445c4499815215e440f41118152207c14e85ef0ca20ed41e888a3102a110c088449789de06944df8588821f043c2b680a9103e1cc4405881109ce162437c86f50c961b2456b8255093a15a411c85e8821f02a440f84e706b6043c410848b103a12342b680a9103e1cc440588110b121be437b864b0d622b5c12b82550156031c05c81a5102a1d9c3d38497101e0fe42828065061a0b8c40b8395088620640b7836107822d7a24bc0a9103e15b42c486f90c96202c3988ad710220da42f4410f8ae202a440f84990b66125c24d810e893315b438587050c9623dc12a84990b11043e56186f90dde192c35c88c504aa12740874adb833a06b42f08ad98162095a56bc48f04ae02c406185e495ab06742f24ac9834a1292563c0a9103e13d456381e10f4d2b1e054881f09e6139c5974ac5803a0b02087c10f0b652b0e05489a3103d023e047808b08ed2af62bd84e30b112ace595839e954b0f942d04aa383361732550c3e5072914a62d385290b652a160ce82548e9b08e4298874c94230b6c1d24a0d8d220e924f9c4451125278612282471019276e076847b072926861f2815d075e03b40b083950816118a05fc0af017e17824cfc4191225263e0738910815302a43f8496b918a18d24a9c49f158e0bd2474c28f16091a7628485a08d331054319c5a90b6911562da85b3067a105433d43ab91620e2a1bcc4fb0b410cee11a851685a7115448941198d3a1a2a087c571093d02a655d80a90f4e09cc1d540a9815220842d2810f0232205446187670e62202c408833b05a608dc40c880f07e613dc029859b0d32206c48d881d0aa22c8c298852111d2205c1bc86330c82193c0fc8b0d0bce068c2e648e98afe154427b8237078e29944a98b3314f223a246ec0b902ce2306508825a916f10441ca4757815a095a34cc1a5145a0f7e412863485a7046440a810f067620641f9859b075609cc3d380a9104217044ee881d05a6206a19dc3ab04e61e9c11b82750ece02a44108119102a043c0ba829d0ca21ae419d880f07ee17044ee859b103a206c268852b034a268219dc23702ea0a74329866f0c6e195402983d906ca28b419d88b710350eae08c8815021e167c48c859d11820ed41fb83f3102e13443b3880f103205d41b2833b046e1e9c4e5881d0b060b6c22c89f2867705d426880a910420a7432a83ab0d92206c2958568823302a441083df076a04641f783e90d3104661ef88dd07fe1d9c087833b103624a43d38757101e205c1da80a910421cc4405881100a6030448b896b0232) (q (ReplayFast.packedGroup 6 0xafc32f85e88a2305d42b786ac86c305d42b784110a220d84356cb990d121ab460f451182ea02e461343618c52065c0d181a5046e05d42088c210af230a460a85810afe0a7412b86530cae02ac05686170d6225dc5788aeb08f211cc004836506c2115c60c8b83063214446084c298ad617444824c279842095a612c8090ffa113c3c24c2382be0a04124820f0f852e0e4348b8310c5308632486b1183f17442394b4f8ad62d3a60ec04512992e0e4218b830ff9306e163839a983321dc4448809109e2aa44424c1790e215143e64c1590d61e74227888a982711cc198847692ef20e44168789105220f41f2897690c321b43cf844d087a2182608c44f0876112c2ef4c0f90ee2a8443649f785662752483c50304fa241a49fc2730b4115864fb893f0ac130362eb8a169817175c2cf4c0985161722603c5db0b8930160b786fc9807174c2b04c0185b62dea5ffc19d0b992ff62ed890e8cd705dc3354bfb81d609a25dfc4d3177d2fe62bc88a897cb08cc5f245378a6214da3fdc07302a910be298842f0b750c962958110864711644cc431b8ff60c94191831b04921eaa5fbc17917eb02d412b4bf380e6035c0ab4bf18ae62b3a4f4c175046e27a40a64bef811e244a5f6c165160e075a5f5c41114e52fa64e1825497cf137c11b8bbe97cb14cc5914be3832a27fa5f0c5a50daa1b5c38688c50baa101c2da4bdf8b4a2d3a5eec249103d2f6e07583a4817f02fc3004bd9833e096a5ebc449051a172a28bc5e90462145a542ca850bc92f560bb8606972306fc5c84bd3885229225e8c6b913ed0d0e4638624867f114421f801285af0b5c183833f012e0d0a5e7c5d70892171a4bfc4e906ca25fa55ac52f16c2134c55a48f196c21aec36c84d30a5e08cc4784bcd87fa0fa41724a898a022a2254dc7e90fd614ac4b6ca9b12d92f2e43380c10eed2f2644081a50fd52f1e31d81f69387191c45588b50e0a270a5e2c3fd0a020c3a5e1c5810fc924ee2758a9b12752c6e58d80b50bc12b4656885e8978313d4088c11113452efe2a88ac2977b229412d4bbb8af219625dccb4d0b752ede11b87a2976b17642cd4bb386ca1fd25d8c2370f6d2ebe2cb84e90f712ea629f8ba8975b21dc43883a710e52eae2a4854100252ea62a38012974f1ee43df83a70f75243648684eb09be2202486c7b909a61eea2cbc4eb09ee2122255c59704e609d425584fb155a2432255c4fb099a011425584b30a4f0b2c5ad44ab89f6132429385d90a3212ac2a1835900fa0dc4187802700cd149e27d82eb099a2cdc4e48aad0fce149c3ba490d84c609fa293c91f10ca243406083730a4d2e9605c816712ad2e8e1f7840105c9272e13c89ca869317141a485c6973f15ac2d9470180a21c025cec43b08962afa5cdc3f711252e66060838c815f02bc41f4b9793f617242a18abe972b18bc0eb4941856625025a1c261048a2d0a5c9c2cf0731054e09c8152972301cc1104b8f889a10f455f421b84a21ba2106c20d04352e361ed89909717181430780f097131ddc42b88330e9e22143dc8b878c7a16d25c1caa910cd0d1641488510e8a069441286510bce2d341a2462984aa22ac329869a8a6f10942dd43458b4a169c31285b50a6e105448941798346065c2f241018c5205e2006c3a901da05841a2800d02012d6609c840e928306844a049fd808601142654665884216942da86ff0e1a2d4c1db869106e6160422c839f0e0a1a241c587090d6227f44cc8351007211cc23880930bd219942a882de85bb137c16e4b3f8472298a293c4fd0a4d10ce1a7843296532bbc59f449b95d6126a4a0c4f712812a661a78a98941f0d4450748278696209a169c34f05a529e601c8b5894cb0d3c53c49cf869e273a184c1c7061122be2d68a648f1f0a9445746098f1e2ca20c3c609030d1f6e26987da965b15f44b9471d84a21c724fbc4d713ed2c0e13988e48413142c104407b84e601ea57cc3bb16050b8601e82e090bb039c596481381b22be23d5c8130f551dae42e876a951b2a3440f49e1848627821aac04506a90ba602282e885cf0114173481f8152207a5c0c6071539046608c838e87570eac3364b7f858e0e5a5bdc36509ba0bd25bbc51d0b750ade15b81ad0945237e1e388de87230f3c1c8429b8a560a6a5b9c3b507b20efc3bd89f510e9271e26e82db138d2dc604980910ac9271e34888bd138e0e8a184c50b05960c241a184b6943b093437548fd83c216c2304c50b0c1119be163850b095916c627f84cc864314f42e2417389d20d941ec85a50a5616c447e87050e0e1c2433786c90d62158423c854f02e62872100c4c7154e0c8428c820085cb01141724b65849202a25b1c45902992d860d5852f12d92d7e55283e50a12140c173815d01fe0c7c2058aa1016e0e4a5aec52b100614742998aaf03821f0a5aac4dd0aa218fa5a3c36702ee11e2597c36708ed2cae2d285d4868b0e5c1ca834505a92c165bd83a295fb2cac1d1430980be0b2c1844af58a3a12b2572c19b0bc92b8e299862495bf0e2c06482be95af14742b2420980be071c104434386860dc2241c16f0846120a492c3fd12492b0e2958b229477070c51d43478822171a16bc34705ad280e2a584ca930f08cc3e643a78a560e9c4c340d5872a0e4c06a82a8930f14ac4b6c48b1405120e241847283d325b40f44963851e) (ReplayFast.packedGroup 6 0x13ec1d88b4f10f10e3e176826305d6040c1c783b1094212ac32388ab0be21c14312851d0b262aba255c58104aa095c46a819501562abc55082e50f9a14fc55344a18ad610442228441086e16d4385864b04aa095c46a819501721e04557853f0bbd0ec61768581020e0ec44558b8904aa111431443b184c60bac2cb8053020616042bf81070ca61c142f38a7308222e2432385f1169e215c3a782370ab50e3e08185af05da160415f886f06c30f945da42ed87620bb442b874f106616e443342ed85da098c029810309f60d844288745105208dc27b861b032a2abc28e863d0c490d862b780c1132a0f4c32488ab0d1a1c141c78625055a2bd2176c57f10b220dc3a9836084c7040c15f85810afe098c42c88370ea621cc43d884b05da0d862dc886885db0fa45a78361110227cc3cd426382060afc2c083b10942098c416874910a62114438850107fa0d842dc879510c6111453a891f1156147417642638b020afc1d884a103d615e4083825307d212ac13188410e7a208c1b0878d0b72210c2228aa101a603941b6824f103d16e6081856b132a22ac3298705128d12ae13f83791005098e28083e90b42098c52644a190de2004423887907d60de4255891a87632d3c081c5790206080e5ee88088207080c15f85810afe0ec4081887b0bae16e4250888113be212c4ea8361033e1e6c3e882950a8a172a250c57f0b02040c2dc82bf10f621cc2eb8b4b09a215b40d282590c8e22d4250851d0b8516e605580c112ed040e15f81eb0b02041c338868b0d960e4c356886510022ec4060883110f2040c0d284eb0b72096442386470a020c2c2f889f090632aa427d84b3108e06544ea46ad8ce2160415f868b0d960e4c08385d7169620c448d84d110fe1ab442483610f32275422e8295179d275612c863916dd21fe2eb85790ada069443f884301820d8412c878d0c8e22d4250851d17ae207a43fc1a500a608dc30d46cb857e160443785d7046e246c2cd887109a214040d2884500a6186a345c68b07d20f941f58865108e16e443c84fb0966065448b4671857e15bc1568671076a1b2c1f483e510ca25c44ea46cb8b021a2e4378bcd07e60ff443188450b7221c4100c4fb040119c615682bf0b0215b4338886f0bae246c2cd887109a214040d284a3108a27e45b74671857e07ac08382530ce2200413f8c0c8ce30ab415f856d10fe030452f867115521b2c43c467186fa15bc42380530b720f4c27b887913aa13ec105868b154e19c416c82f694bf0df42eb88311236257c168487f855a0afc2b6824d10fe175c5a58831123613444df884310ce08dc02981a5145a27e425149bf92be26fa43fc865154200bc12580148bfb092c37543b18af20d165ee880684070afc2c085790ade104410183b5068a17f443e8443076221aa2fec3b508220afc2c0856f0bfa21bc1f283b110c917f61da84110ade0fcc1f488630763030451a4345911621fc1f48876840710442c0857f0af215bc1a28203111621dc4448809046e0d843cf844510da030452f888506f2246c23d83b10bfa213a1d8c9c904ce0ec252fc0c1034a13ac2dc8a67109e0744526c5011265080e2088443089215fc2bc820306c21e72101c5d70b3629341b082030f1929360298a4d046e297a526c86901820f4c5264a5f8b36134448d861b0c5307ac1b087208c370f7c0fc434588220afc2b7887f068a0d843cb844f10ca03042fec3d3146917460188b5a86c302e449788ec868b0afc400858110de15fc43d8b3714be03fa15fc5810afe15e42338175057e0ed41ec83cf06c20d1446c8b82868b0d1415f83cf07b20ed423385810afe2ccc20885d10bfa0cac21d88608bfb309460a844f10ee22245c2884e8ba305d405c85d10c52095c0cf81a30c9222ac30d85f30d62194c0a48475053a179c19a834b03e217f401c8114982b30943cd87950f1a2e1617180fe966715e42bf858108ce0afc1da83d9079e0d840838b3317ba1fda599c5810afe15e42b68b9b07260e5415680ab103e2ccc5c288710d9706943654b8585c609244d04b3384a615b45e488810d97096432388b509d6128a1b0c88710ea201c435884d12aa0b8c02083a901fe102c3654345857e0f3c1ec83b50af2094c1a2885b10721d54435884d0c7a29cc2088425082a224c4c48883104a169c3288b32868b0afc1e785810af2041c1b08b850822109420a8429171222ac32987050bce207c60785a7068a18241278c15105a1d244298b32982b2a8406980e504921ba2607c24910052e2612a8257034a1ab25c2c5af03d615ac2da8b890e162da60d2859886c30afc1e783d90afe0d8442c88370ea621a4425863d133729cc2088b9a86c316bc15f83b508ce2da215fc1750b0215fc083856b0c5206540d28361057e08dc5c2899b13820a7428e86511146095c05586ad155e25da5c2c2bf0c5206940ca857f0af2221c4358883136221342e889e893370afc1b086290b0215fc129899b179221a44bb80ab17362e14425499b857e0d8431481a50b0215fc2bc899b17972f74401499b833e06940ca81eb09f62abc259899b0a8a14f43e5895d154e0b3c5ccc04516b5266e6078c1901562e124bbc873154221a2356c0ab17962a8443842bf846e05d40608629034606942b78511083e20ec32886530cae22c430b86b113aa2bc423e899b15d6))) (q (q (ReplayFast.packedGroup 6 0xf9c4bc43df82de242420643b1851617121c5c27104d100b612586eb005a2562176c08b03ed078e0f184cc83b307644b2406f838e01bc0194225844a0edc1e58844844b218c1df884283cb08dc4db402b97ba201c1058a0300561d941f781e504fa23920f2c20b03ca280c3d2822509a213ec28088030fee06945a7880907621ff44c68984844b1e9410581e5140600ac3b28b7d101208dc5a7880315ce1fdc27b85cf09ee08dc3fc87f30e5a0e3c4a382550c3610443fe88ab00a22a8438280db0c4a28e43c285310c66244a105c57f100907963d281e51002280c2b784d109f6140440187f7034a2d3c11b8365044a20243c282ed07960acc4a089850f861afc35d82950d1a1b641c585df0ad107960f287a500561d9450183ef0b3620042ec82370b5e082c40181a509d624cc3fb8365044a0bb41e582b3130a1afc35d86730db20bd44df89b685db1ff461282ec844b05bc415420b846e00ac3b28a0307de166c2ec88010ff21fcc39689c909921fdc2a584f706ca159c36480a904a2093c37484cf10f61ff20f2c7a503a2079426884fb1006069411b83df03e907960e887a5046e287440081d114461e9411b802b0eca280c1f7859b0bb202a4128824f03ca1ba411284cf0ffa082c4d58785051a20c41408139172d288e3d2823714062b9c50ec803034a0f7c0b24a038b021ffa4fcc27103c209a20c3c4ff030d27de1f78b0293e716844f8c5030a1a0b9a4c2c56d130927562088429072a036c3ce49bf85b2280a4c2c4f1153d25de17389f48b9f0654557851d0b9e2c8a4a3c237071e0954415861b083210ac455808b0e0a298a487c1a510e121fe2bf858110e521ee32a86470cd6095c12a85e9016a05e2267c02f059e16f42564355899e0d54264486197fe0952418c43f08a22afa3e8c4ff135a1b2a00ac44b00291cde27984e710911b2e0f086ad0b611b1e1be8c1110c11ab612681908763110c1f083b0802b0044007801300291a2e15484b28cff13e42778848839f003c0e7467185920aa2321c03b15a1028e05180e8808b08dc022463d85920e6a315c24b143918a616480e5073517be14a8aca808b13d42f74041808201141d740438082010c134460390ca11243c945df8a3a10442e445d183a209a22c9c2331075156e0cf89168a230a5449840b7888602da006c00d075d117652c845d0f4112ae1718a82881b15ac33f433f888a099a18dc31b067d0fa618d8baa868f0c6c5d4400f8636003a008c31b0021004e18d8012810b0c6c04242bf818227ba131c025073505ce12488068207176c1a3402b8af200ac1a240ff851a243a017c393005e0e5205bc393072a257c05b402b81fe00ac0818808805703fc01585810ffe0f943fe80c107d220041da8172820703fc01585810ffe0fac3fb83e910020f943fe857f100a040c3d283b50af215bc2b6817504c6017c20887c3103e180c14588030b9213a415989f70a3a288a0b9c56f0ad60afa07fc57917b900ae08185810afe03fc0b988050ffe1e943fe850300562df440482d7932a22ac3828b5d0c4900ae07f81730ffa03042b7856b10020f3c0158809057f10844c2402b81fe05cc3fe8801079e15fc40281030f4a140c2c087ff0af215bc2b6817504c61044211881f0f0a0a342e4851d00561fdc02f87c30c06200c27482be80bf08cc321899480570a3417183a902be103416b805f061600bc0158154881b27ec553417381fe040c2bf81730f7621a42558273081a302c444852b151d10362bf817310f603fc43483cf0182040c3dd827309561604439856f0952212c17389f7075e1a3c07585f513dd081e04b809b040d0afe4fb82b31445098e1e7851082e7040c581816984921e9a07fc56b04c6104407f81690886111440481730f0905a607f81030f4a15fc2c0840d100a140c2cd826308220df40838801134217640ba82e30b5e1fdc61283d90172164a07fc2630afe1604081840d057e0bac0b487bb05ce09cc0ae8919081611ec07f416984c61044081856b160605a422184450f7e1dfc0b9c0b9149505a6581857f0206160420682bf04c6156c20881030afe1ebc3d487230f6e0f640b987bf089e1dfc05c81690b27291432482568ab7156c2cd893f0bb21ee421d85bd01fe2abc25680450ba1098e2bf8581020610341c98263154200bc2bc881f014b0294250c24f0dd1098e2bf85810206103455080ab0b26098c3dd84ab04e624642eb85df1111098e2c981070afe040c2c0840d1542128417580ab04c6125431e862b0a0618a231ec3930bae26fa315c59b127e175c314c7bf0bbf14ac2dcc257119618922c9c1070afe040c2c0840d1542128417585930f760b9c13983af00822d7a2c9c57f0b02040c2068aa1072600bc08384a105d6098c24a82d5063e2e6407f42638206098c2adc50309f61ee2131c57f0b02040c2068aa1072600bc5528b9904c5128615f88050fee0b8c07642bf857e1eec425827314490afe2508aa5127e0afc3d644ab8f762204139869c8943140c28087ac881b1ed44398b030ffd0ec62b68736871f103412a42ed87ca15b43158aa0857f0b8c131426787c6224a131c3af04ce1332081c579068a0afc2c0857f04c60bac176837d071e21cc402887b05ce0fa41d7804102061b1c4bb41038afe0e3c3a9883710b2040c2b58411170d0e3e08182bf071e) (ReplayFast.packedGroup 6 0x2ea437b86b10e1a214c5e98aa90f35214e22c879f1732213a380c79317a621b20a7c123013e0ed4083814f0e521f7c3f587a30fde138c27686ed0dee1a4433988530fca11644eb87e307f21f7416d839f0e020e94471c37b11c617a24ebc4210249214e3f783e714be1f8a0a7c123013e0ed4083858b0dda1bbc348870d118a053c3dd87af0f521efc2d28a5f0f660f9c1fc87b50f5a11645a982db0aa60e9422a860d1691053e0a783b50b161bb434888530e9211645d44853813e048c0a78a67027a0ed408389d707f2295c506835110b2214c420c63f1081283608383b5013e04f453389d707f2162c3768691054a1bbc4628a0d1096222457a8a72941b162c37686910e1a04f40838a0d155209245344aa98b4a2b3a506c2a510ee283442742a585460a944168459073d283622c8bb493af162c37788c50dda1c34348886910da218c42888290b4a29cc22c8a7716a6109420a83a10aa619e43058b48829f0f9c59c8a670247198c0a7812301f603ac04f83b515521eec3d187b513ae11641fc89910f5a1bb416d8a0c9553048c07d80eb013e0ed45e1809f024603ec0a78aa904922e1a554c3b506fa0fe452b8b2f1755053e09180fb01d616141da814f0f6a1e9c22c828d13222aa4376869115f12f0e3f587e509c611642c886ed0d220e9457c82db0fc60fe43ee414f824603ec04f8249029d048e0918662925708b40cf838303f21b0e04581008247027c1da812304921e9c0a78b8706fa0fe452b8bab165e1f5a0a7c585076a041c0a783f914ae164437c864b0d860a545fe414f8b0a0ed42c5892b0f8a205c3988815103a0a540a74b2f876a295c2c886ed0d2211645d486f70d62041c5e1816f0162280457582350bd22cbc30682a301de0e925e1c3b514ae1644376869108b22ea4083879b0f121e345dac2db14ee0e7a5d5c5910df2192c3f2874910a620b43ca80b11402199c40c4ba9807200f41d24b9982da2cba5a7c7e50f2a12644314b1f889e28fe146897a9257162c37686910fae204453488170e6220540f38af88a2f15dc30283370c1e264a0f3c9910df222cc5a4860d0a2d053e2718103024b1bdc3588b1f0dda1a4422c892b15f211cc4c98177169d048e2c2809f07ce0fb41738123049609241d98a3f170e0a5413481e70106118c21f897a82470ed404f83ed14ae164437b86b105ce0f9c0918125049a092c12483b3147e2e1c229815f052a05440a7841100e611c41b2836c9713151425a4b878fae2e160628814970710fc0a8409f8482027a11fc5a508b205bc11f44ed876a2642191c877064621b21c1c22d05390ade37788c510421f1429c881a813f198c1c1809f1445032e3768586813f2f740f08a45076a162c37c864b11c20b942d8809f0492043c40d409f876a162c37c864b11c21bbc35c86ed0e1a1a440f08585020e291420182e506fa16c4124881708b21cc440d880f101613b41aa85710ae619f412a82b70742067404f80ca86ab11640f085d50a960d52470c0650a0a23845b5c19504a92cbe2c586f90c9602c433385e882db05b45974b5f96922d3e302860e94ef162c37c864b06f619f412a81a3032e032a1c1c3830cc5206611a85e88ccf05e412a40b1816219f2331c24910310e0e5ee84b9076a0e0c17583ed07f2199c39487d90fbe1f943f1845906e6162c37686f70d221ac428ac33905be198c28a8b4f02ee29da5a7c4731826104c33c45158e1a16ac5a985150bed199e1c183f90cce2ce612488148ccf2f741da858b0dda1a441f682eb0972041c59c87b508b20ce457c82df0cce2d264c9867c96730ed41f68bdd0b161bb43488b3705d612e41248b490cb208d459c4b49966e05dc59cca77102e0ce622c833894ef0d3453b4b37807200f4529874896671fbc5e98782961f1efc5e9877e94b312644f5ca5f0f3d21ee0b7882b846619621c1c82b17ba09243d383b510f61e1a062c4990f0d02ce21188b113d60e0c05980c50332179243dc16f008920ae5ee8a5904920ed42c586ed0e1a20842d28a4915ba1054212880b0e62203c43d87a68a27144c4154af5882a109443d4a5997ba296414a828d147f1f5c1da8a3e94b32f741248a59102a16145fe4aa997fa1eca547c0db137d29665ee83b514b22a3c5334a9f84922082547c295051a1f5c51fc7a7140f162c37c864b11aa1f12246c2b30d7222c40d2848c8cff033406b862184960924406448f8cfe281a246c4a3070628fc246848f0c410e0e15986b911620e0c4f24a838a7a301a52ccbdd14b2299e1248a639042297e2d28b3894b32f7412487a7101e0ed42c586ef0d7222c42c28a58940f1f5c503881a94b3176c2e385c5082210fc28e8b4916d6206a522c0fb13f1288e12487d6943b05bc51949d78f6a1ecc3bf84591319273606680d70df526fe06680d70dc926de0cf825511561c1457149a5914623524cbc7ed10d626361b98482930b190446a4975845a25d24b2c289103d25862d28421169a16d2498c5db126109be1378a2e92b300ac5e1405585ee265c02a46cb81f60f9c3a389d70555061e0f081870d95120e0638482928f1524110493388722afa43dc4f9139a1bbc46286f9116619ac531482b8cd6244a015c57900551b6601782aa8d7f13e44e6468d859e269230dc2cf0bbf072c25a45818b0221da2e7c0d7161d133e0e08960881b)) (q (ReplayFast.packedGroup 6 0x9b6609889d122501a6124881f049201a4005826d0156038406f8697102e0f0433e87d684db092403484b9001609b44a589390ba22cb43da426d849201a41be84b90016252c12083010fad064643b83810f2901a61248069103e064428d8815020e09043d38817024a1f5a0c8c00b01f60ebc1208b8701ae03340c8406980d209961248aba82b709043f6406980d2092440f88150972002c08383cd023e1e9c0928816823f03ec4bb83af025a01743564069823e207c132811f10d601a406f80cf049e1baa034c265023e21ac005815b01f621d40348459111616945678711118a2754539415b84ca047c435800b02b621d4034888b10d609b43f684590f7a2aa438886b9118a29cc208839b055a0dec24584d90ab10dee4358883058e0dea034c11f04ca21ac13687bd0016041c58f879d02de12c4328865711461ae4358886b00d2139426c884d16fe220a034c87509720ba443587ed00d22dcc4268b7f13120952034c16f08b21d5441c885b00d211cc426841107360ab41638883131225ba0adc4b902b5047e132826d00160924205811f0fae1e9c0558abd0df21bbc40a88b30c96231406d878710221cc4405810f0a2e096c42080610cfa206c0ca881707ae2e242a284af075e0bfc407440b849209b43eb824904ca12e4005840b0ba21ebc3d487230f661efc48a87b5129703ec0ad45d180162af449c80fb0ba124e6376870d1042169456e87311016245440b45d1957a1bb427185d088170924132840b01f60c063d38abd0df2205432583010bff235449c440b84921e9c12482650972002c2718abd0df222cc31d85ff102a24e40ad83018f0e2044398880b00c2205a0adc3af05ce0eb41ca839708160c04231815b025124e622787c5052a25ea491c6ef118a0e02030c16f08b20f0459686590dda1bdc38686b108ee304c44e8060922b11641e08b2d14921bb437c86f7084a105438688b30d622cac2a9891302ee0a74471c09508ed21060b7829d046a0e0442f883d0eb21b4e2f4862195b2199a2e8c5d1075d18460b784b08bff08b40cf838303f2058c369426597ba0994136837d05e309245c380d7019a0bc228bcbd90f89099613283cd17b90ece0cf896084cb09941d944bb932e1e721d9c5ff17b904962c586ed0d220ce41a6845915f22ea41ce82a50dee1ac437788b10df218ec386837309c60494471841f082612ec04785170766244a25dc413083e138c16d834d08b207e40fb81a5034612ec2ea85ab153a19ec308865f132624e22ffc5ff04da288c0b481070b161bb43488339069a116457c8ba90016210447186210252058c32c462180ba093431048e3846a2d7a420c2db0d2b092440745ff8bfe275a2e8c2d90ba117fe00585ff001603ec5ee858b0dda092434a46978d5a27d234ac7a709c617422ffc2d913e917462a888bd0e1a12f42b88a430ba915d64c082f6884f06cc0ff823b047a021208cc373056604643ed439f94ca2b3a184c7e50fba1f8c3c184590d29002e5b2800a813f2d541b6400b8016198a037c2cb00de0c22005c241001500fe34888bd073e15d42e884c08017002c01f886b07ce210404f888712460dee5aa884c80d3116416d80690e2e1a5c35883a5073e05b4471406982de116416d85ff074a29041cf857306f62d4c07785530c16183c30f86790c0a04d421380691826051c31386b48bff05bc22c86910d52105c0b68c130bfd0ece2a98b52807f002c04f803f07660ed41f683f910c621a443684590b4a100e2c586ed0e1a2b3a1d9c03f0016027c1da8a5514ae048e083824902450d9e055867c8247048c40e87d70b161bb437786910e1a231415288210c4a29cc2d28b2b16920cf420a8add0aa617aa01fc00b013e0ed401f80eb01f60d9c1fc886310d211642c786ed0d221c345f883a086cf0ed41a7c249024f29a4091c81d0b161bb4348880f1422205a01fc00b007e0fe459c4061812a15dc4c18912807f002c091809f007e018422c8457069e09c41da8a5510e61f943a4882d108a1e54270816f0b1602c437686f7117a1ac42e9826903a212fc248867d1532030c23c84271295018601f8453013e0b9c1d98403163e29a201fc00b013e0ed401f8869109620742c586f70d622c7c3cd816f029900fe005809f076a00fc52a858b0dda1bdc34886b1054a09243c3816f082e2bac23b8c13101e205c3988a8d06ce245431f403f8016048c52a8403089e093413880db00c200fc4c28126807f00fc02d824b0e1d01860308181024d29561f38b389437297c44449eb94be21da4e6c37d169e27ac24c86650fdd031652f89cc80172f741da800b018a027c1f680eb143621cc22c8af914aa162a50dc58f1436295e22c89d694371bb43488af913af092440b40c580162f7412480c50492092c126812300ca09c44eb8127141b035c40649d7824609c40c0898582f6010c4c2400b8246002c124881f018b03143eb467f8fd612643cd400b8cfe0df420180fb049a092c124880d04e2002c02d8127030205ec4c2c08503ba09a234ac2db02de108c34a833882470904091485996aa21d2429c9610c0217a40cb81a302f22c6c1bb8a1a908321d41fd8862829f1c344c2412397ba198c091809f076a053c59983b5161e0ed452c870107f2295c2c586ed0d220f9c1528bab10a60d44420885890a7162c376869108b2) (ReplayFast.packedGroup 6 0x2c3d2809f001602cc1f783b50f0a1fc43fe87ff08b20dcc24181268167002c034809f00160ed4403872d0fe61fe43fe87850a2e05bc24c84230dde1bdc3ea86b111f211643ff83ed0fee13e45a385e90166200c504800b0f860a44498409f8016200404f800b0f4a04f401f8124808706ec021412587f60f9c1be83b5020e201c39687f30ff21ffc3ea84ed08b21bb453b848f0d22183a04fc00b1002002c3d2812500161ff41f787ff08b210043fb8ba3076a1fc40c78803024e13c43fc87f30e5a123431a86ab0dae08dc5168a71013e22e20c7c7f704022d54402412580161e9400587f1024a049e12187d4824b002c40387fd0a2e1bdc35886ed0d221fe43f9872d076a041c09382eb07da1ffc22c8373024a1452093c7f1100e1ff452f8809051a145c37787f90fe61cb43fb84f9091a200c091c97b150620c208fc00b100103de09c8b8281e71334263818f045103ae0498100818b03143ff40cd8a8a0ec2062c80516aa1fda048c09111c5027e0288b8081330aec2514069900e1ff452f880880870734374403f84861fc2016c2cb0396173a005c24116ca198c5ee806903b200b4034800b01320ba4021803f013e0f0444d887303220194030870510e223dc2aa409f813e116406280650245031604f8459018a264437686910dee1ac437c864b0e1a09c406680eb074215cc12b8b53015604c40b186590aba11da066c27106ce04b2062c783143a1fba04fc87717a61e5201fc9cd0a3600fc3f14043805a026417480690016010c1e0851b113621dc439806500c2169443884d500df14ac4544043805a026403482710016010c04f80c501d601bc032834e80df031407b80f301d6036c1388131030202140ee8249024e01bc4478587056e109c11d81ff037e2032062c0db04e204b402d8b5b072d027e04f845904e208d44c886ed0d220a942888ba9019a019406280eb06460e941a68914818b09c412580c4819b213c52f8842818b04b406289be813f27ac431409980d209c400580fb023e27d404f804304960b64173806504d20744097830901320332097c92d01be0aaa01fca590e0100b6097800b00d200fc1388a4503c2079c1c588750f3a03cc22c816f04120d541df884d0a0a00b21aac87508b207841c580f301d60d543548473082200bc2fe435588b21a4438683a10ae60d520f3c06903b329144eb83c108b201a41388a4503c2264437686910e1a0d542b98bfb074104be0058069007e29145ee89790a36264437686910e1a275c22c83550ae60e8407589f8819b219c3f484990f31027e138811f019a0762030c2c70a160c2a01fca2300d2027c0f3812f007e01843ce403f807e01843cd403f807e0f043ca80618492043a01fc5550dda1a4426a8271054a275c22c803f17520182104c86b076e12ea030c34d00c209243c3412f80d209c40f380fb001604bc032826903a2027c125820913ea0b645ee83098bfe122c26a858911e613020f3c069025e0194138800b108207644bc8bdd04e20194420851b13221bb434889d708b2092440a8af901d6092c506812c825f027c034827100160b9c4fa81e7025e0924112c10f0f0d04be034800b05ce27d44bc812e83cf1fb43f587dd0fca226c26a82db08b2079c2c3412f825e221c42c884c825f089413889910dda092440b8459103a203c54682db007d027e03482710086002c04f8309025e0ba429388831102215c3a788330f320184438452780ca142c293830a825f0194138800b049604bc441879904121fa424c8866841303ec49686ca825f09c4021809984e2019407d812f04d21a5c0ee83ad01320822184c00b05ce27d4124881b06120924126824b0d1a2032184c225116e116425d85ff061209245c248b7969e21d204fc06904e2010c005809f00de18fe124881a83b309c408f89f50496035c155406f84e20194420850b03b2253431f80d705d201ba420c0f3019a04b231fc11f13ea035c0668c1c813f01a4138800b05ce27d404f887111062204424845907821446270899105b6079e01f86ec813f144400582e713ea041c4bc85db013e079c14685c70b8a10fc53089a683cf1f5c40e8a8d101e205c112863f06a2207c39887c503ce049a04fc841013e0c6e124881c813f176c04f8b55101d027e146897b0692171421f853d0636003c008809e908321d4422886310e6261c2a88365147a274a261ca37098500fe3488bdb007d206614587c08dd71e6c5aa878c8da708dc5d9406996ca01a433146ad870219fe38585d19166192c1bd406997ba05a41208068846b286c4344069949e092411a8069020e1be4459864b0fae174440887311016036c1bd87868bff19fc434423580d2002c11a80df0d2d0bc637c8588846b0bc4034c169149e090437c864b11660924034816f053a08d4408873110161b4c3eb40698dda1c343488249020e1e1c03487d70bfe208453185a515ba1cc44058a69102e0f0453b848f0c1f2d7c1d045ff849201a43eb86f90c96041c2ff85d18a361bb43488815091e2cdc4088a69102e18144cc860f1691123e11a81770cb101a6124800b00d2298c40a88b70dde2314539882080d3002c4bc8249102a0f341248b87001601a451189f5103a0b8c2478a070a23176c288455985061f4a28bc3cd132101a6034866288170a1c4bd437b8c420c062c688190539))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c058816d0c0209540d4819b0bc100a6403858b0dee1ac42ed85c7082200a2019c00b0ffa002407b8033024a03dc019800b10121fdc33283cb0ffe0fbc059814e81bb091406e8b1c824b176446740b3801600242108a730e0a1c24358868901661c2c325827d0d3a200c3fc87f30e5a1fdc4f28b4701922a142f440f78066002c034409b8fde297c3f6407d86e201f404d81e9040d037606e8a3a810702d40414071851a03da019c00b00e20494038800904fa002c3fe80330f8605640bd8803035604a425387f682f709f434e41598ffa0fbc2008ba30ffe1fdc0c78803035604a6297823312fe20d2091c1c7025100ce038800904fa002c3fe817b0d3a200c019878502de108c08287ff09521fdc4f686870609041622c83b7131900ce005800900e205ec3978123036600cc374824f0151016e0ed84cc80670a5413e869d00b6035c0398159026204b40198181020a0214254823b128e0b420d9c1bf03661ba20bdc7fd076a0fbc3ff845906e6120c3c2817b015210045d183ef0ffe0a540c7824f04a21ba402d80d700e6087c019883105a206d62a485c882f706fc0d986e902470944054407180161ff40c8800b100e1cbc004849902461e143e182950fe2093c12886e9037e035c039821f1062055c038817b010a064e11d820c8297052c12381b503861ba20a5c7850526091c5a14123900e126428b87850df2192c3f8828d0246234c4014129836e1ba2053c19b04a9002600580091001027e1df84e505b62aca014c459077e22e2004c00b0f4a074c0ee800b00121cb43f987f910121ab43c2400983ba002404f800b03261fc440481e70e5e036c144824f072a0e5c5c78251041e0aa41408029014e052c09441e7936e1f0a0c9c00901b607740c9809f00162a84020839708221fc440482510b4a16d4385864b049e0aa434688cd1005077600587a50326002c092800b013e00244bc878502de1fc40ee88d91005077634681d9849e086a0e9c00b0faa002c01f41cd8dfa1eb20c9c00b0322002404f800b039a002c3d2809f0012064c00588070e5a1fcc3fc87ff165a1be42e889790f09064e0058009013e064c0e6c7a5100e1cb43f987f910121ab43c280db034e125c40141a7872a0e5c20882c714920f5c3fb419380161e9404f8009001625e4403872d0fe61fe43c285d10df22af435f8589100a1fdc2778ae71005002600580090f49057e27482b307560bd2059c0b5107d0026004800b01661ff2092c05d0fa902ce0058191046e26aa021c28d159610fc22880730396087c00740098166002c3fe8785013e00240058043029e202421085a50ff21fcc39685b50e1622cc19d85a5084216d4385864b0bd22fdc4b0404388a611643ff845700ba1f5402183cb08d21fdc2e98237024a200c27585670daa22f40e6404388b21ffc02e87d508a6115c3fc87f30e5a174c11b8125100613ac02187f707520b64171880509160b741b586bc824b08dc3f887f30e5a069c3e1895d0b321b840f287f715ce201426f8b290ace148c413404389d6123415983650cda1b5c17d856705ea01442a882e08013027c005804307961fdc0048125029f1f5413d8a2e824b202405483b304a21f0c12786e9005a200c0d2896080130f2c3fb83b70ffe01743ea87f104a20a3411b814f1006064c3e1824f0dd2005c00486cd039a057c61188310249002627581a50ff21fcc396864b0c7605940e88259016a0dfc1c38a4d100a122c49d81d30946147c29680090d6e0c642d685f6832713ac0d282370b3214bc370893b0ac620142a58a88829f08dc3f887f30e5a069c57387c312ba20140a785990aa2137c56786e10b5616b4413856680bb090c0544043813e002c02188030fe2064c3f881270fe20a3427582370ff21fcc39681a500ba104420f84130b92147454b86e10dae1b7c31d86b90d6228b45668bee80bb069402e85990d6907361d482d905c60ee4402405d834a1fc411b87f90e5a11cc02e81770f8617a42cc8631134a1b0431a81bb89d614bc5b08bec80bb093c10d807301ae0a5423984711172058c1ad87f702ae017441881310a82087c1d880310b2a0c3a021c00b0fe2010c0c9c127101210842d287f90fe61cb42da89050e0a05dc344885281070ddc51a40438fe2041c021828d0faa064c3ff81bb08222e5c56589fb02720a041278b590422020c23241bb86e612543fc87f30e5a06ec35486b50d561a444588999071a02d406489930c1617840cb859883770dcc3528473117205dc5ea85770cd219840dd86930e220ce456782de837722c456f849c83271fc414680430faa1fe43f9872d034e1f0c4ae822d029e166435a86e10d4a06ec2088413172e27ec2e481390a3a0a0454b824f0326134426f8227099220120ddc7f90fe61cb42398177117215dc3fb8acf15ce2012021c0d904f60a4c13082470085069e2a28295049e09442e486e91062072c039821e816702cc00588070ffa12640c8c03f0fa902660d38098824b035c3fd402d80ba00b2059c00b00d2002c3c287f10486002c3fe87a5100e145c37c87d501662da440140b38fe20a34091409f8016027c40040158876005204fc00b0f4a002c1da80b307f60f9c1fc809f0f0a05bc403872d0fe61fe43ff87f708b21afc37c86f70fe222cc32586b106f611cc46b87d50822102c40440b3823e) (q (ReplayFast.packedGroup 6 0xd5c56742bb95162cfa0eec0c10aa2169415d8313085614c4389849d0b6e0ef4388836303ba2b3a15dc0c1057605c449b42bb8aa216943038683056e244c2908a3916461c1c26e86c906a6159215bc419151616d20c0c23703010a9626f823703f20a0602680530d0109a656e88fb15dd07a601e80370076130c0fb415996ca20245b287a516ca0174402823709be154439687f90fe61f5459181590ff21cb43f9821f0f0a154426f82370b4a00643b283ff0306096432786510caa1c3446286c9159e07a42da4259846e2c8c2988521043e0064233829d044e024c04585670dc21b5c5f0863b0cf607e40bc80b5093908d63d187bb0aa21efc3d787a90e46243439d87b9174e2c8c31281ad033a08e40cbc70b0c9617320b6c3fd0a0e16820acc1590346065c0b6422991da231c3714227846e040414e422193860e2412d421f8b4a174438586e2843b10e400741318306036409840338b4a2b8c37187c300661e1210ac2110a5e2f4436b421184662402107c3ff06f108361ff869c841313640f34033837a00ca103c2a3054e12f20ffc1e10a062c0c5e684cc83d3159c22984111611079e0d0852f12d9074e143855883870dbc04241a782e2180200cc37d008600640e187e6824b1ac4575410384921f52071c039171500661be81a70031034602e81d2815f0fac517409b81fa0eb200cc0090086040c04d81e70032049403b842114e61c2c459859280ef0904404401983d205d4057807701e210842d283cf03d6162c376870d15ba006203bc7d300ee202441081bd084609ac141879f04c2093c06880e30df507a63be877b0ec21d943b38a6f085a06f413582830eba0984127881283cf0024081812502ea02bc0f387bf0f7a1ebc210801880ef05d405780771115079e0f3842114e61c2c459869a83cf05d41e78045111504a6228812883bb1d2c1ab41c384822002081c103100209040e141038386040c1438afa8207040c0d3c05d0385046e1218afa8207040c0d38175015e070c03b80f18486207a03bc3cf02ea25f437b86b115d605d41e78045003101d603a8076815f0f3c3aa8af113a225f200cc175171a1be437b86b10dde22c42fa83cf08e611e405786fd08b20dac2f4860d01e2046c08b801900b1074e5b287d48387010c0d9ca230fa9069e0048094831f14c450741298a861722021c0430251016e3ab81788087016c0548043049220020c0c159032e068c0b686250e1622cc32585e70b9905b606085310a42127432885e70b9a244c45584190e0a29ca0acc5a5018226e44ab88ab02e21c145398b21029f28e44cf40438086053c1c88153849220220a7c00900f9010e021812980b62d943fe40438086016c5b28800819f1504107821c8107143449f4077887e054a021c05b0012033c054804305160a340ba83cf0182106c32886150d5619ac2c9807713de2bac2f487810c1a020a021c05b019e05d405483cf01820024021841b0ca21854355866b00ee27bc57585e90c1a020c082c2490f09020e08284230105010e02d80cf02ea02a41e780c104a2053c32886150d561b5c41d866b0b260474575822b046e04a412782490dd21e9400b804300e606cc02c880304420d940a684e90a3a300a0a7c41b019d023e1b5808f08f210442e98ad70b91051e124872c825309243e140cf80b60024062cb650ec901a622881b480b7016c0628865167201a2062c05b001203143ba80cf10f903160928391079e031444541258ef6297c3be411f83c223d202dc05b10d621f440f811f0822108c51f879c823f002402d877b10fa21ac1e780c102ea1d5424e86510c2a1aac14e89ef08e6126c22c860d0107020c078405b8012016c3ba8865019f0304537867c818b2bfc2c5405b80b6030e40a82490ff9016e004805b0b16271406080958ece01f6124876480ef00e43a282bf0e35016e1ed8a6f0ee100ce06c89628053140c02d40098012047a005c4ff09650026005803f001200cc03b8a0b0052176203bc029001601f4403889100ed01f600587d50066002c014807d0012202440380c307ae1fdc0628785085205bc1c0870b0e0a1c24459864b11ee1ac414e858909a2025440181a7058e033c09184b2812b05bc3fc87f30e5a02c42aa8095100a12ac23a40c587ae1fdc06d81a7018a0c0c16480f783b21fc2062c41114e61c1447b888d0b11030e2d28bd30f0a036c0d389b5100501f61f383b500ef1cb43f987f91012201c3ff85a51492162c21284150dda1be4377870d116623145a985130c4900a60e980330012002c01483fb04fa241c4f9806d018a09f41fd80650a1a288418682c300f901b64f984a902ba0ebc34e816108c60c7c21d8b30805300cc0058807005201b44bc878502de030c1eb87f713761fc414587c301ee1be42c48077019e128207bc8b313c5030e4bc878502de19643f8828b0f2101b600580330052201c4bc878500da0f5c3fb89bb0fe202943c2816f072e0b1c40180c30df201dc2c440c38f0a1fe43f9872d1166192c059c29d047202c63008adb04a901de1cb82c7111901b60b788070ff21cb42c580b10cb21be437b864b0c4e1ac420b810308f2025412a860500ee188c2fd8135028a051c0618335042a01b2014c00b100e0ed401983f90fee0f9c3ff84590fe200a42c586f70d621be432587f90fe61cb4146828b0f0a) (ReplayFast.packedGroup 6 0x31c10f402d80ba00b400c800301761fac0ff87d4817700642eb800313960904402402d80ba037400c85d7000600b450b827904e61f52016c0030032054401687d504f21fdc2868924805b05440018019005a135c1e981e704f20f4c0a580bb023100b62eb87e50aa200b43e68291048a088412385c50b8e1b742a0821c82a30064001821502a209043ee4151800609cc00c85d70b3e0ed42ce84d102a209040f3c2db06e60acc0f987db0232042c582415184821f9206ec019000601740f380dd0eca1f543fb83ff0d09037600c800303ce1d943ea855101ba00b40a841e78bae2764120876280bb02a402e8c0f03ce054a10ac3fd01050806325825883cf079c100852b00060064312870b0c9608540ff8259932a1f5210ac9950fd508060ea800283cf000c0f381f584fa09cc3b241e782a6000c0ea80030032079c47283ff03fe1d920f3c249100907560f580c589a6154429585a50c4a0e9c5df8b510dfe08e41a588bd057200ec0c581d481330ff4342402d89ba0852001c0a90006006401680c503ce1e8c04c85d703a203343bf87a100bf059c02f41e78bae02a414385c70b8a0d2421c853d0f6103160018019005a031402e87a30bae02a40b2c1d100ae1dfc3d0845d04662e92062c003003200b404cc5d70ebe27643d2405785160ec411085410b8e10e43d84003803200b42eb80c513be02a400c802d00ae000c2eb80c507fa281400c85d703a2094c11b809917922e943cd40998032175c0e88099181e056611b81a512762e9428e83b10f01026611b819f04122e943cc4057805a006406283fd05d605640544003805a00642eb80c513be00b400c85d7018a0ff450282eb015224342eb81d102b207d40f380030f021e6c1d882370a3a24ea001c1a5018e096c32386c9116a17c411b8a2d02ca255c577803702d616342fc863100ae000c04c848b03ad079e116820103ce1e6a100c19f018e096c32388ab0be222d43648653037507d62eb877713b2200a0ddc22d033e07d401d8aef060218c40dd41598bae09642e2820104860562100c51d045a090c3f481a109d625b41004259850e0a2c3f48bb70f8213ac0f38201967a166a062c0c516ca1fda062c019005a080406285d704b202a40e880cd056a156c3c04259922e0ad422e872108922ac2100c201044f1f7412087f68403031401682010031088622385490b95085e3f48241100508061008241056a1e141498bce8403175c08385af06fa0ad43c1844912ce085a0f9c7e50fb60b6c2ba415185221f0a062c019005a175c1be815103e604dc06283ff13b21fdc27b80190bae1fe439687f3100a154405481d10f0a03343e1819f046e00642e880c70dc21c644ab85630ace058c0b5853506b615dc4758486826f04dc48d41f38bae08044ec87f70402165c2eb89d908ce1fe439687f31006069415981f30d8202a456488350a3a0ec43e142018b2e175c38d87690ede1db43bb8a7b0152080436085d1043f07443ae420185662b2441a851d07621d820f9c237116618ec2e8822700a228b20a8c151003200b42eb876516f21f520acc7c10762171c1a4854102b10746224896682b310e43f04151803200b42eb89d90129053e5868b0a826713ac32a86c90ca618dc11b81a10422152c515402d805a0ada064c0770fdd00b601680c881df09043d2402d805a169411b80ef06960d4456e82690e321c4438a84d109d6192c46286c910ae2b8c2b287c90a3a12bc0ca81c913721f7a077c02d02b200640778253020e12e4233837d0266053c0a38b6504fd053e15f874f0301042615082a7093d03be016815909720064233813316ca200c3ea84fb01de14742998b19155d03be00c8467097204cc401872d046e16942d986ff0e161c14383869111661a2436485e7053a181c07786690d0613dc16f87f715ce1ffc1b983bd0e06294c2e981090aca0cdc1a9414786f205b409bcbcd040103be2d285b30e0a1a24385863b1646284c2a580ef142a1322099c52b046e16942d9870b11660a742f387050d761a2431d84eb160e284c077864303ed03be01b8113021a2bb4140402d8b4a056400c802d0f5e1dbc11b826909d6215c10782750ff100b601680c9815202d612487a48117093c0ab815100e604dc373402d8152051c0548159097200645b287650fe60ffc02e87d5043e1e140c1813309f6032427b87f715ce1ffc016808b08560e3a045c3730972032411b801908ce053c11080b5071e10641c288250ca21a4c31a86d7053a022c0f981d1099213342a582d916e20e8c29085eb01dd08862d2801914961044110402d92ba093c016821a844308dc2d2825b12ae190432388ab01161c342f8870503e618940e8851d0aae133425685d505fa1212064c21f046e169400c8467019210ac2988b5701d6284a064c0c90b4a0b0c52541338faa200c29581a5053613ac1108bb88193032405a813308320aec45188c51472199c33d41338032119c0a7821f046e16942da86ff0e162314459863b0576096414e83750ba6022c2048b0d0bc604ca161c419093a0aee00c8467029e08dc32886350576096414e854f011619e45868b94857f0a84419829b89d60a6a15dc6510c6a0bb414e414f843e16941138651118a053c2da42b796ca20220eec5a503ba08e430386a7056e1d3415d862508561bfc389870d077a))) (q (q (ReplayFast.packedGroup 6 0x47e117820882030f644f440f583722e22075caeb04d9035e41d86ae819f0a2408f40c789a625b204fc583013d01b61f2806c817f160c4e34069852a01a2052c28b019d021e1fc89ba80eb00ac52740158886005202fc249014900ce1758bae80330a1c40c400b8066006423380bf018e03ac3b287f10ff21cb43c2844903060a3412880d70f4a017c37c86f511661b2408f87c3046603d414e84f3111a225c08087f7024604a40058087172e0b2c03a411f84a2093c5f986e881eb08cc07a40d78f0a0a3412887650306112439687f908ce13d42c486f9116618ec121824f0faa1ba449580d7164e1f0a075c0c7017e00cc09382490ece09c407584db09ce20740c3881a81d71d9c3c382410fae04c437a86c90df2192c45980190306112423380eb0f8a0a54125824d04ae20340558b2681d71cc44088233053a03ac2b385690a961544297881d023e206a093c0c7017e00cc2d7801908ce092439881310f4e1be437a82411166192c31d86c90fae13d45fa812681eb03d414e4127846e2bbc14e892b01d605442b38569161a28b40fb81f90aa2153c0eb81a30c5e178432d83110a7503d60758a270ad1031e05f80c70eca1fc407a82430faa050402fc72f00321624493858b09a213cc44688970ffe0ed402f87f681eb1fe439687f10fe61e9407a8126818f02fc13280c704922714098c589124e136c40b8ac7103900de01b803b0e4608dc27a81f681eb13d42e882f0818305ac14e408b8a3a158a02fc06513920b8c18681df08c2070a019c0c9006602fc06080bf0066022c09880f50c4a2b8c02f851d0a561f0c40288030382052e27f84ae81eb022c01980bf02621d942d286ff0e0a1c3447b8589124e162c26884f3111a225c3ff83b50fee287c4e489af0596076c07a86e8826304c4312852b00be09243b3881d103609c40c3405f94e6106451c85a516420064233855109b616243768691117a1c341038add159e19e43518357073a0eec59b8b3f00bd04c638587050c9623dc2c4858b09b6139c279824902962074470880e81a3000c0b940338066022c06883d5085a162c37788c515c6053c3f887d70f0e1f1413581bd11d100ce045801901a2054c0c0803309b6139c0c883d1076a09240a587d70f0e203c1388065026100ce2c486ef118a2b8c01986250a56056a0c0c58b0dde2314019858b0dde231457185a5136a056e12487d70f0e206c3e2826b038a23a2019c7650faa09dc019415381a2169421686e307761c1447b858909b6053c40e87f1158e205a0a7c249024d052e1e88779150229743b6408b811603260a988208117032404540c181820f5433e40c9819203be05a87a680bf169400c84670aa2136c02f40c98b4a000c11b80c9018203bc52784f502220f5449786f90dde09a429085310e26179c2fa88b108321f1a077c8390eaa216c0c040c9846e169400c8467017e293c27a81110df21bbc37a82690a4214c4459863b118a1b2414e86e314e6054420c81f7007603ac2b38551029e18bc33c87f30492202a05fc0030689022e06480ef017e169411b80d1149e13d437c86ef04d222cc2fa88b1118a16945908ae307aa08a4083837d008a29cc51c85e702c6104420c87c7166a182439380ab0512090c04540bf81de169405f8019046e052c0688a4f09ea1be43778269116618ec462849508ce16945908ae30dc608dc14e8a73147210640a881f703f22c340eb862f0c5a19e400281b082a300dc361414b81a213d42d288a90a56051e31f880281a3000c09b40bf8006006423380d1028e1efc3ac883d10be222c26f8237157a154437c86f511661b242b38563066602fc2d585ad0cf2069c14e40bf8aa2137c11b8abd0dea1b242b1856706661bbc45886f90c7622cc376870d159e0a0458683d50bce23b405f8432828f051c077c0ef0f45051e2a885a50006137c11b81e904d204dc52786ed0df21bbc37a88bd1166231436482071642158c29085e7133e29ca09bc0f10fd90346064819101a2046612087a281a315442d280030032119c26f823703d209a40ad805f8b121be437786f51166231436486e30ace03ac14e405d84821fba016c551158608dc062400380be000c016801906fa01742eb892902a20bac09b880480bb017400c800300be22240ff880880bb0174068805f00062d9416b880481a3000c00c802d00be0df406888050faa09e40a340d183fe02a612087ea80bf0064001802d0a1204642eb84cf12521f0c00c802d01a2046400185d7125214240a587650152074402f8784829709f44ad411980ba034400c846716ca20243fc872d0fe6077202ec00303ea000c016801916ca017205dc2790fa901761068764805b00b45b28802805b00b402e8003003202ec08c814b02a300642eb87f707fa2814402414b842a07fc42541198032000c08c814b02a22df4281880482a303041e982530ffe279c100868e8297006400181190eca201413e850312b504662eb827313b207fc2cf8a170ef221cc1da80c112e2279a05dc05d017600640018b650bae1fdc2868ba081bb23c43e183b1051615042a489330b8d02ee00c805d005a02ec5b2841b0c2a1b142eb80a903a203041e984d70f0a154447883b902ce1f0c08e83b105de14742b040bb8032000c05d876507fe09f460540bb8bae09cc4ec859f142e0ed43b981190152) (ReplayFast.packedGroup 6 0x6c40a781e7103e14241b081c30053200417285090fee1ffc4d68b55005220120f3c14f00a2079c40f8107049228bc121827e82d305a44238169078621120f3c14f0362014440f83e504921e943ff880103321fda0efc6190e322b3a0eec49109790756029818e829f06c402e81d5029e207c28489ad07e624fc01481d784a2093c15540298052086a0a7c05d03620fcc0ea8509127e053c028810705ce057402887f70ff21fcc396872f100a1ffc26e855117ca1f0c0e0809103ae1e120aec3f302ba276c5a541d78aa213740eb8b230a3a12ba0eac81f03620fcc02e8051020e053c129824904fe0de40ee82e708ce1cbc402809103a907760ee87bb09ee212a0eec4dd09be1eb20eac02b06fa16942a881d50c9e194445e870d114623141038add159e18945398a390a62101c399843083ab16940ea87af0e461ea43d6877f02ce02e414e81d70f6a05742298acf093a1c420ebc0b9078e22bc3a685b883ab154401585a5046e23b42f381e904d22c8c3c485310a421864489870b0e3229cc2038ace829f053c40f4181830200ac02141c38bb224a20d8c1b1103d016e02d8254836309240d3c00b0ff9068e00587b2832f002c11b88ed108622ec49e415b8fc62564001405d80ba080a08cc1190729055e3ad8182824b03940ab40918306207a02ecbcb00ba014404887f70e5a1fcc3fc85a50a56068c0d38625035a06740cb409182b6024402e8bdf00a20f940e183e5034606740d681b081232f2c02e815b00a22f740ea87f7005605a409285a50fe61cb43ff880102ea11644828425082a068c0d6819d012107563fb83f30b4a1fc43fc87f30e5a1cbc0c187850a56069c31288cb016104962d28add10aa1c5c0ba8124812307542d385250e161c244e0864b0d6202442e641d58cf6244c2f2804f015a28a20e1c7ad1606031442541bb94f2237a0d8c5a5005614ac06284e90c4a1bfc38587050e1a192c35d8add0212069c2e6875316061c8a0d3c23906d21fd20d1c52b09d22fa20ccc4590201063e0b380b9145102a65788ab717510176054805d1011061e11689fe80bb0174054c0a9042d060e1278141888a244408cc393005e034c15440a9815205040ad80c502321e943ea85d91396201208cc7a50faa0fcc13c88e5100902a60a0815b023202a43d680c500f6212a08cc3e5018a04640c187eb16061e8a054c14100a2031408c80a902d214ac2ec862511421c243db87b50d6205d45b14119815207fc08c4141844e01440ad8141030e16943698800830f05ec1f987d5131e1e120c1c3e504dd05065f3805100a609040a081990fbe1ca427881eb0b4a2edc2958a130c4a0da43858ad1178d05ee295834311d905a61ec83c710dd056e0c0802b000621b4433815b02bf1ecc06288690ffa00ac0ff804282b700ac0018bdf10cd0506295814116dd03ce285894281c7037c31e40cf8aa2137425e403180620aa2028c81f02e6046c04a815f01c605ec0718187023602540678bdd0f4a06cc015800902be01442eb891b100901460d9802b00120144404818f17350146015800900a2063c4044051901201441ce82e5100a13ec55384c701e6054628c8aae80a31fe43ff8aa10fe61cb440280db0f0a01443fb40cf823602540c380e3036600ac004815f019e175c46180ff81fe1e92095c5d713bd03fe2a8823709be207c066895d115a14742a1853d0ac62afc37084c50c9629aa067c20301de046c04a818701c606cc5ee802b0ff200242a8823709be07a45f287f3031e1fc43e18b9b0fee05443c28183019d038e071811b012a061c0d9802b001204ac44285d71186200a071c12b023602540d9802b0012057c071827d1816080a071c11b012a061c0d9812b034605a43d2802b0012207c27582370ff21fcc39688051012175c22180ff0b82171c3c287f7051617443e186c10dc2038c0ad41a3823602540c381b3025605a401580090f4a23c40d28237018e20243e1881f0a3a175c1d841698056002446185d7153d04ae5e5811b012a061c0d9812b120e05a45ee880482d300ac0ea412b9796046c04a8187034605a409541a397be06ca0c7c72d0fe61fe42d28411088a16d433f8784830f060401580030ffa00ac0018b388303046c0b5c00b0fc5057e1f783ff12b20022076c20516fa27c4076415b837618e41bd41538bb22772028c4f7046e17440a8870b0c6618940c7851d02d601445f18aae82a308dc59185210a621744370870b0ace18cc1b48912828325ac312413787d21722095c8030f4a0314483880481c714bc0d086510ca6195435c86370d9212940fc82f30ad103162bf80c481a300f401d84c08017034408d87d70016207a068c0d1029e002e580800a81a3046c068802b0205028605080e280fb059c4768b150539002e005856d0ade00ac2bf857900fa04ac08d87ed0faa1fac4ac815104ea03ec1f78c0d15260de41d787e70fba165c3f482d907960d944a082b302be254c3e084110846147454a87828257002c2bc802b026e01f4005802b02821f544ac827501f60fbc34b8a2f0b3e04ac1d6414180fa002c2b6856b04f60904404820b1406050454988030fee14ac27482b3093e1aec382861c80fb002c2bc807c82a300ac3f687d50f461fac4fb89588283242c10785d880fb01f440f413189fe133a093c28d05161e02091c34b0549)) (q (ReplayFast.packedGroup 6 0x1b648685d900da247405ac20b10062024016880480db24343f387ef0fd22edc3f5878307be00b201ac00b10da219c43287b30b4a14ac59d4033801a00d42eb89df001a0ff401a85d7140a01b405a8215103e175c01940b5801a0ff401a85d7140a0144036881f05160a340b2845d046e2e94093879911e21e6a01ac06d001a02d405b8035042a143408087c30382250a05bc0b7006a003410a8808816f003401a821500a201b4045c08b103d02962d28add10ae0294388408b90061fe439687f3016606c43c282890f8500d600680d70a0e02d403680350f7e02dc11b800d058e094c02882990f3e03b44768ba5111219540ca855109be1b2404584b6806b207c00683fd00da02d402880d713361c2c01585a50dfe1c3456e80350c9604043d082890e661dfa080c253042602dc14c403591660144476881f0202186401a81830e3d040639c81830f11035e006805100da0bac07f885f0eb222143df81a509d608dc5d2881f0f3e0a243e9852f023e222428081330bce181c3418b690d821b845648569065e035a07fc051103e03fc3d787230f521ee4059877f051206c43d040b38b4a1874385864b1166059c05940ff857e2f7c3a788570c321c2c3128ae30a621f3c03e82890f3102d6036802b000621b4036802b0006003405a87b301bb08543fe40b5905221443a280510c321c2c3128ae30a621f2c03e89650f2501f651c88ed0c6619440c3867a80f716940158003105221443a2861d0e1618640af406d80da003403d85d70b8203743f5812b0fd2154426980b500a2207c145828d00321e0c108867500f90376029807b80da01ec00680b5001a01b403d80990a0e119c05b8bb70f46003416387ef0e5201443c1829911da03b406e87ea81db0b1c4d882190959037632a86c90ca618dc2a884df0ac6159c28e8531096e065409140b7888a2e6a04cc7ef001a0ff404c80b5842a1f5204cc5a50fd2187438588b30e5601443d188ed01221e0a03dc00d00f6026412e816c8133141c4a1407b903e00341fe8285013201ec3cc879f04662efc3c2879b0a022ab204cc28300a200340b3809903a61f3c0bd87a1042a1f0a04cc00d01320034119829d0caa1b2432888c50d722b8c44287bf0a5e13ac0d081510ad20844252804706b615441568bc5111101b6036881e814b231430e406d80da0a1c0b5406d80da05ac141800b0f95027603d878305121f0203dc28505061e02036c07b00da084c006813d05322d140d3406d842601b403dc16b050a002c3c9406d801a0ff4028813d05321a14005886d0f6605ec433405d80061ff202bc25101d1003640f800d02e5014e143881e809f0f942eb8a1704e603b2019c80301ba2012014c00b00371f8c01580430fc5003602e8051020e207c00680330a12046c014801b16fa09244d0824f135a0944155402985ca25640018103009e09243fb80290bae0744456814f019a1e1428e88050f86059c26e855104662db42b1404f8ffa010c2eb89288067014402e881f001a041c027824300660f94124827f181a0de417389a0806700cc015816a809f014440f82490f4a1fdc3ff804f03322002027c05100ba207c1218249001a256401981030bae0fcc48d80ff100900ce00187b30fc6010c2eb81d1019a1e4c3e58167002f02e44ba400d820e00cc08d801700360f9405b806d04e6200c3ea800d1002093c02987850fee012c3e181750e5a1fcc3fc83d9009e06540d6819d00ae0a74335822b0bd202942f28b9d013a1b6202bc0b90ca2194c4518617162602c2027c4e907b202e4460825b009e192432386b1116a053444f8acd139d012e11981ab1749006e0b5802b0086000c60682730ff9005e0e1811b0206006c1468251179e09240b488030ff21fcc39687ff1002093c0ba84590dd2053400b86b51166192c3358860803700cc08d804b020601ec02b83f30886302c2e3827305161ffc3c287c3078e059c00d407b8066046c08185d700af01ec56081690492200c3fc87f30e5a1ffc400845903d1006e119829d0036194c30b805680f71e543c2879700f61baa02bc0b9174a047408b81ab0336013c419885714f221c2025c11b12b2000c43187e30ffa214441483c70086175c0ff81d110d21e4c025818e8067015c12180330f5a1f74424802b034a000c42183e500a60402019c0570486065c1f280530066040a029c04103a900ce1f280b7016a00cc11b8052816f175c05b405380a62b0414e89ff0ca60694390861710f202e423e41d5889e06ee1278118832f05ac01580430006175c0e888670f661e4c0d2819680af046c0dd8057038709243fb41018f1a08dc5d2405792b2040c0e18057051a2f3c12488010f4a06643ff405780ae0f640ba81d508b202a408087b90f5e1ea43bf81e9829a1ad4459864b03cf19ac05841d58f6a07543ca405783d20f1c02b81d503cd015e3db87a10bae015a0f3c1e70f2d07a63e6886f05162dd20e1c9590006218c1e381c28377046c12488030f4a1fdc3ff87d5035613c402983c702a223740ba8785037620020f3c5d707e602da0e1c0030f661f8c029818f00861e4c0ddc5d703a1033e5518254809702e40b382db0096013c0dd849304ae190445e80ce80bb01741a241b18a7206ac5a641879146016a0a8c1a1030d053e28483f311ca16c455384c703f6054202ec20300ba) (ReplayFast.packedGroup 6 0x1ac4075402d801a005c1fb801b00a2202401a8019004a003400b83f70d0a006c3ea8a250b822d74312870b0c9600b440182c7136229d40fe847f178900b600c800d002e0fdc342801b0faa1fcc39687f900a202cc3c2872f0121009600680190a1a0004174801707ee00b45ba8025058e0184183806306822e6a012c03f0036200c00d80250faa20142a880510ffe0f0c22c84d305621fcc39687f90e5e05d401685af001a005c1fb8a0300061fc4127804300931e1461281188087116405886410c921c343588b530b5603aa01fc001002e00b45ba801b100100960068025002d00b6006801707ee006c028802d006b2004404872f0ffe05d41e184590b4a08fc48287f1006a1e12012c3f7004900b6006801707ee0ba400c850d005a0b1c18383f70a1a166c23f8b9a805b006c00c81eb004f200c40480c5100900963428018802f005c00dc00d003209cc51282150482010a00ccbdd0f4a00340138051020e006c0128bdd134200641fb80f104fe2aac55282ff0726113c11b88030faa1e140d28ba4804f003401283f700a2041c08d8bdd04fe2a440068019004a0144083811b17ba006c3d2837d00020ba401389590b5e200c40087ff0faa1fe439687f3100a069426c848b005a30942e482370a3a031a019c0b902ea20ec32886530caa195c45186170d921ac4058808f0239009e1fb8507004d00960c0801b80320004006805108ce0ff42eb8b750346006c52d81a7123a002c0b58867034a08dc5d286030b8d006e00c800d07fa175c502887f000601440d18869046e15443fe824113ba05ac4338ab5103e07440ac4019801a006c00c8033015e0144083803e8033006401987ef0056000c43680510f7e003400d8107004a01ac442403380ee00660288019020e00cc006801b015e00fe5ee827e8067003400d83eb003209bc01f4019801a006c0288107003200cc012804907d6010428085c105c62554029815d03c603f4338402587d6141c5558a5b058e099c19f827f072e11ec23f809b061e00940744049801a0144019801b00320fac04c823500560172019c0510032003400d816b0056000c3d9803310d201ec433881f04922b9a019c02b000620a43a2885108ce16940288619046e137c2a8870b0e322c8c5398a39159e14c420380488033003400d83eb00a2041c01980190a020b8c556815c8033003400d80330096090400c404b87d6141c5558b7f04be250a019c00b001a006c1f587b3006621a42808aad0ff900ce11b8bbf0ffa2d14433401b8036080a016c459078605d446e8ba50ba201340f786b50d9a12fc2a980ea8037003407880330086006c1fb8152804f0b1c1858307012e019c0138942803703c40198043001a006c07885a5001a00cc02183f700a200b439287b70f6a05d41e18459103e28cc482877f006b10440dd402d81e22564001805112b2243401680570b4a2f7c05282bf00961d3c440845903bd00b63f5802d0fd100ce02880f1001a041c0198bdd04fe2b4c1748809006a0ff428382c700a62862035c237001a0ff402881a5174a207c0ab879e80bb014415f8bdf014a1d3c3a886190e161894298807d01221e6202bcbdf10e1014e1858307012e019c23f8262806b0144019846701e225640018099121a08d401a804b8b4a0afc5ef80a5046e1d3c44086190aa21c2c38c8b230baa28e4539853108b6012603e8430806b243c5d6403381e225640b5806d00060144428882908ce1ff42d287450f66003403d861910ce1c2c38c85070c4a28e45398ae30a3a14c43e5807d0862101c56785d510d2152c40f8ae9095a27f459281cb04a20aa200dc5d90b81006648680b4802f280c02e4001801a01440838033006a00041f580170a1a1a14417800b0b7e006c55083930592207c1468056802f003400083eb006a00cc0288107016e002c00d8bdd04fe268448c8aa50b7e0bfc1c94001806a00cc00682eb00a2005c0f58049140602dc02187d5003220040ba87ff0786116440f80a910061fe4145828d0f861e140d580b911ba2e9412d808d0c92016430085f30d620004035861f113a04d40a1401987ee143400c4049801a005c01a803301060fdc0298042802f00d400680bb07ee005c28380198b3616fc5cd4017806a006405b87d501ae1e94028881f02ea0a2c14687c3002e1e1200cc03500a2090406b801900921ee440f828b051a1e84025877e8093014440f81750516117411b8ba50116049a00cc00d0176090406b805102ea0df401a82eb0f461f943f487df0fb20f0c22c881f051a00643c181a1045a0a7432886530caa195c35c86170d921ac4024889d182613ac2978a71057a129206bc035006601443db88790fce06945d88ba5103e0a343cb40bb806602dc021c9590086056a05bc053006902762ec882e81171e2c1c1406d90da16040014035801a00d428380330bb201b4015808b008501b600680330bb200d4283806d01170fdc2cd406d80161f8c45f87fc806b00cc0068051006a1434036802b00860fdc49f808b101101b600680350a1a00cc2ec806d07ee168c49f80ba80db07ac00587e310da219c4e580c510d100d601985d9001a014401a85c100da03fc44287bf111208dc0d2811f174a1f4c40f82890f3d01b601985d9001a014401a85c107ee207c486806d027a0a1404e87ef0fd21e8c5db81a11535)))) (q (q (ReplayFast.packedGroup 6 0x42e17a82f706be042c0c383a283bb16a420a85ec82c305843e141db82a60e520d2c1330349009e0bb802683ab08dc49a41d3885e18cc3108a3902f507460158399072602ac1da88d0839f04e41ca41a182a60e4a08fc53d023d058612487c482b7157c23c415982c2056207dc43b0725028e01780a3072902260708845011221c2063c24d0dcd019e4eb80fb018e019c00b409393461bd436486ed0e1a15442bd82330ace24d42b183330126148c0d0839e82a30a5409a89bd02b60b540a8807a8397084c14b41c7846205ca0e1c139026a236a025c0a9135a012c04b402395c2171a010c0230042096a0ddc02b09ce00b40d18173036308e449a41ab8b121be44598060828705bc49a4085828602120d3c43503021a7a0d2c155112504be32f817a80c30a7429986ef118a2e7c0308032806b04bc01a4033825e00ca030c12f00c1028609780a0834704bc58840b1825e02c20d0c12f0aed066e097837a833304bc2e84197825e2cfa0c7c12f0b99061e097878e830b04bc4894183825e10c20c0c12f0ced05fe097860482fb04bc300417b825e19ea0b9c12f0bd10166097805882db13cc3d6416b8022004c007800882d3004c0e74165814e247a0afc08713c1057609a839482b704d42e340bf8afe02fa032c3f900c9038e1fc80e282b3119c231412382fa048a0abc45f0245055621b812282a70f8409141518902048a0a7c4410245052e22281228287061409141418892048a09cc3f5024504d6221812282670fc409141318a7a247a05dc543017504be3fc824910210276057809c818b0704036409b8136031428c84ac825b093c08b4105820a1e1a095c2cd0731033e015817507b61964118858b0dee1ac457586f90bea2bc43258257017a033a079c23d04760212044c3f916fd0196163806501e606dc0e38951011104960158920819702fc065406780ce02043a341238cc6200208fc28d11cd023e015808f02fd047601589c5124102fe45e855109b60b6c48180be8233038404140798d2222f457e406380f2018a018c0790061010603c8040822f01e408c410180f21c3a06ac07901a903fe03c8b5a81fb01e447f40f180f21c72052c0790551025e03c8326811301e44a6408580f20212025c0b30149005603c837d06521b6c3638a8f0e1d002603c80470de60c74193832901da002400a8096808f01e418e83270652041c02386fb00021dac0258088808f000c023808981fa2642023c07900161b9407886e7020e1acc15483b507ba0f243a080d5072e0db44c7841101561b6c07685a502ce16d43858705116617d431388f7053a05140a4858901121344050894d008e0452078c0f101fe000a078c00304a6002c37281070e8203c43a140ff8056162c07ec07901fe03f418e83270652090c3d540ff8df601e407f86e70dde231437c88b300161b94359864d053e2924208870f10ba018436d40ff80f2169437788c50df2192c00586e50552189428e8a4908221c3c055825b032a12d44d986d0802b119c1fa801500ad03f640686e7020e012c03780790b5e002c37283290d8e017c38740bf8aa22fec05f40f180f20aa41f0814101d20e5a025c0790de60aa41da83d50e82012c37240ed8af2000a036c14b00d900fe25c803e81d723f403640dd826201b206bc7d100d9031e4fc806c818b2a9c03640c1968201b205dca6d00d902de4d4806c816b26c403640b383b601b2057c2e300d902b60f0806c815313fc03640a789fa01b2052c4cb00d90276266806c8137131c03640998972223a040c4b905cd01fe25c850e80f31cbc040807f00f2291a04bc00b0dc9024603a88a511a9023e37c864b11a5023614a88e681170f6c01581751055020e1f3839480fb02ac12d88ab095a1c145bb407b80e6049203bc4e7064900ce2c486f50d921bbc4628533147222a42dd85690b5211bc019406f81722c5a036c31b100901ae45385ba80cf01941f3827101f61d1c125812f0259018e09c815500e61cfa030ca390c6610bc4898b3f01810136163802b123e12d426881950099017611985910de215a202bc32d0026003c00882a9072500062c2800080a715340ee405182de0a72027c02b02fd01365de85888097110c1c940498afa0b6c27084c0803300640d48254808714fc2574041838226b4345403f85460a844118b7b106d00d633d85a908a900ce19884308033095c0568018805b06b456a402992be150c256402786d611e2012c1710472196200dc1a904b5006605385e4802f002c061400d89ce01ba001c3450003003400c850d0002000c41780170036099c2de866e803701440068107003200041f586850006020c00b804f13420b6417187d50b5e0104401880510020ee436688b30c96207c3f9872d0ff2093c0f3837d0091005e0008003001a0fac00b82c7072e02ac00c80830d0a20243ea84891335005e000800d0032005c286809c802f003400c850d0002000c1f5808300a2041c0f5815d05c6009a001c019000200341f58685002e05ac015800301b9005e00c8001001a0fac34280288003003400c850d004a005c2e0802d00020b1c25685bd1735000600d88030036003400b802d00022dd440087f30e5a1fe400c83f70d0a1f543ff85af1406000c02887f100661e146128251049e18a4374403388b20f0c0ba8033047202c402186490a9e) (q (ReplayFast.packedGroup 6 0x51a008c01100ee007e03480c8803304142c2800b01860324227822100450046008810500561d3c419801902ea0f6c5c686590dde206c11588c5043201a412788850082189412887b90a3a08f436840198022041400580c3029620cc3a780410f72206c10c824f04a21b44039807b03260212008c0b9002201a403140118016030c00c801110661d3c0b380b9027a041c129806f003e01641da83dd079209ac09a88030df221c41c981db11320b2406080e880330044419874f02ce02e444280590e161894294863314e60cf40bd80191156194c14e823103090166459864b053a096c3ab81a900b102365718233121100460b3802b041208cc0b380b9002201a600580c3020e001a031c167028e0046015807709ce20f43ac8010809f069401788930296041405c804c805f087c113800e800f000c003843b012a01a410e851d063e018c273804f0dda1be437786f5117a192c2fa86b90d920954084819d035a0234050803d0e5a0ee4125802f15e22ae40b380ab01320412017c43b076a0f741e4826b01f600bc3a480c10149028602786f90c961d5c0dd408d82ea0f6c4ce8af1031d018e001800708760254034821d0b0a018c1ed8ae100de171c093881a80c7000c003843b012a01a410e808d0442018c40d408d8876094c082806f076a0f240518c1702ae0eb2034c08d0476028408240078006001c0348105012a0286112814f00dd001e10d809d001e08a40ff800703dd027622581b480d30234034825e81331314099815080c7093c03180d301ca025a02dc0e501a61bea02ccae5038d010e31081728083000c53e86f91166192c2f3805b02e500b626d8092802306c4008401f819e000a008c003009e1be432581730eae00b412d400795e6000a002c011001620a403b8833000a0f741e4826b105a0b1c0ea849d01361bbc44c4005800e001439a80770056162c01286f91166192c00f810502ce02e4476882b04b606bc316817c803f002c41480110056162c376880b0dee19cc34883170542001c0028735054604b40998153104620b4279810b162d0046005882900ee20cc015817507b6162c37b8673008a022c3d4880b049e004412880408023142c01f80a8801b010c2d4802b001a004400f858b0dde23142d985330bda101c28e82110189010e18a85a900560034008801f01de00d6015858b0df218ec32581eb008a00dc02d81a2803f0c54015801f03d608dc27a8075126a1be40b881130c9618ec0fc8757006e05e40b9401f87ba09ac1da801f020a05842d484050016041c01a85b50b66104428e853311261ecc28581c1096e0b14021800e806b0f7413583c9076a002c015870511ee162409284d1006a0b1c4a1814b0342045c0db87b4806b1ecc43187fd015e03aa00fc5a9005610743198167017217b438583dd079222cc32585f50c4e12c44a4825b028a0524050801f00b20452008c1610b5200ac008803510361ee407984d10e6e02640918105083a17b440183c9015a0274438416180560f6c0ee41238022206c01a87b901e6004439b814b026618a40df81f681e716a4015858911521bbc28e8533118a1a643198105049e08640b08251024603cc3684035903600443a78315005608dc01a84f5012224d40b18167020a08640b040f381e608f213cc65311ee293a13ac13902ab05541ca42738a6629fc312426f844e084a0c3c5a50af2061c4b9426d887a0412135c6950fed099e0ea825683e70b2c0f941d5815602e412e81da8137029c057809a829f0f241ee83db0016041c40a881b101e205c0d282c704ce104409a814b029e2084082800f02ce09ac33784ad02ca1e9c268857b03a909ae28e822704662d5a0dfc4e7049e206a0c9c1bf0325039e073810480f30b6c03c426987c62dfa131c41108520e6c06dc0db0209097e114800e82a30544262425d8296041212cc0b9020900d611b883b0ca2228c462805b147214dc01a423f877e30020e9c8a303a508d60b38104839317940b941ab846606aa030c6f9116608b427a80608027019c3ff400f8026003a023c1c9043a12d2008c00b10cd003e008800f008e1bca0fdc235095d05860fd8160828305040b041b5836a0582109c61b02c105460a88160811b02340b040f381e605820b4c21302d10316062816080f701ec0b0406380c6058209bc13702c1064e0c98160808301040b040438086058211ecb9102c103360668160847730240b040dd81ba0582034c06902c103d607a8160846b0d1c0b042298a820582113c53f02c101ce039816084430a540b0421f8a8e058210ec54502c1086e1458160837f06fc0b041bd837a058210cc28902c1085e147816081ef0f9c1c988db005e0292043c3db07ae0f343b287fd0fee021c07b40658a16019210ac0a5072d08462bc8402825b052c096420f90ee213c133886c83a723140e9420d8a3a2942105c2330413139c49a40cb89e600ac06541c9839205820f2c6bf0de20792102c5a517f2000a101cacb02c108064c8800283ff04d42e441fd800226443f641fb849e052c03d81f784a21b420fac2f9158a0bd20dcc1b902c107060e0816083e7177c0b041ef876205820f4c6fd108904be150812f0581079e119893483c71ed43af87470f65078603387470f69077e3df87b50ebe1dfc20687b2828305042f74085824602120c3ca8716a5) (ReplayFast.packedGroup 6 0x1fc4038c00d01ca086c0668ae103fd012600283e703ae0122035c02b01221ea40d5405b84a2093c0528096801b016c001800d01e6035c03580910f7d01ae07980d70a662b8c102870b01ea192c5b580b4801b016c54f800500b6000c035800d000a019406980bf0a3a024c0508bc10f6101ae001800500b601c4006c00d01ea081428e80e300d501c6079800501060fe405380b504c6065403e80ae80b71fcc02d406f849603940718047018d01ae12680ff0492028c045404781ca038c035804680af04d406980bf026602ec04e805680d7091c038405b90120014079808700d601bc0ca85a500b614cc046823304e604fc4a2406f80d61cb4001802b06fa02d43fb84f3035501ae001806b0e5a000c05a87f709e6016c088806f0a3a03143d240878006169400280f300561cb4043820117a617b40ee86f90822109445980590ffe061c3358a0e800b03cc002809480d71cb407387a500d6016a07ac4f502d903ce1328190800f09bc00340f183e6001a077cb93000d0036006800681af035c00340eb84d2001a023c047000d03a607e800681cf070400340e5843a001a06ec0dd000d01ee03d81f4818b031400340e38426001a066c0cd000d003e007800681b3080c003408980f60222069c165000d033e03d812e81830c8400340bf834a001a025c04b000d02f6098800680cb019400340bb8176001a054c0a9000d01b60368006816f02dc00340298052001a053c0a7000d02d605a80068173306c00340b1895a001a03ec07d000d01360268006815f2dfc00340ad81ea001a052c68d000d028e15780068143089c003409d8a7a001a04dc1b7000d026603d82c08127087c003408f8a86001a045c4b5000d021644a800681070b1c0034079800e02a44d681c5048e01c42594073800e039c1218247048a20341378b9300e601e203dc495000d01e613687aa80ef15e403ac589114e2faa003c147000e01dc001404980920ea2039c0e7003e04aa038c2450149009e238802705a500f621485ba804b06f413b803d004900b601685c680df00ac001819905e101ae03a81d30ddd01a601582790c21018e4a886e6804b009413040238236001408180050fad001e064811b000e06cc00185790b0a005c011806910920f5c40d8ae100c621ec0174069804601a400b402f806600bc2e34069800616140478ae100c6043c01980350b8d018e10d80628047001404a8003002e051c04780690046093c0874023827204d40114069802e001404a81c3027204d4004801981be0e52003c11b002e006409a800700d2001404a81c301c6093c00440698206001e00387d70006023c40d4007802e206c3eb81350266001c0e180e30012043c011c0db006a131409b4019802e046c00c8095000a1fa43eb81750006161401180030af2082a011c21b15c2018a00cc017023601a403581b3004609243968018804709243f9401980061614011816f0af2021c2c580190df2192c11c80b080d7303c0344023806600bc01140698236206c00b83f90fe2288c087803301b60e52031c09d03de2324114816a80bf01ac2c4405b8272036c12e839480b3036c041404f84da0e52024c159075d011609e81ca808304f409d403d842e041201ac221020900ce2278104805f0a34082402d85260412012c0d90209007e226810480370f1405f40199776000a008c58300f1003e0dc81fa801b019c075839d05c900160018041002200ac2c586f91166192c31d800d001e13d411b88ed008a0414002814117b2067c57b4005801a002c06180410056162c37c88b3001e23b4082814b008a058c325800511aa007a007c00d0016030c00881070032058c0b3802f0036003c03181d50f4e004400580c310161cc440b87f1005a035a007c0c3020a0a3408f8129001e01c4072805e80370104015858b0df2192c017801b001a002c061801902ce04140a5800500221d6441e87bf1042009402d803303b626b443b84d1012602a200dc0bd003500960c48005107a1d64020802b0b161be43258757004a0722019c14b01e100be006800b018600640b381050296058c0028069003f208410c807b0c250066002802b008220ac00f400d808200ac2c586f90c96095c045800501720062002c041005600142c586f90dde17d4462800d02ea05845788025147214dc0c2400d80e60164037800b01860104027802b0b161be432587570dee19cc37788c50bea1bb445e80050022125408384f3001a00d458b826704aa02f40ca8033005e074415682cf010a00f457885dd0312062c0c680a504a21e9c40b804900d900f608682f705f600f41af8196810b00ac020858b0016001437788c500b20034061804f09e607441568b171472009437b86730cb2043417b82fb007a0d7c0c24033800a0104005802b006501ce0378073020900ce1198033105501be020806e80e7002c020802b0b161bbc4628005027a101451c86250a62060c524405980b2002c0618041009e004403180ab07320b3c078880e80c7010458b40598016030c020804f002204cc449404f8822052c12c86448083004400580c3020e0ed41ee83db04d6013c1198059008214cc0318411029608d45ab40639126030a02cc135112501061ed800b018600441ee826b020e0ed41e4804f04660b1c015820f10ee052c0828167129e026a008c011011e))) (q (q (ReplayFast.packedGroup 5 0x192c33986c907ae294429a8173002e0b6c0338808801b00140048007006a1fbc3df80650102213c1eb880903c209c4065400780060024003857b09b6003400f82370285007e00f8072801b0014006800702de057c12184290dfa203a006c007001a007e00482330a66136c2bd805f126a11b4237805c801b001412080250f49001e00180050012001c06d89231131001e00484db0af6001c55e86ed117a00342a88206801b002455e86f9116619ac37788c50d3214dc51c81eb0c7600dc0c24007800e0f041eb802104d5001e002800909b615ec1be858f0dda1bbc37b88bd118a19cc00381b30a6616cc2b880d1035601ac032803e800f00242c786f70d621bbc46286f91166001c214816f007a056c02840078012163c37788c50d3214dc51c86f70ce6136c1be8029000e00fc0c0865d04d600241b2800c800f0014041806507f20e6c02787a7049e007c003402980120014010808103c21fc43ff83e7014a0762010c00501d601943da40178cbe17e400b80210131005e01182f700aa06a44b44011801200e401d80110e79001e3d8800704a21b3a006c2db00f5002600b8001000600340028029048200b409a8139038600641258008805b00b4006802f082200cc0228c050fb901160068029005e00cc208802d01ae01a40b781cc80631f740f287a2805f00340148031005e010657085c28063001421d824b049a025c06f80ee805b0014032806e805700cc02c4029801a0014014813502720064015824501a900ae006802900ae00ac172802d01ea001409c813501da1f542c486f91166192c39683950fe61e940cd80da805b001409a81390032070c054802d005e01b405b8031016100b6054800502720cac0aa8097009602cc04d805a8057001400681c3027204d4015811900b203dc127804503fe00bc0ab840f075a03e402040298056003400280490052057c03c87a515c203d4116802d005e170c0198a0116ce0f04044402f811e02740b5402d887600b40428a00805300343ea80290f4a2b843f88069005d00a6015800d0092001403280a915c200a4038802f0fe101c6076807102d602742e1841102de20ac1e081e880e310ec042887a809300141f380a500920384123824504290126038804900561f5404887a680e300340248005005601e40548ae1005201c40b5809d0182170c022803280e310ec464804500b101be015800d000a020c1fc80a7016a02ec05e80fb02d1016e1ac82230241012600283e700b60294024402b801a0394071807d0c5601f4006806f01ba039406980f50056162437c863b006e192c459803500e21e9c405819a806b00cc01a80d880fb) (ReplayFast.packedGroup 4 0x74009820d109d007600280db010628c200bc0050012036c00684e303d615ec003837d0fb21ca43f78035005600cc3f2802107821f7401881fd06ca0b6c2a686ed0dee017434886b10a6a29040d38026802700240028081001a138c003837d006a1fbc3ac884f157a0f5c37686f90dee1a4445e864b0ce620243a388770026005c1568255032a022a00bc00905b60bd417b846b013e07b412a401380120b6c2bd8abd0df2192c27186ed07ae1bdc35886730d22123c4c5801306ba23bc520843502fe1a82009c2f903e20952006c0090af6003426d816f03ce0024008800d06fa06cc009801701021eb41eb802300121ea439188990dee1ac437688bd02de136c2bd89350472227c3d281e3029a0b6c02982d2802f00140728083009a02ac5184013801a0044002806502de0394000826b0dfa10440204011800e0322006c005000e0df406d800d003e00ac01980210366008c004823309b615ec2c486ed0dee1bd434888bd0ce61b2400881df0f5a0f0416d823f06ca2944520805305f2007429a80ce8023001400484db0af6162437a86c90dee19cc37c864b046624d40bb86ed04d6004c1eb8a5100220b6c29a801702e5008600283f90171007e0048005001a08cc26d857b000e0df43f787590f7e226403289350df21bdc37a884f02ee)) (q (ReplayFast.packedGroup 3 0x1fba006c005000e04e40ae80090af60df426d85890dde231400687a30f7e1c8c0358beb00030014004800704ea04e4000802111b6006403f800f02010036002800909b615ec2c486ed00ca09ac00680111012019c138801a8023002426d857b00e9003600281cf000f000c0048005001a00440238233000e136c0708a01076a03a2003c011000a003407080070066091412380ef0029003600180090af600342718013002e08bc0a140178012004c00684e3000e08dc00b8b6700d21f7400280e501060fe407880ad00c5005e03487ee80270024006801711321be432588d50012003444c86f50d9208dc2718007006a) (ReplayFast.packedGroup 2 0xb0186000c000800501c2001c09c80e88003002400080ab023a06ca000c005000e04e40ae8009001a07ac2bd8007149e1be4459864b0c7600dc000825d1292003c008883d0085004600484e300ed003e00484e300ee1fba000c00d03d60df40008091001207ac2bd8a4f0df218ec01b87d900c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h56 h58 h63 h89 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4043 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1018,Z2269,Z3384⟩,⟨⟨(R u71 Z328 71),Z4153,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1497 u95 95) u125 125),Z2480,Z3689⟩,⟨Z540,Z1848,Z2681,Z3874⟩,⟨Z795,Z2124,(R u63 (R u57 Z3011 57) 63),Z3961⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4063 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,Z2341,Z3445⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3746⟩,⟨Z586,(R u101 Z1892 101),(R u56 Z2755 56),Z3898⟩,⟨Z877,Z2193,(R (R Z3102 u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 (R u89 Z1265 89) 121),Z2366,Z3563⟩,⟨Z456,Z1737,Z2618,Z3783⟩,⟨Z665,(R u101 Z1933 101),Z2788,Z3919⟩,⟨Z903,Z2229,Z3204,Z3999⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,(R Z1340 u122 122),Z2415,Z3641⟩,⟨Z482,Z1791,Z2655,Z3832⟩,⟨(R u71 Z749 71),(R u56 Z2025 56),(R (R u56 Z2880 56) u64 64),Z3941⟩,⟨Z952,Z2250,Z3319,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4048 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,Z2299,Z3412⟩,⟨⟨(R u7 Z337 7),Z4160,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1534,Z2487,Z3710⟩,⟨Z547,Z1867,Z2688,Z3878⟩,⟨Z811,Z2135,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3966⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2345,Z3469⟩,⟨(R u89 (R u65 Z430 65) 89),(R u101 (R u65 Z1692 65) 101),Z2583,Z3758⟩,⟨Z594,(R u101 Z1899 101),Z2762,Z3903⟩,⟨Z881,(R (R Z2217 u105 105) u123 123),(R u57 Z3111 57),Z3985⟩⟩,⟨⟨⟨Z155,Z4108,Z155,Z155⟩,(R u121 (R u89 Z1274 89) 121),Z2371,Z3569⟩,⟨Z460,Z1753,(R (R Z2642 u113 113) u123 123),Z3789⟩,⟨(R Z678 u30 30),(R u101 Z1939 101),Z2799,Z3923⟩,⟨Z908,Z2233,(R (R Z3209 u122 122) u125 125),Z4006⟩⟩,⟨⟨⟨Z262,Z4135,Z262,Z262⟩,(R (R Z1392 u95 95) u123 123),Z2440,Z3651⟩,⟨Z487,Z1817,(R u56 Z2659 56),Z3839⟩,⟨Z771,(R u56 Z2030 56),(R (R u56 Z2885 56) u64 64),Z3946⟩,⟨Z969,Z2255,Z3327,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4054 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),Z2329,Z3430⟩,⟨(R u7 Z342 7),Z1544,(R u57 Z2499 57),Z3716⟩,⟨Z561,(R u37 Z1874 37),Z2700,Z3882⟩,⟨(R u89 (R u65 Z845 65) 89),(R Z2143 u58 58),(R (R (R Z3078 u28 28) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1196 32),Z2351,Z3501⟩,⟨Z446,Z1724,(R Z2590 u113 113),Z3762⟩,⟨Z598,(R u37 Z1907 37),(R u56 Z2767 56),(R Z3907 u29 29)⟩,⟨Z889,(R Z2221 u123 123),(R (R Z3179 u58 58) u64 64),Z3989⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,(R u121 (R u89 Z1280 89) 121),Z2375,Z3615⟩,⟨Z472,Z1759,Z2647,Z3811⟩,⟨Z701,(R u37 (R u7 Z1974 7) 37),(R u63 (R u56 Z2811 56) 63),Z3928⟩,⟨Z917,Z2237,(R u63 (R u31 Z3230 31) 63),Z4012⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,Z1428,(R Z2456 u64 64),Z3656⟩,⟨(R (R Z519 u15 15) u27 27),Z1829,Z2663,Z3860⟩,⟨(R u32 Z775 32),(R Z2061 u120 120),(R u57 Z2923 57),Z3951⟩,⟨Z982,Z2260,Z3335,(R (R Z4034 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4058 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1120,Z2335,Z3436⟩,⟨(R u71 Z368 71),(R Z1552 u96 96),Z2545,Z3724⟩,⟨(R Z570 u28 28),(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101),Z3886⟩,⟨Z868,(R (R Z2168 u105 105) u122 122),Z3098,Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4097,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u56 (R u32 Z1202 32) 56),Z2358,Z3512⟩,⟨Z452,Z1729,Z2594,Z3776⟩,⟨Z635,(R u37 Z1911 37),Z2771,Z3913⟩,⟨Z897,Z2225,(R (R Z3183 u30 30) u58 58),Z3993⟩⟩,⟨⟨⟨Z164,Z4122,Z164,Z164⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u63 Z2388 63),Z3619⟩,⟨Z478,Z1765,Z2651,Z3828⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z2000 71) 101),(R u56 Z2862 56),Z3935⟩,⟨Z945,Z2241,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4020⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4147,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1435,(R Z2461 u64 64),Z3663⟩,⟨Z526,Z1843,Z2667,Z3864⟩,⟨(R Z780 u15 15),(R u57 Z2076 57),(R u63 (R u57 Z3000 57) 63),Z3955⟩,⟨(R Z996 u28 28),Z2264,Z3353,(R Z4039 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4044 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1019,Z2270,Z3385⟩,⟨⟨(R u71 Z330 71),Z4155,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1531,Z2482,Z3696⟩,⟨Z541,Z1853,Z2682,Z3875⟩,⟨Z797,Z2126,(R u57 Z3013 57),Z3962⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),Z2342,Z3446⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3752⟩,⟨Z588,(R u101 Z1895 101),(R u56 Z2757 56),Z3899⟩,⟨Z878,Z2194,(R Z3104 u122 122),Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4105,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 (R u89 Z1268 89) 121),Z2367,Z3564⟩,⟨Z457,Z1749,Z2619,Z3784⟩,⟨(R Z673 u30 30),(R u101 Z1934 101),Z2796,Z3920⟩,⟨Z904,Z2230,(R (R Z3205 u122 122) u125 125),(R Z4000 u27 27)⟩⟩,⟨⟨⟨Z186,Z4132,Z186,Z186⟩,(R u89 Z1369 89),(R Z2432 u127 127),Z3644⟩,⟨Z483,Z1799,Z2656,Z3833⟩,⟨Z758,(R u56 Z2027 56),(R (R u56 Z2881 56) u64 64),Z3942⟩,⟨Z958,Z2251,Z3321,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4051 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1044 u5 5) u23 23) u29 29),(R u101 Z2304 101),Z3424⟩,⟨⟨(R u7 Z339 7),Z4165,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1535,(R u57 Z2490 57),Z3712⟩,⟨Z548,Z1868,Z2689,Z3879⟩,⟨(R u1 Z814 1),(R Z2138 u58 58),(R (R (R Z3075 u28 28) u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,Z2346,Z3488⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),Z2586,Z3759⟩,⟨Z595,(R u101 Z1901 101),(R u56 Z2764 56),Z3904⟩,⟨Z882,(R Z2218 u105 105),(R u63 (R u57 Z3116 57) 63),Z3986⟩⟩,⟨⟨⟨Z156,Z4109,Z156,Z156⟩,(R u121 (R u89 Z1276 89) 121),Z2372,Z3570⟩,⟨Z462,Z1754,(R Z2643 u113 113),Z3791⟩,⟨Z682,(R u37 (R u7 Z1962 7) 37),Z2806,Z3924⟩,⟨Z909,Z2234,(R Z3210 u122 122),Z4008⟩⟩,⟨⟨⟨Z264,Z4137,Z264,Z264⟩,Z1422,Z2444,Z3652⟩,⟨Z493,Z1818,(R u56 Z2660 56),Z3854⟩,⟨(R u32 Z772 32),(R u56 Z2031 56),(R u57 Z2919 57),Z3947⟩,⟨Z970,Z2257,Z3328,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4055 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,Z2330,Z3432⟩,⟨(R u7 Z343 7),Z1545,(R u57 Z2503 57),Z3718⟩,⟨Z564,(R u37 Z1875 37),(R u37 Z2703 37),Z3883⟩,⟨(R u65 Z849 65),(R (R Z2164 u105 105) u122 122),Z3095,Z3971⟩⟩,⟨⟨⟨Z87,Z4091,Z87,Z87⟩,(R u56 (R u32 Z1197 32) 56),Z2353,Z3508⟩,⟨Z447,Z1726,(R (R Z2591 u113 113) u122 122),Z3763⟩,⟨(R (R (R Z620 u5 5) u15 15) u29 29),(R u37 Z1908 37),(R u56 Z2768 56),(R Z3908 u29 29)⟩,⟨Z891,(R (R Z2222 u105 105) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨Z161,Z4116,Z161,Z161⟩,Z1288,Z2382,Z3616⟩,⟨Z473,Z1760,(R u56 Z2648 56),Z3823⟩,⟨Z702,(R u101 (R u71 Z1988 71) 101),(R u63 Z2817 63),Z3929⟩,⟨Z921,Z2238,(R u63 (R u31 Z3231 31) 63),Z4015⟩⟩,⟨⟨⟨Z290,Z4142,Z290,Z290⟩,Z1429,(R Z2458 u64 64),Z3658⟩,⟨Z522,Z1831,(R u56 Z2664 56),Z3861⟩,⟨Z776,(R u57 Z2067 57),(R u57 Z2924 57),Z3952⟩,⟨(R Z991 u28 28),Z2261,Z3337,(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4059 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1123,Z2336,Z3437⟩,⟨(R u71 Z370 71),(R u32 (R u31 Z1614 31) 32),Z2547,Z3727⟩,⟨(R Z571 u28 28),(R u101 Z1889 101),(R u101 Z2742 101),Z3895⟩,⟨Z869,(R Z2169 u122 122),(R (R Z3099 u122 122) u123 123),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4098,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1209,Z2361,Z3515⟩,⟨Z453,Z1732,Z2613,Z3778⟩,⟨(R Z646 u69 69),(R u37 Z1912 37),Z2778,Z3914⟩,⟨Z899,Z2226,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3994⟩⟩,⟨⟨⟨Z181,Z4126,Z181,Z181⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2394 63),Z3620⟩,⟨Z479,Z1773,(R u56 Z2652 56),Z3829⟩,⟨(R u71 Z740 71),Z2011,(R u56 Z2865 56),Z3936⟩,⟨Z947,Z2242,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4021⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4148,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1436,Z2464,Z3665⟩,⟨Z529,Z1844,Z2675,Z3866⟩,⟨Z785,(R u57 Z2080 57),(R u57 Z3001 57),Z3957⟩,⟨Z998,Z2265,Z3372,(R Z4040 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4045 u27 27),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1020,Z2276,Z3386⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4156,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1532,Z2483,Z3707⟩,⟨Z545,Z1856,Z2683,Z3876⟩,⟨Z799,Z2130,Z3052,(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4080,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1167 71),Z2343,Z3456⟩,⟨(R u89 (R u65 Z421 65) 89),(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58),Z3754⟩,⟨Z591,(R u101 Z1896 101),Z2758,Z3900⟩,⟨Z879,Z2195,(R u63 (R u57 Z3106 57) 63),(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4106,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 (R u89 Z1270 89) 121),Z2368,Z3566⟩,⟨Z458,Z1750,Z2630,Z3786⟩,⟨(R Z675 u30 30),(R u101 Z1936 101),Z2797,Z3921⟩,⟨Z905,Z2231,(R (R Z3206 u122 122) u125 125),(R Z4001 u29 29)⟩⟩,⟨⟨⟨Z187,Z4133,Z187,Z187⟩,(R u89 Z1370 89),(R Z2433 u127 127),Z3645⟩,⟨Z484,Z1813,Z2657,Z3835⟩,⟨Z769,(R u56 Z2028 56),(R (R u56 Z2883 56) u64 64),(R Z3943 u27 27)⟩,⟨Z964,Z2252,Z3322,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,(R u101 Z2317 101),Z3425⟩,⟨(R u7 Z340 7),Z1536,(R u57 Z2493 57),Z3713⟩,⟨Z557,Z1869,Z2693,Z3880⟩,⟨(R u1 Z821 1),(R Z2140 u58 58),(R (R Z3076 u28 28) u58 58),Z3968⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4087,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1193 32),Z2348,Z3489⟩,⟨Z443,Z1712,(R (R Z2588 u113 113) u122 122),Z3760⟩,⟨Z596,(R u101 (R Z1904 u69 69) 101),(R u56 Z2765 56),(R Z3905 u27 27)⟩,⟨Z884,(R (R Z2219 u105 105) u123 123),(R u63 (R u57 Z3117 57) 63),Z3987⟩⟩,⟨⟨⟨Z158,Z4111,Z158,Z158⟩,(R u121 (R u89 Z1277 89) 121),Z2373,Z3613⟩,⟨Z467,Z1756,(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨Z690,(R u37 (R u7 Z1971 7) 37),(R u56 Z2807 56),Z3926⟩,⟨Z910,Z2235,(R u63 (R u31 Z3227 31) 63),Z4009⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4138,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1423,Z2448,Z3653⟩,⟨Z497,Z1819,Z2661,Z3858⟩,⟨Z773,Z2033,(R u57 Z2920 57),Z3948⟩,⟨Z973,Z2258,Z3331,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4056 u29 29),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1088,Z2332,Z3433⟩,⟨(R u7 Z344 7),Z1546,Z2541,Z3719⟩,⟨(R Z567 u28 28),(R u37 Z1882 37),(R u37 Z2712 37),Z3884⟩,⟨Z864,(R (R Z2166 u105 105) u122 122),Z3096,Z3972⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R u32 Z1199 32),Z2354,Z3509⟩,⟨Z450,Z1727,(R (R Z2592 u113 113) u122 122),Z3764⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u37 Z1909 37),(R u56 Z2769 56),Z3911⟩,⟨Z892,Z2223,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3991⟩⟩,⟨⟨⟨Z162,Z4118,Z162,Z162⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2383,Z3617⟩,⟨Z476,Z1761,Z2649,Z3826⟩,⟨Z703,(R u101 (R u71 Z1997 71) 101),(R (R Z2856 u120 120) u127 127),Z3933⟩,⟨(R (R Z938 u23 23) u27 27),Z2239,(R (R u63 Z3232 63) u64 64),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4144,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1430,(R Z2459 u64 64),Z3660⟩,⟨Z523,Z1839,(R u56 Z2665 56),Z3862⟩,⟨(R u32 Z777 32),(R u57 Z2070 57),(R u57 Z2926 57),Z3953⟩,⟨(R Z992 u28 28),Z2262,Z3339,(R Z4037 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4060 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1124,Z2339,Z3439⟩,⟨Z387,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2548,Z3733⟩,⟨(R Z572 u28 28),(R u101 Z1890 101),Z2753,Z3896⟩,⟨Z873,Z2170,(R (R Z3100 u122 122) u123 123),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1220,Z2362,Z3519⟩,⟨Z454,Z1734,Z2615,Z3780⟩,⟨Z652,(R u37 Z1913 37),Z2784,Z3915⟩,⟨Z901,Z2227,Z3198,Z3996⟩⟩,⟨⟨⟨Z182,Z4127,Z182,Z182⟩,Z1325,(R Z2404 u15 15),Z3632⟩,⟨Z480,Z1787,(R u56 Z2653 56),Z3830⟩,⟨(R u71 Z742 71),Z2022,(R u56 Z2869 56),Z3939⟩,⟨Z948,Z2243,Z3317,Z4022⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4150,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1440,Z2471,Z3666⟩,⟨Z535,Z1845,Z2676,Z3868⟩,⟨Z788,Z2117,(R u57 Z3002 57),Z3958⟩,⟨Z1010,Z2266,Z3373,(R Z4041 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4047 u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1021,(R u37 Z2278 37),Z3390⟩,⟨⟨Z334,Z4159,Z334,Z334⟩,Z1533,Z2486,Z3708⟩,⟨Z546,Z1865,Z2687,Z3877⟩,⟨Z802,Z2132,(R (R Z3073 u58 58) u64 64),(R Z3964 u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4083,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1171 71),Z2344,Z3458⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1678 1) 37),Z2579,Z3757⟩,⟨Z593,(R u101 Z1898 101),Z2760,Z3901⟩,⟨Z880,Z2205,(R u57 Z3110 57),(R Z3983 u29 29)⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,(R u121 (R u89 Z1271 89) 121),Z2369,Z3568⟩,⟨Z459,Z1752,(R (R Z2641 u113 113) u123 123),Z3787⟩,⟨(R Z676 u30 30),(R u101 Z1937 101),Z2798,Z3922⟩,⟨Z906,Z2232,(R (R Z3207 u122 122) u125 125),Z4003⟩⟩,⟨⟨⟨Z188,Z4134,Z188,Z188⟩,Z1375,Z2435,Z3647⟩,⟨Z485,Z1814,(R u56 Z2658 56),Z3837⟩,⟨(R u32 Z770 32),Z2029,(R (R u56 Z2884 56) u64 64),(R Z3944 u29 29)⟩,⟨Z966,Z2253,Z3324,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4053 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1058,(R (R Z2325 u105 105) u125 125),Z3427⟩,⟨(R u7 Z341 7),Z1543,(R u57 Z2497 57),Z3715⟩,⟨Z559,Z1870,(R Z2698 u120 120),Z3881⟩,⟨(R u65 Z840 65),(R Z2141 u58 58),(R (R Z3077 u28 28) u64 64),Z3969⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 Z1195 56),Z2349,Z3500⟩,⟨Z444,Z1723,(R (R Z2589 u113 113) u122 122),Z3761⟩,⟨Z597,(R u37 Z1906 37),(R u56 Z2766 56),(R Z3906 u27 27)⟩,⟨Z887,(R (R Z2220 u105 105) u123 123),Z3158,Z3988⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,(R u121 (R u89 Z1279 89) 121),Z2374,Z3614⟩,⟨Z470,Z1758,(R (R Z2646 u113 113) u123 123),Z3801⟩,⟨Z699,(R u37 (R u7 Z1973 7) 37),(R u63 (R u56 Z2808 56) 63),Z3927⟩,⟨Z911,Z2236,(R u63 (R u31 Z3229 31) 63),Z4011⟩⟩,⟨⟨⟨Z284,Z4140,Z284,Z284⟩,Z1424,Z2450,Z3654⟩,⟨(R (R Z514 u15 15) u27 27),Z1825,Z2662,Z3859⟩,⟨(R u32 Z774 32),Z2055,(R u57 Z2921 57),Z3949⟩,⟨Z976,Z2259,Z3333,Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4057 u29 29),Z35,Z35⟩,(R Z1102 u30 30),Z2333,Z3434⟩,⟨(R u71 Z367 71),(R Z1547 u96 96),Z2542,Z3722⟩,⟨(R Z569 u28 28),(R u37 Z1883 37),Z2722,Z3885⟩,⟨Z866,(R (R Z2167 u105 105) u122 122),Z3097,Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4093,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 (R u32 Z1200 32) 56),Z2356,Z3510⟩,⟨Z451,Z1728,(R Z2593 u122 122),Z3775⟩,⟨Z631,(R u37 Z1910 37),Z2770,Z3912⟩,⟨Z894,Z2224,(R (R Z3182 u30 30) u64 64),Z3992⟩⟩,⟨⟨⟨Z163,Z4120,Z163,Z163⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u63 Z2385 63),Z3618⟩,⟨Z477,Z1763,Z2650,Z3827⟩,⟨Z704,(R u101 (R u71 Z1999 71) 101),(R u56 Z2860 56),Z3934⟩,⟨(R (R Z943 u23 23) u27 27),Z2240,Z3302,(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z4145,(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,Z1434,(R Z2460 u64 64),Z3661⟩,⟨Z525,Z1842,(R u56 Z2666 56),Z3863⟩,⟨(R u32 Z778 32),(R u57 Z2074 57),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3954⟩,⟨(R Z995 u28 28),Z2263,Z3351,(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4062 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1127,Z2340,Z3443⟩,⟨(R u1 Z389 1),Z1659,(R Z2562 u58 58),Z3742⟩,⟨Z575,(R u101 Z1891 101),(R u56 Z2754 56),Z3897⟩,⟨Z875,Z2191,(R (R Z3101 u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1232 u96 96) u120 120),Z2365,Z3531⟩,⟨Z455,Z1735,Z2616,Z3782⟩,⟨Z663,(R u101 Z1932 101),Z2786,Z3916⟩,⟨Z902,Z2228,Z3200,Z3997⟩⟩,⟨⟨⟨Z183,Z4128,Z183,Z183⟩,Z1328,Z2409,Z3635⟩,⟨Z481,Z1788,(R u56 Z2654 56),Z3831⟩,⟨(R u71 Z746 71),(R u56 Z2023 56),(R u56 Z2875 56),Z3940⟩,⟨Z950,Z2244,Z3318,Z4023⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4151,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1441 u96 96),Z2475,Z3670⟩,⟨Z538,Z1847,Z2677,Z3873⟩,⟨Z791,Z2121,(R u63 (R u57 Z3010 57) 63),Z3960⟩,⟨Z1017,Z2268,Z3382,(R Z4042 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
