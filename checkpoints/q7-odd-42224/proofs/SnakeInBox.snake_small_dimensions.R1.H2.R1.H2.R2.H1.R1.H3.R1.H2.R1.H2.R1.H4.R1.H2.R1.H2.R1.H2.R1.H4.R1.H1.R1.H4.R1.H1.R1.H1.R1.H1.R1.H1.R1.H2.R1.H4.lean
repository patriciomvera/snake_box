import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2337980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (lf 123705863954589) (lf 4362510381) (lf 122610245099679)) (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (lf 25841275035683) (lf 869299194036617376) (lf 7047274537)) (node (node (lf 117110136348821) (lf 139650460008506) (lf 117110136348821) (lf 117110136348821)) (lf 3288703013) (lf 1925339) (lf 679987)) (node (lf 120409073885339) (lf 3691405331) (lf 119311441666201) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3178845) (lf 9463472261) (lf 9463472261)) (lf 2617548835) (lf 35738356244535) (lf 141302345441489)) (node (node (lf 10805715081) (lf 1376296) (lf 10805715081) (lf 10805715081)) (lf 100617059360931) (lf 125907840344261) (lf 8255299691)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 1062944631225090188) (lf 15906611405) (lf 7986798647)) (node (lf 121506572230797) (lf 531458844581576726) (lf 68725987057755) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3260783) (lf 40134926082057) (lf 40134926082057)) (lf 29140078370853) (lf 96114251527134608588390430) (lf 59930162520133)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 468400752277372936) (lf 1646665) (lf 139104127639781)) (node (node (lf 17593863946260) (lf 126458870415456) (lf 17593863946260) (lf 17593863946260)) (lf 16040452267) (lf 5704933395) (lf 141304224653533)) (node (lf 6375596055) (lf 106115288719513) (lf 121510733455517) (lf 3244321))) (node (node (node (lf 24740957888517) (lf 117657945423896) (lf 24740957888517) (lf 24740957888517)) (lf 125905692565667) (lf 140200551833759) (lf 4353927054535982596134)) (node (node (lf 46732801122309) (lf 117659958689846) (lf 46732801122309) (lf 46732801122309)) (lf 1400875) (lf 128106595147913) (lf 1648386740300070958)) (node (lf 119309428072601) (lf 106114751783085) (lf 52232641372183) (lf 140754603065566)) (node (lf 35736342749209) (lf 105015911211163) (lf 53332690034719) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 8389140525) (lf 1843297)) (node (node (lf 5435957261) (lf 139648446742556) (lf 5435957261) (lf 5435957261)) (lf 56628003282983) (lf 9445602264933327044768) (lf 57731139051561)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 3984712917445207425036) (lf 6241787981) (lf 2072757)) (node (lf 981886983952621714) (lf 3557187621) (lf 1008925627905638600) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (lf 3422904355) (lf 69823350956087) (lf 9445746397716005191840)) (node (node (lf 14027071633) (lf 100067101294636) (lf 14027071633) (lf 14027071633)) (lf 1035923583082487970) (lf 1026937276964864197) (lf 16040960235)) (node (node (lf 100615985488019) (lf 125358553464916) (lf 100615985488019) (lf 100615985488019)) (lf 3288719399) (lf 1712209) (lf 8389615707)) (node (lf 990879889489084564) (lf 105015777091735) (lf 68725987057749) (lf 3227925))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (lf 55528894308389) (lf 140200686117051) (lf 486445941139456068)) (node (node (lf 29139004465171) (lf 116560312827956) (lf 29139004465171) (lf 29139004465171)) (lf 92919941079177) (lf 44535120437257) (lf 139104127590573)) (node (node (lf 88520954929301) (lf 126459138850916) (lf 88520954929301) (lf 88520954929301)) (lf 8781505959783715651750) (lf 1744981) (lf 69827243663455)) (node (lf 10805829783) (lf 101716973658265) (lf 123709890863261) (lf 3227941))) (node (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 99517145063557) (lf 1581121) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 1490998) (lf 99516071190675) (lf 99516071190675)) (lf 10994736881380318609451) (lf 128107668971721) (lf 139654017663206)) (node (lf 7969822190145161576596) (lf 106114751766673) (lf 531476438915268630) (lf 140203706269886)) (node (lf 53328528777241) (lf 104466155389082) (lf 69825364451415) (lf 3244349)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 8389042205) (lf 53332622934096)) (node (node (lf 3288604689) (lf 102265856147496) (lf 3288604689) (lf 3288604689)) (lf 56628540203047) (lf 55530505183301) (lf 128108608430249)) (node (node (lf 47832447000599) (lf 138551351017536) (lf 47832447000599) (lf 47832447000599)) (lf 95119232770189) (lf 5167947789) (lf 1040503)) (node (lf 6241394717) (lf 12148056213) (lf 6376087579) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 11476983971) (lf 34638576148511) (lf 6913040483)) (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (lf 26940786663461) (lf 56630687899719) (lf 1941613)) (node (node (lf 819742003801809042) (lf 139652204838996) (lf 819742003801809042) (lf 819742003801809042)) (lf 7449468971) (lf 1513254010118275088) (lf 8523833403)) (node (lf 1302559) (lf 104465954168982) (lf 68725987057693) (lf 3227927))) (node (node (node (lf 110512261111941) (lf 92369177608216) (lf 110512261111941) (lf 110512261111941)) (lf 55528894275589) (lf 140200686117039) (lf 486445941139210276)) (node (node (lf 29139004497941) (lf 126455917625396) (lf 29139004497941) (lf 29139004497941)) (lf 97318121808009) (lf 468418346611163144) (lf 1135037413930598572)) (node (node (lf 88520954929289) (lf 1884262) (lf 88520954929289) (lf 88520954929289)) (lf 35737416622121) (lf 51132995510293) (lf 572024230805094494)) (node (lf 12819095707) (lf 833265998702641304) (lf 139103053652125) (lf 3227943))) (node (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (lf 125905692565637) (lf 4362477601) (lf 1071984270166769830)) (node (node (lf 86321931657349) (lf 109963645616186) (lf 86321931657349) (lf 86321931657349)) (lf 129204227498147) (lf 8560226109437932765320) (lf 974947)) (node (lf 1269787) (lf 864788446912512144) (lf 118761685827734) (lf 141304224555201)) (node (lf 35736342700049) (lf 4362559517) (lf 12913153249393756520478) (lf 3162431)))) (node (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 11658900736126495391772) (lf 141302345490653)) (node (node (lf 9731940489) (lf 117659019165736) (lf 9731940489) (lf 9731940489)) (lf 100616656707747) (lf 55531042086981) (lf 128108407095464)) (node (node (lf 10256777031044749778962) (lf 123158724870216) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 130303739076749) (lf 15906513101) (lf 8523800679)) (node (lf 88521223397517) (lf 30239992635415) (lf 14967070875) (lf 3162383))) (node (node (node (lf 40133852209157) (lf 3244397) (lf 40133852209157) (lf 40133852209157)) (lf 29139809902627) (lf 69823216672815) (lf 6913024035)) (node (node (lf 10134659219) (lf 126455380754476) (lf 10134659219) (lf 10134659219)) (lf 26940786647049) (lf 127008023060679) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 1753174) (lf 18143619768341) (lf 18143619768341)) (lf 12819243183) (lf 123159329734856) (lf 8389615725)) (node (lf 6375612447) (lf 106115288719541) (lf 105181121517887267174711324) (lf 3244315))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 95119098552483) (lf 140200551866551) (lf 61029808365639)) (node (node (lf 46732801155093) (lf 102266795671606) (lf 46732801155093) (lf 46732801155093)) (lf 8560081976655523119240) (lf 110514274869385) (lf 69826438324327)) (node (node (lf 88520954912905) (lf 2080894) (lf 88520954912905) (lf 88520954912905)) (lf 35737416572945) (lf 50583239688212) (lf 572022031244836926)) (node (lf 14966841503) (lf 3959840811) (lf 9298167940976408625308) (lf 3195179))) (node (node (node (lf 385055) (lf 109961632350236) (lf 385055) (lf 385055)) (lf 8412526037914533249156) (lf 141300197744825) (lf 7047274597)) (node (node (lf 117108257235077) (lf 125356808634426) (lf 117108257235077) (lf 117108257235077)) (lf 1053937981860438178) (lf 876635) (lf 1007699)) (node (lf 87421711769747) (lf 3557187619) (lf 119311441764553) (lf 141304157438144)) (node (lf 87045020344130017658339344) (lf 8389091381) (lf 140202833862875) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (lf 106113677910169) (lf 4362510365) (lf 1008928926708973726)) (node (node (lf 11678236816) (lf 126454307012636) (lf 11678236816) (lf 11678236816)) (lf 30239321546787) (lf 1153027620231119024) (lf 57731273269289)) (node (node (lf 7822122132367603810436) (lf 109964048269376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288702989) (lf 15705260236) (lf 549504032302579762)) (node (lf 120409073901723) (lf 3959840803) (lf 123709622493337) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3195229) (lf 10000343173) (lf 10000343173)) (lf 6644080675) (lf 69823350956091) (lf 141302345441441)) (node (node (lf 11879456905) (lf 138549740404776) (lf 11879456905) (lf 11879456905)) (lf 127005875298467) (lf 112713432342661) (lf 7449960491)) (node (node (lf 100615985504407) (lf 139651399532616) (lf 100615985504407) (lf 100615985504407)) (lf 1062946280693858444) (lf 14832738445) (lf 7986667575)) (node (lf 121506840682645) (lf 531454995955236886) (lf 53332555816989) (lf 3326223))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 24741763391493) (lf 106115691405495) (lf 55531981545509)) (node (node (lf 15944596496403) (lf 102266661453876) (lf 15944596496403) (lf 15944596496403)) (lf 468400752277356552) (lf 44535120453701) (lf 130307900350637)) (node (node (lf 13745371906056) (lf 1835104) (lf 13745371906056) (lf 13745371906056)) (lf 12819226791) (lf 6107619411) (lf 16980484317)) (node (lf 6375858207) (lf 101717107875993) (lf 139103053766813) (lf 3293473))) (node (node (node (lf 9887797121270329483268) (lf 125354526933016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517413531813) (lf 9371810785588751483038) (lf 4353900032388126785574)) (node (node (lf 83417800140907063963435012) (lf 123157516910646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 32438747488291) (lf 114912455598217) (lf 140203773485287)) (node (lf 119309428007049) (lf 106114751783081) (lf 531476438915366982) (lf 140754603065534)) (node (lf 53328528793625) (lf 104466155389082) (lf 69825498701911) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (lf 106113677893785) (lf 8389140509) (lf 53332690051153)) (node (node (lf 2214731785) (lf 94569274638376) (lf 2214731785) (lf 2214731785)) (lf 56628540153895) (lf 1153027619828400288) (lf 7047028777)) (node (node (lf 30238247673875) (lf 125357211287616) (lf 30238247673875) (lf 30238247673875)) (lf 97318390292645) (lf 7315529805) (lf 1876181)) (node (lf 1286173) (lf 3557072917) (lf 1008925627771322520) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3162463) (lf 11074117765) (lf 11074117765)) (lf 3615787041520735256611) (lf 69823350956079) (lf 9445746397716005126304)) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (lf 1035927981531660455) (lf 1026932878649892996) (lf 15906726059)) (node (node (lf 118208171532435) (lf 126458065109076) (lf 118208171532435) (lf 118208171532435)) (lf 4228259887) (lf 53331750395977) (lf 8389615675)) (node (lf 990879889489084556) (lf 105015642742935) (lf 53332555767837) (lf 3277077))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 55528088969221) (lf 106115691372719) (lf 486445941139456036)) (node (node (lf 46731190509587) (lf 117659824472116) (lf 46731190509587) (lf 46731190509587)) (lf 101716705222823) (lf 468418346611163204) (lf 130307497500845)) (node (node (lf 84122774184073) (lf 1867876) (lf 84122774184073) (lf 84122774184073)) (lf 1450033) (lf 51132995625029) (lf 69827243663423)) (node (lf 12819112095) (lf 106115288604825) (lf 139103322218653) (lf 3309861))) (node (node (node (lf 112710479126669) (lf 139648178307096) (lf 112710479126669) (lf 112710479126669)) (lf 125906229469349) (lf 4362592305) (lf 131407143297191)) (node (node (lf 117108257235091) (lf 138550679928886) (lf 117108257235091) (lf 117108257235091)) (lf 102816082665643) (lf 128107132035209) (lf 131407344877742)) (node (lf 7969822186296669536392) (lf 106114751733905) (lf 122610110881991) (lf 141304359002337)) (node (lf 35736342732817) (lf 12550750362) (lf 52232909938719) (lf 3277117)))) (node (node (node (node (lf 1409359877) (lf 3293515) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 8388976669) (lf 53332622934048)) (node (node (lf 5436088337) (lf 105564391079976) (lf 5436088337) (lf 5436088337)) (lf 10847144907794660253730) (lf 55531042054213) (lf 128108474212521)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 130303739125925) (lf 7315628109) (lf 974951)) (node (lf 6241361941) (lf 101167217803412) (lf 4501428942933745877018) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 93469629776035) (lf 69823216705591) (lf 7181475939)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (lf 26940786663433) (lf 179226167279687) (lf 68726792478821)) (node (node (lf 963857191877664914) (lf 123159664394326) (lf 963857191877664914) (lf 963857191877664914)) (lf 7449468967) (lf 123709085556937) (lf 8255266875)) (node (lf 2214846491) (lf 101167352037526) (lf 68725718556749) (lf 3277079))) (node (node (node (lf 92919001391241) (lf 94568200896536) (lf 92919001391241) (lf 92919001391241)) (lf 88253503491431971867082756) (lf 140200686117023) (lf 1062977070777794724)) (node (node (lf 46731190542357) (lf 1474612) (lf 46731190542357) (lf 46731190542357)) (lf 128104984289445) (lf 468418346611146760) (lf 1067481769849749676)) (node (node (lf 119307817394327) (lf 138553901154406) (lf 119307817394327) (lf 119307817394327)) (lf 35737416605737) (lf 50583239802948) (lf 572024230805094462)) (node (lf 14966579355) (lf 864792845495894168) (lf 9298167940976811344076) (lf 3260711))) (node (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 125906229436549) (lf 35738289045536) (lf 127558852591782)) (node (node (lf 99516339658901) (lf 116560715481146) (lf 99516339658901) (lf 99516339658901)) (lf 129205167038635) (lf 8560262138234951729288) (lf 974931)) (node (lf 10404368998033204142098) (lf 864788446778294416) (lf 999917878962077846) (lf 141304291885280)) (node (lf 53328528744465) (lf 8389140539) (lf 12913288357932669026334) (lf 3211583)))) (node (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 11658900736126495326236) (lf 123710025212065)) (node (node (lf 10805715085) (lf 123156577386536) (lf 10805715085) (lf 10805715085)) (lf 127004935774371) (lf 55531042021381) (lf 1925227)) (node (node (lf 10256777044239291965458) (lf 125357748158536) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 792728653582860428) (lf 14832738501) (lf 8523800663)) (node (lf 121506840682651) (lf 34638307581975) (lf 122060556427418) (lf 3211535))) (node (node (node (lf 40134925950981) (lf 3309933) (lf 40134925950981) (lf 40134925950981)) (lf 55528088969251) (lf 69823216672799) (lf 7181459491)) (node (node (lf 10403094675) (lf 1409068) (lf 10403094675) (lf 10403094675)) (lf 216195324652584968) (lf 14362935495) (lf 59930162339885)) (node (node (lf 13745439023113) (lf 138552827412566) (lf 13745439023113) (lf 13745439023113)) (lf 16040468655) (lf 123159329734800) (lf 8389501021)) (node (lf 2080595991) (lf 101717107974313) (lf 139103322218715) (lf 3277083))) (node (node (node (lf 900803498022609028) (lf 105563317338136) (lf 900803498022609028) (lf 900803498022609028)) (lf 99517145063587) (lf 140200551866543) (lf 61029808365607)) (node (node (lf 29139004465157) (lf 105565330604086) (lf 29139004465157) (lf 29139004465157)) (lf 8560118005452542083208) (lf 114912455614601) (lf 69826438324271)) (node (node (lf 101715094446217) (lf 139654889193596) (lf 101715094446217) (lf 101715094446217)) (lf 11215841098488869093392) (lf 990910679573102740) (lf 141304358887615)) (node (lf 8191210140627843104918) (lf 3959840795) (lf 1826911) (lf 3244331))) (node (node (node (lf 148437157003280) (lf 116558702215196) (lf 148437157003280) (lf 148437157003280)) (lf 8412526040113556504708) (lf 141300197744817) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 126456320278586) (lf 117110136316053) (lf 117110136316053)) (lf 1053944578930204834) (lf 181426532859980) (lf 1007667)) (node (lf 102815008792731) (lf 3557187603) (lf 119311441764505) (lf 3162371)) (node (lf 87046201075363972919820304) (lf 3959791645) (lf 140202833862871) (lf 3195205))))) (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (lf 123705863954585) (lf 8389140533) (lf 1144037465621479582)) (node (node (lf 1187857) (lf 1277980) (lf 1187857) (lf 1187857)) (lf 56627600613411) (lf 1153027620231119008) (lf 7047258185)) (node (node (lf 7822230218758660702340) (lf 116561118134336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7315267629) (lf 1679437) (lf 2072805)) (node (lf 120409073868947) (lf 3959840787) (lf 119311307448473) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3244381) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 35738356211759) (lf 9445746397716005191888)) (node (node (lf 14026940553) (lf 139649252048936) (lf 14026940553) (lf 14026940553)) (lf 127005875364007) (lf 117111478853765) (lf 7181459499)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 1433647) (lf 15906480269) (lf 8523849851)) (node (lf 121506572181645) (lf 531458844581478422) (lf 68725718605909) (lf 3178773))) (node (node (node (lf 9740205143287027277828) (lf 3309935) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 55528357437477) (lf 106115691405487) (lf 57731139018789)) (node (node (lf 29138736029715) (lf 105565196386356) (lf 29138736029715) (lf 29138736029715)) (lf 97318121824421) (lf 40136939708425) (lf 139104127639725)) (node (node (lf 17593863946248) (lf 138553498501216) (lf 17593863946248) (lf 17593863946248)) (lf 16040452263) (lf 5839151123) (lf 140754468831452)) (node (lf 3468267126628559306774) (lf 106115288703145) (lf 123709890928797) (lf 3326241))) (node (node (node (lf 86321394720901) (lf 126454038577176) (lf 86321394720901) (lf 86321394720901)) (lf 95119098552453) (lf 9371810785588483047582) (lf 4353927054535982366758)) (node (node (lf 83418980732527781374738436) (lf 125356540198966) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 58827831861283) (lf 128107668906181) (lf 140203773485231)) (node (lf 6789122479188201341064) (lf 106114751766697) (lf 531476438915366934) (lf 140754602934462)) (node (lf 53330676293663) (lf 12752216234) (lf 53332690001951) (lf 3326257)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (lf 123705863938201) (lf 3557138461) (lf 53332690051105)) (node (node (lf 3288473609) (lf 98967321215016) (lf 3288473609) (lf 3288473609)) (lf 30239724199971) (lf 1613893) (lf 128108608659657)) (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 97318390292621) (lf 6241755205) (lf 1876149)) (node (lf 2214830107) (lf 29140413874196) (lf 1794139) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 69823350956063) (lf 9445746397715736690848)) (node (node (lf 7674638256168252833928) (lf 105564659515436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1035927981531652258) (lf 1026937276964839556) (lf 16040943787)) (node (node (lf 118209782145171) (lf 1736788) (lf 118209782145171) (lf 118209782145171)) (lf 7449485359) (lf 53331750395921) (lf 8523833451)) (node (lf 990878240020267148) (lf 855785096552431766) (lf 68725987057741) (lf 3326229))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (lf 55528894341157) (lf 106115691372703) (lf 468429893160960036)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 97318121824393) (lf 360328107062231048) (lf 139104127393965)) (node (node (lf 101715094462613) (lf 138553766936676) (lf 101715094462613) (lf 101715094462613)) (lf 26941189365801) (lf 51132995624981) (lf 69827243532351)) (node (lf 14966595743) (lf 864792845495992488) (lf 121510330736797) (lf 3162407))) (node (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 125905424130181) (lf 4362592289) (lf 130857454854342)) (node (node (lf 99516339626131) (lf 139650191573046) (lf 99516339626131) (lf 99516339626131)) (lf 129204361732267) (lf 8560262142083443769540) (lf 139654017630382)) (node (lf 7969822190145161576584) (lf 864788446912544936) (lf 122060287959238) (lf 141304359002305)) (node (lf 53328528777233) (lf 4362559541) (lf 69825364451359) (lf 3309885)))) (node (node (node (node (lf 2483101701) (lf 3342667) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 11658630516849915559964) (lf 53332622835744)) (node (node (lf 5436219409) (lf 109962437656616) (lf 5436219409) (lf 5436219409)) (lf 10847144912193109418018) (lf 46734143692805) (lf 128108541542600)) (node (node (lf 47832447049751) (lf 116561655005256) (lf 47832447049751) (lf 47832447049751)) (lf 130303739125901) (lf 3984911095072614285324) (lf 974935)) (node (lf 3394345040695296950284) (lf 1499191) (lf 14967087323) (lf 3326217))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (lf 1351717) (lf 69823216705583) (lf 6778806307)) (node (node (lf 3422740499) (lf 123156845821996) (lf 3422740499) (lf 3422740499)) (lf 57727649128487) (lf 179227241021511) (lf 59930565189677)) (node (node (lf 963870386419851410) (lf 125358687682646) (lf 963870386419851410) (lf 963870386419851410)) (lf 7449600047) (lf 123709085556881) (lf 2072701)) (node (lf 2214846487) (lf 855785096552431766) (lf 68725718556701) (lf 3326231))) (node (node (node (lf 110511187435657) (lf 98966247473176) (lf 110511187435657) (lf 110511187435657)) (lf 88255274378863047984037892) (lf 105015911309487) (lf 1892455)) (node (node (lf 29138736029701) (lf 138550545711156) (lf 29138736029701) (lf 29138736029701)) (lf 6789194545579406164104) (lf 119310502125765) (lf 1135037413527748780)) (node (node (lf 119307280507017) (lf 139653412798566) (lf 119307280507017) (lf 119307280507017)) (lf 26941055115281) (lf 50583239802900) (lf 572024230804963390)) (node (lf 12819095703) (lf 864792845361676440) (lf 9298167940976811344028) (lf 3309863))) (node (node (node (lf 253969) (lf 102265050841116) (lf 253969) (lf 253969)) (lf 8412526040113757855906) (lf 106115691389105) (lf 130857387475110)) (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 102816082649251) (lf 8560262142083443753096) (lf 974899)) (node (lf 10404369013426501156891) (lf 3691421747) (lf 122060220711062) (lf 141304291885248)) (node (lf 53330676293657) (lf 3959857197) (lf 12913288357382577635358) (lf 3277119)))) (node (node (node (node (lf 4630814725) (lf 3227987) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624741008) (lf 11658900732827557789724) (lf 123710025179297)) (node (node (lf 11879456909) (lf 125355600674856) (lf 11879456909) (lf 11879456909)) (lf 100617059377319) (lf 11953868503918762827780) (lf 7449976939)) (node (node (lf 87421443301523) (lf 126457259802696) (lf 87421443301523) (lf 87421443301523)) (lf 1062946280693907620) (lf 15906480325) (lf 8523800631)) (node (lf 86322065875085) (lf 279253416822489110) (lf 1810525) (lf 3244303))) (node (node (node (lf 22541666230281) (lf 3211631) (lf 22541666230281) (lf 22541666230281)) (lf 55528357404707) (lf 96111964126363120197550110) (lf 13060772241828668530722)) (node (node (lf 10403111059) (lf 138550008840236) (lf 10403111059) (lf 10403111059)) (lf 468400752277372964) (lf 15436677319) (lf 13429720636300764741676)) (node (node (lf 18143619768329) (lf 139652339056726) (lf 18143619768329) (lf 18143619768329)) (lf 11745452199) (lf 5839167571) (lf 68727664902236)) (node (lf 6375596059) (lf 101717107974297) (lf 123709890977949) (lf 3326235))) (node (node (node (lf 900812294115631236) (lf 109961363914776) (lf 900812294115631236) (lf 900812294115631236)) (lf 125905424130211) (lf 140200551866527) (lf 61029808136231)) (node (node (lf 46731190509573) (lf 109963377180726) (lf 46731190509573) (lf 46731190509573)) (lf 8560118009301034123400) (lf 128107668906183) (lf 69826438291503)) (node (lf 119307280490633) (lf 11215908654132681342992) (lf 1761367) (lf 141304358756543)) (node (lf 1318945) (lf 8254873627) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (lf 8412526040113757855876) (lf 141300197695665) (lf 57731273498665)) (node (node (lf 99516339626117) (lf 1523770) (lf 99516339626117) (lf 99516339626117)) (lf 1053944579064422562) (lf 1794253) (lf 811091)) (node (lf 120407194837147) (lf 3959873587) (lf 123709622509769) (lf 3187075)) (node (lf 88521357631641) (lf 8389091373) (lf 140202833862815) (lf 3227973))))) (node (node (node (node (node (lf 141839281831940) (lf 3260743) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454623) (lf 4362444829) (lf 1144036915530088606)) (node (node (lf 2214731789) (lf 138548935098396) (lf 2214731789) (lf 2214731789)) (lf 30239724216359) (lf 1153027620231053472) (lf 7047258153)) (node (node (lf 7822230220957683957892) (lf 117660629778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7315234853) (lf 5436448837) (lf 2072789)) (node (lf 981871590655615122) (lf 1482805) (lf 123709622395033) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 6644097059) (lf 35738356211743) (lf 8302034753247350751392)) (node (node (lf 11879587985) (lf 98967589650476) (lf 11879587985) (lf 11879587985)) (lf 819750800968704162) (lf 125907571875973) (lf 4501501009324950700074)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 3288719403) (lf 8707854109071898083468) (lf 8389615723)) (node (lf 720662262378037388) (lf 105015777091751) (lf 53332555767885) (lf 3195157))) (node (node (node (lf 9740205152083120300036) (lf 3342703) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 29139809902597) (lf 106115691405471) (lf 59930162274341)) (node (node (lf 46730922074131) (lf 109963242962996) (lf 46730922074131) (lf 46730922074131)) (lf 101716168335525) (lf 44535120453641) (lf 139104127590605)) (node (node (lf 17593863929864) (lf 139653010145376) (lf 17593863929864) (lf 17593863929864)) (lf 16040583343) (lf 12470404365078758055954) (lf 2089087)) (node (lf 10805829787) (lf 106115288703129) (lf 139103322218701) (lf 3178789))) (node (node (node (lf 95117487743109) (lf 1245208) (lf 95117487743109) (lf 95117487743109)) (lf 125905692598437) (lf 9371806279240076607646) (lf 131407277777095)) (node (node (lf 86321931657363) (lf 126456051843126) (lf 86321931657363) (lf 86321931657363)) (lf 10994736874783114616866) (lf 119310502109321) (lf 140203773452463)) (node (lf 7969714099905612644488) (lf 97318390276241) (lf 531472590289027094) (lf 1153061708313116862)) (node (lf 35736342732825) (lf 12752216218) (lf 69825498701855) (lf 3195197)))) (node (node (node (node (lf 10872832132) (lf 3244363) (lf 10872832132) (lf 10872832132)) (lf 106113677893777) (lf 8389042221) (lf 53332689952801)) (node (node (lf 5435957257) (lf 100066832859176) (lf 5435957257) (lf 5435957257)) (lf 56628540137507) (lf 46734412161093) (lf 128108608659625)) (node (node (lf 30238650343447) (lf 1572928) (lf 30238650343447) (lf 30238650343447)) (lf 130304007577771) (lf 7315497029) (lf 1745077)) (node (lf 2214830101) (lf 12416622757) (lf 6376104027) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 34638576148527) (lf 9445746396616225063072)) (node (node (lf 1204243) (lf 109962706092076) (lf 1204243) (lf 1204243)) (lf 1384489) (lf 1630279) (lf 130857723322538)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 4228243499) (lf 53331750363153) (lf 8523833435)) (node (lf 990879889489035404) (lf 104465954168998) (lf 53332555702301) (lf 3211543))) (node (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (lf 55528357404677) (lf 140200686117047) (lf 486444291670442020)) (node (node (lf 15944596496389) (lf 125356405981236) (lf 15944596496389) (lf 15944596496389)) (lf 101716168335497) (lf 468414498119122952) (lf 1135037413930598604)) (node (node (lf 119307280507029) (lf 139653278580836) (lf 119307280507029) (lf 119307280507029)) (lf 35737416622125) (lf 46734814781461) (lf 69826438225983)) (node (lf 10671579287) (lf 864792845495992472) (lf 139103053717661) (lf 3211559))) (node (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (lf 99517413499013) (lf 35738356162593) (lf 130857454854310)) (node (node (lf 117108525670547) (lf 105565599039546) (lf 117108525670547) (lf 117108525670547)) (lf 102815948431523) (lf 7969930299079227113608) (lf 1007735)) (node (lf 7969822190145161560200) (lf 797232803100295312) (lf 122060287959190) (lf 141304358772929)) (node (lf 53330676293661) (lf 4362559533) (lf 69825364418591) (lf 3326269)))) (node (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 11658900736126495391788) (lf 53332488618016)) (node (node (lf 2951695242168969035784) (lf 116559507521576) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 96218610196643) (lf 55530236715013) (lf 128108541542568)) (node (node (lf 10256632915856673923090) (lf 117661166649416) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 97318390243469) (lf 14832771277) (lf 974903)) (node (lf 88521223397525) (lf 34638307680279) (lf 14832853147) (lf 3195149))) (node (node (node (lf 22541666164741) (lf 3178861) (lf 22541666164741) (lf 22541666164741)) (lf 24741763391523) (lf 69823216705567) (lf 7181492323)) (node (node (lf 3025491222364862709779) (lf 125355869110316) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 57727112241161) (lf 179227241136199) (lf 68726792429645)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 11879702695) (lf 123709085524113) (lf 68727732019293)) (node (lf 4228128799) (lf 104465886920854) (lf 105181121531399715726917660) (lf 3195163))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 88255274414894044026257412) (lf 105015911309471) (lf 61029942616135)) (node (node (lf 46730922074117) (lf 139650057355316) (lf 46730922074117) (lf 46730922074117)) (lf 8560118009301034123428) (lf 128106595147973) (lf 1957999)) (node (node (lf 119309428007063) (lf 2064508) (lf 119309428007063) (lf 119309428007063)) (lf 35737416605713) (lf 46734747664404) (lf 572024230268092478)) (node (lf 14966579351) (lf 1531963) (lf 9298154428528259072156) (lf 3326247))) (node (node (node (lf 385041) (lf 105563585773596) (lf 385041) (lf 385041)) (lf 8412490009117514285188) (lf 106115691389089) (lf 1908841)) (node (node (lf 99516071190661) (lf 123157785346106) (lf 99516071190661) (lf 99516071190661)) (lf 129205167022243) (lf 876621) (lf 1007715)) (node (lf 10404369013426501148690) (lf 3959857203) (lf 123709622509781) (lf 141304291655872)) (node (lf 53330676293649) (lf 3959857181) (lf 123710025195735) (lf 3350935)))) (node (node (node (node (lf 2508919334607006007301) (lf 3277139) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1335331) (lf 1564735) (lf 141302345474265)) (node (node (lf 14026940557) (lf 126455112319016) (lf 14026940557) (lf 14026940557)) (lf 127005875314855) (lf 11953940561512800755716) (lf 7449960547)) (node (node (lf 100615582834835) (lf 1638472) (lf 100615582834835) (lf 100615582834835)) (lf 1062946280693907596) (lf 13758931085) (lf 7986798679)) (node (lf 121506572230805) (lf 531458844581576742) (lf 53332555817045) (lf 3260687))) (node (node (node (lf 40134926016521) (lf 3244399) (lf 40134926016521) (lf 40134926016521)) (lf 55528894275619) (lf 96114251527134608856825886) (lf 1876069)) (node (node (lf 84672462880915) (lf 139649520484396) (lf 84672462880915) (lf 84672462880915)) (lf 468396903785332744) (lf 15436792007) (lf 13429788191944845393964)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (lf 12819226795) (lf 6107603027) (lf 17249050861)) (node (lf 4228112407) (lf 106115288719529) (lf 139103053766869) (lf 3178785))) (node (node (node (lf 900812294652502148) (lf 116558433779736) (lf 900812294652502148) (lf 900812294652502148)) (lf 99517413499043) (lf 140200551833775) (lf 4353927054535982596166)) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (lf 8560118009301034107016) (lf 119310502125705) (lf 1648378493627318318)) (node (lf 119309428007061) (lf 97318524526761) (lf 47834326425623) (lf 140203773386943)) (node (lf 18144022470681) (lf 4501284809600976371738) (lf 69825498701915) (lf 3178801))) (node (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (lf 1368103) (lf 141300197695649) (lf 7047274569)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 1417261) (lf 1925325) (lf 811059)) (node (lf 102814874558611) (lf 3691405347) (lf 123709622509721) (lf 3195139)) (node (lf 106113677910173) (lf 8389091357) (lf 140202699612375) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p2337980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c59bc6b10e792a4e3888a92966b092445b4a218baa2cb4073819f01e228840074b2d96522cb4599c5210ba52cc61fc88d9112223ec597c37514bd299647b88d914ca23e2596c5d51652174c29181a7165728a418f4b298b2e0f9a593c7150e2e2382592c8f71202178c47a4b2380d2069a2ebc0ad0a4601a42eb4b21883e121a58fc449090d2c764c58874960315f45804b1b8796122a4b5c44905e625ac1f4836106d2281a58cc53d0aa52c5e036826506412c560d083ea94cb1c5c1ba8a6513a215642aa86470df21cf2532c38b162229942a98739162719043814b118dfa153c3264b0f87620ebc09189e4961b0a741d74219841608642ea4b0b805e041a584c1d501052c1e2ca856c94f71c4453d4b05821215924ddc485091607544dd4b03889a112c0414b018ede17ec316853715ed2bfe126824111392bf657e868b0cfe227a57ec8950d02247257dc36b1375118622f846101052be6093816c95ef27ac3b24af58e2e23a2579c6f90aa52bc629e856695df1ae44a54aed8a02174a2ecc035057517562ec84fd0ba92bae0848ae98bb615ba573c6ad05f12b96179850295c70964177831a95c30bbc1194adf82fe06a22eec5430bba158a56ec7250ea92b660348ad895b728bc51a8ad9841206ba3bdc84b0ef6001a3fec8490ff92b5e088814295ab04242b34ad38216050a3c9c8490f2529962d48abb0e7a0e2c53249c1877e2702568c36509050566050802302b2016a567c3c507252b362028912902b205427d4acb84fe0eda564c37507452b1e29784d093870ecc1d883431385137e2b784df0ae92b1606c81469587051c1c68035046a0b52560c0f1157f039c00744f380b213ca55ec6370c7225c255dc5a90aa92ae637c8554956f043c0858974956b09244e84ab384fe0eca548c49315212ac61c687010aa92abe1428662955b09fc1604aab82221c8c1d04aa986d22a9e1b08082954b07a430b4aa3822205023cdc79b00f52a8605d8188953f074c0c44a9d80e20c8254dc6cd14d52a6614f83ae952f14f42aa4a95825a0eca549c71711d9203e40784fa952318c43244a8f824e15c2546c1f502812a2e06f8a898b562a12543c64d0dfa155a542c4930ab12a0e20f83ae950307a453fc041028d29f610581ae94f71c4c4aa4a79824e0f0c1d84a7780e206ba53ac0d90aad29ce29281ae94e3054416a4a6f823e003a536c299075d204612182c28f0f13ec3c3881094d701c41914a69850e10bc1cf4a678082050a532c6f70c95298e1798320931308144c44a61824e0eca346c4b90d1a19ca52fc72105160e7a52ec67d05160af252dc28b0d060afa13ec44307cd09d613a800b04f9296605d8597030d295e10a836b079612223fac79f10861fd252ac0a70105039600380e50ef6212c3d24a5384e209840074a518246020a527c29f0ce5293602784a509e5292e053833b01051df63be880b09f5292609389d4948f18c43254a4587420e7c0898291051e25d2521c84d0efd290625f8691097528fe046808b08e528f634e869f0c9128ee0e985990c0928e629e85648eb308243abc1fd01051bbe3ac86ef0ead28de37a86fb0ea928d60348a2e94671c7421983a094630d7c16a4a2f943628b60418a2b82f6115c1f34a1b85d6286a514c2eb140d289e17a8082944b12e42ba4a2382fe02fa510c2ef07c5287e3668502943b203427d4a1b88aa0f9250cc4570105285e348890c942b2514509c40911691a9635283de9423116c22e8082941f1dac506c5fb0ec9282e219891294130f9c503c17b0105281612c82d494070bbc1f54a01883e0f9a4ffc45b12b127f60bf800e939311144e449fb8bc61d524fcc1c713ef0f9c1f589dd839627724fac35f010527ce22c83b093e30a7422a83ac93df03d444249ed88020fb445549eb88a2114c04149e985ba08b416f49e788860ec24f2c29d0105278e202886893c30bbc18e49df8802101445e49dd867e020a4edc4610761276614f82da900f210c40349d78ec625624eac4b90ae1274e14c83b293a30dd41c649cf889e1d8a4e6c71713970dd41cf49af935e04624e4c4470105270614e89c0938f0a641d649c58672270e0e580829383112c1d649bf8b0a24b24dec363053a0b724ddc363010526e622483e6936f05b44dac587128526ce2248764936314f42ab49af8f5e1ede42687b6935b0d9413183c505a926ae45d8365121d26a62c280eb02d5269e2d585588fb321343ec49a587920f2c46249a38c6219e432649a181d6003a4cfc219128526763b589089337161c10c816c8fa71c24387892e8d8f210c3e946c18d821b1a4ccc1d3030d265e2198754932b01ec27d879b109a20324c9c65d057926462d581ef0c25263e0e780bd02611b1e3638502931b0a2c330498b8b9216f42814989842e020a4c3c07b008e1e64425878e930b1c8433086ff0745260e03483228f4720243c6c07b0f1a1e8a101c203042a020a4c0c5b10c250ab611882ac92ff081c10d808292fb12342ab497b86460c7c11782fc92f3091432549778012003413b4975800e01ec3bf884d0f351e0e00387818f061e024b9c49912e3001c27d87811092203a4b7c3e1063d25b61088201010525ae109848692d3096c134800e92cf170c4b2c5d10a05258e08a85e5084e25862b287010741257e2d185dd0c2525764a5867912a1) (ReplayFast.packedGroup 6 0x28ce1be8a32937b0efc4de42ad867a0ab2573c34115cd29660cf8a5896d318c43304b678ede17ec314431188220c444424b5b897219b259cc53d02221592279c4b909e52c7e3d9879f8f3e01ea521c00714861eba3fac76f1285175e388895887c71fd421e4311968e0c442eb890f034615241c3844307c50c461888b468eff1dfc00343118bae243c0d18549070e2c7c24083d116722d6c13282590622003c0bf83e89653012c16a4b1f963e27224cdc6b10639175e48785d70782266c24045d783462ca42eb8b4696770a2c15f45d79676175a5b2c8a116c71a1c4a54b3d811e0b0a59dcb3d167606ba5b0c5a90e792ca648781a307f22ca447e47738c121dca594c9c9165223a24e2c5a91561029e05389c496bf1bfc3254b5d8e4a1cf25a4c12d07610f8e5a08b3916b601c4188850303020f8a59ccb4916762ce258fc069163e2d6e0d781ab005e05fc082480b89f6202c42588370d792d662ed875496af1bfc1c64b5386ce020a59ccb39035e06ac18d818102fe1aac0828503004614640564b49863a0c8c177806d001e2d0e0bf83e6906b001c31e878b0fee20d259ec0e701e22cae00786cb85de0f922ebc6cb0bae2cac18883e496572cac0d545d780d22b6418f80e701e2175a59dc31507c92ce60d58a2906351b2e191806906460c7403682eb05de020c007817b01ce047405f46c38d961b0c281478182e6001c3c087b8966f14dc313480d89f61b7c406884d10792ca60348ad9163e030411a89d0963f06ac1f0831a8347103c0d188ba963b0dac1b1848503fe020a0d1c1a316892c5609783b094a71484291831e834b1a1c48541a3834a068c487899b07f22d0c47e499b87f2110c47e41a3921e06940d18b4693170154581496b81b22ac20d1c1a306d228ba2eac2491295068e39a854908862ca42e985210b3a0e1c5358235034612041df85d501822ac22eac1a30ba6148c290831f14d608bc28b8b3914a6175413c45d785de003a2eac323004a175a26dc6a90ec5069620781a511750bb60c383e6843311244ac41a58432136c2ea8b37168a25ac0d283f911e106960c5859d07f2216458e80d90d362ac42aa8559046a1be429e848f0e7a23d459d86b111220d940d2831d06460bb41788069034201b458f496b8b3a25ac42e80d91336262c1798b15167a0c6a4b5c99b13162d5c5a4876f12d52cde10c85d50b3a216c06c841110ee0fe44c588ef15620bcc2aa8235162a1be459b83208433136c48f890f0baa0fe447e84110432221259dcab10aaa091c11c85410a7e25c2435c5ef0bd2265210cc86b06d20d8439a85490432020c4e48b5290d71cd42a482190b2a069439a854904322d244358b3a96af262c1798b15063d21ae43589c896931674358873d0df21c942a9849313161b0c4a74b319622154a2eac40f0baa22ea0d1c20f03462ce23dfc7bf00f5288630884c30ac517561fc88fd121e1cd42a485d514422d241b48361141128864878a210e6a15242ea81a5070e2cc459c820f00d2120459481a707a2174c0bf8ae30a4229ac5a7c265001d288648787350a9217540d282191662288459480690ba6069c28b817f0bae0124290800f05de0c7a598cb4f13912c7e0078083025602fa532c07b03f21efe3cc884b0f7d294e0d3832302fe294a435c06912de069a26dc40f121e299426d88bb168a21ac5a3899b86d20d8404189c902f60fa4179898a90d7084c1c3899b07a2122c240876f10d62d1a580c07f00fa119a435c213139201a42ce81a5034e0f844b7831b0d6208d439e8ab10e4a0364435499b8a921cd45a385bd0426266c4e48b42933714dc02b85d689b7136c45d45958ede2c7a26dc7350a92086426d8b2716022a4a275c5210d9d136e5a28b470b2a0d941b0836909b61cd42a4821916ad136e2c387350a92086420f847b08ea272404189eb11d207640ea862d1336136c275837507f22cc4480839f0e4a1d4c13f8b558dae19c22cac595168b10444424595968e16545a1c98b16830bcc1f24b3b8b3a25644c5872505e61cf41f486b103420c7a2b9c4b90ae516561fc83870e6a15242ca8aa7939223f22cac587043214dc02a80ad0bae01a403385950c5a11e44cd816f0172041a532c40f121e2d1445d87350a9217545a48b4114ca07fc55387350a92175453281a316922d045a483f90e6a152459c88fc94cb2d245a083f90e6a15242ea8a6506c2282447e4b2d8efa1fe2532cb49168216741fc87350a9217541c38481034a0f4459d8b2d0cee1a4c5324b418e6a15242ea8387041e0da40348b4116852d265a48b4f8e6a15242ea807f041e0da403481a5034e165c2e984ff0a4225bc4bd4b45881e2d1445d4b4b821200d40b34b458e6a1524487821916962d145a7836116a92d5e5a9808296ab0fe439a85490baa020c47e8b5382f60fa4177830d1582069a5a8c43f0feb1fd403d479f90861e7a5a7c7350a92243c5a58b45043228845a34b4d8ac2198a5a5cb45169327245a3c3f911f92d1639a85490baa08641b4805500d22d0e05685170ba6165c0d387350a9206942ea4b41841e015c1e88480967f08d43588322967b08d45584b3b8e6a15242ea859d07f2069459c885911b203644e885550ab208d437c848d0e7a1ac4323865311f12ce62ea8b2d033607fc04182eb07d106962ce80c1034a2ac42aa82350df2)) (q (ReplayFast.packedGroup 6 0x1e2c18b838318da23a2641c80f0f0630e4386893e83f711a44a1876f12b220744078711086e043403b803d028e024462b82c103f631e2640cc81018215344a1876f110a22ec4ac81af03521c4418b817111d20df421986a4990311a44a1876f12b21c445f18c7d007a051c0488c5705820f6463c4bab8d461edc5d54c7f87e6243a605c091028d301e29f85528f9f206429845f197aa2a5c5d38a85103a206441685310c2e18440f185f483f731743c183850a821c0c3188c0a821b207441688150f8a10dc388899503f610d453f8141028e1d5401b85f10a7a26c4086884287b318cc62e86490a961c0c1be838507b21dfc35387cf0db20a525f1c4370e2231f46038be298fb10d4634c6db0ea52f8e3df879b0f1229fc0a081470ff61ec401b8be317d6127c0028c6897c718cc5f1864a98f71acc63cc70d12950c5e03483b916060c5a63bc041099d31d62408b15155131ce22783b098e330c443f431787260c5c2404c6f82760afa5b3c717164e2a4c4718b6711b931b61418433073d30e631a8c3892fb03044be4bed97da2282635c44f141931a64d8811a98cf260c5814c0786fa10cc1cf828705061cc43aa8bf11466042c6038ab70f361e7c01b87b7105e051c0b981e9180520466328783006e2042632c23705060af2631c39f172a0e82630c287073d317e22783b909092f465e8814498bb00dc12582c298b701b40194c598e1a253262bc2c304420b025f6cbed12ad10de388843698ab0d4c45e4c5383d20502623c33305812f8e11d8c4717c52f465e882c098a301b40074c4f88620e82626cab70741312e1dc8c49889e0eba623c3850f052fb65f6892c988b1c244694b678afa2d9a621c715147131062b28c3f82120ec261ec71711812fb65f688fc987710ec21c879a987308ec3254bed97da219a61bc1f90c2d30d65f88555181f30446074c33857a00541604c3181da30be07e800e97db1c245f64c2d858604fc2394c2b865a1d4a614c041057d309e2cf8612984b18e433145e18bc2184a3b8c76d0ee2251a4cec99d1225308e4ac8c218ed6250a60fc5090a0e156260ec8bb18371b244a54c19806e051a352c6a50e05210e40a877d0f161fe41c18843093d305e24f89b0982b143c2ac4c13806e00741614c118aaa14342ab4c0f8f0e209c2db482197e21e643cf8821105e17c429e89b10aaa14342db4c0d8efe1f3a605c7cf105a300c14a4c098ee2250a603c43314be0cc2602c1910aa9300e398843315561d545f885f0980314fc3814bff86960af25fec90f17f71db44ac4bf991ae1db44624bf7905a17c221bc73117d210dc0a04bf586b207c42394bf383c207040a04bf18a7e163c2aa4bed8e0a2fb44694bef8bc6046a5f6c0d906ee17541c64a438a7a1504521811a886f1cc40e0843697d71e643cd87f90efe15042aa85570a1a127a5f4c1b703721d523dfc7bf03f52f961c18be497cf1cc42f3843697cb08ec31a8b110e052f8e11d824b0efe15045f0c7030c86155a5efc26f07252f76211875497b7107c2404bd9817604125ebc10902812f5629f859f0aa910de21b8754965b2cb424e4bd3891612142268aa897a309fc5e7c109076d2cd61208b34979b179c08d4bcb885610b43c44bc98a621df440b4bc78e62108c4fd4bc58d521baa0f3c1f503ce21fa5e1c0d30b5615525e0c34305512efe39889fa977b0334070897097770cec3754bb9892619325dbc59f0b4e20525dac52f0a562ea24fdc71b13f52ece3c4880509692ec6390828b0cfa2ebe3188662975b1a242498a86975705cc1ef4ba98bbe179c4ca4ba7807a07cc0a34ba5828e050401e8ab6974700dc15f40b78a82042c05b4ba18a8215525cfc6cd0d8a140a198c7310ea60f7c19886a3173b01ec42286de973703f40d74b99800e1f7417349af816626bc0b94b95850e2e525cbcaab0fee107c2ed8764972b0a0c55b4b93892a15625c8c283046e0afa3d1c7a3096d2e3e03e836e971b09141614b8b8e3a0e7a5c4c6e30cd92e1e49f868711352e160e780bd02692e0e034831a97031b8c35749f586ce27d25bfc44307821204554812307612df61b283cb09012dee367832296f32d042814b778a6e02b25bac55b16e702ec1f34b71830209f25b7c37906f61e0a59cc17b08ae0fa250ec45907c9213602580ac90970d841b48840909318cc381479d8bbe178c40a87870f3a1e2c421c6350e0521064e4808302f60fa2419c16f02ca15ec09a483190da0924440482b86ea0e820c2c185001d208e3bd87830f8e203c35b82548fef1c8c59c478b8fee1e2a3f7c7f70fdd1f963fb87e48faf1fdc3eb47c58fee1f123dec7f70f791ed63fb87b48f5b1fdc3d647958fee1e5227dc83109f501ee418807a800f20c400347ff90621ffa3e1c8310f851e164218784903f210c42045479092151a3e8c8490fa11f2642487c88f6321243d847a990921ea2402c849100918f6426863c903b213450e477f909a1dfa409c84d10451fee42687fa8fcf21343f347a7909a1e9a3cbc84d0f2d1e6642587988fe3212c3f847cd90961f323d0c84b105518f6419863c8a8f20742a3479d903e151a27dc81309f501ee3d0807a8f331e6403d47898f3a01ea003c789000d1e163c280068f171e2c0034a458e3e2912587c3c3161d258e3918962949b16145264b6d8d8a298a5b5c679148d) (ReplayFast.packedGroup 6 0x348e19f83430465348606f8a969a3f2ae439e4d1d84920dec062838c9a37155c37e86488b47168c2ef8612992b18cc64a4d1986d60d8c5818083076b048c1da4d17823e26a268ac1270af615c2689c59d0e8934460c781930c2d343e2d185df0c212d5e24680c116ae1932686c50f093b1dec3fc849c9a171b9c228876293b30f0c4ec4d098786048c0b64d078c9a192c287849c9a0b01340074d03847e1e0a680c2490ca1148e0ff820f010501ce0d481a70a4601ca58dc20b16353396227848509063394525408b811e022c30a4cff9932158a67eca5f05161bfc3304cfb896215a24bac287050625d267cc1d7026133de0fa8cf58b52184a679c6b3047625c2678c14319df031c06b877e992332440a24ced98ae0e8a675c4290e3a272a674c20b01ea05a2673c58f101933960e483b099a3083c0ff8b0319a1338e66b864899c32dbc3814cdf885a265266ec023005e0b6a17ec26500da0c8c18d86ab05f9336e058811699b31ec408b4cd78dee1cf266ac26f001d334e15183b699a32aa42414ccf892623e2666c0f7001d33163968cc4999714f42b14cc9946e0e7a663c2c1006a05b205ac0b5022d3316397899499872dbc1c64cc1806a0d2c16a4cbf8e5e1d4265ec11115561c042b24cbb81a22a0265cc2b9028d32de38086f318c52ef62cf85a7177932d60fa84729967083c1b5848a993b036464e49a181f22682609c4b1182532c61358ace995f10141f988c2820f05b40b58209020d32b6379853d0a82198c655c77f100612ca653c33d194d32a6128838c96572d0c5954ca784620be2652c73111fd328e1ba8429074132761248b57193932862598c9f900a203a64ec2490c990a261448994993700dc067814699171bec3a94c7f87822c0c1d783b1054a2942352c6b50d4931f61de83b298ef0bdc11945eb901e17ac3c44c5786fe0e043bf4c138d06304c37f8a5e98271c84145866298071cf4393872910292f9614582c097c71c6c2f1875092f31ae44bc4be189261a245d5c6490dfa154a5b3cc2f10e529a634f8702905b16a429e871b0bc62aec2b281390c2510be218842f0f11043647e8bed021a32123ffc0c11361043608687cd8d0e31e23dfc1f50b52185c2a985070a611b861b489828d8f15042ab46a58c6625e2086c10d11f917c61e983928a971214245836913d504365f68c85021a219a220c1b50382184a21bc7d9107a1b7a0fdc037028504364968bed03f631fc0868c78886b0ca458943858e1a239214ac38505031504381410d87fe043439586b90d661adc14080c701ae0a5421a42e386660cb415e42958d721adc359872b0b5216942a880c101ae031c40e880f10060a545f287828503043435b86b30882155429f86f305c6203c1408995086e1b82220c73b02190a5638a87130be212dc62f8c7716cd0436395873d07fa0ffc2d485a50b660a5408680c701ae326c63c43d9865a2032086c38707b2043403b8075007a207427d87870286051c3d787dd0f961eec0488c5705860b0417382570002304c0b9855713621c0408d839b07bd0436234810d17c61b8464f837d14d226521eccc3919120f64220803d101e051c3c18091070a15045f082c2888332241ec8469021a1b8464f87bf13290f6637886f30e221c5c6458ca0852b0a542a88c7905cb18cc3244295870e0f64172807700ea021401e8143028e024c04882c117c6110414a837d18060e6c085882d17561d4a14ac2c10586315c35284d30a96304c12b87c70f9a1dec14a83850c6e1c0a352c6a50002304c2ab89b10dfa046c3d988070d8e12cc14a87f18db2197a352c25714861f2c2ab87ff093d11065f182c104fe0b0c62b8469070e110460989b109a6327c14589590d4a1a3648f89390d1a2542352c93f126a27ac506444184ae1f1c3f8877b070a150408580b308821a925f1c711193a2bd2172c46917c6327457a86e105ca327c627c37d14d11efe1be842f18c51b8664f86a786fa043c62742e5993a11a43df878d028e29fc4048801108e00dc24f8c9f16ce2fac4d882830c760b9425986630dc21a9a1ecc469187218cc324854b092632843888be318fa00f40a3809107b20b02650cc9d16ce1c0c1be8c9f91d2327662f8958993730e44b84c998dfa198a171c03d0ab2051c323809105850a0617180c701ae1e0c1c1823b0c6a0a02171c5550ab2322438086fd0a82191c3c1828185020b8c1154c97857a09fc1d74c95901e18d43c14c7f98fe2fb2649c4af0ae932461cd82c0991f203c40289950bde12ca0fdc1fb11f93236007806d035d322e2498a6714fe155c0da8a4283f707ec4334c6798ce1202644c49b04962a1a643c37d0d7907ee5f681fb190b0fe44694c838f3601ec3bf87e306ba315a640c3f307f223120fdcbed03f624b263dc37d14bd07ee0fd8c7e98db10cc3a946bd88660f7a0fdc72b18da0ff41ff873b18f607ec06b80c70d7a31e2589c07b0fc60d7241dc4fb10751af639d83ff07fa1cac35b84348be31c445498889117e0c5c0d744358182221445d81af062e23a438b837d17ca1e0c407853f1626154a0fdc5550ab21c04379853f0a82143c0fd8ba7102a13ec3de883b0d7a17c424d8be70f1626540b9843505c60f7a63dcc7b18db1cac39e83fd07fe16a42d285b3190207ec06080c701ae320c3b788851176256440a81af0e22))) (q (q (ReplayFast.packedGroup 6 0xc7c357823506960ce46f28dbf0dda28746f4c95111d229744a54dbf86e20bbc1f5817b1bc636fa6f2c2ef07d605ec18c8a5996a622821b8cde51b720c6417783eb02f62d4c13088a106e22d8c52c825f063608cc5f0c34b04fe0af252ccdcf11a50dc66dc86cb05de0c6411a831b014e140c1f5817b16a611a41b880ab046609842ea850f11da24b4358841f0e6a2f8450e83a712b21dd41c987250e2229646f4894316b218aa5f0c2ef063236e41f5817b16a611a411a8371010a08cc13f86cb06360d2c13085d50a1e252c45086b1083e23b44748be101e6219c34383a497c3029c1a588a1125a252c23481af072616741e9813716c62f82601c0f307252556315862f0bb6181c56e857d1262255433d8922874b11cc1ce813d05810e761d286f507392f8666b82c1186619245f08499008a1e546014de98e6a18242d48aed035e379e0608d1e86e30c6c119833706e137964e2890e9bc7378c6e7c9c51b9e143a6f1c2ef054608cc12f88d29bab0a8c669814d075d27164e284430d9527164e282ef10960c6418d825f046a37524e2c2ef063223b4287884b0636097c4e28469018206bc49681a311a5378644b868712512716177884b06320c6c12f823511da143c109820b125a234c4a1886701b227126dfc2ef06320c7c6dc85030d962e046df4ddd8a4206aa6ecc53d0222159a6e9c6ff0de20e7a523caeb0ea9280e066877e8a1f36e42878b9f12ad143e5ab895705de0c6418f884b0642096412f823511da36e4130821f07ca107c05383391142234c496837116c6028c0558a47143a25643888a030a061a6c35786d70ea61bec37b872f071a192c32680e1019a143c4b84a4791a623a41e6871713a2030406c8a4710cd2d5e6dc82ef063209844a54a4782ca04244154a038ba2149c5ab81ae91db1c1c4ab8db905de0c641308a03053622843878ddd0d9637641198235063e1ac45b1841f0caa234c4a588ed0e8e1c943888dd315ba1d4c1718a471a02163c3198ddf8a1a2032476c8d316c6373c6d78443139223b41078dd313a203042ce81ae9bbb0bbc387884b1ba2376e38389569bb3280c14d831911421c3c6dc82ef04c209fc116831b0696234c4a5868704920af26ebc40511b50c6618c86ca85370a6c570449d892212725a9c9f515c5280e50186ca948f0c7c18d86b1046a192a501c319140607445238b5315c5291e38783191b720bbc1308a470bab22842ea88d2948f1c3c18c87071b720bbc1308a470d620c7c4258dd112ad375646989d111d1291e6e1894b148e25426e9c73d0dee1c94325894e9ba3234c6e7c405121d37362e286269b9725244688ab511cd098613086c30641372639289fa9b8b37142394dc786ea2aaa6e2c1f513c6215218cc2ef1b7201c40348503139228441f581d1145e1194691834706321aba6dfc3391b7d370e450894b1b8319f44a84dbf909611926dec94b0d12247a6ddc03f158d2e2e2198b8a95db13fc5764db98302280a6dbcb5f071936d606c85549b67035c6444db1818e2e826d7c44907c936b622283e89943328432f4b3d812a2cf26d5c2f707d5346e2498d1a9b5306040d54da78b5215626d2c06d0645368e3aa83350ea136860f9803d028909ce139826f11ca22a435c873c9b3f01ec4224d9d85d60c6a6cdc18107cd366635583e49b2f083c03281ae9613122c242833901462c226cac0e9041a2b7a6c9c79f0f66046a6c8c94f085223926c7c0410289363612382390f05362e2f18563011612d40228795101136261e083b09b0f097c66a4d85946e297a570c25915c12e363448b8c99471c746514d7f87d607646bf4d7185161c840208a5f074a296c160837f04960d641a88ab68dab06040d6459b8302166a368c3cb00a6059205bc0c7016d0dce36884ff0da90db61b6807f06e532b637e8cac9a4b1bcc6924d638e36358a4b0c72312c132f63918cbc99fb1c8467e4d4d877e3532594c3bf1ae10bf600582fc9493160452440b7870202da548c367165119ee33d8a9093f32e7c45d499d80fa27e23b8c7711339360e0d781a900da27f26c0c231055135fe19f84649afb0bac1f24d7b8f1a2eda6bcc10903ba05a2185c2f307d5066e033800900620094185831307ce02b4293819b030d35de36483229aeb110c1d74b2984ca2ca226ec57509ba15ba650c5e30bbe32826b9c0ff01de003a6b8cb1d19662c0a6b7cb03162a020a6b6c29d08aa0eba58ecb1d09052ebe33d8bae9ad704b42ba4d698a5e07dc30b4d678a5e18526b2c17f0359125e29784d28923124424b89709ac7178c4fd86f90ac535861d981d5075d357e51d85749abb1c943a84d5b8916120c22885229ab317346abc5c10a05355614e845f075d354e1b3804b04ca0b7a6a8c0b90761326664c85669a9f0a7c1d94d39817a34e26a6c44307620ebc14e8d4506d6020c0e7827c9a971c6421586dd0ea5276e09489da9a932b9c3b44d47902e14c26a2c5230901350e3f288149a8312041a4852282ef16440bb4d3f8886120a69ec71d18761e6c69dc5e70ea934e60e781329a6f19bc26e86749a6b17e43b24d3385460eca698c169004605b2334c669097934be2da8a9684f3002400682789a5b037c068885e96a70ce45a94d2b8822100c4884d2989621c6c2f1865f0dee1d42693c71108521d520e3c1c714a9349637c8b590b35) (ReplayFast.packedGroup 6 0x16a44ab4af58dea175c05c8c4915e902e64a187170e26175c37a80b9121a239c70d8405080610041f68883117223ec287845916822d0c1f3800f145e060413283670ebb2a6c28140b98e2e1bd405c8dd7053e1d725c4c3ed11fd1d7671d815901b21c5c6eb85d70de61d7455d89108ebb03640fa840507da2f3c47f4159920a101449740b98e2e38ec2eb86f5026e0e1c3798c830eba333c1e788db11be100c20083ed01b221cc45488d90536284405c88dd02b21a3c70188e482b3237403483671aa6003c0bf83eb05e6259c3828d65035623940ac868509260b7c11a8a8681732844034836705361a4425c80571712354c16f89670172003a667ce3b0bae1d7422c8e4f0dea04dc6678c829c9f24141f688f28ebb1c5c47485d7026e1bd46418e3b0eba333e7278cce9cab23bc1fb8876999f243c06c86f5053e175c37981f507da1c140a081091c8629d466788f099071c5464189068ebb2414201840107da21ec45888f3143a0a6c5a183e7001e0604517826515ca0d9c3668982817335940bf83eb01720c4c512875d0e8938ee72a8e3a9cb31c4c38a89369caf148c0d74e558e2e23a437a85d71caa31261df829f189139564878e53880a376a641c7150e262c9c49b829f190539464a58685123d393e52786f49c9b1c1c4754e4388b20eda5e7c459179e0502641c3ed11ea116464183e69a5706a40d681c901360872641cd39076d273e08480268deb228438b8d2b0bae1bd422788e88deb34ac37a85d70ede283471b46f59286320c37a80d90de62aea37acc831c961bd42a48e428deb255c72585d71a561db464180d90e2e1c5437986f51c6a24d4472844f139e1d9437185ff071a36d457f859d143e1d12725c70512ad341e68389529907320c4964d078822220a641c9430e2625446ed870b0bae1c5c71b8d0711d234ac2348387089e36f44a585d5123e103c71a804101aa031416182bf04fe0ca45e78c829a0f0e1c37884c10af212e44ea856d16c6252c2ea81090bb638d406a8da11a0e192c3fd86b70e762064722c5310c2134ae48784051a56175c38a89391c8a1c5c4748a0d08b239261f688fc9c8f1c1c4964e458ed6255a695c943121e228470f81f50e0a34aa721c7131256252406c8e349a570fb42eb87171a5604dc1c383d5125a036471a88e511f211645eb83b09c83237c43d88b111e611642e885c316f134ae450890f0e161c1c4a185d7026e0e1c1ea81f51a561c5c20283ed1bae248447f804108b20ec408481449a57175c38b87150a9234ac709840507da277c6eb894d127623fc71a857911da11645a18b410182003c7028e3f894a156a71ec3ed112138ee38989509c731a2c48f4e378e2a24e271ac6f504920e32672cce5139d38ce0bd86029c63251c2e588889c5f06fc0a24e27818212347134e2d86ce28ba715c27f083e0eb2714c24106a60b0a713c59d0ab5389610f800e9c4723a4390895095ff2bfc59a888a99f333e42b64e218c2e163c2fa4e1f870e38763ba89569c37254c202890c9baf375c4754e19834e06bc2cb81889c2f28ec2b74e1593be244420788ac9c2734ac443840510ed2b36566895a804f0364546402384ca0b6401380230ab538460428bca949f1a4425c8a4e990736840a281e31905383e2de859a8b7f14042df8e049c1b30744ab47778eee1d12705c7051251382615981448a13184c28486149c0f1ec408d4e05925e35644434d078de2341a701c49314e938063c5880896fb082c5be4dff86ca0c42129c0070f96094a6fec4b10ac537ee03681ac9bf325d41d1418f8326063c3094021834e008402e4df7878237d610584809be7178c51c4df1849236da602c18f180937be2f189909bdb18d41154deb84620a9a6f4c1090ad137962e587449bbb098c18e4dd1849225aa6dfc0450f261e226dcc17f16860ea405f4da583ee1e326a0c28b07392e2e1328da4959f098c5674b658abe198a5a9c4930ca12ce612482be95c70e0408583a294b30df45c549c58b86140a4aac72d17510e9665989c916390dc66b08d6d01050c66130800b010605ec039426182b6373c6f189c505360bbc18c837107ca107c13088a111d2243c469825f06360c84119834b014e148413f83a512a90986177831902b60a6c6dc826116c9294e46786871119255643380f3035d056e0ad841f0d95210649480d910c51dd620288d28ddb002c006814d0209056e18c82ef0dda2ce450e837109fe143c39a88ed1b720984374815b1ba2097c18d832106961ac429085190eea243c4a5892d12a2256438c872516c2250c4aa81dd08e5056e221815a8ddb0dc427f8db905de0c6413086ed109636bc571831b14a6097c374815b1392083c0d780c111d222844a58ab511a5056e177831910960c6c12f822d06e20c7c28c8a5311da002c0068d410692210429180ad035e056c08246ed86e20bbc18c86ed14b236fc0538de504b22d4c190817b1bb9379637688a09b7f2b8c4504a598dda0bbc18c83e902f62962376cdbf0dda1b2a6dfc50f05de0c6418d825f1ba11bb615783711b720bbc18c82610696029c3768dbf064214840d7894b12a223a407985d514b936fe1a58db905de0c641308dbe8ddb36e4177831904c21bb26dfc2351bd11bb61a5841f055e370c487895111d2219c14583a486e336e4177831904c2140c36583710642)) (q (ReplayFast.packedGroup 6 0x2c64308872d0e5e12d42838c9e9d1b100445985e31d1714f46218563096a200c40488050f6a39f430985090b3e20743968be313f61a7c216870306f6045a73ec53d03ca11b466d89fb17aa3044396880e8043008473e8e899c26235420588709d0f10444ab4e7d804239f446940cb8b562a2473380cb01ba08ec3c14e858f122f2c1a884729cfb39f473f4e8386a60af2740c40310f539fe201870710f5311e2f18d690c22184c295847103ca11b44fd8d630dde33142638c469cfb100c43c886d0d1639a428dc7051101008628d80211cc139e649d8bc711fd008628d80211cf2235c46a88c90af6232c2f18e7b9b9237364f6846d1b9a39c273cc51b1c3d39c607a8ada9c6b22cc5e388aa8a37391c010c5490b12049c71a8e711cc238d42a48589024e35ac01081630a3501f61d983b102ca0a9403e4e359c6a39ca73bc60f07b211ca73ace3d07da36f44788e6911f139ce72488d29c6b15242c481271ad639c438281271ce6098413a8e349ce7049c7188e3b82ca38ec5164e319b7238c40074e69892609247344e318e0a152451680651c6206bc11a859d1ca2247c733894a9ce3057c07380f11cdf34cc007451b8a3639b613089ec98ab315445149ed93be235420488a68a37152471b8589024e146c2e9c88d080a228a28dc5490ba6231c00788d50d1616a42048a2d114e019456c81a715da165c281851b006608d41388e67119d174e2a48e15080a2484007868b145a01b456c81a70b3a165c2e9851b006608d41388e6712990fbe4f688c307de229a735c011001d01be2e8806f035d39a63268e67175a2ef631986351779399e2498b311509399624a85529cc707943094e61995e029446a40218a9216240938e4107660ec40b282a50546008423184571c6e020c024c049001d1e963bd87a49c7b38f444646c18d82252a03ec463004301f40e880209c77012404c8e3b001d397e4ec86911cbb1c3c2c44e5b80fa072c0b2805d804a01726f7c9351bde220272cc899112e37bc4364e55810a020a726cda3101a1d42720c1531aa538ee0bf81a69c6f047c5114e35854608cc6698c7707c2259a718c2091c6128b67118a2c9c6301240328e2d835e00cc2e884a89c470a9422a83b692cf259c0d44d6b82c2354e10489c29a9f04b405f8a3b1ad534c611a82c306a6361c45f4b81825a385c05f44f1804a00c427849a9935205ac07c85d793a6003a011c7130046254216cc12707860eca011c71711d2008c71b81270ede228438b88e900460b642eb844f1c6e049c6c44b3595762532514caa911750b6648785d70e2e008c16c80a51c2a384c6eb8459143a2d041f38b2b145e05ec0c0804900da03c42818ad90a2e146c0cd803285b338dc16c80230b021c142bd87171452239446f8b8111b928a671b82d900461c142bd83ed0bae1bcc0938d071452092459a838b125223e42aa89f30b3a29060af8ada945338dc16c80230b021c142bd8a40940b174456c42d9921e1c5c16c8dd705b238dc01185d7024e34c216ccd531c6e353c01182af0bae1c5c1c38a0511ca0f341248e350182037c43983ed05b2100446c88dd1152216c50883e514520f9a502ca051a0f100c4424a0587da100409385d71492341c1248a049a0f1cd445b88f908b2143c5a18d07001d354e01185d70e2e354c202840302b2375c70980a51c2a03d422c8b411c0a2b6a6e6c59d0c25354e39a8d4f0e2e354c72688de9aa7008c20185d708020fb444287170e0e24a47208e4f116238d40608ada9a9f1c5c47480231c6e049c2eb87051a6302947098e1508b22cac683ca2f19cb03c40248c838412059a635c70b1259316e1e1829f075931263d184d097b3146c2e94b8184920b622b5c7610ad619b25aac04d161f03c462d4af585e62e02549c0f1001d11862308b0e94f7176c3b34a41925a252c502c2d9123d216e02a885a93c70154041485b841205ba011c02310cd1dbe1e18d4e8deb0134698816b014e00bc16a42d98de20b6222fc27f095e2d5216cc689177102e64f1885a804702e401187130e2e175c3b782d91cb231ac47342d98e2e1bd401185d701721dbc22f85fb05b223a222fcc49164d0b662278764853719d4520866e825f1b8c33a40238046388c0118a7b1cb202e4389890d1c360fb43b588fb08b22832011c023025e1c5c6eb412f80462a4c05c86f5026e1dac38b8c8311b617ec201840107da1d8443988a911b21b8c2e58de50d9a166c281402381721bd4388813705362b3464180a508b2008a052c387014a320420288ee814b2e2448840239c26385401181590bf60e1c3b486e30dce25b40528c81080a0c4471688ee814b3854709891107da23fc5958a2f07ce01b4025836703022bd405640238bf615dc2b6829f0ade04b409780230ed2117c23083a912da0d9c5488dcd001e029450240238b8a1b9c333808312da0d9c6e68023014a003c12c82d8853702e437a8711026e0e1c14d876b190617ec3838a0d0ec211643718ccf08be11643b58bd908c1333e72a887588060fb443a4bd98b9625b43a287050c5614d4055809f0da606bc0d582fd17b10a6e3048913080610041f688891c6222fc480829b145e08441b38069035606040bf800f04ca21345b68af58a6a140a05cc6f50bae1c4c38b80b915ea239c1df8ccf12a6341c1fc8d4d11f5333e3b68ce4979f) (ReplayFast.packedGroup 6 0x264c13a888d1d73100c4364275932609d401081371d7215242c28afd1d66178c75e842d085639fc46888c710e234a425881ed03de1b642ee878d0a12205275ec5e313f6358c377872d0e5e3ac40f78ebb910612c443c4eb98b1213047408eb7872a38d475983f11d163ad441888d09d6b178c62183951d5a107c36588a49d5b14f42f189fb0dde1cb439786dd1d5a3ac2740ce8111913ace465840310f9264e38389929d6311cc2848e9b06a212c4406499384ea264c757ceab178e23f2756c1e503ee3a8a755c8cb1d4f0fb447a499384ea16242608021072a04dc4c9815b199e107c753888d1d5310044454ea79d3e3a9674c89fb0bc614f4396872f0dde310c74d81e503ee3a8c36e8e8d11a13a8e662879f18221ecc66d4e9f9d2a23224c9c8a1145609d42c484c10042264c74e82a913c60eb420f8e9f12713a8656081649d3f2b042f189fb02ca1cb439781dd1d353a7622a83ad067a0f9274dc4730a1218541ac8bc89d33232c74bc4011165264e010827502be05844c988a5083e24e42f186ef0dae3a5c1f08a35034d3a5e1f58181173e1abc4b28ada964705fc59180829327008413a8705114a107c43a88d1114e232c52988cf06a6178c6b1824513261bba74ac401116131de21685e3152e310c3098cdb03ee259e3d88bca90eb100445d427584ea0ecc01083b1068636042c084bd10ea118c0ec857490eb160425e8c7684eb05840af80210b0215ec43a888d112e100c436896704ea38f63828e7492cf21d42c0888d080621b40af8021097a353c0b0800f1c7a12f451588a508aa020c0328d5f034d21d60108581097a21d44b383f11c6a0bbc63bcd5f07d5259e43a816102be00842c084bd04ea0fbc2ba85db147606a44b3874305e21abc36b86ef074f108c47e4275897a056c66783a70e0a15d413a8a3b18ee259a667c3b704620f92570c06b0a0521d60108581097a2bf42bd8ae10e0a15d472f85db03de184c2d5840311910fc643a83f1199e230a43ac87510e1397e438887b10f239a44404e359c6a229c20388709c6b1004201886e95c3057c0108581097a353c0b08ae1145615d451d86051c33170c0d44ae182c2057c5708c5107dd2b865708e19076e02041544ae19c3207440d348a5876e0f9403ec33d05510086010807d053e31f408f8969053e31f40aa81271cbd01f6487807d114a21fc5098020914b01f40108ae1114a01f401087091c6a04243878e939be6102c43d887d1d07178c6214df3927637cc4974e35804201f4452870900420ef41d8841f0caa1c3c2c484c11c6a102c3e9893b0b563a3a71ac87b110e21f42d48e8e9ac322645e3889095c32224205870912b522960108127077a34cc2c0857b00fa229443f8a138e12102c4a248a58e120ef41708393046a22944a7c8a3081621b2452c70d1b7a2294205887b10f222042d48e66914b1c343e98887124225342d58e6685c303a4666407d921e00843848ae1054601f44a282e107e623da170c709128a03cc1de83931c6e003c1378a1280fb2b84151827f00421c2403e88a512b6358407983bd072638dc3868235001e253c13786871d0622fa03ecae1004201f471a84c10b0a1c241de82e11cf234c420f842307622c9447a88f31d2304246214d3195ba0fcc59242e1854609fc38480f3077a19541c98e370e1a08d4698810907560f941708e3b0bc6159462185690e0215140078929096a37b40088e009c7724ec007840904de22ca71ac07d1cba00826b3ce79081238d203ecae1054600841de8e4101e6049c2c0807d1a630ef472080f31c752b860108709077a31f41d78127083e2b844a389450e4a1d4c36b870f1a6e1622570c0210e1231f409381090caa2b84452893d12b61c3c49885890a7a2bc42d484c1157612bc58c84b5003620243ca8d311ac30fcc4804d3198fa047c1de8d61075e03cc09b84550726020c33980850cee01146984ae180420ef41d7841f18fa049c384870f0b12276436b8d3693b31d4c37787250bc624ea1b8c5ab1a41008648789430042276446983c3053e100c2008ccf10de0ecc5708d6706e127664ec88d29ca702c40724a83853e2a0c4fd4d059a0a05924ecc02107860a7c1f6840113b2240445f83b315c228bc6b3c11f1522003a4ecc0211ace3a442008d671ca60f0c14f8e4f0b1222c457083b300b21a4408f8b4f13b13a461e1829f0caa0e5409b85490b12130402c86911d1a0b741af83671ac2020a6b3c3c3053e29820f6c1ed1acd39f6382890a905320a442385b909f21b7a010c90f0042250a520c72d1739008632a8395026e008426085810b0a290446b88cb1192178c29e8e8b188612d44018809100a1ed405a8e7d1bdf184c284859f103902d63968be313f61a7c21680b50e05290601085850b02130432a8395026e2904418ce13080621ec444886d10fa178c7458c43096a200c40488050f6a39f430985090b3e2074382872d1bde20c45f186870c661a743254e8b8bc6332a520c02112b2161449683ed0b02130432a8395026e290447a8b251d15290609b83950caa13042c08e8d1d22290420f8e929483160449c85e31886184c084859d14820ec2749c4731272178c4fd86ef0a121cb439783d89d2311b426086551d22169c2cf860d0eaa1be4396881d100612d42b189389d2311b4260865512723a3e2f189fb1ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x27c43aa872514331c244a949f18e122b7449088870b5609d208bc0f3022d27962b186f90dfa1d5471586628a37146c48747cf8e5a3a8c22081b50b4e37bc3e78614937f01340788d430eae0592480c6d917c5146e28d80211a5226fc4808109024e27944f888d1118e33ec46549f19c363b342b484b1138f101449049019a52146c03e8021097a24042c489c713cb178c76749c79cc2271c4f288d1080a254a4f2ce1319bd271e1e180f51a8627c471b8a190786350c4e389e503fa3412480c9011da134a628d8d29024e26fc7484b259d962c942f183ed11953b2e1a18ecb0eaa108c4788cfb11e93b2e37c87310aca23d2694c51b137e146c7658ed11d21244e201891310f9337e4638871119612c433f81ef1a521b6436e8d630bba07b42848cde9da315ec7404ecb804212f403e89011d231c1c2c44d4380a608240b249018786274c56081168a37146c48085811d963b3c2f18e911a853b3e4658ecd880a24ea765ce4114f3100c53c4e4190e210144434d4380fa01642c083c31d96350c72081649a870f0c5608d43138d3b2e02c83c313e23b2c560875902c93b2e4e3841f15ba255a480c549004212f42c4812715b2240253cc40b11a9240603e85490b12146c730812714f2240420f81dd1ad62b7476586129203049c1e189f114f20ecc22b8083083e0a640298add02ca23545608e128a37146c48085811d9304247504e839d0624da750cd4f188624e2480c51b120201f2720c20903fa27946a1c41f1a86353e2f1893893cb27941d64d438eaa1cc447e49018b0201641e183b30532240456dceb30bc6264444249138bc621c43aa86ef08e61424200872d0e5e1b746a1835a92033904750451b8a92008403e89010786244c0608589024e0ec420f84bd15b62f742aa85570b56124c28d4bdd8df22d642ba4b3f8ea6352c36c8ba8922701f41e185490b12049c1d883b30532008425e8d4f1202003c026816503ba270c053809b127a244c56dc8c7080621e249ec8d10806220a489c9130b5621c438288810802124c4d1867b167e21ba489cad90c2524062a48589024e0f0c48080e70baf03c42eb49018a92162425e8116868723ec3988bdc822f049c1e183b31c82353c14c8d0480fb045c03e83430e1e24c21a1c1171226251c03e8343127a14f4384895b15760304480840b111124064ad83bd07e610241c98901117e38dc6c34117822e01f456d870f12092b6e08b890900fa04dc38489110e4a16a41a189070bc614f43098c051d89045e4a18adb00fa045c71dc70f112d045e56d802100fa0ef476488a3068622641f9840b081222444368117111536062588e8a95b701f46c087091c762b363878bc70bc624bc4798acd081610242ce887b116203cc56d4e3b80fa36041a1870f12490d0e03e80210685360603e80211d9236042f183bd072a04dc7458c43021238ec20f83b09d9716ac4434e3b9b923ab44a94d819d9201f41de8021068624ec2d483f3081610245668b2510fa22cc079815b1c6e38ec1c94343877a049c2c08c7d076212f41a18d810aea28ec0ec83eb08c53b26384807c9d7f16a45664bc187662f041d8443d87ca0ebc19e8d80822f178c0ad8a1b05520ecc0848a3880fb008408b807d118a244c484891108222444392890d072a04dc1fc8ec9120e178c6e48be31b463b1436c85ad0b52168440e89050fe6161421e8ebf12053b263928137024e15ec2c08905097a16a456c8ec59b46184c66cc61117d2235e0498a6480fb250c08b8e89022e00841ca813700fa235c468888d11aa1a0476288cb0bc637242168ec71192161446384b10ac636ec2b4854519b22f2a763c5a918ed3b1646a81270af6160446484bd0b522b64566cadd153b11b4309407d822e174c08b8acd0042045c03e8a9d02b2161457e8021153a05642c28e1b080a330a760c08b0585330e49d89210bc612c46948d630bba36ec36c86dd085a26542368508953b2b342a48395026e10144a9893b1cf237cc74584011d5a22f463b815b0b3a2b0456d407d822e15ec0ac8117159a045c20280210b022bf44f68e610b022484734894d12a612f42bd812702b635ac5608d4f001e01b413881af034e2bb466181810a060edc599807d1539330e20f859d04ea2b662ed85748f83331438142759ad2184c30887550dde079429586dd1989045e0108395026e09d446289131126242448686810f8221dc56c89070bc60dc44828585120612c469481ed0ad2158c36e86f90a8a27ec0df879f0f66045a56cc877121215ec2c0890512062a2c73e47c184ea224c4628021121a1a0409b8ad9120e1f0438389048f83242448985e30316224c48683950a7a310c74581090f82330c4568ec111de1cc41bb8be30cb21c0a760c893121a056c38288a51216107c12489a3146e15441c64cc39212167c2d3868104821c1448586a51346203c24d855119851f0654b86130c22110466d80930f621f040fc4ad99212224c462857b0b022414481896f9cd239f2278c1fd034d09d60108275024e047c0a781531d8a233476084bf07da100447b88b5145e056c0348ad9001e069c2e785c30ba2140c2c486c516da2d04138896f0d2e02ac2784ec592b209d409381090e0e24e42f18ec3988624b213ac27512853b06201887e9d7f06fc67d427584ea256275ecccf1149264e5e388c284eb) (ReplayFast.packedGroup 6 0x4dc3848d611d5618044c942a18042049c73980e901ee31f41d8800f054220dc23146978d2e135c060828900420e5409b8a05180231dc09b8c1701e62cd42f18ad8966b24ec205887c940b1954093857107660ec45e084af097a09fc1508457001a002c04189e302da041c104894f125e102c43d494f929e1a0438686630dfa18c459a469789ae1a5c50287091191281632a8403140a21ea34bc709004219541448c8309ae0e5409b8697119622342f18a391d1626440848ead10e2107c07880e7199e003a34bc65519861a5c72c4cc38caa04dc3008eb31582056c74b4c83824e15c45e083b3076212f4006800b0542115c04189e30e12041a613c4d904eb09d449244d99cf2146c26c8d3089af008414484d7072a04dc5828c01160a309c63bc8c9159a2492613cb05072a04dc60b8b050caa309c2f18e8b1472146c56c84b1021224840b4885b1385309e49d8409072622cc137825f14de2f0260bc8cb11aa3b1c6e44c0182b20e1c2028ecf0c02228a26bc2890042135c60087090042230c5e38b051195300638488c9160a232c2f18a39132204244388acb82d207f45ac44d78512135c727838700420e5409b8b051ac2180475544d78806008414483870e6a135c43d8e9f1456286c287808304122b2c0b744d780420a2426b4b5982d605a474e80a10105135e58284d710da226451585e31d16310c2588109112a05ac74e89e289af2c141c38735072a04dc34086011d66135c0b4816f023e00d45ac8e2911652d66517850f00912c1609383a982d605a405089c28513243c1d48289077a008458288c91186108c5e388cb024e15bc38385db15ba2352582c3a9014a0ea414487071c9d0ea61de88d30752228257fc0950c290ea614483a90caa341c502c0f51582056c74a43a985122bfc1d48a051cfe384a502c3bd140a2c144f64a0587ce0f940c083bd0e0e3a7c5728a05145d2bfe6838289077a195457f84e18caa00844f6875709c22c165a0818b080a05647028e7089c3101434084e119851d5e3ab84e11d792bfe51583bd00421c1c74f8ae982b6286c041820902ce2b2e59180488513243c1de82891ce50cfe37d838d04921c1447c4289877a0cfc32a8289111a100c436869781e2039c007815b1d510a261de833f029a008409b8acb05121a5c4388eb315d22642144c3bd029a030432a8021072a04dc07880e7001e056c4538353199e0a2420f88cb1b023a92144c68117aa333c20f857108e612bc0f281f70f9e1bdc37c872d0cc630441444acb9a0e04dc1ca83bd0c020cfc0a680c10caa008407880e715fe2b2c560815b1d312bfe560815b13d92b2e32a8ebd083e003c0ad89f18f9e1bec1c6870515fd0cfe19f890e92031be43e7cb590add138622b84550106278c641433f867e178c29e8b05067e0ef409b84e10d2f178c2ae85490caa3a2c4c884b11d6e21b2300ce8b0bc6310c29e8ead085a10ac63b846b0b4e167c300808b1d4624044ca46018b3e169c34084b10bc60b0c1608249048e19743a8872d176e203c3da87fd19b6305a270c33f077a2f1c2f18c431d1619541ca813709c2223446189f11d59138674584b1178e178c621853d0caa00841ca81370802138444a888b11223af45158a1b083e278c4fd86ef02ce1b740ee87cf0c2a025423944e1826e0e5474585e3188610042ae8655097e00847568681083e10b4270846b0c02059c0ee86150a5213bc24689b101c203341c58cdb057a1ebc142877e8c0300d456582c089c312c45e3865511e23ad4457433f867e24e226cc42311e9135e104840107da22cc51788f4867f0cfc1de88d287df177c613433f9a0e008426b8cdf00420cfc1f78c01024e20dc32a8127006a101434b80210eae0edc13f8a8f09b213843008653170318c433c86628ca70fb447c46018ca61b0c30084de89c32e243828aff09c120de0ec856e8d2f020422b83b7199e0aa21f7c0210caa1d5c19f804f18022e0409383ef13c50cfe60080210caa1d5c5c08127077a059c0fe820901060cfc1f7c00f0542348c1db433f810610141f6833f076e09fc19b833d07de224447f86810802198c4558631094f01b460d832287df0fbc67d801115fe129c44e8679106d129e34084010d2e22da1f7c4a7006606644fb433f814e0cfc22a83ef19f701b418d4c01804219543ab8b81024e33ec0278c01001e08b41db84571c91300602781271802278a67dc6550eae2e04093816703ba07f4104808307da33ec00782a1076e115447e4cfb806213d42948ae90c29337e2578a8e89c30fb466f88910cfa23e226bc0210caa1d5c26b84e1151d337e1f682bf1121135e01086550eae2e04093816703fa082404184d71803003c15083b708aa392241bc4010d2f18c42028b6b0cbe268c36c84990d7e20e441b8b6f0efa1cbc60044d78ae2135c34b803300da21d234bc6550d2e09c443a49f1883e3af23abc4bd151d0086010895884b309644fa82d48a37178c75f414f9196231c6c088c8804300844a1407d9a861d5a010c90f0a3601f4010811f029e0f0c08b4275978e23ca08bc9690725008628d811700fa00846a780590b0a0f0c13a89f10e122b3456cc9911d7e221a4f8c925132221f213ac0f31ad6059208bc51b1cba008603e83c3004215ec2c083b1097a045c56c841f13e224ac48a887b04ea16c4384892e93e3)) (q (ReplayFast.packedGroup 6 0x13c6214842311b1053e26084bd070e062c0108137029e236c449890505161a0c52c870d1216124c31889a30cc2091436c84150e121fbc2ba8911176e176c3928ec488af124c4d1414f898212f4010870d029e223c44b889d0852124c5ee85530b52115638488a2829f130425e8021029e107c214842311b215d451d83e6829f008409b868317ba053c13ac28b14be350467e8381146e1b742f381190f5e1ecc62b82598f3e0d64619414f91be239424985530b52052e38488ea822f357c05f402180422562083c271161d00864878275029e014c08383c30042045c074811f138605a208bc275029e041c02683c3001e274c0a58116829f041c387802104ea0f0c083814f04b2250c49c892d0a360d0e384895684b30f0c0938b0513a633320a7c0e9023e05aa083c943121e041c13a802104b2053c1e18ecf0ede04241a14259820e3a24083845704ea0f0c010845509e20424091825900a601640418d6d164909662788123023e03d41e1816f0412020c14e8d6d1ace09641af8b4f05a913c607a83c302d2350c4e1445587863b3c2f184f111a223543e788c7195e27b402c8d6d02b61154560812310b6020a278cecf0bc60f0c70d87cf138e016422a8109080a37ca22bc2750042175c7444107820e243a22ac3c3110622e21a1c5e30aca1be45414107804209d4083814f053e0f0c49c85e315061be42b281090765053e14f83c3024e2a5462d89d30dea003a083c7050e0e09d41e182af0042041c19f8343029e01644894343824e2a3c1d984af04fe240219fc8cf08062202083c7050e0e09d401085d709e2178c38383c3020e01644a78d5302d9041e5e388910bc61c1c1e1810712560d0c48e8e830926042451587ff16b1041e1e187070cf2264c19f810909620ec4478845708aa020c4df8b5900a6039c08348918bc60f0c38287071252233c1f688f9147235b40848a2b13a626fc55f8b5889e324d4465892507863a9c4488d6d122e28ac249808309e2014c104815b158205ba2ebc3c3160a039c2eb4993988615a4258891492273acc2f189131192264443849138bc624f4201887b188604240b689c307620774042841f122524065c0893c9173274c549816a91230f0c02c89251d4e35b4515808304123b240b644f1926e22cc12689a2829f3acc49e814f080613c22ebc3c3024e175c5824883823e039c0b547cf8cfe12c419f44f190f63aec745433f9bd22792170c261001d09d64a18275121d0a2604582c084eb09d414482e1113e0cfc1de80e901e603dc07d84f11cb10cfe170888d0512100c1f6886d112203c4073800f04c23aa2170c28904ea0cfc1de80e901e603dc07d87090f9e13c474981091a660b823e7c8830816254a278c1271cdd0cfe144833f1cc20fc653c8e4101e2039c736800e867f0fc419f8eae87e31c1c19f828904ea0fc456d8e8087e303c407383f109e23a7c6f18ac089e31cd407880e707e213c42f18e8b095e003c6ea82a3083e19d436b86ee89e32b042878e9887e3003c0ad82a0867f1c1c0938289018209d401084f107e203c4073800f1172334c20f833f11861cc43e7433f87da0cfc3e748b990622342278c735051213c4464840310f62b042878e9e89e309d445c893d11a6100c27848b9824e1cd414480c104ea008407880e7001e143c667841f054229244f888c71202155c2498705119d0a86468840111710a2601082a105120ef458288990e12228c28d8e3a85130a842e9870705420a2444c8d61111a178c13a889f00420e5409b88971cb23a2c29e8a39021228ac7118993112a12d44f188031012059c3da81dd0169264e2f186970b4e167c382889d09261a144d880cd01c232541c5864c8d2f14f45108b1885130a8444683ed1122223401082891d710a8615080210d2e0ef458287091cf20fcc38784d911e51a5e15086971d5d02d605a8dee8d2f0a84730870705421a5c41bce4f11911a5e150812700421a5c461873108461f3a34bc2a10042049c13a869690630fb447d469787da23ec4ea8e3c8543008415083bd160a1c2449c8acd0bc60ef43848ad91472042456542a18542135e20188d2854309d409b82a109ae21c4709855d072a1c1c43884e1098220c226bc2a104ea008434b84d711aa146c6e488c9083e27b45a08d591ce1135e3ab85e309ae042462185650df227ec6e6815889af288c26b47579c36234234bc55d0bc609d401087070d2e20dc74f875714720424516820902ce015404c88c7035e1a2c2ce8c46906f09d42ae87070d2e178c0108837129f04247614837945624b45ac8de3145e08240b380551c611d5e3838395026e3a7c200855d1d1a1a2c7348705116d1a5e515802111a224ac741810908022ba445c42a184ea0a84441887110fa384c38384f19492138643c868b0e0a397a150c0210541135e71189ed1bc6003c0368ce5010605ec27842a192720a2651581270eae388c041820902ce026470b81a684eb250c487828904ea0a843878e60851309d414480f501f60a8474444638c6219f44bc4289851209d415084630e1e174a231c70f1d1200845828ecf0bc6118c73d88d488c700845828ecf0bc6152427081090aca1be46e689fa85431c1c13ac4d70d2e09d461382a111e60fcc49742a18042049c2b884af018239cc0798c7d04fe253a13ac69709ae0a241508275072a) (ReplayFast.packedGroup 6 0x48451183f311e5045e09b896f0e1203cc3868137072608d408b891b1242133c3928b6115ba0d641a88d3d0d661adc2ef881c822f03cc1c98235026e1c346de855d04ea264c473826f04be003c079839304de1c340908117095e27942658912932710244c9894c940b16a4547496f831623743458709070e23ac2d4870d151e23923abc021026e1d5c46d88c5120a2cbc4b784c10b02241c74584b5100a20fc502496f93960a1c13f8b2f121a20ac482818b12061a2c4aa89110e4a16a45b08add0ea6110434e86d7176a19d430b84af1b7629924aac90512061a2c4b7475780421d5c32a89550982160456d88df119224942f18d270e5a1cbc4e589631d360a1c57ec1f7054d2b6e2c089c69507380425a49c78982195401081371106232c4708ecf13960a1c141870515b624d24aac18b004204dc4aa88df1192100472788b104c220ac4e5815915820424141870512522ad405880e50022288c007495592aa36f434588c70e0a271a4aac0210eae2a0c2c481371c3a1c144aa88c715d3233c574827f0d3219bc33986d7095e132c3774ae9873e0e7451b81090bb6324c26549558e0a272c143828312aa246c56dc249156a133c06680e106b211c43bf897507de34f42f3872d1d3525564e58283050e09fc415855d0002169c56d866f0ce61b5c25786ef0ea636ec4aa4adb8e0a1a6256cc24909262ad47338bbd0c992b362d38acb8b3e32520e5c1cb08c92a3e2498e67150a154c11d824b0a821eae3c287ab01c52a0e4608a4991ba10143458e6911d61c144724757804204dc3ab84c10b021bd448e87ff125529062838552923b1ffc44146f58dea24da3abc021026e16242ae88e915fa1d5c13a892a8eaf2bf401088e90b12157409b86dd0e0a09d43ab46dd84ea234448e8e69129100066b484410f361e2448087b1000204620a5c14b128509662898650834b10a41cf81a5146d07060c08e18834b10a41cf8dd3057a1bec5af864d06b20d443a9869d093221aa0abc28b0d0236146a08dd31699053e214828b14be36146a08cfd06fe0e040e086dd02321ebc3d982590efd052e01083cd029e19540a588db112624140ab8589120e13042f18a391d16045425a8805107e281421c839b1766022c50c82c10e1a069250cc09115fd28162f189fb146e1bbc396839f050e1b7a0abc02111b6055c0b1816102be1604481868b120a286421988ef14461c344858a05001e09845204a058d1624145028a41915a091473385a90bad286634589050e1a242c249870912221c942d48b6115ba1acc35b8e670aa6177c40a823b049615043c54993892609143528e670c9a169c2cf86f71ba622443a9414b829622823d4c553101e00642a087a901c51f4624986511cce1934289859f0dee18cc31a8dd3101e1d4c19987d10525052e0a78655004204dc0a5855d0bc616242608993085210b421588df0a7a02d651c8e8b096a2ecc401880903ee1ed405a4993829615742c48993029d281613787090b2d27c61cf83a1022625d24c9c655098224b4441ce8b13f612d4396872f1d1e200c2d3881c829700841e6815702c605840af814b085210b421584f111c2237c511858111ba1a2c3868d91132622a4130800f04de220a4c9c353048a1a945c68e67007e35ea441c597103f01b4716414b829e00841e6870d02950c9662b839e854f349c52086ee829719540a58589124a24d438484d912762764392840916c22b7436b88b30d661adc2ef8d3704c2203419282a68f271a1c1c38235099e0d641a883531166207c137825f0bce003c3c4879b015e1ec408c83a10dfe315c307c49b0c99133e3438473057a0b0c0f281f7050e1e243c98045002632220a5c14b02ae058c0b0815f0b021c241c784cf0fa60fcc20488f31162288c1308597001d133e6de88830b2e27942ed8575095e244c265892107e6264c47844cb8926132c267860f0c1611cc15c8e669227253448983f316ae23e24f2cd2715ba1cc447f899394460b822cbc06d035e069c019859717b1220e6de894f0bb615d425789930812253449082451105264e6de88af113e239c26584cf0c1e0ae4239494f9b7a349c56e86f7117a253449082451771244e007894d14460fcc47c481f9a4e1bbc56e87310e5a0b8c20e87eb103e1b7a480c77f18ae15041d080b10aa9239e6de88b7115e227c441864d0dee349a44fc8b7092622ba0a5c65502ae238446f858111ba1c3447284930d16052c2ed85df0e1215d447584af0e4a16a45ae86b30d6e132c73b87529107179c2ef84930c9a399c37b86330b4e18343a9881d08e60b8c1ac879a82972b740a5414f8042053c2ae85e30b121304441889f121a24ac47384291a4e3a3c45cc6fb0e5a1cbc2d386ef073e2246143880c9107053c2f18021079a220c46d8893120a0a2c340853d1b0a28e41cb870d121618c43a5c7030e961982441c021029e216c1e68021026e220c21488df1d8e052a42dc5e3111e225c214885a910704dc3ff485b9a4e1bec1cf8e8b0cba1bba3ffc5e313f6358c51b86f914be159475688de829f00841e68157029e243449b892b11ce160421484bd123a1c344a4849317ba154c2d48a18829f00840a786f51206160448346f5826e1bd42c088e111321dbe340842904e91bd646e889508522bf413a414f80420f340ab84c1029e16222ebc7091221))) (q (q (ReplayFast.packedGroup 6 0x1c140ad894904e20a8449a42718b5607bc0f589910c2e11cc1a8878d10361e8c0ad879b123636f413884550649056e34384cb0a6212642858baa80ef2214010815b00ee0fc4384858e87e301dc1908429004204dc1f88471124a372449744719a9e10a456e8d85146e24ec63086ef0eaa1cbc396891d08e21a5a03bc07711410d5e31886790bbe268c24984990c161d4c59f86d9107607dc1ab84728c171cb43a48ca089b3092c307407780ee24b2248c6fb0dfe0dfc1c08b5f0ea6193434e849080ef15740ad8321085202d409b876f07e21c3403b84d90c16176c15086dc80ef1c3409b855d0ede0e1c21480cb0c1a176c2ef86dd09820a844a989490e4a2d8434380768dbb177c2ae876f085236f436e892112361c945b080778d6e1d4c359880d0efa0f6403b82870f1e01161608c3300891b762f385db08521574138839d021215ba306c55d0ede10a456e8d27146e254c4a686f90e5a0e8408489d5129e248413087930926003c5db855700221eb405880e28c17254c1f988fa89b310a456e8ca51a4d0fc6384815a854312e42b98109054109c6143828300021834305847306b20acc62440019ad200043cd83a118ae1c04732415b864210a4010815b04e2225c44c888d0bc6216c4418d270e5a1cbc4e586970dde0ccc238427182b60c8401083cd016a04dc36e827109b23b3c1f885e3188635e446646dd8852249446485e312c6358c4fd87ff13961bbc396872f095509c6190842902b6008409b86dd0e0a36f413888311196233c54785e313f61ffc45c483188522cbc4e58ad9050e24d42f1896315fa233236ec429004204dc26089c7123a1dbc49b44718b4e20320adce1d11420c84382855d00420f3421480b5026e1dbc238815b09720a8408489d485430e741d0827f0df61d4c36b867482b7234441882a11b96328c065815b01820424007804f02d511c6190870508e2157421480b5026e36f436e827110fe20dc73a487f84e236f42148ae8906f032c214855d026e2b6465189cb080222dc08482870506373c2b78001001e28ec2ce84cf81e237ea238c429026e232441b89291946272c20080cb156a0a0c45880b101ca373c73542718852231c48d89cb04922ad426780cd01c20d6423889750bce09c241dcb6b134612642ebc83b0d7d0c8601088e88197039c13a40b5816a032c190887f1212100c2eb42a786660a9a190c0cb0af602d4010832111b6224c43b8907112a1c3c46248958bc61044488818f156a39f2448c5af19890c8606585850af602d401083211122223c44c88950bc610a40f78d270df60e7c4b1847303da14241948cc491230084065857b0b0a02d4190889103de24e4466c5e30852349c37c872d0e5e158c75886ee912307bc2a488e10bc6100c4c087d311810c86439886d10fa21e421485e318260c823e8c37f0f05032e0658909016a21fc2018a13119907ae1ac81eb08e5032e065890e8f271d546c28a370dde1844396872f073e14ac448445581ba12544d340cb816a032c436840308161154446475783ca3692065c0b501961bd627088848c03102c47544e18816255a138c4291a4e1cb43978e9a819702d406541a595e61d4a065c709019610a40108137034a15742c484c1123a3a020d2ceb30b02234c20184e08197008446f887303de100c2d588c11322179c2f188e10b0223743458d691d0a032c1c240b5816a09c448481a5128a10142ebc70f119909c648780b50af600840d282710b1f223c44c88a30a27178c37a42718e1e09c2190c96313f6358c51b86ef0e5a1cbc255839e84e309c419085e30a261bd446a4513864210a42f18d270df21cb4397815719d6258c2b186ef09570a1c15381f71d610c862bd8ece84e3375c46041a58e0e02d20a5c02d095502d605a89090042238c44d8429124e052c13889450e4a1d4c36b8405119a03cc3868393127e08d41908b870b0224cc0ab81a5128209fc69b4321924e2464345849316a62eb4588873b0aa509c605a89090042238c44d892708521c244668375105609c42c08933022a1c145c3893f04922ad407089f106b228fc16142718b12242401088e3124e246434583ed080223dc45a8261158209d400780110e0a24fc124849316a62ad432680cd0dee349c59885130b1e325208bc9a30fa102d6450814b004202d446d8905022e107c21988ef04e2231407983930e121c344888b4307ca242c3928b61045e1ae4007826f115909c601088db086623bc21c843b120a062c09b82710982160448385e318860e6c13983210b52242c278c70512210c8629e868704922ad459c80e10aa2268c6c542738c26235c3084271920a1624481868b1cd2242c4aa89110e4a068c5b08e150d620984560826104ea003c138806d06420c8c0d781ad05d6071a08bc0b5120a04dc3ab8117120616044838dc90bad045e0c583870d161c243868911140a242a05ac14b0042045c20f842909e2237c05a88c101e60e4c38488eb16860f9439285a9045e09cc00740b5804210a446f842b085a04dc3c984c10b0223842f1853d0c0202d23c9c4291492237a08bc14b0042045c3ab42758242288a08bc1170b0209d446f89250bc61c2449786f58e4a349a13ac1170b021304079818b026e247447086f50caa1c3449a87930725045e0798589022e1c24497840911620e4c137825f001e) (ReplayFast.packedGroup 6 0x117c75388b31d66143c0e586b500fa2b04007823d009a0994036859d02ce2db40d681dd030211cc281834b1535117e21485e30ffe0c1c4b18e8b0dde07dc25882a686bf0c84651810919d610a40008077055e008409b855d0e0a1b742b784010e621cb42ed8a3b0dde0ccc1af807d047a11565db87e50eae11cc50c835a86bf22ac6bf83e6847b10a46758ca30e92110408c84e50f660a343cf811783ee11cc04a861680fb03843e589d0800f038465440018e6a001c00087d3119100064878321000e0d7c3848321085208f417f800700ee0abc000887103de16ac4c8847308aa185a000c581000e231c2ae8321085208f403b82af004204dc38288cf0926045c11a80011186117c02680f1103e054c03e40018d0a124c214873114b22f9c693875304420ccc51e8001176a2edc2698a3f0f19117e39a8776847b0c84003823d06bf162426083070e12232a183c4290bc6220c74586ef146e19741cf423d8642001c2c080770e0a157421482af026e0c1c38488a7118e233c2498117047a093c27285410162155a183c70908520e8451b85df0dfe229c46388cf03ca1a1424983070c91079646388cf0d0a12420d2c1a50aaa1be43c987530f660ccc3cf41a5816204643d787b30f4e1e7c0718333003606920e0c0cb001d001e190873500ee00842388007120a0fb44798ca319d6100c084827f10f6143c0e58ac1001e0134132806d0e0a00cc5b6807d0b020d7c25187ff0a0607740e0407d84ca0134036803300fa207a003c47106421cd403b8021026e07940038589120e01642f183711d1628e443b845f022a10cc21c827311de167428781cb001e0994078806d099e00cc5b681810946140a003c2ff06ea1cd403b82af004204dc2ae8581120612a411a87051216124c545823f04a221dc329800709ca1f544158a33074610e447782930a1e072c33d800f0d6201b435dc9ab0645194e06686c689cb1e2c3c2877f0f66046403c8075088234f43968bb689530e3407080cd0e0a242c34284931cce2b3432641e580ee07942c484c1064210a41ba8471004233ac13f870509ca27443e584a906bf0e1c39a8eb31d4e0d7c2878ac089cb33ac13f842909820dd406080e106be12a63ff888312c607dc522435f80b20e1c39a8eb31d4e143c0e5800f04ca01b40198b6d09ca128c16d850302c2070203ec16100fa12a41af8a9a83cb16042ae832108e21cd403b8021026e100c6518ceb021209fc35a86bb0f96079443c83ed11e21b2428781cb1525079611a8ceb19460bfc1c382af026e079405780cd0a82155c2468493067e194c2878b55001d1f2e1c387350022094419f86530eef143c0e5800e83cb08840f280070d0a1f2c12a46bb99d609fc6518109080616042ae837507da0e3406080e1019a1aec364c73510f223c428781cb001e0134132881f02c228c403e46bb85fe0abc09b8e5103cb10a435d807900ea179c0f284411a4e11cc396835b0fca2eda35dc1190f5e1ecc3d8877f100e0a3414784b70f1228fc56346b599d6328c21482ff0d921ad4110838b0eee16743a484410ab2046400e89010f5d1ad66758ca308520dd4157838d01c203343bb859d088204643d787b314060a343cf81f708e60c9430b447188e23a54482447186420dd403b81371176100435d8589120e13042f183711d1628e408a811308e2242c126838d01c2117c21c82730b4e167c2a88c951346193c25a86b5193d117e2f189cb0dde117c32e8a1688e3178c51c811506e23a2c349845f087211c4139445f8bc6272c377845f0cba243235dc58112061c14485824d0d0a124c4e88b530c9a399c07080cd0d762b2a42dc493022d1a3e3478950822f1a1408b483b82a6058403e835f1b3920de66a839280ef01dc4a1414f88521a040ab814e8f471a0c2588cfe8dbb291c415458f932a150c2c9407780ee243a072c3e50dba0faa05acd8515d6350203bc0770042039405a87a30b1e1c3c28948318b9a1704185451391aa144c46547ff8bc610a469386fb0df21cb4397839f12c6158c3778615066619743d6c6df101a211c296878c854300c400740b581ca01dc05a870f111902d63d1807701ca02d401082a089c30e845758adc8543163c270870f05411dbe45e83f311550a8609b876f085221c446a88d10e16294c4f68caf15ba032c47685db0bce003c150856d0ade004446384af021236ec1ce83a1070225d22c7c70f118112ae28585d681cb008407287a30b1e04dc6eb84290ede101449d85e31a4e20ac37c872d0e5e04546758563095627623b7c42902ae1dba072c021070e01dc3d185d3070e375c385840514f2221c20083870a9204dc45e894d0492274473080cb11da328c675800f01620a0c00880e48f471c1c03b47938a7a150408c4749819a2e8236ec1d1030d1a5e07b8bde8c1f0a0c729445f93963a2c22f86ee8397039c0bf8b4307d60bcc17581cb034e06a403889c4861705fc18585028c1b2db4281407780ee243a305c28b16d113c61248ab5019a0384265c551192a1932238c5a909e1056e1458a5880ef008403b81ef02b6223c44b84290b5611cc4c88617080e11562f3832507e30ca41968c8b073d0c9604a827180f61f8c1ad41eb84be27820adc07709c224b405a8077064210a40f781370b5607ac23989910c2e0d442ed85e70bc61e343b7881b0f46)) (q (ReplayFast.packedGroup 6 0x1ebc3fc849f0992131430a8e8b179907060fa80d9004e2b1403a8007071a08fc0e5842d148629d40e0864301161d3438141cb81b20e3411f800703ea009c5628a3f03821be469d8a428383380c53a80470c861e44381872d103901d6380837906f6380c53a849b0efe1e443d7804700ea2fbc045419b8002219a03ec0cb08020004146819b085233ac6518117038207d442f874906be1c1403e41c1851a117a03ec37510c6001c03e419b87da23f4000828d0336215c46f81f5158a009c4b58db50e0a0054521823f11c9066e00081e50196100439a8a2b0382217c44b88b103ea286c30b8613010614a42ed836700d21c1449481cd0b36066c20f81cb046a2e7c4c1419b9456286c04187350a1e2d045a183e50a06003c366819b1305072e0fa8617051a08f4239875303960c9437d86f70e5a0c9c1c684ab04560354062864f0a0e12720e6c5d10b86140c57286c5063d0706146840100021d2438281c1039a07d4562802701b225ac6da8617002a2a5c2ac8a43183e046c264823f0f5e1fec24f41cd9436000438287491456079439a886310a2073413a838b04a208fc54285550ab21e2c3c1885d0dfa14f432284991012218440784b3149e1fc443242758a1e1d2455881ef0182038442e832103ba087430980850bc609d44308bcb0e9e293c402878310ca12cc31a86790cbd0c865918c8c84eb178c1ab8861149e21920e6c7350a1e17442e1830b0a06003c36282f3162d070642988b703ea2b14013896b1b6a005411f8a42834b1d4c34e880e819700040d280cb038210a46758ca305060a1c38281cd10be382c65a8ab506b203545ca41cd8b4e167c0e6868709e10736431884103ea2b1401b8ba48383215c46f81f5158a036401e80370e0a239412481c10719032e14680cb085233ac6518117050e1e2438281cd156a02c44ba80d501c2217a0e6c863108224a46d88d8d13a1032e38280cb10ae374446f41a5872a06940e641c196de3a145e585e7146d06960008387055e0f54382894b04921a1c0d281c104b31cbc2ef87548383000439a82490d0e07dc0e041fd8e5a1d520fbc50d04b107063438249080207020e6c1cd03cb1cbc2ef8a9d0ea90736000828d0e0a032c1248687039a07dc32686510dfa142c2a981e483ef126428381e590be07d430b41cd8d0e09240008387055e0f542008735038305ac2eb872d0d3a1d4c0d2c41f08d6325a0b5c687049236dc328864b0036325468e80cd10bd032e431892912d6009c6da82470472290a010c02115e101de01f8974800300044ac4021900612d2000c943121e0004387816b004201dc06581cc80ef0084000816b038201dc0d288c111aa10a4205887101ea1c941578409195e27b413a8261001e0044026826500da1c2c01988cf091a129446386851a4e177c27087530dfe0dfc1c081e5147a208c32441a5800200840b581c100ee23a42a484050806384c70a80a501ea098413a800f009a01b4651810902ce15bc51d81a50b7e06b20e0c57b0382073628988c0838315ec065cdd7080a032c49d41a5839a18120b5c7070001032e2f1842903ed000603b800101962414497840b10f6101420488c90ede22c2065c00100ee0084065890e820f0bbc36583eb1a46074423240cb819611c42038471020e0d7c59a8ecf12760f2407983930812098c459410788e205ac0d281070792133a0d2c4291c261b1c65186b502120134078806d04ca33940fe859682d70abc09b89df038227b43ab805902d616a40d2840907020c8438688b682d7221c079839302d6096c1348121001d11c646d88eb08e2102c439447191d61014460847101e60e4c1318491881222a2065c0cb0922243c203c407080616ac15781370816069446a87010792098c0b08554880f102c20388bc8923180446d416181820e4a065c161122221dc39280cb134a2314079870d0726242c13184911159032e48885a90e4a21dc09b80a516c2385420786b104c23b142f189070196003c183c06d04ca1aea0b0c4a90d9205842c484c10f0a0c1c2898b350edf0f243b74785860e1dde49d8409116505862c081c102c2133a3b7c2631805133e08382630726058e0798884820f0abc09b88d510e216a40d28caf0e020e0406582610aa6003c190848d009a041c46741618792057c0b0816311aa21c426786b5195d07060e08887081221ba0e0c9ed0eae03cc1c989ed04d2096c1358235055e10a43bb840903821dba3bbc92110b625323abc3c913d91b261c38e4113be1d5c36386b5009a03c4036826510761b223abc3870b1213041838ece8d930e1c72089df0d8e133c35a46c7880a2e2235ac0cb05c1133e13285968953236c47588730e4a11c420288c101e60e4c131826b11522394248c6b916c111c61e4840511810006000892c854f06042e184ce83ef20ac3ff811503ee33ac6b186ef0cba0a9a0fec1dd03fa11cc041834b1b390006000890e83df1a1473340018e1200020d2c42906be0a3408b81a5080e07ba000c00111a51156377833308a901e603c85e708a907be2148117051a0e7c0d281ef08bf11cc0e5861686bf10a42f1845f199106961cf81a507410c86380837f0aaa154c24d87aa851b179c731423d88e6185c196832483970ca4192407d89ca04641468b1e80030c8421480010e6a01dc0108137194633ac084835f0802) (ReplayFast.packedGroup 6 0x3041d383e701760a345b3810711510a361d88109151909d639a81f7046a11a43a38001052a214c20583f3109e0aec42c41f78e8e11a42a481f6847b035c60c412d825a15ba0fbc00100a207dc469828d047a107c2148275052a102447583bb08ca30fc6f9446587760ec45368109025a2a3400780c104d20e4a13ac4230852119413a85a90e4a07d4215842d08522d8428d8db118f216a42544275884610a445e827511d623fc13185ab07760aec443446590d2214c42b88590816098c1dd884f05770e0c1c9423d847a10244ab4295881221a211ec2af10ce07d423881f5055e22f411e82630b56169c2cf84650ea627ec3aa84730bce0c9c0468147028a030406b80c70a9a0e4c19883bb083a23ac1be8a590e06089c55e869f192a20d2146c00100a207dc469828d05760a52255c0410d160b0a15dc1f5085610b421482bb11461c942d48b610e1a227428d8db109530fbc30b84a90d6e1acc047880f1c0e051215dc2bb12ad12a62d4872507de0e144ca84a78d661cf21c2c6b70e790aee2d4872503ea10a420f8b6108d620b46d886170a16129401e8da105760b0c084827f0d0e0edc1c244a5885610b42148bcb0f1a1ec440d811b1b1e14c214ac42b085a21a442887250b522d84236846b0c2e142c38688630d0e07bc35982c3011e0732146c00100a207dc469828d052a1024451835319690a560fa84a5052a16ac205823c894b228c238c7250b52032a14accb506b20d442388295093b0fcc47e429588ca1d542f3879f0fd608f420e85a7052911c61eb8cb506a20d6423287550bce1e7c3f5841d0b521d543a98cb506a20d640fa8b610d3a2ea4285861688cb1c9411e85a706490a3643488510e4a16a45b08753022e0a3434e870d10c61a1c0f786b705c60732065c28d0195117e1a0897a88ab303c55c440785760b0c1998681173909c61948270871321b4445838384c230c21abc147002e1562190cc5718c50b6e26684d30cfe12da13ac42d085207d46d886130c2e178c13a80d30282051c08d808f12cd09d60fa86130bc6185c6d8842d084610a413a808f028a046c20e87e70f5d09d6215842d08461e7c3f5841c847b07d41f7823d051a185c08b80d3134e307c0a384c9064107de38481f6847b07d430985e30c2e0a3408b83ef08e60cfc3a9823d065a3a143cd88050f621f9c16d80410d162ed420e869f04e90b6e3cd832109ee141c3d684b305b50cfe37c8a4106490cc63f487eb0f621e0c3c3811b06fe18ec3814327864a30ac13843258e621cb4397841d0fde2052190c5311032205c40e87990e5a31a214ac75303ea179c3cf87bb0f121ec43cd85e307de2ea459f869f052a05cc198837d0706046c677814085b71a042ac855319de1bf45574275852a051c0a282bf0236035c5ca4255828e005c02341fd8b86166a0fbc05111a507363c68ba910363912028c051121d011e2ac8617028e023c60f84c90a62011c3ca881a83831fa420d41a589362dba0b5c08b028900165f580050236178c4d88509093d056636282f3063902e62e18da880fb12642ac4075851a290c2aa405180a205640288387000202e42028e131c2a029406c894503ea2a340a38075071200540b58429073e371451f807c82d707d406c8147080a01d400a838917aa2a3420088eb02d610b421581a50b4e072c0e081cd010a28ba0e6c42b085a2f2c66287b10f9209540028223023614f438141cb802a0364124803d008208e45f541a5802a03646da85590c2e290c264808f0472261a0b5c40511d608d406c8bd503ea051c20083871b8a0d2c15c816b0b4e07045178e0d130505ae0fa8db5051a1be4065407581b22f540fa8147151a27444b5838d0b4e1bec0e5807502d600f401b8b6f17960692065c23d0ea50146028894280f3051c660847280a300041c3840301960144427887b03ea2b1401380d907de01e42d38705067e0704214837519d627442398a3f000e01f61108329156d01e61c3887b004e042406c81f5158a0a344b58db50c2e184c54b8559002a1be404784c90bb63acc43c8987144a352c49e4051819610042018001070e1cd403e859d00a2217c44b8e4f116207d42878e0b00f20f3c46f842906ea33ac651847304fe04241a581cd01822b0a0e6ca23001e01b454881af133a087203cc59d0e6a286c5158083010a0d9c03481f7083e01e42828509039a176c11a859b0c1907de39a850f07ce2d0c1f28181001e2b941328a9a80f3096403c41cd8a1a14240fb89a30bc61a144958925149e245203cc5b9104e1e1c39687550ea6179c36d879e80a30fb447e840100f210a46758ca300a207d456280d908e628fc4e88329002a088455b405199460424675827f08520e1c0008395079e0d7c1ba87050e6a214c428886310c2143c00381cd046a08fc27280af0a82194c007864309261c0c42e872d00a2115416d85db09b907361ba800710a2167c2d389d110b60304066855110ba288c64a864d001e19dc132805105b501e6382859f0b4e100439a819b03ea2b1401380d90212070444e88b70a1e072c1c6823500f2107c4728b4107ce0ec41db818105961d7203cca3f039a179c0fe8078839b11cc1a58235116e073405784a7001d07360e689fb0ea6046c1968b1e839b169c3968cc5176e0cb43da8bef0ddd072e380837906f629d400b877f0ef6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac252800f12da06ac20f80710b6e0c2a252c06d09491afe130817b02fe003c4fa8b8a8b6f163406c87551a4a29d46da8c11186a126c2db863319c2209227cc2af0d8e1c440028609016a1cd446980d90802252c5b185d51b663274558838d1b6e12645b78825107216dc27c86be8d931d4c3aa833310411b1e38280b48d6b1ad449646bb8b4a301a35ac6b5016a219c38488d307da100c20088fd110a22ec10685cb05d91ad6388874708d20004002885e8cfb20745fb8e4c85230e7c1d08291051e2ada33dc5e31979197e007825f1175196e2848d470c29194e06280b30281191635583ea8c8701c425244b780d212dc5c1463b81fe06ba306c731148e28ca305cd87117918060a5855a8bdb150c2b245d781f238fa03bc03b00ed16fe1b986ae816b1c4405a45878d6e19222b9c29f076d15462be85728a9b1c1438488ce836b06d45f486fb074106f60de81bb146e0e8228dc0e1140514663428b5289cb1c8427244cf8d22133a289c5170a321d12287c0230db90cfe392833e89e71c7c3d144f183aa396a086c2af021903de1de80f689cb19f430544e18e363a2a267c58109e511560118ac8852b1c7c14a4423842a1b42203c02310550f662348e60863b0f1c601414b8a3e052a158c33d1bd507c662b83a0816b255c3ba8725016a001430482b1080e219c205888515ba1d4c20483f3117623f4386826304c207c44a58c3108e20c941c981dd077611cc474834b063a1ac439e85a508460f6434d86cf0a4a10ac18d44238e4a1cf436c86790c621924211855115450c7618e842b85d625b2211c3250e7a19242d28551103a2fcc5fb4407816a0f24205888501e610241c9826311750ac6002840b110a0ac41c7c40911750e160848af0816b02d44ab433f8e5a1cbc37c8454816b101405a42ed84c22b0423840b5816a255a172c88704c22d0408d842b029f172453b40b5816a2284469814f0e1a102c4428725000a2d8c4a58409064a22ec15887530eaa0fcc47e8261186207c423881dd08e60d441ac82e50d66203436f85ed1b3d0b96192873d0b4a0f6431982e50c96154465c41f184c207c2158c41f084610a447e88e904c2366c5a08c311686286c007806d0709053e4338725000a102c204888511760fcc47e8261029e07c62ce85bd0b920d7c39e800f0d62055e137806d14c6140a0a7c26101e608346ca8c8c816b02d409fc70d11a502d632a80051b86053c4ab813f1142252c47484291ae2055c48f89390afa02d209fc6551b86001439288a112960cfc46988bb081622146a583f311fa09846188a1b05520c9417684cf083e1d4c3aa86d9027e0d2c1ac81f10d620ac41c78db918a20c8a158c393152a33520f8c725064a18c45b58b5d0cf60ac42d28c8f0cc504fe192847303c207c44ca85a50a7e2fc439e8553027e191c20344cf94362d046cd8a35070b25b419842ed9a96228409b865512720bb420f87530eaa1b645fa886a864b16cc1c242ed914a34e41f3414f85da22840a788e885db255c002840b05da234c4338885077a15fc093820d01e605a2176c40b07e61024002894b11a624e443388bb11fa22141de853d01e60c9450d82ed123d0c962588ad5064913362e386cd0e8912de1f081a689532d6c490411b910e03b408d44a592da06aa238c2611b0511960bf835f035110b602082c08857366c28143a780d227da1afc5bd0b920c2a19fcdc3129618c44bc43318a0605e62e481ae825304a40bc80be864f014c0b7432595662eba176c587131205a40b7812313c50aee2058884852b14f46fe428d846a058213ac02f001d07de653819b8a020bb2083ca6d001d03de083839301ee0ebc1f28231001d041e08f83b0819714740194005800a250a028c1091445001623487470a920144469874708d2152402881f7020e00140cd82750e1207d411a847307de0c0414680c101a6031c06b839300ea0d7c06585a70a9a0c943aa87530bce0cb41938a3f028a0cc420e837d14b21c0c32d869f1019032e065833f0c2d0a360fa8473028e28fc14685ab0b4e0c943aa85e7064d0a3655c80ca84eb1d1c234854900a207dc083800503361c240fa8cb5047a0d4418082b906b2051c06980c70e1a253411d8cef0f061e6c3f48be70839066e23487470335079600e8558823730bc4434005884623f42348747000207dc083811b08520014384807591d60eec45140058e8e07dc08384690002046c0f2854900a20abc1e9870903ea08f400280d3018e221c386894d048a08ec45e87831c2228ba002c1f5047a10b42158429084629fc5468ba717961e6c3fe87b10fce0014122823b083a16ac03a41e588d200043848868823710a420f870910d2046c61f88ea823708d40b08a8c820f1dd42d4872503ca07d40838409019616a439281f50eaa2d743a98cb5022e185c34e83510a162ea2083c107023610a447483bb1141046e2348747000207dc08381e508161c3421182af07a623f4157842d0852107c0fa85a916ba09d4063851b0c2e142c25280851b42042408d8ebd0f5e28b4677823b110109d6216842b085216a428d8ba7151a36c46c941e58b5207dc3a384690a9201440008b5d0816079438688630c8e1acc35b87a90ab1041e2d4872503ee08d413a81f5020e10241c980c1028e032c15c8cb4820f08d43a38469083e10a4204840b0726) (ReplayFast.packedGroup 6 0x11cc38b870d026e25a4098800f002203f4032804b006612340a788bd129a0c04182834f0c9e1bfc31a8c4c829f123450a8549026e16a467b8b190bb61ddc2b784d50b15032e157805f142a07d401c84730e1a2d0c1f28d9b07ce05c40bd80b700ea087c17b82f50a06020c282808512ae02dc0fa84090b52095445b8617029e035c40c825303de14c203ac3e5142a07d400786db15ce00442ed860319ee184c28488bd129a12a42cf8c9506020c14325405f85c2017c13083a700ea286c22c8b41019501d61d3826108d204dc035cc2f1b0e17c202fc2e10e1a11a409b805f072a116445d8331081217ec451894d06a601d202fc2e10e1a00e4234813709220f4c36886bb12da0cc422e8a11010a067c1c98235055609dc006821f045e04c41f58171030202dc035859d0b920684281869b00be10241dd88a3129a11cc34381e11b661ab202fc085007204dc44588b70d0e36cc3c18233196e00d402f84df0aa60b0c3bb849906a217ac3fb406b835e01ac04f85030c561d6c2df42ab826e11a41e98393046a02142488039001200440158025035e167411984090776228c4a68cb70d0e30b42aa4233810a00e444588b7196e1a1c2aa8553185a227c1a58b76833f04dc234870d0662284422e86bb12da124401c839101fa03b40078131033e0e3c11983eb04fe0aac0ce839d02221ddc2ba856f0aa219a4335805f06da15ac31080ac871f0f8417b81ab0b362b82198c6bb12da0f946cd83e70db60bdc0bd800b0a06020c1b683730b9201ac29a8627015a149c273805e85c30e3c13182e10662116c22e84b7810625b41b384b686630e3c17083e707ca366c0bd82eb05e6020c4b6806906610b861d380fd05c11b6e6a483e48da3176c2fd87f70eed0e3e1c7895686b71c5c1ce81f106521f841ad42558b5209542ac46c795da0be20d6c1ad013606a2248c49111d51afe50a81f5007211cc54681471576155c00b88bd069e2ada0cfc5c90b7a03f4076819f001e36ac28146bb88b60f941a087688c8706a4134825b13f913562b784d50ae90d7e66b864a861705fc1af8b430616116c32146678096099401945b78a9a316446a459781a634ba2aec57509ba12f2251c57d166d0e9e0bf835f074d0d5e22c83ae85971b9c4a842c78d0a346a01cc00508da00e20e5c37511d100e625180d9039600e41c3841f08d2100c1f681410212044447488fd0aba04dc4428a1d13e60f54721829d1456366c16385b70ed21d8c3b58602839700e420f81cb141e24e20e5c1cb03ea250a0e5c9390072128c06c8469080610041f681cb11fa22142cb8137083e0e1c0a081090c450b1e1f282f307ce05ec1ab89f31c863af416382cb0106287c4c1462391d222ec1ab8ebd173e109e35f83e68397128c1f68401080600e406c8425084e274456281cb110a23f420f8a011b3622ec4508b9f0d7d0ede50685fb0ed215d42b7857d0c3e188c25e81af0cce19ac66e42e58a6a0d9c426407591d6062c1f283e71a720ec41db807504fe0cf434382bd12da091417246ad92ea0af2254c6770cf21a1425489528c171ab41a086ea8be714fc2aa40398072255a2cbc5ff03f9128e01c842b988a255a1ddc46907a6228c1c983530c1501f62d3807c8073101401c43578ae60f544f940398072234a002c00512b100e61f9803911f90c6638a8cca844f16644cc4039800a00e44ac421d8c12028639a84690ef202843b24039883e00e4304846d08d233d42ed87350ef21d92108c7790ec505e62ed8768829f33bc05b83570efd02862ed8cf680731024205841f000a0f9401c8947117e222436582f305d6366c5a1800f0a0625b435d4039883e102c236846b007222141f283e70812102c6cd8b4302f6028445a88e30d960bcc175808318e2003c28180690e1a09bc1c983bb11362e1c5e88035008200cc251891881432d0c6cd83e50812102c45d86cb05e60bac05080cb945e01a44b68d9b02f102864b6814e8073102c4428137083e0f9c1f284090e6a11a46cd8b4302f600e40cb81990196044410886cb05e60bac050841f007204dc39a840901960444108842b07c9084639a840907ce032c0bd83e5142a084462185db144e3522065c3e70332065c0bd8b431b360f9423482270d960bcc175896d0143003c281821d038e09bc05080cb1305089e50a88b30bf61da41a0896c8073107c1f2846d084a109c01c831905d61c8c088853d07ce05ec0b88005188602dc0a080d71caa1e7c3c4879b105e1e0c62b85f3044e1ca4381431982220f9c0b883e51886176c05b81410182035c6a4821f05ea0c643c180850f1100e61f3817b1686366c09b839502e20f94204840b0e6a152423480b700721b2c17982eb0d8e31c4007808304de165c1c9804b07a500e650a88b30bf61da41a086ad15ce140c10f85c90106021429a87890f36189c3c18cef0afa051c01c88ae82f3003c28180fd02f1053e471850316ce053a363c503001e1aee2e48071173516de3568ca6844f1bc411383a289f30ba46f644d7940e2212172c2e511791296382894a852f0a5c1194005800a1c2405a44658d7632543268cf30c910e9e0768d65074e1192002c4d71ce613e43638711000a182405a873511a6036420088a11296221445d833f0b9612945cf8181140216da252c88504c2172c30480d9067e1cd435f83e707d6)) (q (ReplayFast.packedGroup 6 0x195415445678caa1baa2a8c67512a114d633889508a4f19bc4a8451f8ce62542279c66d12a113ae32a86e889cf19544ae44bf8caa12fa26fc6550d2912f632a84bc89ab11243b144d1890e12141b283d0891f16942f942db891e0b6a266c2bd011a0afa265c76d136513260208b3a82d707cc0b544b781aa32a2254c0bb05f9129e1e582b3090a128e1b589c8893b1d8c3b2849d15ce0f9224ec00d044e0f9a248c059024e0f4c4e0820288e7113c3b68764888b2dfc50d8202886f080c5bf442d88860f92213c5e30aca3724084841f1b11107610583cb00b216040b741538406054c4e041cf839e2bea1f0c05907960b7a1eac027101d0f4e2c08af88617110c18543cf9392079c50443bb87960aca1dbc4431bed0e9e29181ad05d6066418f438f8e52168439e4025804a02b21c4c731132d0db636f88470bbe179c3d6880d0b5a185c0f9878c86a706044dc41df821e077c0a040178b561c5c06981470282269c5ea8ab90c260d4c264808f021e005c283849f0ff21e843cc877d0bea10e4634435b8936011a1a9c5ab15490be62458485089a2bea0cdcb1515f629b45a4827d07ca066c0c382f909fa2dea1a8cdb1043a25c2198c4330e3a0df43928a5905060f7c3a986a306610d3e1418331886e0b9a190c06d0c750c2e1df8a6c85db06b40d542e58a5e184204ac1f3007a185c04a82c281431a2c38a828b096213cc05085dd0cca179437f86390c6e374c1d1833502260b92052c0a505da3852183c0590af60f0c09389a8829b057c0a6857085fb166454f402d805a147c25642f780460ddc3988702824304842b842e59b7626543cd852b0efe00ec26842e1889e047c6c442b38916120c10a89c885571db422489b91b3638cc3b2411987460e7c0df811884f71cc463642779a1a1932138c1110a7a159c3fb83a315560a0c145828703862ecc25a803d19e2200a12ac37d0d4e37e2129c0d717250946341842c84670bfc183421d8e4e129a108c3e50c161d8a0fac26110a507be2f1856883cf11146be41e1939236620d6c52305d636b20d0c4fd0a021b4a0cfc009001a047413d80e902c9053e29e81310bd2203c4b88805022612d42b341318a7a310c2b181131505046e2b28563022a2eca08bc7510dde0cac66240cb89261a1454380cd01c2012c73340bf884231ea000c21704060002050c715096219fc331407987720eba03ac249058501ae0db8e2e80bf044449d40518b821b5201cc07f06ce0bf2013c2511a050016002806b0072009c47e403987da234a013c02700721164035805100be079c0508e3480bf00e422c8d9b00a207d40358027184201d402f8b4112ca1d12028c06b00f20142050c76b099a34d45bc4079807211646cd806b004e0e54234813700f2234c31180d917ad01e617f8074807300e403580519a0e234a01cc03903ea250c01387090ed63794028805f973e01d201cc06b007211cc03c82ff11d2234c2038ac5139a017c0878a3f04e101e6035807590ea234a035c709004f009c37a404b8b4e167c2654027804e12744ab402788d204dc0258387080a009c2e983d500d6251402f8dd7139e27ca035c04b070e11a409b802707aa174c2028e1501b201ac22c8a1b168228bc4f98d9b07ce25b428181091a7217242fd84a314ce2482035c04b070e009c2e984691bae017e1ba80d90046017c12389d080bf00e45fa8c62804f012c20284691c2a0e1c01c813700be25140fa8dc5004e0d2c084806b08b2286c2b98b2b17162f14108406b81b20e1c01c8469026e375c1e789cd13a209fc11a807880bf012c2348e1500be116450d8b41145e366c595896d0a0601a4172405f809610142348e1501b20e1c01c8549026e375c1e7805f1422117422d8387026e371c4e689d1127609fc11a85fb1c1e2a4425b830b0209017e025838708d204dc1e78dd71c2a101401c8b2b00da101c6e38109076e24ea025c04b11a501462fc8e0e8097017c02589571286116410e404b80be1c341eb818b007211a409b804b05fe098403a805111d6228c4a6841d02361c5c34387e90be2361c6d980af17ea1f44631405180d6116c22e88e904c20bfc0c5803908d204dc05085f104de01440fa85a908e6045c007817f017e04241ce8a8d028a035c159835a80a3098444d800f00a22c8c1ce81dd1c1211ca050c039018231c41c48abb174e07d411e8cb680d709842348137168601aa03ac04b04c2017c386818b04c601d422d845d0142046c06540a184c60abc130870d0316028422e845b0197020c1b3898317061aac1f084eb035902860608c7103ea095203ac26103160f9c1f28d9b02f60bac17980cb01422cac08d807481970f9417982eb07ce05ec6cd8b4304c2062c638800f00eb140c041806d0cce1474213404b80be1c3401c8469026e285424881f508e6012c1e980751422021462a871703ea00e420485a9111622dc11e8321196e20642a984930f7d01d650a81f5007211cc38b870d16860f946cd83e702e205ec05b8075043e08bc17a83930106030404281470d7e1c041cf82b304aa228a025c05f142a124438682af0196116c22e8a11010a012c10f895703ea00e42398717081216a412a88b71b62035c677835b156e094c40c832903de1efc380839e809715242348137009603b40bf80bf07d61b1c695404b810a28540fa80390922) (ReplayFast.packedGroup 6 0x2ae410e83250c690bc61308c6709021134581806906360bc436784fd0a4219ba338ccd117a5050e01e8143028e04240488aad076519be0c481aa8cdb08d41c944ed8a6e086c31644b9897215f42764625933e05a2310c4b90c4102a631480a90c4919ae4da899f0c5d005e0f4801682631c8c09842918e420a42306c71d0c1918ae38c87ce82371c8c08d41b788d237fa0dac1b70369132634184c8837b1c740de4609879618aa0f7c71b03dd0c9e1e583268be316042f8427b8e3a09ea1c4c71d071112461e0849085f30efc17c400180fe00022ebc5850bad162630485888cd318243bc453b8c1214ea29cc6090a71181630486048c071824301462d8c5a250a313c627128518a631489428c4b18944a1462f8c5e250a10bc2171285086e10d8942840308044a14205840a250a103c207128517de2fb89428b7b16f44a145bb8b76250a2bbc577128515fe2bf89428afb15f44a145378a6e250a30dc61b128517f62fe89428bf717ec4a146198c32250a2e4c5c91285171e2e389428a6714cc4a145c58b8a250a106c20d1285172e2e589428c3f187c4a145838b06250a109c213128517ae36285ea8ccf368c1f143d587aa202a32ac9a314b613145d84645878e1a5a315c203053a29c44e0442d90220b0401e878885470a8c6254327842a0c9a0fbc1f7085918761de842316060ec2176c84b15520c340bd82ec8be312e409045798af2162a0e3c3bf1a7e110c13e848506c6071a2e9c20302d9173e52c8a330526042c6064307860e12f468a45a79a262ac22cac9c907cd0b3e13f82cf17b60e7a28ec3cb08f60ed457d44db89020f9c0bd8afa89ab0f0c2f844cb88d226ac6ad447395de0d0a19bc261074e003c07784708393121419b81c914a910de1fc843711f90dce1c3863f0baa0dcc1c3863f0baa274445085d3070e18fc2ea84730c622ee2239c0e11142174c1c3863f0baa0236145837500460e8c59781bf14ba2ce4195808d1b7d0dce06c89d085eb12bc25c8dd912710a5e17a8296861f0afc18082c080a303dc47e870700a1074e315894280a3243c0288957061e1c3c38588d306e61b3c27e85210a4a039400781d305da2d12072c00d05de098407244378822103c189c88504c222ea187c70712ae1c3c32286ab0a02234c187800f01ca0984155430f91a6074e0bf8b44829b074c44240658e1e234a028c90f029a0144280800900ca03942e780ff0625019635889570e1e234c03289590e4a002418783130b3a1cf2189cd9703c10c3e28080e480cb03fc5a24051829a243c38383e50e1e234c4e48e87110a03fc0328d9700a21484281414d8e0e1aac487830f029a14846ab414d81fe1aac4ab8d971392366c2818525035e148c17588bb06e61c3419e40f7921e23f4224814d01ee1db46d783e70d56255c224830f1686366c0bd85030a420c4c007826111761c3c19ec40f11a50c4e07f8d9701060bac189430f910a255c0e9c70f032f104446940f7921e36bc48784490eca243c22480f7029a26e426d859903a6140c290851d061e2dd42ad82270202065c07a848508e6121a187c90f089203dc0a689b903a60c3c2c1861d090a121c57d870f07a10c3e4878449029a26e42cc85db128613541a0830f0e0e0c4e3858372861f2e7c1878957090e0774291898111090536487814d11a61c246d78313086e0c3c17585a68627255c6d7892d0d62250c2d4833d110a132c1898b610df2347c5e180c110ce0f1c1c944cb92ae127620988ba867b11246cc8daf06a62ccc2818525067a10de3868372867b1b2c1758c311cad0536496890f089203dc358833d110a2d0c0a68957034610dc365800f00da0bb40bd8aa9093a250c2d48b6106221be41058db510cd12761098594886f255c155c40f117505362248b43070e24b4358876d09b610dc45d849d0e0a0aac4a586d309aa09342928daf04222b9c28c83410016247c29184b9090a06bc0a68104893b14844e242ab88921db426d870505561b4c10985250a26121424381af0c5e18ac0af85fd08e72bec1e844378d962e7c00781810b8601b4176433d921e112407b88e90316037c208840d12ae22ec60e876d067a24e455a88a113562b4432a85ab1286079c2d3433d8eda1124265849d0bfe2e7a07bc90f04fa0cf417f80f712ae11cc2cc89f881ef243c50e833d061e286c13e8d990e6a10dc46983b901ee1c346a28b1516921b3c27e81868b4f25fc2ca4437943a243c19e830f0d96286c6cc8411110a2dc45a185230a06003c1888521064224b219eca1d1b3222ec653807911a60cf41abc40f12ad0cf613e8a1d1b32329c721833d1a7201e46ba876d099608443b1849d0e0e17fc2d3874315ce148c28186ed14e50cf61e083571b322874653833d086d03de4dc8daf077201e46cc89f3194e34e418980f68cab0f2c43380d3152d193e12285188c9b12cc612463b92b217e62fc89428c6b36cc2478db112e1188e2f38be90c2518862bc856c8c1733e42b845f58caa2eea108c6550421157632a855c8be32a644a8443d8caa10f22f5caf512a104be0978950899f133c4a8429b853625422e9c6551b8116fe51289508b4f342c4a8459f99a625422cdcc7f12a1162e4ea8950854b0a944a845758cd62542151c2a312a112e625c89508ae71b8c4a8429f853e25422b5c69112a10ab632a82ac8553))) (q (q (ReplayFast.packedGroup 6 0x10c04381ed08220294001811784162212001c0030852243a052c5e30086007c043813703da10440018429087610e4139859d022e029443b41178bc6000c214843b0872010c043813703da1044139801f081e1674219841f0e8e1dcc2438093910a22ec17688fc810f219c38b80430bc6021c6ae86d70006044404984550ad212c413f84af0aa1045642c884f03ea35ca043c0430e2e007c2f18869022211542b2856904fe1be42578be30dae19742a840438bc6033c3fb80030866234c2148043003e107c18c8c43010e04241cd891111fe221c4348b43063a082c0c680f3078e25a411a81650696176445140cf8236234a043c7170bc6357400183970e4a010c46980cf087210cc2148117008a021c37685ad0b4205ac2af8703022a1a7c64f84b482d715941d185450cba12d440188090fce20743eb86a30d3a105418482210526090c3bf40938bc604440b581170ad1010e4698093008616c43e9404391a6024c38b85e3008635743e94043800610ec2f1871711a610e40228799102e1844067811703de158c2ee839b0dfa14c427b850b0f5a2d740218662822f178c1cb843908762ecc2e386570cba1532049c7170bc6000c1cb8439087614f42d583190126154c0228611022a141c3e040cf800610e421d8717022e033c0f6c01f12ad033e2f180cf1ab906361e38df4822f007c2f181170e2e35744ab4117803e255c08b85a902371c3c4964117800610e421d84290bc61c5c5ae8613008a184434e8a650a5604442f68994819f1c942f185b1130207b45ae8611031a1a74295858e80ef0d8c101401f803e22840018429121e000c20f843309c2033c38b8867087223f42f180771c8e024e022853d0aa6288408d40778a1a22142d58e46808b024c309401f803e1c145b1401f808a007a030c69d0dbd01162f18717019e138439a8003087210cc21480450512022c1cd8283188615942b486f90a8a2f8c0308803107a12d436f81ed05ca125c27b8829003a1e2a030c7e70efe090c1238416808b178c1cb8439087610cc2148c3b0f321f7c02280610aca158c089839b007630cc160877f098e088c30886150e06224453240618f321f7c3f387890a8a363401d8061058225d4121841680c315146c687e7002a1dfc6328416808b10ec21c87990fbe1e3c61d84290bc62ecc08d81ef0a8a0e6c022803b85720d741218b910efd007e38b85e300060e5c06784e10e6a10e421d842900c230ec3cc807b1026205c422801f07460afc15e811300762ecc08d8ccb0bba1be45f186df09ee14d429885b88077178c03d884500761dfc03b85630df21bf45f1822b0d461b7a03bc5e30abe131c308861514ca343c2d78cc5103a29a408b401f800610e421d85e30e2e018403d8845019e138439a839b188615942b486f90a8a150c5f18bb30dbe13dc00f40618bc61bb4760401f800610e421d84290bc601dc16186ed18761e644ba88130fbe0d7429a8061031e007c26185b98c22064430a453594ca16e430940cf89c21cd40018439087610cc21485e30e2e04441cb85650ad205ac1d1854518762ecc3f3853512ea299c19780cf083114d62f181110e2e15a42578003072e0e8c13f84e10aca1be45f186d70a6a10e421d816b00f621143ea86fd0526088433b86df0d3a192c4a5868f1141138600185e30e2e138408883970aca15a41d186f90cba2f8a270c0030bc61c5c270828b0d02171c2a683978e020e5c2b2454d8a9a0e8a2e3c5e30dfa04542b1454d96ca1d2a270ce470a7a000c2198429083e178c38b8c4309c20e5c1cd81150e9619e42a6837111fa243c4508867110a14361e5820b09b5045637b865917c502263e988d2808719e42db40038cf6178c38b896113f61bbc51b811502261be4397872d0dae0e7c2b1827f066612bc32e85350f5a19dc30880890f3201ec08d8cc50f1e1f5428684d300ee010c00182928113178c38b89fb0e5e1bbc3968961022a28dc1cf83330df2158c32e87ad0c2209fc36b84af0a6a19dc2e3808b0de9021e04380890c29024e04986108b8f178c4fd86ef0df21cb42b184b5100a171a37acddf09a51bc6160830f06b90a262f182890ddb178c50c46eb86b22f9236dc3bf18120be436d820715f6120a326c3bf053e35d2197c24701aa2742174c111021e1e2455b88050c9907c662b81f1073e042c141877e8453087437486b709f6203c4b887dd0dd608a414182e9065e0e7a375c783192a08ec1bf828304551ba610e8c390e7a1bdc32484d912e50b3e16782de8d7b092c5d1466d86ea2ce45a583a287a72c0c5868d6e84632bec1b5817b0b29067602b8537015a0b540ce823107d500061e981270002270a30ec66d06bd1646074811f0c3905ce398837d17321e0c35e87b90b220fdc0b946e78e4a1c441cf875315ba0a1c6734291810a0a42315c5e30c551b8e1e28483090a267457d46dd88a627ac57d821b09151b6e581821b05f11b561e28483090a081c57d46d1897613ca367c0f314f9117e22f831e8d8f13f428086ce8ce30ee433846c5840e086c04146bf8d722daa355c28b008213241288b9104860d341aa8ab68d2b084c24346918bf61d922e3c83f0dbd16ee2dd85c70a0503ee07d83c702d11a16403882e8133026416a468381b20e3233ac5ab156119ce11682a88cdf02045c746358a6e13ba18dc6870b52) (ReplayFast.packedGroup 6 0xc044e841b381b20b1a062c38b018a0d7c32585ad1929005e0f485ab01b20dd400b8ab5096e011a0bac433058902de4b88815016e1ef41ee8653036605d2164c00701b21a0c11f85f31b6201f44b8407780ee129a162c0d906ea1c5c1d084b7071a01f45ea810b047e009c4b887e90e5a106c3aa81730ea50a662be85fb0d2213b44f541e383c610ec14c42b9936a267c0b742a78b622a920f8c6870e2e0a2c2728bb115c612cc40181f10efe315c19a823b0746133417442158efe0852150c6a114d107963a4877f0a3607944e8429f86ea11544e681bf0f361e243ec877f004e13e214cc10f037a179c0e24289800a1ad2140cc090e89088e111816484eb078c2f0426d843a1cf435b881482e729641998a3302160df425b87170d4e2ad44e8822102e61b642e7426993f21d1212ec6fd0a82161c23240198026006415f425b8b6618c432484d90e6e085c23240e38a9e006c3208739042e1c0c071837f0f49067e57d82d1033d08be1a582c084571c5c340898c842f0e0414042159876318a0e4c5b3182905b63458c2880ff14f44da807f00aa00bc4be816e82a735441c941518392120a0a4c6990da1048e2ef872f07de368c66c40f186963512075c5830c4902663fa86c5091100c613380991aed00be04189e3042e18d40b684af070900ae1de83a880170f0c00582c9053e0b440a8839680170a7c1e180eb0016049c54a83d313a609d2005c29f00560fb408f800b04ea002c01583ed023e0a7c078802b064e0f0c0b7820b03ba0b7c14f83ed023e002c1508031005e08ac25f80eb042a2bec16e84df09de14a429d84fd09fe003c0c382650246108c3b686170b5616a44434123889613ac1a4859505f5002e017802b045612fc07583c3042a2bec0188549053e002c117825d0246052416f8327089635541a484eb09fe12b429d84ee829303ac1e1821515f600c4017802b07da04240a48481089e3a844ac4123853e097407583c3042a2bec20082dc805f00ac0178153024624e20a9c99f05f1048e018853d01d60f0c10a8afb053e267c0b783ed023e152412d8b0b076e09741158c090fea0a24318895911a60bdc47e402f853e00ac1e1899f02de00bc53783ec805703ac1e181230056047c1d6844307a6039c2c8847a82470a7c12e815301d60f0c10a8afb05ba08ac26f89b50902107c227844312720c244ac402b82a603ac1e1821515f60b74115829f001e0dc4136802b09d2137a075c3c3053e0b1407583ab053a080c240402b80562132075c29907a603ac0918ac108861182116c44f12b1048e14f802f05320b94469410795822212075c3c3053e0a7410182c5090100c6018892d045a26f4101829f04560f0c183810701d609a4017802b04ca0f4c20b810902462bec04182dd109a09fc1d58a57054e14e427e84ff0c06159c3b442a792720ae446388af1246103c153422d853e0f0c1168d1913d1085622683b481d703ac007410784560c1c25f80eb137a080c1e18585149a34240078afb13d100c6115829f07860b4c2018491006224b42c28d17020e0c9c07a870f042a110c23dc8d308c323f41fb8884842b08541e18480820f2c0c08343ed87860fb222dc6070c4d00c625f8031005e24b42c285d7082e0c9c27785170a75100e201892c8847113c1e187650912180c4cf4403884603ac201800e884708ac14f826d09bd105e4cf858302dd100e14f825d080103ae08f80eb07a5100626f822a87db27042e943d387862704101816485930a7c1e182c900a62c0c1d642cd80b226da14fc29f05f201dc30442b9896219fc3898c98853f0ae414e829f0786048c57d82030756120214fc2b9053a080c1e1829f02da0b341cbc05306e32c0c24042e58b22003a16fc20307860c9c528816885730f0c28e82d500a62c0c3048480854f247c4ab862b18110a7e0a983c3057215fc2c18c09053e1204581805305aa0a641d581650182255c49c8ac1125a34bc442429f857230244da857f07862bec23d8123053e247c15389388573054c1e182b905be2bec1b5851d02460f4c14c82cd02ca26842c442df84560ae40a983c309022c0c22780530ee60b7c38284de857312442c2805902a60f0c1728afb06c60dac28e812308c20a640b289390ee61c2409183c3057226fc55f42e58b0a124402c815308d20f0c24082d5083e2c0c227844307560a6421187730e1224e41728309977e23f2172cbf912622b041b8888885b324e415cc92d110a0dc446942a784561c4c1e184b1187e2bc214fcc730ee6160c496429b849a22ea149ca89123d0a26467894d07f223e2115c22b053e193447e828909aa107c22789590e621d4c36b829a85130a7c16c422b87861c4c38a829f14c224e2037c40512ae01bc7234205842e0814041416b8e16252a037c06f1c3d03c6136800e80df0014433816b12b2100c4428401117608ac4748e4903ea28bc13084591682082400782890a0603c4037428988b2366a0b5c00502d5091e10b85370c5908ae11587051c3d08ae70f83ed11fa252c45d8403110a0984383892d000a219c35a895903ea003c07882a700da08ac281806f04121d645088d7c845717ac5b6826506e5088e084840683eb039c5a18a1108b611741048b2283df15cc4ac40f981f2013c0b341ed8e16139a0b5c7070d69029642a83f910d1010e3968a688007)) (q (ReplayFast.packedGroup 6 0x4f44a5804d11a609ac1c9404d80de243c105832702d201340b74179881e06dc45d404d809a01bc487800b11d204241058407083e2df424081cf00e504f609e820d02d205bc084805302f201bc487800b11d226ec6048957081e22ec203841f16f905e609e820d02de014c026816911a61dbc1c98073017a25a209ec13d125a019409e892d02f223a4037890f19d20424203841f16fa22ec723835682f3002c387816b921e04fe03788d2827b18fc09e816902de042402c8e51123e124c0b588e90016243c037813e82d7124c09f806f121e032c12689ab17b6101a09fc8d30ede22ec21585a90d72338a09ec20b121e04ee03788d30ede22ec2048342824f11a445d89ab036a1202089c2eb117501de03b83ba81f703a456740bf8eda0612050c7690ec227ac33440198516006455a4099886e003a01dc37d05161a0452f841f0076028404c813b01f6221412b805f91a60fe44ab403d8fa6235201dc28b14b2256443387170d020a2c02f837d14be10c420f83a3189e02fc04586d715c6044c3b385db00760a2c21886150a1200f403d87990fc6205c29880410de1044e1be8a5f083e022c36b817900be1c5c1458ae306fa297c21883a314b2313c05f8bfd0226184c5e7868106fa297c02f803d0a12184c38b828b074604445718c4f0116255c2d08126807b00f450c8c90824f10c41be842f132a151c150411385161a0401dc1f3027a01ec3cd82c1057e1f8c01d409986fa297c20f828b14b202fc04586d707fe044c04c891117fa1d8a089c3ff12ae02841be8a5f083e03ee04586d70eda1d8a02fc37d14be107c38b828b0746296405f83d701161b5c157811301f605ac09f87670bf6049c02f886882d7256c093c70717d903ee1458a5912b2022c36b80bf051629641be8a5f0226049c4cf841f027e03ec3b383f50bfa02c605888ba824f107c04c813f0ec503ee1be8a5f083e022c36b80bf05162964089813f0ece17ec38b83a3021203ec2ed8681133e05ac49d88d5052a0f1c4908127136a0d2c663416b86fa297c20f818711a503ee4968583121e267c07d88d2827f1dc43fa891082271c5c1be8a5f05160e8c52c80bf0116044c1ff841f07fa22ec4ac86d7121e1fd43b385fb0bfa2aa434a884f022221f2089c3ff06fa297c20f808b0dae0a2c34080a1022604ec12b8884827702fc48741139902267c3fa87670bfa02c445d83f511a502c6554848681430a2c52c89588133108450540818102114c3378098811b0f1c2a5408b856e04fc176808b02761014487899f011a24b420881a3081e22ec188808f87f2024a046c4e502d5006612480190119022e14586810e2e2614115866519fa06fc31c80b1084a023c05081130ac2022c1ac846f0f32196a045cc3305821e0c0458788811f1a0467e80b10516261438b8665084a10a40df828b0d0211b4047879f0f1a20bc40482410966131c23582c0811f1bac047803f04821a1425942419c421852058c22b0c6e1bdc37f868119fa0a2c4c281bf0e2e199409d813706720c3c12082bd099a0cac18283030f3e1e343d987eb10120c2c00182d102b61d4408c84b3102a02c45da84c5058a14542d785ad08310c2e3408cfd0516090415e832b099a0ce44c281bf16a20ff41fa830a84830adc38683390482234a19cc2b704561bf43408cfd051626140df828b0d020c6438688d307161c144ab8abb18d50c6615e84cd06562c4a185c4e50b6d095e18e818d046a2ffa09dc86702760a2c3408111130904ee43382b70c7e0a2c340871715c62614115866519fa18e4340828b056a0cac087813b0966200c404877f0f1a00dc00c8c0a82770cac087828b0d021324355825702762c4c2378a7e84af024453f80190ef61f1c1c5825685db255c38282b789ca252a15ac251186632aa09dc13b02720064648832b156d0a5e3fa8296853b038464442978dba1b52133cb030905076e24c8af30649060e0c1829701050716349826707c106f60d38aa9013a01ca0dac1e70a4505f60d18b6105da1ac41d38310812f179c21d8441037a06d40e2404396c6010c037813e80870ce413f828b0cee392c71c870b125a14f4343868b0e2e0adc15a8283050e243c021851f0a4e12bc2b982cb053a16a418c8b190bb6179417a8af11576219c08481130036080c3c589751002021424f89eb01061414288852d03b6140c04b817d180a221214ec2cb0ae6243c3fa82f510ce0c2c4da829d0a05010e29e871704fe25640218af1095e147a021c7250e2e0e6c1cc87530e06010c36f863d107900860888cef00410d265fd800318110ce65b1827f05161a2c346430b936a0814250853309ea18b42fe89e2853b1fd42fc829c859f0b3c16b4309895e2ec2183cc31106d049e4cf87f50911000609383c11b1231cc4c5800086031c442f7875485f7368c022879a85f32f4c45d42f78e3a10ec61d897519d90b9634484931b660b7e12e855285bb14a40e942d99ae621c2169c0451b46073214ec4ed15ed09962d48db1071e1ba20c2c3cb030a080c2288363090507de15385a901a617cc04a8bc8838f12142458b0103aa0ce40414187878e267c6048484830b1214245845315f5026e38486db0136353438382d881370efc221827d075e0a740e38d4d061635bc58a836b169212040c381f701360614132873f06450b462ef8cbe858b) (ReplayFast.packedGroup 6 0x255c00bc01f032e2212003c031000e2564383892d000a243c5fe84490421001e09b8031003e221438387090e0a24b4469894b0512243c04d88e9002e0dd4003840d181222ec0f386c509a2014e20f82911391005e0018016809b2aac49c40398502255a018c01f110a23f41fb88d30e12007c44283ff12ad009e0378c44803f007c43380eb009a256401c802711a6046c38489570e4a016c3b983a5163a32cc47e8053014e277401888bb16c2098c4cd405b809a256401388d30e12255c392870d0072084c029805b11762bbc39e859d00e6190c1c94073804e234c38489570e1a084c029805b11762bbc08d8039046212044e4894b018230c41c882c7033a247a02dc02711a60e0c5674053809a009c46987090e1a11a44ac87110072007c43388fd006222ec4d58acf04c6120461880ed01fa107c69182f108ce23a458081d503b20df45558a59059e24e413f84dd00b626b2018c02711a61c241fe8956804f014c4ab801f10ce00c447e809b11d20dd4383892d01b20e340298957006204ec11a88fd00a6255c234818b05fe0d943828a9b02b2106c4a585030fd206042e18027035a02bc05c4031803e219c026895900a6255c234803900e623a452c827b071209fc044823507ea0e2c45d89ab02e60b5416b894b18361a4c018823300b5022604489d080e70ddc00f886700a6255c039838d01130364723407388d2007c433805312ae0fd44d588bb165200e411a838b00e61cfc633407383ba148c0a081091381014e01c8053074a2d1a029c04d0e6a1dcc1098053125a1714234840f117626ac1908155168d014e026873500720fe447e83a50ee6084c0bc404d8072007c433804d00a624b4002890f0112234c03983a5027a132a039c74717f601ca044c01f10ce014c4968005121e013401c82970e1a1c244ab808911fa1cac05089eb16c21ac423988bb04c61b82050c039009a007c4338053125a0014487808911fa1c244ab848107fa26aa044c44909b5014e2a4805300bf243c03780ce80a700e4383895700a623f4387844911a6103c09340538e0e15244ab811b190901360298957009a234c037890f0a461144207806f121e00e40938b46809b014c4ab81dd009a243c2918213041e0d8c08d8cf50bb61aec05088fd06821cac5b083fd0d62377445d4053803e219c39a805300de001404440538e8e00e44878bfd0a46114458e4039803e219c0c58053078a0efc46988e906ea017c49680b711fa03d44ab803908ee11fc109810501761d14382894b0d061d9412689f90bb617fc3fb8938820b255c234895907ea05d4252403981ea255c05b88fd00a60f14469801f10ce017c49680d9077e23a41fa803912b209ec1c48173094900e605b88fd00a60f14469801f07ea22ec07a8957077e1db4268805301ea255c05b88fd078a234c00f886700be24b41df88e906ea27ac22980bb007201a41fa88ba817716742e585d10b86140c34d87050592252a01cc7450e0a06ac0d780bb020a062401c81a081eb02dc47e8053078a321205bc053078a234c00f886700be24b406c8469016e103c0bc88bb042605f437c8aba816f014c4ab80f5046202da07ac053078a234c00f886700be24b406c83bf11d20dd41c6846908f22d0c0ae874101ea04ea0aec05308f22d0c23f83c511a6007c433805f125a03641df88e906ea0e3423480b9027722ec12684a48173098407a8471173e003c01480b8816f255c02983c511a6007c433805f125a03641df88e906ea0e3405b8487041e1c141e7829b129502de4ab80d906ea0e34011818b083e11244e48407073e2564042810f044204ec5ea80b70ea6057419987451a7a16740f240b781b21be439685571822007405b415d84421d543a985db066607f455b89f9049e1b0209dc33f0d91017e02f8053078a234c23483d700a21c1c4ab813b04620aac0aac46907ae014407a8831066d04ee2348233055503d61308233001d017e2a48e4711fa014c1e2805e81d7243c05fc06f000a033a029c90f00de234c026c01f10ce00d6002811a803f007c1e483cb02d5007e01a80f311a603d4496806f121e082c00588e906ea01340bc8957018202fc4ac801f12720e3411a80eb083e273413f813b05aa014c0ae89c90c1a23f209dc06f121e2bec4d58447027903ae01a80f311a601bc487820b16fa120445d83f5046223f2026c03501e6234c037890f041603d4496804d00e705e44ab404d806a03cc469806f121e002c10580f5125a30242e580bf00ee2c6c3828745038e26ac4a586b1059a093428c891e806b04ec487820b01d6255c01a8c090b962c6c24281a903a22bea01ac0eb12ae04ec48780bf12b2002c474842b0416007c49c803505fe01342408afb06d60d8c09289bf00e605ec09ec3f511f9013600588e9083e088c1fa8053154d00d609d890f001623a438b804d01d610ac4ab80bf12b2007c49c841d123e15ec4968375041604dc0c588bb16fa107c1118407139a096401a8053139223f4398827b17ce0e2419989af07be08943518bb505ce1f6c3ee880505b613ea075c13b121e002c474820b009a1cd409e88d3030a22ec4d58b7d1636107c11181b702aa014c49689eb0ee603aa0c2c33d027b04ec487820b009a1dbc18e88bb196225a40cf818d1636061430f8adf0279061639a8773089204f61fe88fc809b)))) (q (q (q (ReplayFast.packedGroup 6 0x23a41dc88bb0e1a252c00388a10e261a040108b6b0d6e1acc6d9863102c2123c0a1881d0fc2009c1428661006b0af4171835c804f24b4002890f002a23a41dc8161091e0e4c386894b000e228418d8971003a36c2010c00711421a044968005121e005447483b90e1a252c6d98235047605841c9831b002e191c68f801d925a00144878137000e22842ce85b5110a30c410982610219005e12e8556802b24b400388a10e2e0054340801718f20b94249825a802f001c45080170e2e0a2c3408ae30116007452f8dd3073a0dfc3318111021e12cc15a8803065a00843bf401d800e228400b871705161a040458335003a0444087802103e231e2010c005047a30cc0488b12803b0a2c57183a306fe007467781fb0efd005e38b828b0d022b8c045801700420afc26682e3006e0ba46a083a318ae0072010c28b15c6090c11b877f100600846e9839d0cc604442594021846e0a2c57182430efe0cd400e83a3021e2adc1aa842c803b0cd43f98803000a1bfc1be866309661fdc3a781c3087d005e145804109921aac1288b91048635041aa834d0f0601ac3c44015925a00144878007114204dc00a8885003a009c10980210b3a043401488bb002e247c3868031800e22844a58aef0c9d005e2d985a5000e22844ac87250e2e130400b870d12962d8c4bc86a50dfe1b9c016c43b0cf900a61c184708043009c00388a1003a25644968005121e00544428717072a04dc5ae8021123e005c17a89390afa1c3457788bb0c1615f4109839501da162c2b6898f0256176c0d48aa915ba186420f86948043001c45080211259009e00e892d004e00a448f402792b21c5c2d487250c4600b42aa8701004d00b609b8087127216a46d88725000e228438b862301ae00b4084813919ea176c2df402d9b4225d417b839c8053001c4508029125900764968005002a221438b800711421d1c00e891f1c720104021802d127204443fb8ad7028a035c0dc80311b4225d412a82c1073a0cac5a840318fee176c002890f0fea00c45cb402d925a001c4508015110a007448f8041008638e4002890f005a084c3fa85fb006a125412984d30b3a0b72021c0c715a500d6002890f0fea17ec01880071142010438b8035010a27ac348403598c6107c035848712ea08ba018c37d136623f2016c007114224b400a8885003a247c014c5a900430b9463c401d800a243c38b80071142130417a80171272007400f8021021e009e38685a91b621c5c00388a1000a252c5b18db303b609942328aef0c8e02544ba831918c500862d48db1000e22841d1827f00860a0c346894b1b6636840ed821d12e209d44ba401f8fea0a6200ec90f072a001c45086ff06fa23f407b8449137236bc1a98b4302f60ac4346812f12962d8c281897911760984554800f04de29aa00bc11104e22bc41bf8381096a00844018ad7006e1dfa00ac92d0b6a034c2478db10ab20ffc209870d00171c5c00388a112962d8c24d8228800f007c4428031000e002c433801512ae005c00e890f0c9a23a438b8027125a034c2da841111a6347c1e281df1a5e07242478ab90e1a0a5c4a58959043a19f2013c01512ae007c0a6401d801602fc4334017803e221400a89570016219c20888d30b6207a4157870d0e1e252c49680d306b6369a00ac00b10ce001c018801f110a0abc013890f0c9a23a400b81e90e12234c06889d1028e0054383892d0b56011a00bc709003e00c4013890f1812007449c800b10ce001c32688e90e0e24b444280d311a6005c4e88141081a08d408488bb13561c140ac894b0b761d1435889f9036617dc2df891e802f077400588670062001c013890f0c9a23a4383892d003e22140698c0911a60dd40c8840d0ab222ec4d5870509a2252c20f89c90926005c48f401d8016219c0188007004e243c32688e90e0e24b400f888501a6044429e8c050281005e0058867000e15ac02b8537015a00b425c804c8017002c469870912ae007c44280170816243a00bc00b11a61c244ab83c9003e2214014870f125a16d400b829716ba256200bc0310016234c00e8709002e1dca00ec3c90566128c37140178062002c469870912ae11a41eb801f110a03dc01a849c8017007c4428e8700de243c00588e9000e00c400f88850e0e01dc4968c090692037c49c89a7091a1c1426782931295001e00b8957188a005c4ab801f110a1c1c496840d00de005c4ab800710ce00c4487807700a6302404d88e9003e221406f85ab13a2269c2aa801d00b2247c54584a480b308d403789ab1176001c433890f0796130402c81c505aa252c13f823f1959014e037890f002e255c0038867006201dc604801f110a19dc33f81ed123e24b406f85ab1562103411a89ab07c1005e029801680b71fd44ac40538e6a001c43380310792014c45d82630e1a1a5c01a83930d8e03a4072800e80a7007c2098884806b00c41e482630d2e0e4c074800f05de03940f583eb06ce060a014c0310d6211a43868aef117626ac07d864503d6003a003c01f110a001c4ab8197005200d448740298062016c4a5800712ae04dc00f8885078a01cc1c980290e1e0304474892d0b6a2a5c49c85550ab21c0424d805307ca0f9c5b982ad131e089c081855d19b901ce00f888504c61272014c4430726054c387810313ce35b413e8029033634e202dc70d000e) (ReplayFast.packedGroup 6 0x5fe0b0800904f206220bec03302b905ee4f780b50ab505e620980b482eb15c4099c1d7026505ce09c800e82d307bc098855101ea12ea0abc6290152055c0414161834e22120aec1ab110905660d4888482af080444241558b9622120a9c1ff110900ce01988848043008444240ff81fe22120a8c20f1109053e104888481cf039c44240ef81de2212008c011110905362e68884828f17444424145830222120a1c17b110904ee0cc8884827305fc44241338e8e1812098c76112b104be3b28958825b17f44ac412b8dca2562094c45d12b1049e2298958824311444ac411f8596256208ec75f12b1046e22c8958810f0924043410f8c460bea04bc71d012d03ce079862e821b10e41f84105800e0dca07cc58501f1040e4da82468203001c2ea40fd81ca241203cc3b900f205441d840fb97aa0e3454381a5101d03de0dd89ae805300a435740f58bf62562079cc2108b503c60d7888481db104404740e98b862212072c46901c700040b540dd8b82221206bc4330c19003600681330b3d034620688d2819f091422b40c79182348447040bf8926126424d8842817b0004469806f11a6255c0d1892c8047008c61e40bb8202221205ccb0902d1002e0058502816f08e414189d118de115205ac5c5110902be25481d2815b084c44240a787ee23f2050c73b156102463998848811b1d1c3b9402b87820be4101844b0056120a044c3470409021e1c68d011c4e1cf2040c52f02da10d4255407f8046188c03f82590bbe0b4419a82fb008a01ec3bf83e3108a0a7c14786de80ff203c5b780230c46207417d83d512d61e7203bc2590bbe199a039c68703e20a2c35e4071800e2282036c549000101ae22f88ba80d3111445d406789a222ea02cc1e71175015e17f897680ab0bfc4f640538d8622ea027c6cb1175011e57288ba80872dfc45d4041862222ea01bc2ff15cd00d65a088ba806701a445d403180ce22ea017c315117500b618688ba80570d8445d402985e622ea013c2ff0da5008603688ba803f0bbc45d401d85fe0dba00bc97b1175005618f88ba802301c445d400b8d9a22ea004c323117500161b488ba800324b400287090002255c4338009121e02d44ac870d000e22844a58b63081222ec1f988fd00160054205888504c207d4008800f0d6209bc036801d19c50046106826103ea00a400785bd0b92055a005c59d0b6a221410680288013219c0008957000e22841e3870d12962d8c00488e900162bbc231841307fa00842cd888511fa16741db809d0d9d002e4cf83c7117619145bf8bd311fa0ffc44280f3063a0c5c32f86cf023e187c015400990ce1c3400489590e4a252c1928711000e22845b183c700162bbc35988bb0c8a004400b8c8909b2092c58880dd00261bfc3188553110a0b0c373834b083e063200bc0071142119400b80af0182197c1c940118d66219c00388a10936124c320891f042e00443c389710f660dfc14187030a7a0462008c9b5117619144cf83c70b4a14fc2f9870301820df41c982b902d223f432f8055023a079c041400b800e2284392871118722d742da85a5110a0c7411a865116d6192c28c8b5f093618cc373814f0059002600388a116c6252c4cf83c70fea0024046808111d222ec38b803115de0914231891f1872194400f89b5091a126c49c807f005e04c44f582cb14f500264cf8c5e8003255c004890f0e1a252c43383c7000e22845b180110926247c24d85a903b608740108aef117619140058a9717aa155449c880f0de615043c180011c49002e43385a9078e252c00388a116c6008457788bb0c8a0044249891f070e03041c9865f004e000400589388003001c45080010be21604090830911d1002e39c854f129619044338493123e009c38180af15de16a401988e901c60df40058c0512bd00ce170842712b1009e38987150be224e2010cde70c390046008828d1b4d00462d48b311b4d00264ab85a910ce001c45080b512b2002400a870d1296102445d840b07e6221447e826103ea003c008826f00da0b7c00ec48d092600cc027891e802b03cc15d4009800e1f3445040058686001c450892d000a243c00a88e90772008401388bb0e1a2d8c4a58db30012221406985b50b2e005c1728939123e0074639801f0212314a00ec4990b2e24e42da8005121e001c450895907fe2d7410e88fd0c8e110c6ba81f718ea0a943624009800e22844968005121e00544748021004e22ec3868b63129636cc39a8671001225643b98725064a00d40608c31003a123c10f8350806b243c10987250e2222ec338800711420ee43868b6307260c5c11a825f034e06bc183861f0c3202f409683b3076224e413f841f0602133415e8753065a2c4a004c3b9089e31cc62582a3054a0c1c61885230012276c05e81bd0901009e002890f0772001c450841307fa1c3444288fd12962d8c2218d75048a09fc15280f10579008600388a10042118c63c4021800e228449687130d0200544748005121e0ee439a88bb0e1a252c3188db300422dac35986b7004e097c137800f015e00d439485a50a7e17cc38180c101a622143388129155200dc47e83db0b26176c020844f0896256415485e9152a24e2020c3b900f21204339834504261da43b94037888610f201ac7130d0220744b887e1050a19842668034804f24b4002890f002a)) (q (ReplayFast.packedGroup 6 0xac02a894a80b700340038219024e0594514803302fd0156496805511a500360ab88d306ae00344a5824d00ce002a006c00717f6252c383800d00e20076433805712590036003811700b61c1c496894b000e01745fd8071032203041fa88fd043204d40068487003a06a4281809d028e03c202ec94b00d61c244a5806f00e2234c0038bfb1296017402b8e4680bb219c4a5805d00d701ac038405d8e12252c02e806f80e209141ab86bf11a9017603888d300ba002c4a5824500cf0124723405d855e001c5fd894b022e0174033406b88c6255a033c8e900ce04147234067849a2dac35c830511462974475405b822e0f2c5fd848503320602011c9ef004500960628db6800f001c012405781b20642012c16b0049015608288e8809b046c0d3402983de00a2024c0df0ce9008e0118142804b03ac0124031871e185c10e818719c500964ab80250e1e038a012c90f01c60094018805508160f644f7811b004600b41f38011006f05142814025879a0f64012803180de2152012c40b0812008c4f78409062604a40c6803302c204e402488328047053c0c6400d823e275a005c00b009a059c01187090019008e02d805713ad00360b3805b009a08640b2821b0016122c055809d001a059c0688004801b055407880af02b9002e003816700460f041dc804d02ce016c11680a3006200940c1812d001603440aa80ad034a121c35485f5004e0034292803701e205741f28aa08017059c02d804d045a00c4051818300f2022436287450256002a011c04d02ce016c011802500d6019a044c05b025a186c058406b8046059c02d812f11d2059c011805b13ae18ec0968167078e008c026899f00f2016c4a58707090e0cec00e80ab013a022403581350b76041c3a2892d0d62247c206864f111902260aa80f102be03ca03cc16700b606aa011c04d0046019e38483d0804701340b3821900ce008c2bf808b0111008e0338167078e086401188d907ea2302011c16702ca016c03c81030976013434c8067078e1c1c23b8219083e252c03584f30dae07bc04f802311f9027e0aa81a503a6144c013407980ce059c026805b02ca086407a811d00f2022e0aa83fb11f901e6383894b020e0524035888f11be033c46e406b925a0414622406782ce0f1c026805b08ea11dc09081650432107c03388fd00f2040c34c808b015215fc0c280890c5a027c3a1856d00d612f42ba8168815304c436b802281170fdc46040238976008c1be839f07ee09fc446808b0a3d01e6383841f0bb603d431d811d00f2237c4fc8d13018d01e6383892d11fa0df40118079073e332c1fb827f095e223452f855080f323f41fb88ca80cf0554073404d800e013202bc4850906081c525404d92ae01c4033805702ce01e4026805b0305013602b806700f2252c0b3804d0bb603d434389390e2a103c4bc88d30dfa0ee4620407982ce252c02d804d025e252c2ed80f5164e1a1c47489390222159437e8978809b016c20f822d02ca013412286870d722d7c474840f1556234c49c80010aee05e4054404d845a03d420f82450d0e1ae45af804d11d1019e038805702ce016c0a5818302ce016c02b814b00f2234c0b380570296016c116812d1452019a0a5c16700b6052c097805b025a28a403388d302af1c3c00040678822019a0a5c94b02ce23a40b280850432107c34384690e2e23f41be86a7189e2c4c62e8c6281730004469405790ce059c02b80b911d1019e056848680af255c033805702961034032414b80020cf202bc06710ce059c1ca805b00ae0cf2033c06712ad04d60f789d680cf059c033886700b6267c1e381b280cf065c03341078a6e19aa033c39500ce00040b3839500ce02b402d8107090e234c05e808e820f02b41ca805b0432049c0b281211452122c1e880bd01cf00cc078817d01ce057c17e81568173016c4cf805d878208b42424057815a058c1e3839302de02e4242805709e2017409a406782ce02b4387805b020e0f4403381af0915041e05a8167015a016c2c189ef029605ec317815909c6041a0cdc3c103350636094818c836b311446a419184921a1c2d386b11be1022661180f5030a18a4044812e831b063404140a181b21a0c0508b5e82d71c240b5416780be15240714143825206340c880f0820f18a40b380f5170900b608d8034803f045c2408a2902860fa400f802d020e05820d9c48b090a06be0938a28835b03040ac417382b205cc078414b816a160c4f7814a835704bc243812d145100be0a2817d02ba272401783e8835308640d3c14507cd06960aa8744814718ec0c1405d8146017205cc99f136a02e415c410d821a2c4a0d0c7250b42177c03d4011829a0044078419f850625c20cec4d70b2901e6116807883370be40a981511452099a0ccc36b02c904a60948198831b27fc0c6419982860f9a0c8c033010501ee31182d280c3188c2b8856f0bb61d446d1804500f6073442284c1097a0182018c22d13ad009607a812e801300c42908517004a00220c6c11307c9013e09c83e6804300cc01089c9009e003c09c8594831703c40ac831302e700840b941898c0203c20a5c14b02f5061e2838b2c827f04fc38780e48297052c078418581ea04c20b7c0ad091505960938121010504d60b781650afe04d20c1c22d025d04ce2bc81330c4106061e581170915) (ReplayFast.packedGroup 6 0x1cd43e9400980120042003c07110ce009c4a5868700460014388800d08d2000408b8017125e23ac49d870f13de15ec00388d501ae24840c4859d003e19b404b84af08360a1c6dd879f0fd5005e01388e9005200ac23489ef0046001439281170e2200dc01c859d0b5a056438781711186321c13d86a3002d00e64a58023000a1c445ae821d00661adc00b403793de045c006846907ae00cc2ce818a8067001439280230e2200344a58b5d043a105435b87eb0fce00cc3c3402b92960014011868700520fe41ba89ef0e4a045c234802b098200dc47a857b0a1e021c0c4801f087610e435986b70e7612bc1398dbb175100de006811713de062c08b80050e4a252c2ce8b5d043a1adc01180050e22003449c808d0af6143c030841f024a02c2015c94b000a1c44011868707f20dd43928037010e1acc35b873b00f6176c01588f10c4223d2015c9ef022e0034015818a806f16142bd891680570034002872500461c444a584690b3a2d7404b821d0d6e0684136877d0f8a205c01b8085004900a6000892c804f008c002800311d100062a480e30a9201c401c80270a92000403880e5005201b401f80050e621c444a580230a9201c434380e50172040414e837700560e340258b110246154c04880be807f0034433806911f9009e2a48071004e00e601f80b8804f1524000807101ca23a40138029805202e2013c02300e20014001871100721cc4627827b086628cc0ad825901ee009c3518c8680731524038894b00722ad405c40398a9202e4002802300061c444a58549000201c434380e5001a0a74066841b0fd21ec401c8782807f252c024802280730a0c1bf811880570dec066838c800300ac00040378a6230da000c0230b52152405c8001020225ac43340338bbe043a018c10d0d5900ae038854901ca243c2a480310056104405c402b826e1524072800d022e066c03c802a806300140118735011900b60118005031e34442ef8b3d179100ae01180050e22252c39285a90c462d7435b86b30a92039400688e9005610540ad80168057008c2d480050a9203943f587ed0f0e1f0c2ef83ef008a07e2012c0590339008e01180251259009e006800514b209ec1a78c86804b009c01280ad00460394006802b0e6a02f405c80ed008100ae4ab802d004a02b40068071129630243848c4502aa0a04080802b0d6227e428c891f136a18a455a8599035900b64a5807110ce255c6048057188900a64a582490d0e00346d980670d050096011892d004a065c014894b10ce034c038802d036a0924558402d8052219c038894b0d0e034c013859d036a37c435880388053008c0008197005100ae01588e8805301c40da894b004e267c00680df014e2ad402188e8804f008c07140258002008e0b3870f11a600346ed83f9082202d405688fd086e05cc07f80ef01310046008803702b1007e58381750ad90076041811307d100360ab800c802f10cc627827b04b22032006c8d3081a234c207894b027e01c4006890f002e255c60481a5003a0fd40284017827e01c4006890f12ae055460481a51c8e1ac4604894b049a146448f866b020e14cc01381e1027900364a58687049a1a9400b895710ce391c06c807d0019006e3888375016e0cbc10a401792960fd4343813f049a059c08b895711fa005c47483c1088635d45f08480802f04dc4a58687000a1c44352824d0006274472389390182032c14e80cd1622012c00b891e800f04cc0038620802f048c2a985810932067c336400d81b203ea005c687054e07a44c085b107fe326c5408ba70282110401886b70a6220643cb87b700c606540598176801303740a68502800f03742cc8158800b055c469800508220152002c055001a001c00483f911fa0014045400980aa00244a5800d0016001a009c13b07d1003e06a8024801704dc03882af04921a1c1e883f90142002c04488fc801723f4496831304fa013401681390a06002c0074005800a063447e400b81fe0042004c055001a001c00488d30822219c1fc88fd0432007a004c07100aa0abc006800708d2002c42a83d1082208b41fc8859062609f40c68047027200140198151001e0104004885f022a03c2005c055032e234c4a5805500e2001c1e0824907f2045c0068469039623a41c680c10032002c23e88fd008224b400880510052008c06e85028017252c038800b00aa1a1c00383c1001a23a412481cb071a0fe408b804f002619441af801b0b3a16a403780931641004e4a5805500e20924343838d01820fe40068007055e11a43588017090e0d2c5148093057a01d40d8891f03460a1c009803f16a201ba00bc00d000e08640b2812108ea016c0198501002d013e08b873511fa08640978487009e28a4049809903ae03e405e401984921a1c32a8018811708640448480808f0f9c1f28145008d02260a8818c80f301040d1808e80ab0d0c02a406f939a183c20340559bb60152024c249009101ae68e8df1071a326c65d86ff06f209da02ac05511a6252c038800b04920124496405580aa255a033c37716de070202ac05500e224b44a5800717f6234c02b886680ab001c02a8117129601c434382af17f60034005892d0202234c0c880c101c203340258b110aa61264033874301d2051c281805b0269019e13487450b1a1ac402ecc950c9501560038bfb001a))) (q (q (ReplayFast.packedGroup 4 0x8ec040802c800f001c000805e800f0004496870712ae00a40028725000e008c388894b00220e5423480710d0e01941248d1d07f2003c39e821d0c46025400986b700ee265462e83290d79003e4a58687004609242d0873b001e37c2008c02912ae004403840139296001401183f90e4a00345ae821d0d6e01fa008c8e90022001438880071296008c34384690006004c0ad828b09ca01cc35e8ae302da1b64019823b0b4216b44b84013800e00440068015002602ec16c83131185005600287111296008c0f18687001a10cc13d8a5914660e2462782590506042c1b683310d6618cc3c0824b0c95004e47e846900220034009859d0071004e234801300a20022009c02101e1004600280071296008c34382491a3a23a4197801b012a16842d6873b00b900260a9815114522724041811300260052003c017000e0004008800910bd0046006801f000f001c4a5802500021c1c46f801111920064038402590ce01c4003802912960094475870f00322352012c007004a23a401d870f006e230a012c94b003223a2003c0011c8e001c013802b001321a400680090176029408a4009801a1c3c42a83f910b2110c01a800902a20092015c00d003f008c00f8004804f001c00680010046001442f801f811a066a003c007002f1c1c01440118002) (ReplayFast.packedGroup 3 0x609f8029121e000c0008007001a019403480a6800723a4003806500e2252c1248411014e000409b801913a2036c064800f0e0e001401180031276002c490400f800e064c00287110046252c343800d1a22025c29780308017008c00285790266188408485991402101a000c94b000e0004011800b002203f442f8d2d03d2104449783f711e6003c46f809b112e3784009400f801e252a008c00b0e0e0042009c24900d500467438006801f2ad4038400b800224b43838001007a001c01185b1000a252c0388b5d0d661adc433894b0046001400387110d0e16c43928001001a07a40058c9b0c2e168c31180c312e2)) (q (ReplayFast.packedGroup 1 0x255c469800308220fe42078469034623f404980410012001c0004003800624b2003c145005e05440a989c9003900060298000800b1c1400040038e16) (ReplayFast.packedGroup 0 0xb38157000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2337980 : (runProg 6 (evenMask 217) (s2337980,get4 s2337980 0) p2337980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h94 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2337980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,Z788,(R u30 Z1511 30),Z2421⟩,⟨⟨(R u71 Z330 71),Z3974,(R u71 Z330 71),(R u71 Z330 71)⟩,Z918,(R Z1653 u94 94),(R u60 Z2656 60)⟩,⟨⟨Z485,Z4064,Z485,Z485⟩,(R u30 Z1087 30),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨Z635,(R u57 Z1251 57),Z2258,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3742,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z814 1),Z1554,Z2478⟩,⟨⟨(R u71 Z365 71),(R (R Z3995 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,Z954,Z1750,(R u37 Z2714 37)⟩,⟨⟨Z523,Z4112,Z523,Z523⟩,(R Z1127 u94 94),(R u101 Z1939 101),(R u57 Z3014 57)⟩,⟨Z687,(R (R Z1364 u28 28) u155 155),Z2332,Z3388⟩⟩,⟨⟨⟨Z161,Z3822,Z161,Z161⟩,Z875,Z1578,Z2547⟩,⟨⟨Z440,Z4017,Z440,Z440⟩,(R (R Z995 u28 28) u148 148),Z1818,Z2784⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4148,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u71 Z1171 71),(R u57 Z2074 57),Z3198⟩,⟨(R u7 Z723 7),Z1426,Z2362,Z3471⟩⟩,⟨⟨⟨Z264,Z3952,Z264,Z264⟩,Z897,Z1598,(R Z2616 u179 179)⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1023,Z1854,(R (R Z2831 u39 39) u56 56)⟩,⟨Z591,Z1210,Z2188,(R (R Z3258 u123 123) u125 125)⟩,⟨Z764,Z1487,Z2386,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,Z795,(R u30 Z1515 30),Z2435⟩,⟨⟨(R u7 Z338 7),Z3979,(R u7 Z338 7),(R u7 Z338 7)⟩,Z924,Z1657,Z2663⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,(R Z1099 u150 150),(R u37 Z1907 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R Z651 u69 69),(R u30 Z1293 30),(R Z2270 u124 124),Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z828 1),Z1560,Z2484⟩,⟨⟨(R u71 Z369 71),Z4000,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z966 u67 67),(R Z1759 u97 97),(R u101 Z2729 101)⟩,⟨⟨Z531,Z4134,Z531,Z531⟩,(R u7 Z1135 7),Z2011,(R u57 Z3111 57)⟩,⟨(R Z701 u94 94),Z1373,Z2341,Z3415⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,Z879,Z1583,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z446,Z4025,Z446,Z446⟩,Z999,Z1831,Z2797⟩,⟨⟨Z573,Z4153,Z573,Z573⟩,Z1177,Z2117,Z3225⟩,⟨(R u71 Z736 71),Z1434,Z2370,Z3491⟩⟩,⟨⟨⟨Z287,Z3958,Z287,Z287⟩,Z904,Z1606,Z2630⟩,⟨⟨Z469,(R (R Z4046 u56 56) u120 120),Z469,Z469⟩,(R Z1047 u5 5),Z1861,(R (R Z2853 u103 103) u120 120)⟩,⟨Z595,Z1222,(R (R Z2195 u44 44) u171 171),(R (R Z3263 u123 123) u125 125)⟩,⟨Z771,(R (R Z1497 u94 94) u125 125),Z2394,Z3601⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,Z799,(R u30 Z1519 30),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z342 7),Z3983,(R u7 Z342 7),(R u7 Z342 7)⟩,Z935,Z1724,Z2683⟩,⟨⟨Z503,Z4077,Z503,Z503⟩,Z1108,(R u37 Z1912 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u30 Z668 30),(R u122 Z1334 122),(R u37 Z2291 37),Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z849 65),Z1565,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z389 1),Z4008,(R u1 Z389 1),(R u1 Z389 1)⟩,Z971,Z1773,Z2753⟩,⟨⟨(R Z540 u67 67),Z4139,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u7 Z1145 7),(R (R Z2034 u39 39) u56 56),(R u57 Z3118 57)⟩,⟨Z705,(R (R Z1390 u89 89) u123 123),Z2345,Z3425⟩⟩,⟨⟨⟨Z183,Z3940,Z183,Z183⟩,Z884,Z1588,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z452,Z4029,Z452,Z452⟩,Z1008,(R (R Z1843 u44 44) u164 164),(R Z2801 u120 120)⟩,⟨⟨Z577,(R (R Z4158 u56 56) u120 120),Z577,Z577⟩,Z1187,Z2135,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z745 71),(R Z1444 u124 124),Z2375,Z3501⟩⟩,⟨⟨⟨Z293,Z3962,Z293,Z293⟩,Z909,(R u30 Z1620 30),(R Z2643 u113 113)⟩,⟨⟨Z477,Z4053,Z477,Z477⟩,Z1056,Z1867,(R u57 Z2920 57)⟩,⟨Z599,(R Z1233 u120 120),(R (R Z2220 u105 105) u123 123),Z3306⟩,⟨Z775,(R u30 Z1503 30),(R Z2404 u39 39),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,Z803,(R u30 Z1523 30),Z2464⟩,⟨⟨(R u71 Z361 71),Z3991,(R u71 Z361 71),(R u71 Z361 71)⟩,Z945,Z1729,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R Z515 u3 3),Z4107,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1121,(R u101 Z1934 101),(R u57 Z3010 57)⟩,⟨Z680,Z1355,(R u101 Z2317 101),Z3382⟩⟩,⟨⟨⟨Z156,Z3813,Z156,Z156⟩,Z866,Z1571,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z415 65),Z4012,(R u65 Z415 65),(R u65 Z415 65)⟩,Z982,Z1799,Z2771⟩,⟨⟨Z547,(R (R Z4143 u56 56) u120 120),Z547,Z547⟩,(R u71 Z1163 71),(R (R Z2058 u103 103) u120 120),(R u30 Z3167 30)⟩,⟨(R u7 Z714 7),Z1421,Z2354,Z3445⟩⟩,⟨⟨⟨Z187,Z3944,Z187,Z187⟩,Z891,Z1592,Z2606⟩,⟨⟨Z456,Z4034,Z456,Z456⟩,Z1019,Z1848,Z2817⟩,⟨⟨Z583,(R (R Z4164 u56 56) u120 120),Z583,Z583⟩,Z1199,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z751 71),(R u30 Z1452 30),Z2381,Z3519⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3968,(R u7 Z314 7),(R u7 Z314 7)⟩,Z914,Z1639,(R u60 Z2649 60)⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,(R Z1072 u69 69),(R u37 Z1885 37),(R u57 Z2924 57)⟩,⟨Z626,(R u57 Z1244 57),Z2251,(R (R Z3316 u120 120) u124 124)⟩,⟨Z779,(R u30 Z1507 30),Z2411,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,Z790,(R u30 Z1512 30),(R Z2430 u103 103)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3975,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z919,(R Z1654 u94 94),Z2657⟩,⟨⟨Z488,Z4067,Z488,Z488⟩,(R u30 Z1090 30),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z641,(R u57 Z1253 57),Z2262,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3743,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z821 1),Z1557,Z2480⟩,⟨⟨(R u71 Z366 71),Z3997,(R u71 Z366 71),(R u71 Z366 71)⟩,Z958,Z1751,(R u37 Z2716 37)⟩,⟨⟨Z525,Z4113,Z525,Z525⟩,(R Z1128 u94 94),(R u101 Z1940 101),(R u57 Z3015 57)⟩,⟨Z691,(R (R Z1365 u28 28) u155 155),Z2333,Z3390⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3823,(R Z162 u3 3),(R Z162 u3 3)⟩,Z876,Z1580,Z2551⟩,⟨⟨Z441,Z4018,Z441,Z441⟩,(R (R Z996 u28 28) u148 148),Z1819,Z2786⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z4149 u56 56) u120 120),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u71 Z1172 71),(R u57 Z2076 57),(R u122 Z3201 122)⟩,⟨(R u7 Z725 7),Z1428,Z2365,Z3473⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,Z901,Z1603,(R Z2618 u179 179)⟩,⟨⟨Z461,Z4043,Z461,Z461⟩,Z1034,Z1857,Z2843⟩,⟨Z592,Z1213,(R (R Z2191 u44 44) u171 171),(R (R Z3259 u123 123) u125 125)⟩,⟨Z765,(R (R Z1494 u89 89) u94 94),Z2388,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,Z796,(R u30 Z1516 30),Z2437⟩,⟨⟨(R u7 Z339 7),Z3980,(R u7 Z339 7),(R u7 Z339 7)⟩,Z926,(R Z1658 u94 94),(R u60 Z2667 60)⟩,⟨⟨Z496,Z4073,Z496,Z496⟩,Z1103,(R u37 Z1908 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z652,(R u30 Z1305 30),(R Z2275 u124 124),Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z833 u145 145),Z1562,Z2485⟩,⟨⟨(R u71 Z370 71),Z4001,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z968 u67 67),(R Z1761 u97 97),(R u101 Z2736 101)⟩,⟨⟨Z532,Z4135,Z532,Z532⟩,(R u7 Z1137 7),Z2022,(R u57 Z3112 57)⟩,⟨(R Z702 u94 94),Z1384,Z2342,Z3417⟩⟩,⟨⟨⟨Z179,Z3866,Z179,Z179⟩,Z880,Z1584,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z447,Z4026,Z447,Z447⟩,Z1001,(R (R Z1839 u44 44) u164 164),Z2798⟩,⟨⟨Z574,(R (R Z4154 u56 56) u120 120),Z574,Z574⟩,Z1182,Z2122,Z3226⟩,⟨(R u71 Z739 71),Z1437,Z2371,Z3495⟩⟩,⟨⟨⟨Z288,Z3959,Z288,Z288⟩,Z905,(R u30 Z1608 30),Z2639⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,Z1051,Z1863,(R (R Z2855 u103 103) u120 120)⟩,⟨Z596,Z1225,Z2201,Z3293⟩,⟨Z772,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2395,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3668,(R u1 Z37 1),(R u1 Z37 1)⟩,Z800,(R u30 Z1520 30),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z343 7),Z3984,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z940 u3 3),Z1726,Z2689⟩,⟨⟨Z509,Z4078,Z509,Z509⟩,Z1109,(R u37 Z1913 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u30 Z671 30),(R (R Z1335 u89 89) u94 94),(R Z2299 u173 173),Z3353⟩⟩,⟨⟨⟨Z87,Z3767,Z87,Z87⟩,(R (R Z859 u89 89) u113 113),Z1566,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z398 1),Z4009,(R u1 Z398 1),(R u1 Z398 1)⟩,Z976,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2758⟩,⟨⟨(R Z541 u67 67),Z4140,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u7 Z1148 7),Z2048,(R u57 Z3123 57)⟩,⟨(R u7 Z707 7),(R (R Z1391 u89 89) u123 123),Z2346,Z3427⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,Z885,Z1589,(R Z2590 u113 113)⟩,⟨⟨Z453,(R (R Z4030 u56 56) u120 120),Z453,Z453⟩,Z1009,(R (R Z1844 u44 44) u164 164),(R Z2802 u120 120)⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,Z1193,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z746 71),(R Z1445 u124 124),Z2376,Z3503⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,Z910,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,Z1058,Z1868,(R u57 Z2921 57)⟩,⟨(R Z621 u5 5),(R Z1234 u120 120),(R Z2221 u123 123),(R (R Z3311 u120 120) u124 124)⟩,⟨Z776,(R u30 Z1504 30),(R Z2406 u39 39),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,(R u30 Z1524 30),Z2465⟩,⟨⟨(R u71 Z362 71),Z3992,(R u71 Z362 71),(R u71 Z362 71)⟩,Z947,Z1732,Z2700⟩,⟨⟨(R Z519 u3 3),Z4108,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1123 u94 94),(R u101 Z1936 101),(R u57 Z3011 57)⟩,⟨Z682,Z1358,(R (R Z2325 u105 105) u125 125),Z3384⟩⟩,⟨⟨⟨Z157,Z3816,Z157,Z157⟩,Z868,Z1572,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4013 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z991 u28 28) u148 148),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2772⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,(R u71 Z1165 71),(R (R Z2061 u103 103) u120 120),(R u30 Z3178 30)⟩,⟨(R u7 Z716 7),Z1422,Z2358,Z3446⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3945,(R Z189 u67 67),(R Z189 u67 67)⟩,Z892,Z1594,Z2607⟩,⟨⟨Z457,Z4035,Z457,Z457⟩,Z1020,Z1851,Z2821⟩,⟨⟨Z586,Z4167,Z586,Z586⟩,(R Z1205 u56 56),(R Z2165 u105 105),Z3246⟩,⟨Z754,(R u30 Z1453 30),Z2382,Z3521⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3971,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z915,Z1641,Z2650⟩,⟨⟨Z482,Z4060,Z482,Z482⟩,(R Z1074 u69 69),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2925 57)⟩,⟨Z628,(R u57 Z1245 57),Z2253,Z3317⟩,⟨Z782,(R u30 Z1508 30),Z2414,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,Z791,(R u30 Z1513 30),(R Z2432 u103 103)⟩,⟨⟨Z334,(R (R Z3976 u56 56) u120 120),Z334,Z334⟩,Z921,(R Z1655 u94 94),(R u60 Z2661 60)⟩,⟨⟨Z490,Z4070,Z490,Z490⟩,(R u30 Z1091 30),Z1905,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z644,(R u57 Z1254 57),Z2264,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3745,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),Z1558,Z2482⟩,⟨⟨(R u71 Z367 71),Z3998,(R u71 Z367 71),(R u71 Z367 71)⟩,Z961,Z1753,(R u37 Z2719 37)⟩,⟨⟨Z526,Z4132,Z526,Z526⟩,Z1129,(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨Z696,(R (R Z1366 u28 28) u155 155),Z2335,Z3412⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3824,(R Z163 u3 3),(R Z163 u3 3)⟩,Z877,Z1581,Z2557⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,Z997,Z1822,Z2788⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4151,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u71 Z1174 71),(R u57 Z2080 57),(R (R Z3208 u94 94) u125 125)⟩,⟨(R Z728 u143 143),Z1431,Z2368,Z3475⟩⟩,⟨⟨⟨Z284,Z3955,Z284,Z284⟩,Z902,Z1604,(R Z2619 u179 179)⟩,⟨⟨Z462,Z4044,Z462,Z462⟩,Z1041,Z1858,Z2847⟩,⟨Z593,Z1219,(R (R Z2193 u44 44) u171 171),(R (R Z3260 u123 123) u125 125)⟩,⟨Z768,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2389,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,Z797,(R u30 Z1517 30),Z2439⟩,⟨⟨(R u7 Z340 7),Z3981,(R u7 Z340 7),(R u7 Z340 7)⟩,Z928,Z1712,Z2676⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,Z1105,(R u37 Z1910 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u30 Z655 30),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),Z1563,Z2486⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,(R Z969 u67 67),(R Z1763 u97 97),(R u101 Z2742 101)⟩,⟨⟨Z535,(R (R Z4136 u56 56) u120 120),Z535,Z535⟩,(R u7 Z1139 7),Z2026,(R u57 Z3116 57)⟩,⟨(R Z703 u94 94),(R Z1388 u89 89),Z2343,Z3420⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,Z882,Z1585,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z450,Z4027,Z450,Z450⟩,Z1002,(R (R Z1840 u44 44) u164 164),Z2799⟩,⟨⟨Z575,Z4156,Z575,Z575⟩,Z1183,Z2124,Z3227⟩,⟨(R u71 Z740 71),(R Z1442 u124 124),Z2373,Z3498⟩⟩,⟨⟨⟨Z290,Z3960,Z290,Z290⟩,Z906,(R u30 Z1609 30),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z472,Z4049,Z472,Z472⟩,Z1053,Z1865,(R (R Z2857 u103 103) u120 120)⟩,⟨Z597,(R Z1230 u120 120),(R (R Z2217 u105 105) u123 123),Z3294⟩,⟨Z773,(R u30 Z1501 30),Z2398,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3670,(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,(R u30 Z1521 30),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z344 7),Z3987,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z943 u3 3),Z1727,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1112,(R Z1931 u166 166),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z674 u142 142),Z1341,(R u101 Z2304 101),Z3359⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,Z864,Z1568,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z401 1),Z4010,(R u1 Z401 1),(R u1 Z401 1)⟩,Z977,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2760⟩,⟨⟨(R Z545 u67 67),Z4141,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1149 7),Z2052,Z3158⟩,⟨(R u7 Z710 7),(R Z1392 u123 123),Z2348,Z3430⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,Z887,Z1590,Z2594⟩,⟨⟨Z454,Z4032,Z454,Z454⟩,Z1017,Z1846,(R Z2805 u120 120)⟩,⟨⟨Z581,Z4161,Z581,Z581⟩,Z1194,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z748 71),(R Z1446 u124 124),Z2378,Z3505⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3964,(R u7 Z304 7),(R u7 Z304 7)⟩,Z912,Z1637,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z479,Z4057,Z479,Z479⟩,Z1060,Z1870,(R u57 Z2922 57)⟩,⟨(R Z623 u5 5),(R u57 Z1239 57),(R (R Z2222 u105 105) u123 123),(R (R Z3312 u120 120) u124 124)⟩,⟨Z777,(R u30 Z1505 30),(R Z2408 u39 39),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3701,(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,(R u30 Z1525 30),Z2468⟩,⟨⟨(R u71 Z363 71),Z3993,(R u71 Z363 71),(R u71 Z363 71)⟩,Z948,(R Z1734 u33 33),(R u37 Z2703 37)⟩,⟨⟨Z520,Z4109,Z520,Z520⟩,(R Z1124 u94 94),(R u101 Z1937 101),(R u57 Z3012 57)⟩,⟨Z683,(R (R Z1362 u28 28) u155 155),Z2329,Z3385⟩⟩,⟨⟨⟨Z158,Z3820,Z158,Z158⟩,Z871,Z1574,(R Z2511 u33 33)⟩,⟨⟨(R u65 Z424 65),Z4015,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z992 u28 28) u148 148),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2776 u56 56)⟩,⟨⟨Z551,Z4146,Z551,Z551⟩,(R u71 Z1167 71),(R u57 Z2067 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),Z1423,Z2359,Z3449⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3948,(R Z190 u67 67),(R Z190 u67 67)⟩,Z894,Z1595,Z2613⟩,⟨⟨Z458,Z4038,Z458,Z458⟩,Z1021,Z1852,Z2824⟩,⟨Z587,(R Z1206 u56 56),Z2170,Z3247⟩,⟨Z758,(R u30 Z1457 30),Z2383,Z3524⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3972,(R u71 Z320 71),(R u71 Z320 71)⟩,Z916,Z1650,Z2651⟩,⟨⟨Z483,(R (R Z4061 u56 56) u120 120),Z483,Z483⟩,(R Z1075 u69 69),(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨Z629,(R u57 Z1248 57),Z2254,Z3318⟩,⟨Z785,(R u30 Z1509 30),Z2418,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3647,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z794,(R u30 Z1514 30),(R Z2434 u103 103)⟩,⟨⟨(R u7 Z336 7),Z3978,(R u7 Z336 7),(R u7 Z336 7)⟩,Z922,(R Z1656 u94 94),(R u60 Z2662 60)⟩,⟨⟨Z491,Z4071,Z491,Z491⟩,(R u30 Z1094 30),(R u37 Z1906 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R Z647 u69 69),Z1288,Z2267,Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z827 1),Z1559,Z2483⟩,⟨⟨(R u71 Z368 71),Z3999,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z964 u67 67),Z1754,(R Z2722 u181 181)⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,(R u7 Z1132 7),Z1957,(R u57 Z3110 57)⟩,⟨(R Z699 u94 94),Z1372,Z2340,Z3413⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3825,(R Z164 u3 3),(R Z164 u3 3)⟩,Z878,Z1582,Z2560⟩,⟨⟨Z444,Z4022,Z444,Z444⟩,Z998,Z1825,Z2796⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4152,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u71 Z1175 71),(R Z2086 u33 33),Z3211⟩,⟨(R u71 Z733 71),Z1432,Z2369,Z3488⟩⟩,⟨⟨⟨Z285,(R (R Z3956 u56 56) u120 120),Z285,Z285⟩,Z903,Z1605,Z2626⟩,⟨⟨Z467,Z4045,Z467,Z467⟩,(R Z1046 u5 5),Z1859,Z2850⟩,⟨Z594,Z1220,(R (R Z2194 u44 44) u171 171),(R Z3262 u123 123)⟩,⟨Z770,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2392,Z3599⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3665,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z798,(R u30 Z1518 30),Z2444⟩,⟨⟨(R u7 Z341 7),Z3982,(R u7 Z341 7),(R u7 Z341 7)⟩,Z932,Z1723,Z2677⟩,⟨⟨Z499,(R (R Z4075 u56 56) u120 120),Z499,Z499⟩,Z1106,(R u37 Z1911 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u30 Z664 30),(R u122 Z1329 122),(R u37 Z2278 37),Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),Z1564,Z2487⟩,⟨⟨Z387,Z4005,Z387,Z387⟩,Z970,Z1765,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,(R u7 Z1143 7),Z2029,(R u57 Z3117 57)⟩,⟨(R Z704 u94 94),(R (R Z1389 u89 89) u123 123),Z2344,Z3424⟩⟩,⟨⟨⟨Z182,Z3939,Z182,Z182⟩,Z883,Z1586,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z451,Z4028,Z451,Z451⟩,Z1004,(R (R Z1842 u44 44) u164 164),(R Z2800 u120 120)⟩,⟨⟨Z576,Z4157,Z576,Z576⟩,Z1184,Z2126,Z3231⟩,⟨(R u71 Z742 71),(R Z1443 u124 124),Z2374,Z3500⟩⟩,⟨⟨⟨Z291,Z3961,Z291,Z291⟩,Z907,Z1614,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z473,Z4050,Z473,Z473⟩,Z1054,Z1866,(R u57 Z2919 57)⟩,⟨Z598,(R Z1231 u120 120),(R (R Z2219 u105 105) u123 123),Z3300⟩,⟨Z774,(R u30 Z1502 30),Z2401,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,Z802,(R u30 Z1522 30),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z360 u136 136),Z3990,(R Z360 u136 136),(R Z360 u136 136)⟩,Z944,Z1728,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R Z514 u3 3),Z4106,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1114,(R u101 Z1933 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z679,Z1353,(R u101 Z2311 101),Z3373⟩⟩,⟨⟨⟨Z155,Z3810,Z155,Z155⟩,Z865,Z1569,(R u57 Z2499 57)⟩,⟨⟨(R Z410 u137 137),Z4011,(R Z410 u137 137),(R Z410 u137 137)⟩,Z980,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2770⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,(R u71 Z1161 71),Z2055,Z3166⟩,⟨(R u7 Z713 7),(R (R Z1393 u89 89) u123 123),Z2353,Z3443⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,Z889,Z1591,Z2600⟩,⟨⟨Z455,Z4033,Z455,Z455⟩,Z1018,Z1847,Z2806⟩,⟨⟨Z582,(R (R Z4163 u56 56) u120 120),Z582,Z582⟩,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z749 71),Z1447,Z2380,Z3506⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3965,(R u7 Z305 7),(R u7 Z305 7)⟩,Z913,Z1638,Z2647⟩,⟨⟨Z480,Z4058,Z480,Z480⟩,Z1067,(R u37 Z1876 37),(R u57 Z2923 57)⟩,⟨(R Z625 u5 5),(R u57 Z1242 57),Z2250,(R (R Z3315 u120 120) u124 124)⟩,⟨Z778,(R u30 Z1506 30),Z2409,Z3613⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3703,(R Z61 u130 130),(R Z61 u130 130)⟩,Z811,Z1553,Z2473⟩,⟨⟨(R u71 Z364 71),Z3994,(R u71 Z364 71),(R u71 Z364 71)⟩,Z952,(R Z1735 u33 33),(R u37 Z2712 37)⟩,⟨⟨Z522,(R (R Z4110 u56 56) u120 120),Z522,Z522⟩,(R Z1126 u94 94),(R u101 Z1938 101),(R u57 Z3013 57)⟩,⟨Z685,(R (R Z1363 u28 28) u155 155),Z2330,Z3386⟩⟩,⟨⟨⟨Z160,Z3821,Z160,Z160⟩,Z873,Z1577,Z2541⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4016,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z994 u28 28) u148 148),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2777 u56 56)⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R u71 Z1169 71),(R u57 Z2070 57),(R u122 Z3195 122)⟩,⟨(R u7 Z722 7),Z1425,Z2361,Z3469⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3951,(R Z191 u67 67),(R Z191 u67 67)⟩,Z895,Z1597,(R Z2615 u179 179)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,Z1022,Z1853,(R (R Z2829 u39 39) u56 56)⟩,⟨Z588,Z1209,Z2185,Z3257⟩,⟨Z759,(R Z1473 u157 157),Z2385,Z3545⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3973,(R u71 Z321 71),(R u71 Z321 71)⟩,Z917,Z1651,(R u60 Z2655 60)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,Z1076,(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨Z631,(R u57 Z1250 57),Z2256,Z3319⟩,⟨Z787,(R u30 Z1510 30),Z2420,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2337980 ok2337980)
