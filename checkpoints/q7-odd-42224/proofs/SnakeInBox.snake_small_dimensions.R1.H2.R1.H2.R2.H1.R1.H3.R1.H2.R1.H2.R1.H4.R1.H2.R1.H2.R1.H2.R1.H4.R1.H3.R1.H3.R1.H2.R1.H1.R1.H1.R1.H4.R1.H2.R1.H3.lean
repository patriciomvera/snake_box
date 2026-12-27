import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2485729 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9076626847213796245654) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 10537345171) (lf 12953575609) (lf 7449960551) (lf 1695879)) (node (lf 53328528744465) (lf 5704933395) (lf 8121147497) (lf 100067101294636)) (node (lf 10994736881380318601250) (lf 68725987057693) (lf 3211529) (lf 14227767363))) (node (node (lf 1368199) (lf 34638576050203) (lf 8121032807) (lf 3408215)) (node (lf 84023517546408279781031942) (lf 55530505150469) (lf 1007699) (lf 92369177608216)) (node (lf 11476983971) (lf 12618104422856248672326) (lf 17114816731) (lf 548916)) (node (lf 16040452267) (lf 139103053652125) (lf 3277079) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 16979959965) (lf 16712016041) (lf 3408231)) (node (lf 32437539397651) (lf 12175328519692063703106) (lf 2056403) (lf 139648178307096)) (node (lf 30239724199971) (lf 16711868569) (lf 1148553160883421374) (lf 13893025846)) (node (lf 97318390276241) (lf 9371954918370892693662) (lf 3227943) (lf 125358553464916))) (node (node (lf 10805715085) (lf 96114251522628260181950494) (lf 7315693613) (lf 3441021)) (node (lf 6375858207) (lf 15906480325) (lf 8523800663) (lf 139648446742556)) (node (lf 1333122667527872520) (lf 14832853203) (lf 8120967233) (lf 126456320278586)) (node (lf 20669964338) (lf 15504023779) (lf 3522869) (lf 126459138850916)))) (node (node (node (lf 1597587) (lf 106115288719513) (lf 131407277777063) (lf 3162443)) (node (lf 10470228114) (lf 12953526433) (lf 140203773452463) (lf 15033171975)) (node (lf 123708011454623) (lf 14698602707) (lf 1121531563521933496) (lf 13892943916)) (node (lf 1417261) (lf 105181121531399715726917660) (lf 3178765) (lf 15033172035))) (node (node (lf 22541666230281) (lf 12819325107) (lf 7047258153) (lf 3277149)) (node (lf 100615985488019) (lf 15369609413) (lf 679987) (lf 102264782405656)) (node (lf 15369314467) (lf 12618104422856248573974) (lf 16980599021) (lf 14227767348)) (node (lf 8781505959783715651750) (lf 69825364418591) (lf 3490073) (lf 15034081376))) (node (node (lf 1302663) (lf 138551351410844) (lf 15906726115) (lf 3482023)) (node (lf 10404369013426501148690) (lf 1925327) (lf 16980582645) (lf 100066027552796)) (node (lf 100617059377319) (lf 2040021) (lf 8523817057) (lf 125356540198966)) (node (lf 3557187619) (lf 53332690051105) (lf 3457321) (lf 139652204838996))) (node (node (lf 14027202705) (lf 106115691372703) (lf 68726792429613) (lf 10469212167)) (node (lf 10671579287) (lf 909391) (lf 7986667575) (lf 102265856147496)) (node (lf 101716168335497) (lf 14698569883) (lf 3227907) (lf 12885450816)) (node (lf 1499191) (lf 1876069) (lf 3522871) (lf 136354877866086)))) (node (node (node (lf 4630585349) (lf 136901614297241) (lf 8781695141208057757862) (lf 3293515)) (node (lf 1237015) (lf 680003) (lf 7449976881) (lf 15435874311)) (node (lf 123708011454617) (lf 1744981) (lf 8523833403) (lf 125355869110316)) (node (lf 3288719399) (lf 139103053766869) (lf 3211535) (lf 15435874371))) (node (node (lf 11342585993) (lf 12953542829) (lf 15638257893) (lf 3490145)) (node (lf 1253401) (lf 12027736546106338197510) (lf 2007267) (lf 13892780056)) (node (lf 15302230178) (lf 15101255893) (lf 2089087) (lf 15435874356)) (node (lf 35737416605737) (lf 123710025195679) (lf 3326235) (lf 16643981391))) (node (node (lf 1695919) (lf 35738356211759) (lf 16040943787) (lf 3375481)) (node (lf 1286173) (lf 1679437) (lf 16980549845) (lf 13892812828)) (node (lf 127005875364007) (lf 1843353) (lf 1024121) (lf 139650191573046)) (node (lf 3959840787) (lf 15101321377) (lf 3309867) (lf 136353804124246))) (node (node (lf 1237139) (lf 140200551866551) (lf 139104127639725) (lf 11543830572)) (node (lf 14966579351) (lf 6510223377) (lf 16712130743) (lf 117659019165736)) (node (lf 1400875) (lf 53332555817045) (lf 3350935) (lf 116561118134336)) (node (lf 11437512784544503578646) (lf 1603340847750594628) (lf 3350935) (lf 139654620758136)))) (node (node (node (lf 319495) (lf 136901614182553) (lf 1908841) (lf 3424597)) (node (lf 30238650343447) (lf 1728707) (lf 974947) (lf 16912449543)) (node (lf 1368227) (lf 186923151433796) (lf 16980599019) (lf 139649520484396)) (node (lf 12819243183) (lf 123709890863261) (lf 3326223) (lf 16912449603))) (node (node (lf 42334217805837) (lf 16980074653) (lf 15638257833) (lf 3424613)) (node (lf 153933775577096) (lf 1712327) (lf 2023651) (lf 125354526933016)) (node (lf 56627600613411) (lf 16711950551) (lf 1148555360443678942) (lf 102266795671606)) (node (lf 4362477609) (lf 140202699612319) (lf 3178785) (lf 17046683727))) (node (node (lf 2214731789) (lf 69823216705591) (lf 7315742765) (lf 3539321)) (node (lf 4228128799) (lf 14027432133) (lf 8121147495) (lf 125354795368476)) (node (lf 57727649128487) (lf 6376104027) (lf 1024065) (lf 116560715481146)) (node (lf 12550824083) (lf 7181475939) (lf 3391797) (lf 126458870415456))) (node (node (lf 10403111059) (lf 1581121) (lf 139104127393965) (lf 12483354682)) (node (lf 18143888220177) (lf 15101206673) (lf 16577781975) (lf 136350717116456)) (node (lf 32438613270563) (lf 68725718605853) (lf 3514795) (lf 126456722931776)) (node (lf 135802505322663) (lf 9003074085041039229124) (lf 3178821) (lf 135802505322663))))) (node (node (node (node (lf 1204359) (lf 9076653869361651826838) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 14295441555) (lf 12953575601) (lf 8523735143) (lf 14228185172)) (node (lf 53330676293657) (lf 14430150867) (lf 206716307161192) (lf 102266124582956)) (node (lf 837765199746654370) (lf 68725718556749) (lf 3227913) (lf 14228676692))) (node (node (lf 1630343) (lf 11585104751532957909034) (lf 7047274537) (lf 3490135)) (node (lf 100615582834835) (lf 55531042021381) (lf 1007667) (lf 94568200896536)) (node (lf 12013854883) (lf 12617996332616565440534) (lf 17114816699) (lf 1597492)) (node (lf 12819226791) (lf 8265136760400524181660) (lf 3375385) (lf 14362001487))) (node (node (lf 1187975) (lf 105565599924380) (lf 7181459499) (lf 3539303)) (node (lf 50031738724379) (lf 1695949) (lf 2056371) (lf 92369446043676)) (node (lf 88859811120685952352403462) (lf 1843413) (lf 1040509) (lf 116560447045686)) (node (lf 106114751733905) (lf 9371950412022486253726) (lf 3309863) (lf 126458065109076))) (node (node (lf 10805715081) (lf 106115691405495) (lf 8389500973) (lf 3473789)) (node (lf 86441664369572614550798358) (lf 8707854109071898083468) (lf 8523800631) (lf 94569274638376)) (node (lf 11879653543) (lf 14967070931) (lf 794689) (lf 136351925076026)) (node (lf 20669964338) (lf 15772459235) (lf 3359031) (lf 136354743648356)))) (node (node (node (lf 1597603) (lf 136902151184567) (lf 131407143526567) (lf 3195211)) (node (lf 116558702772370) (lf 869299194036617376) (lf 1144045712696983758) (lf 15033491552)) (node (lf 123705863938193) (lf 14430134419) (lf 2056315) (lf 116559775957036)) (node (lf 1351139265060642858) (lf 123709890978005) (lf 3244301) (lf 15033983072))) (node (node (lf 9739988966106397196292) (lf 12819325099) (lf 66527500738601) (lf 3211615)) (node (lf 118209782145171) (lf 15369674949) (lf 13651140118577370775602) (lf 105563317338136)) (node (lf 15369347235) (lf 14967038103) (lf 16980599005) (lf 14362001460)) (node (lf 1450033) (lf 105785658228184424664121374) (lf 3522841) (lf 15302516836))) (node (node (lf 1433735) (lf 1564735) (lf 16846266603) (lf 3359091)) (node (lf 120407060603027) (lf 1794243) (lf 16712114405) (lf 102265050841116)) (node (lf 127005338443943) (lf 1745049) (lf 8523817025) (lf 126456051843126)) (node (lf 3557187603) (lf 12986944728738600452128) (lf 3522857) (lf 123159664394326))) (node (node (lf 7674638256168252833928) (lf 140200686117047) (lf 59930162339885) (lf 10470088732)) (node (lf 12819095707) (lf 1695943) (lf 17114800375) (lf 105564391079976)) (node (lf 128105521160359) (lf 16846119067) (lf 3252619) (lf 13087801408)) (node (lf 34638307581975) (lf 57731139264581) (lf 3359035) (lf 138553901154406)))) (node (node (node (lf 4630618117) (lf 106115288604825) (lf 9076843046387410583718) (lf 3342667)) (node (lf 17044108140563) (lf 811075) (lf 893033) (lf 15436144742)) (node (lf 123708011454609) (lf 186923151433810) (lf 8255266875) (lf 126455380754476)) (node (lf 7449485359) (lf 139103053766813) (lf 3244303) (lf 15436636262))) (node (node (lf 11342651529) (lf 12953542813) (lf 128108608659625) (lf 3514795)) (node (lf 1261025489527685128) (lf 15503909063) (lf 2007251) (lf 116558433779736)) (node (lf 15302230184) (lf 1761493) (lf 140204578824415) (lf 16643981364)) (node (lf 26941055115281) (lf 140202833862871) (lf 3440925) (lf 16644694136))) (node (node (lf 927837191354318982) (lf 35738356211743) (lf 9224444023324234498218) (lf 3408249)) (node (lf 51129505521677) (lf 6241755205) (lf 16443547861) (lf 116558702215196)) (node (lf 6715398561535624495238) (lf 16711950489) (lf 8389599329) (lf 105565599039546)) (node (lf 12550856883) (lf 1013431976714698912) (lf 3440941) (lf 138552827412566))) (node (node (lf 1269907) (lf 140200551833775) (lf 139104127590605) (lf 1105972)) (node (lf 1318945) (lf 15101206733) (lf 17114783975) (lf 123156577386536)) (node (lf 25841543503907) (lf 53332555816989) (lf 3416479) (lf 117660629778496)) (node (lf 11437512780695877238806) (lf 1603340847951945796) (lf 3408193) (lf 139654889193596)))) (node (node (node (lf 581639) (lf 864792845495894168) (lf 7047274597) (lf 3490133)) (node (lf 47830836387863) (lf 1859779) (lf 974931) (lf 16912539772)) (node (lf 1400995) (lf 14832804037) (lf 16980599003) (lf 12214255668)) (node (lf 16040468655) (lf 139103322218653) (lf 3358995) (lf 16913031292))) (node (node (lf 9887797112474236461060) (lf 12953428125) (lf 16712016101) (lf 3457381)) (node (lf 1253527) (lf 1908935) (lf 2023635) (lf 126454038577176)) (node (lf 30239724216359) (lf 15101255833) (lf 1148555360443678910) (lf 105565330604086)) (node (lf 3288670225) (lf 140202699579551) (lf 3359011) (lf 17047347326))) (node (node (lf 2214731785) (lf 69823216705567) (lf 59930565189677) (lf 3187075)) (node (lf 2080595991) (lf 14832771277) (lf 8121147479) (lf 126454307012636)) (node (lf 57727112241161) (lf 6241869851) (lf 8389402689) (lf 117660227125306)) (node (lf 837769598262853778) (lf 6778806307) (lf 3424565) (lf 136354475212896))) (node (node (lf 12013723795) (lf 4362592305) (lf 1067481769849749676) (lf 12885426183)) (node (lf 35736342732825) (lf 1728595) (lf 16577781943) (lf 138549740404776)) (node (lf 58826892337187) (lf 53332555767885) (lf 3547567) (lf 136352327729216)) (node (lf 7010591510958326464662) (lf 1892455) (lf 3195205) (lf 7010591510958326464662))))) (node (node (node (node (lf 1335431) (lf 9076653868811560468630) (lf 108203214782563847118569510) (lf 3260743)) (node (lf 14295474323) (lf 12953575585) (lf 7449927727) (lf 14362001415)) (node (lf 87046201075363972919820304) (lf 14698586323) (lf 16712130793) (lf 105564659515436)) (node (lf 1053937981860438178) (lf 68725718556701) (lf 3293449) (lf 14362001475))) (node (node (lf 1122313) (lf 11585104751532957909018) (lf 66527500754985) (lf 3539287)) (node (lf 100615985504407) (lf 11953868503918561476612) (lf 811091) (lf 10200973336)) (node (lf 15235080355) (lf 12618104422856248672278) (lf 2072701) (lf 647220)) (node (lf 16040452263) (lf 1826911) (lf 3408153) (lf 14362992726))) (node (node (lf 1302673) (lf 138551351525548) (lf 109412288176133265261609002) (lf 3441003)) (node (lf 50029859659795) (lf 1794253) (lf 1859763) (lf 94568469331996)) (node (lf 100616656707747) (lf 16711950549) (lf 8523849825) (lf 117659958689846)) (node (lf 3691421747) (lf 1843297) (lf 3375401) (lf 136353669906516))) (node (node (lf 14026940553) (lf 140200686117051) (lf 7315497005) (lf 3383707)) (node (lf 10805829783) (lf 647239) (lf 7986798679) (lf 11274715176)) (node (lf 15637749927) (lf 16846151899) (lf 3187075) (lf 138550948364346)) (node (lf 20669964338) (lf 15772475619) (lf 3408183) (lf 138553766936676)))) (node (node (node (lf 106663500726406) (lf 101717107875993) (lf 9076870068535266394310) (lf 3244363)) (node (lf 14228357266) (lf 565315) (lf 1076488969238724782) (lf 15301640199)) (node (lf 123708011454621) (lf 14698569875) (lf 8523849851) (lf 117659287601196)) (node (lf 1351139265060642828) (lf 139103322218715) (lf 3326221) (lf 15301640259))) (node (node (lf 9740061023700435124228) (lf 12819325083) (lf 8121032745) (lf 3318163)) (node (lf 118209782210711) (lf 1630279) (lf 2023669) (lf 13087473688)) (node (lf 15369347241) (lf 14430036119) (lf 16980549869) (lf 15033172020)) (node (lf 3288719401) (lf 105785658223678075989245982) (lf 3195163) (lf 15435874383))) (node (node (lf 1433759) (lf 35738356244535) (lf 16040943843) (lf 3539315)) (node (lf 837756402579759250) (lf 1925339) (lf 16712114389) (lf 105563585773596)) (node (lf 127005875314855) (lf 16711852185) (lf 1040481) (lf 136351656640566)) (node (lf 3959873587) (lf 15101321437) (lf 3195179) (lf 125358687682646))) (node (node (lf 1812127763) (lf 140200686117039) (lf 139104127639781) (lf 11275395112)) (node (lf 14966579355) (lf 1827023) (lf 16712130791) (lf 13892911144)) (node (lf 15637881001) (lf 9224371956933029675162) (lf 3285391) (lf 12885549120)) (node (lf 65424633159703) (lf 13134568226422340206660) (lf 3440955) (lf 139653412798566)))) (node (node (node (lf 73735) (lf 136902151184553) (lf 9076870068535266164902) (lf 3375445)) (node (lf 30238247673875) (lf 1614019) (lf 860209) (lf 16643981319)) (node (lf 1335331) (lf 186922681647172) (lf 8255135803) (lf 136350985551916)) (node (lf 4228243499) (lf 139103322218709) (lf 3260687) (lf 16643981379))) (node (node (lf 24740957921293) (lf 16980123835) (lf 16712016103) (lf 3375461)) (node (lf 153933775577110) (lf 8486466157489704943750) (lf 2007219) (lf 117657945423896)) (node (lf 1368103) (lf 16711868629) (lf 140204310257855) (lf 16912449588)) (node (lf 3288703017) (lf 140202833862815) (lf 3490077) (lf 16912449615))) (node (node (lf 1187857) (lf 34638576148527) (lf 1941613) (lf 3424633)) (node (lf 1279072873855819802) (lf 5167947789) (lf 2023543) (lf 117658213859356)) (node (lf 8486285992611741450374) (lf 2039961) (lf 8389599297) (lf 12482895930)) (node (lf 12282388643) (lf 1859683) (lf 3457325) (lf 139652339056726))) (node (node (lf 1466515) (lf 140200551833759) (lf 139104127590573) (lf 12214255623)) (node (lf 18144022470681) (lf 14027432081) (lf 17114783959) (lf 125355600674856)) (node (lf 32438747504683) (lf 68725718605909) (lf 3449251) (lf 123158187999296)) (node (lf 105015642841255) (lf 15906676963) (lf 3440961) (lf 105015642841255)))) (node (node (node (lf 1122439) (lf 1116994424628641944) (lf 66527500755045) (lf 3539285)) (node (lf 47832447000599) (lf 1613893) (lf 974899) (lf 17046757502)) (node (lf 1466531) (lf 1810645) (lf 16980598971) (lf 12482723892)) (node (lf 11745452199) (lf 139103053717709) (lf 3490067) (lf 17046683715))) (node (node (lf 112710479126669) (lf 16980123821) (lf 136904835899561) (lf 3539301)) (node (lf 1269787) (lf 1630345) (lf 2023603) (lf 136349643374616)) (node (lf 56628003282983) (lf 2040023) (lf 1148555360443547838) (lf 13087719478)) (node (lf 106114751783081) (lf 8265145767599913156766) (lf 3457315) (lf 117661971955796))) (node (node (lf 3288473609) (lf 69823216672815) (lf 8389501029) (lf 3219847)) (node (lf 4228112407) (lf 15906513101) (lf 8121147447) (lf 136349911810076)) (node (lf 1333122667527872550) (lf 104576584825608357357961242) (lf 991329) (lf 123157785346106)) (node (lf 20669964338) (lf 7181492323) (lf 3473717) (lf 138553498501216))) (node (node (lf 12013756563) (lf 4362592289) (lf 1135037413930401964) (lf 12886007872)) (node (lf 53328528777241) (lf 5839167571) (lf 16577650871) (lf 139649252048936)) (node (lf 58827831877675) (lf 68725987057749) (lf 3383707) (lf 138551351017536)) (node (lf 9076653869361651925158) (lf 57731273252903) (lf 3227973) (lf 9076653869361651925158))))) (node (node (node (node (lf 1335443) (lf 106115288719529) (lf 131407277777095) (lf 3342663)) (node (lf 14295474329) (lf 12953526449) (lf 140203773485287) (lf 14362402902)) (node (lf 106113677910169) (lf 14295916691) (lf 16712016057) (lf 13087637548)) (node (lf 1053944578930204834) (lf 68725718491165) (lf 3326217) (lf 14362894422))) (node (node (lf 22541666164741) (lf 11585104749883086422042) (lf 8121032805) (lf 3359067)) (node (lf 118209782161559) (lf 11953940561512599404548) (lf 811059) (lf 100065759117336)) (node (lf 11611218083) (lf 12618104419007622332438) (lf 1711436586065690716) (lf 1695796)) (node (lf 16040583343) (lf 69825498701911) (lf 3424537) (lf 15033172047))) (node (node (lf 1433745) (lf 138550948757660) (lf 16040960235) (lf 3285391)) (node (lf 10404368998033204142098) (lf 1925325) (lf 9224480056518695862450) (lf 10469408796)) (node (lf 127004935774371) (lf 15101239449) (lf 1040505) (lf 123157516910646)) (node (lf 3959857203) (lf 6510338141) (lf 3408169) (lf 138552693194836))) (node (node (lf 11879587985) (lf 106115691372719) (lf 68726792429645) (lf 10201653272)) (node (lf 12819112095) (lf 778319) (lf 7986798647) (lf 100066832859176)) (node (lf 101716705222823) (lf 14967070875) (lf 3195139) (lf 139650460008506)) (node (lf 2523189) (lf 15504007331) (lf 3506487) (lf 139653278580836)))) (node (node (node (lf 872488965) (lf 136901614297257) (lf 9076870068535266394278) (lf 3260747)) (node (lf 14228357272) (lf 581699) (lf 1144045712696787118) (lf 15301927012)) (node (lf 106113677861009) (lf 8043744303020015894674) (lf 8389615675) (lf 123156845821996)) (node (lf 1941677) (lf 123709890977949) (lf 3162383) (lf 15302418532))) (node (node (lf 92919001391241) (lf 9224227823600260169882) (lf 136904835916005) (lf 3408225)) (node (lf 7895918115861830975622) (lf 12027664488512300269574) (lf 2056437) (lf 10201194520)) (node (lf 11544101026) (lf 9076798001593970114710) (lf 1139548161054703836) (lf 15301640244)) (node (lf 4362477615) (lf 140202833862875) (lf 3277083) (lf 15436734566))) (node (node (lf 1695903) (lf 35738356244527) (lf 16846282987) (lf 3252619)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 16980549861) (lf 13087506460)) (node (lf 127005875298467) (lf 2040033) (lf 1040449) (lf 138550679928886)) (node (lf 3959840803) (lf 15101321425) (lf 3244331) (lf 126458199326806))) (node (node (lf 10109185075051814371347) (lf 140200686117023) (lf 130307900350637) (lf 11543085063)) (node (lf 12819095703) (lf 1958095) (lf 16712130775) (lf 116559507521576)) (node (lf 8560118009301034123400) (lf 1810525) (lf 3326211) (lf 13893107776)) (node (lf 11437512784544503578662) (lf 1603340847951945826) (lf 3277119) (lf 138555109113976)))) (node (node (node (lf 188423) (lf 136902151184537) (lf 9076870067985174806694) (lf 3391829)) (node (lf 47830433718291) (lf 1630403) (lf 1007735) (lf 16644104312)) (node (lf 10699552943005631823907) (lf 1531274456545771588) (lf 17114833147) (lf 138550008840236)) (node (lf 11879702695) (lf 139103322218701) (lf 3293455) (lf 16644595832))) (node (node (lf 24740957888517) (lf 16980074669) (lf 136904835915945) (lf 3391845)) (node (lf 153933305790472) (lf 1630405) (lf 2056439) (lf 123155503644696)) (node (lf 30239321546787) (lf 1843415) (lf 140203773386943) (lf 17046683700)) (node (lf 4362477613) (lf 140202699612375) (lf 3440927) (lf 16913129596))) (node (node (lf 1140957193) (lf 34638576148511) (lf 7315742821) (lf 3449251)) (node (lf 1279072873855819788) (lf 6241755149) (lf 8523817079) (lf 123155772080156)) (node (lf 1384489) (lf 1794139) (lf 1024097) (lf 13893058618)) (node (lf 12282388627) (lf 6913040483) (lf 3375413) (lf 125359358771296))) (node (node (lf 1728659) (lf 7084410014100092207262) (lf 130307497500845) (lf 12214919222)) (node (lf 35736342749209) (lf 123709085556881) (lf 17114783927) (lf 126455112319016)) (node (lf 58827026571307) (lf 51133398294557) (lf 3482023) (lf 125357211287616)) (node (lf 105015642742935) (lf 15906709733) (lf 3547567) (lf 105015642742935)))) (node (node (node (lf 1237127) (lf 1116998273120665752) (lf 57731273498665) (lf 3359063)) (node (lf 30238650327059) (lf 55531042086981) (lf 1007715) (lf 85772107743256)) (node (lf 1859747) (lf 1761367) (lf 17114816747) (lf 12885426228)) (node (lf 12819226795) (lf 139103053717661) (lf 3211543) (lf 17047249022))) (node (node (lf 112161730035853) (lf 16980123805) (lf 15638241449) (lf 3359079)) (node (lf 32437673631771) (lf 1044949476048404616) (lf 2056419) (lf 138548666662936)) (node (lf 56628540153895) (lf 1761433) (lf 1148555359906676926) (lf 12214460470)) (node (lf 106114751766697) (lf 9371954918371161129118) (lf 3211559) (lf 123159530176596))) (node (node (lf 5435957257) (lf 69823216672799) (lf 7315693645) (lf 3416479)) (node (lf 6375596055) (lf 14832738501) (lf 8523800679) (lf 138548935098396)) (node (lf 1333122667058085896) (lf 14967087323) (lf 991297) (lf 125356808634426)) (node (lf 20669964338) (lf 6913024035) (lf 3506485) (lf 139653010145376))) (node (node (lf 14161240211) (lf 1441187619047604256) (lf 1957999) (lf 1597575)) (node (lf 35736342700049) (lf 6107603027) (lf 2039929) (lf 11543150636)) (node (lf 58827831894059) (lf 53332555767837) (lf 3178761) (lf 139650862661696)) (node (lf 9076653869361651925142) (lf 108203214782563847118798918) (lf 3342661) (lf 9076653869361651925142))))))
set_option maxRecDepth 524288 in
private def p2485729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ce26d84dd0e8923c637888ef838a1374215881291db071445a48eb827e17260f185c902b923a617782eb082921f60ff81fd014a21f2473c5030cbf194c2ecc65f0bb1232646481e691cb05240fe481b89ae206a471c09106492386048820291bf0bf418948dd84d2099c02948db88d218ea2a0c5410cb12366260853890bb0bbc176853e8bc3070c42e427584e609d402945418bee17840f3453f8a8212dc29f48d785fa0c9a31dc5750c7523560a58489081d18ee31d81e491a7127424d88b48cf319e402948d188a20612467c03102dd227e25684b1113d17f632785fc919b0ab419345838c9e160a433c20710cd232e3ea84e90ea1232641583128c27184c160482d85fa185a059c1e1105a02ca45cc42902c120d61eb841f106a22e41f748c7905a0782461c1c503e5217e1c8836c8cc712dc0fe463b8946129c293863b07dd185e1be8312812b026404a856a8bb3176430b81e309520c4a2e4c85f0b91186629386190625195e04e84e903e118ee331863a8b4f195c2d345ab8a2e230c3ef83eb06861f222bdc57b0b5516462c88040918b21841f748c38a2e0fac3e488c18aba0d243f841dd83ba20b405c45e389d2178c0f845778aee172245fc14d03f922f625b84af0a11213e26d82fd0a06213c18948bb81560802306c60d058122e631b85c6916f0dfc45ac87506250f261e480b4916722c43f8461b8ac61f7a1f5c51707d61fc430d877f1163158c443461b8a2e0fac3f8851d0ece1cdc11f86e1038e07842ef86330c360d3c3ef837f115f0c4c17e88ab867a1f52454c5630efd22961a787f0910f0d3c3ef4863853a0c6240dc4d90fd915ce431865287d7145c39b881b0fda147428b8767038e0fac3ea81e10bba15dc31d85d90ae6194c44384190862140c3f384990abe1dfc1f78461047a1c62443c2b30a2e1eec28c84bf096e104c20681a5091d206e28b87370a3a1d9c0e381e10bb215cc32984d90c971084281457d8aba1f7a1f5c5170a3a1d9c3cf87bb110e136c0e383eb08e61f9c213881287d7145c28e8767038e0faa2bcc87506290fae17e84db0a1612fc25781e10bae17642ef857d0ae615e432586530c3612ac281884b07d6106414e83f90fcd183e0a281fc8adb0b042b6860e8b5318cc2d445db840207f4048824b016a09fc40d85a68aeb176c2ee85750aee198431d8527093e0fba451c0a7040122061f084f9056610c42094835883e04fc0ae461f8cca187a2f7c10f0386084c1454261808209842ca86470bdd201645188810aba1b5c19b84190da21b3c335880511520adc15a83e5084e1b64267846d07f120162ae86d70da21b3c40288a5110220d421386d8906b145c440855d0dae1b44367866b099e20d4210855f0db61b3445585390a7a1224137828500a60be41e948ad8a2e0f84243846d081e14ec22981470296099409681829153220445484210db522a6440841907ca22a420688ab89e62292454c4871149229e0528052913f053420948819102227c28148a58a8e1b82451c5510dbd228601f806a913f151c37084d509b6137436a86c90766157c2a886cd0dbe223e135888e8c13128418945658aca1824160489d8cba159a44dc4390569226607580cc912f0bf419248958a22088a30cc6610cae1862449c2ab07f1182e30582c08b6b15e42da489189ee07fa447c5170a7922360e3887491170ecc27a853c911309c40ff48878a32146c16748858aa21afa441c23f0e6922062ae86d690ff09b4137805290fb0524029487b83ce20ac18a48798c3615e42ef81e690ef021c36e487590560792439c63b0aee17740f3487187c20fe2437c4f704ea07fa170c2e105be14ba407c1c5101d21b628b852e90d715643f746058c8e1812117c523045d198e324866290c3218431d486984d613dc29d4867829221964328267097b12f41014199828a07540fd40e78332039c029486584ce07ea431c1c7101d21860f2885f8aee17722eac6490ba921760de80528c6f197c31b485b8abe1cca42cc3850a4d215e213850290ab0acc20945ad8cba16b2429c5db0cae174a41bc83704fd21463fc85f28b9b19742e6484f900e194a3c1c783001921361aa834b0f89212e17e83148c73195c31c484986aa211e19f87d0906b145c1d7852f08da20d22e2c81d0b89033e07680ce8bc702d42f186650b45211602082c10b221974305484383fa080407780ae908313ac284483f89da10bc28446318c6618c241ec3250c3e15f42d180b48bd315ec2f4483b817a089232ac6570ca920e61f08433081d20de40785f2906b11cc167483381d60db2418c1e1105f15ec2f0482d8bb2197c2d2482b9042177a408c1c51021166632584aa8aff0104016858f0cb615fa2b8c0410ae21662414c1090226014a413c5e10a0615ec32c48258bc615f42eb81de9047071c29381e10ffa1982410c5790c35207e40e86508c7f199431f481d8cca178a40dc6570be9206606b80d5006e030405f856b800201042b3865d0b2115a6000856b0ad1205e2ee88158c9218ea409c5031023194c407c5730bb2077a406c1c703bd202e0e281e0901309ac1388242900f197c30b4805871a0e5c167480387ae0fba3fdc7fb0a05200600082c10ad2193c30647ff872a14ba3fec5750bb51fee32985730c6e0fba3fcc65f0bb11fde274809d064d1fd621384210fc1) (ReplayFast.packedGroup 6 0xf2440549698b36177a4b3c1e70cfe07ca4b2c54f07d523ae0e288ea92c707540fe461581fa02d2242c3e10825068e43a8616833b068c0d2853a82430674090418583ba00460088578824304840c2408b869e022a178c09d016904560e285c881171f74045874f06fe25944b1408b81621afc3ee80fd06fe110437d89690a0e141418884190f6a1e6434c896705e210d421d833d0fd61f943e983d712c6139430a861d011618fc2bd80b5125602440ff8201026a068c2008155090a04542b549698c5e201c4b1496787960e942b1854d0efa1fcc135853d0a7e130c22781fd0812069424649658c3a15ec07e80b5013a1e0a045c0d100ea022a4b1c8df0f0524ae01380b8914f082446e81fd03fe0544453445b88b624aa2b5c09b012e15aa41ac1b508c220d24b0c4f10416247425a81fe82a706940a9495f817e03d406a495d886a1cc2497c1cd013224ba4adc60d07b615a24acc4fb07ce053c207489184d622424abc939054d25561ed83ee92a7245c499884492a309ac445494f8612131a383c13702b907c60f7870703e125361d983d292970abc20149498942144c28a89370c2524be12b81f088bf115c497845f0b75251e3db800b001219120d9c1b302c1251626d88969287137438d4591836a06e4382425f84be09742c8494183ce1c7249fc02901fe02e249ec359062624ee49b856c85370a6414d84c69273009c0b0493786260b4c18a456d8ada18a41c4493585fe030c1bb835906b924ce148828d0629241627c843112090d6617f8359062517e617e83010b3f167c05045b98b1e16442fc856706020c4c18a82d3054d04162dc810492630a441498598925f115c1f9829f0b7524b62e0814288af115c495c3d907dd0dc617f8371062524a6154843107f1089e0608226924f079c2ee85d50bbe1e4c0c6818b007200dc0494565831a062c01d817d0aca1622492c7f903cd164e09a80910409024e0e3817902ea05f430686130ad215c418080c10126164a491c2a7124317f42c5491f8e0a1c0448ec4f1041614223c5c76f0f15246e20b87ae923313ac2788750922f005c00a80b6922b0c5400982d50075238609a88e092270f5c20f83ee8c2311cc23687270c212446223848c921f07f410080ef121b01c405746278e82002c00486269217201c48445a38c3e168a484c37f0625241e2068413034a123a482c2b307c22204456c40d034a227608c81528337066c246437b86e20dec3094327813a13a40e685d70bbe207430f85a90cae07cc19380b704ae095409f80290b7b15bc2de828e9137078c1e4c09d05fa175c2ef861f0b52208432783c90625217e26787e2904b08fc36e479f847a1c52080c029020202e23cdc17907be045a3cbc02702bd1e4e0d9803503191e3e18083128c23002c00486108f17002c00486228f0f002400585ca8f070cf43e945fb801600242fd470782761c1a3b5c6570c9e092c1d2853c8e7b002c004862c8e4705d42b54707826e0252367c4c90e691ab622a83ee8d27138c0f74683890e0f942294681838a209432e467f8ff21792335c4d307c6131a117c1d304e208ba0e4c1c9039615a2332c3d90b3119760e281f0882b07140f74411882212e420a465b886622b2327c4e911390036345800c8c8b1a6c32246338cce18ca316c6970c59189e33b86268c4719f431146118ce61842326c6830f05182e343860a8c071a4c30145fb8cd617ea2fbc68f0bed17c634e85f08b9719c42e546498a36217a167c2eb11350ad634082ce852f008c14b42b185d60ad2147c2e5051d0abe17282ae851f0a3c15842af851e0aba167c67f059d002e00582ce80130024167400d8f160032322c79b001918ce356800c8c5b1e5c00646278e7a0032311c76b00191846391800c8c171e1c00646038f2600322fdc6cf001917de3c7800c8be31e7c00645cb8e0e0032165c2cb00190a5e14b800c85330a640064295852a003214dc29b001900062f880008b6317c42d8458d8be216322c3c5f10b0d0b0631682c0808318b402045858c5a16122e0c64f0b8116f632786028b77197430545678cba159a2dbc65d0bf5163e32d858e8b3b17dc2e545938c66164a2cdc6330c45165e324859686bb19941ae41178cca045a037c66500dd12ae32684aa888b1914222435d8c4e0d72160c6110581045e2dd81168b2f16f408b40e38b6e038a037c59b00dd164e2ce806e8083165c020458f8b1e01022b7c593008100062b7800090fb083443e4095802e0252456c4f3115915fe00a857e91ab13cc46a485f860a217a468c41d1005226e14b889a828700640a142a7851a0a9a1d6c2e707590eae17383aa854b0a34152402d802a00b2015c01500550ac600d82b0855f006c15740a1802e0282057c01f015d05560108154891b0bbc24641538042054a1dfc2ed077d0c3e14c830e89170bbc245448f85de123a1e1c2ed07850ef617683bc87830bb41e042b5852e0ad241fc4cb107d06860d088d0920709ac145490189f20acc206489d85fa027419245958b2a01022cfc001113a167a2b3c567000117ae11285d701cf19942f5406780ce039a47fc0ab03fd23f61f784a703c51666332859891f713f405681fe91f3130c0fe48f781460232446c88d062519e63ab86788247048c26345b98082163c32d85b891eb121c29d4647800602322cac6470b29)) (q (ReplayFast.packedGroup 6 0x285611c8762809f013c393480f86a6203a4d1c7a50672203e2a687a885db08d43b1404f809e15341a787a8809f013c3b782ed05de1eec48c853f142e268c12587410a2e246c0e287b70aae1ea440785e503de13a419c87a4901f1eec027876f142e203c3a0404f809e1d042a787bb142a145c2ac87b680a308dc3b1404f84f207a42a787bb1232014402782ed05de14fc4d1852304ed287e32c882f03ce1c9a50ec52f14370dbc427491b896e12fc17582ef026a04fc48d4693839a1a4a50cc2350f6d236650b87ba83ef0bac17682ef09aa135c26c84dd09b61eec3d787410f4a14fc50a88d9097e07dc20b4a1785da0bbc135853e942b13dc4d14a1390a6062a508c4f31345283e4898817902e2032506c8611225282e48c82ef05da14e43dd49e18ac61f72421c84313c128262ac85430efd281e278820b13b128163f1845d0fdd280e0dc86f29403071432b49ff8a9a1dfa421c545108527f622e83f28d270964349482386fa208a4fdc1790ad1208e234850f104527e62ca85a1014126b610789ac906308240ff4403883e0f5c27381c5027e20c420149f786fe0bf445a49f5899624724f9c5ab09a227c61c8852e927b24cc49e45c78852171a2fcc2910bf10cb627d832c88230bac17784108b7324cc2dc487b886221ea49ec2e7127915ae00b856a926b145449a4855840e21524d0c003134117e600b85f8935f13ac4d74991886226423cdc1cf0f3526c627b89b0865b083c196492987c224a247bc4f111ed22ee27e88ba8d07147c34147878e121e1a39ec7b30e790ac601182b0859f008c1674763822a1d8a48cc4eb06921f2427787d513e2246439b81c503c60f2444349f189d627be1aa86c092cf07144b349ed901e17924f5c1e30e32177440a880293d3093434049e7813a18524f2c13f038a278e0da85c893c3155c3ef40ab83fe02ac31649df810a1b724eec14d09f612124edc1450c5927563f484fb029a07f430789d493b3098c0e981fc93af07544eac1d70c59274627e80e890ab10e427d814d0566215420981c3037a27424d3c1270c5921560a6843910aa131425c814d0872269a4e9c43f07f127264e48734890b10cc24246d188661b424e8c4c511f5273e3f589cd847e1b6a4e5c23d0e1923ee46e88fb00a5272611e86fe9007118440149c7847e1b224e2c3e7028e103a077c20101de07f2240c5570ab21dd2222c48102fa11124e1c2fd070a18624d5c2c71355270631b8802937f0c3c26343d187a20f3c03549bd81e224324ddc1c7136b11844da49b983ae02ba1c7c38f06d926de275805304ea21bc07889ae936b2184401497d899625f24d9c01f004208024d8c14904e607f2307c1d50c1d26be28484af0a7903a603c80e8934f269c0fe816f006223720e0c14d038126b6220814d13020af40b749ab859a0e8a4d4c8030fad25b63b981b70e190e9e1d3882d12da225a4d3c01d004205ba471c3a511c5269626485089343075c46e89a100a5268e17782ed0a71268605481fe91ef13dc27e87f1074e1f42074c0e9015d0aee20782bb082d05fe306817f0add23a61d785210a79227e1c288de90871f7c2a187dc865b053437484b5099a080447b86e9096a10dc258814d0996227c0fe840f034e23a4011820101de014c0e0c02304020cb415e884302de001c0e08130933f0dfc46f48bb83ae22ea368c3e102520a5c20945fb8da217ea25ec36f116907ee25e81fa933b15744ccc5470fbd263e3d9846d08e61cf24a7c52109ea253a46cc2eb05da0bbc27a88d9065d0a6e0058009056a076c14d47fb893a129c3fd475b822a1d8c3ad899892b70f644ad42038426070c0de88dd00a60294101475b932e1d4c08a87630a82263c3ad899d0a051ffe27987fe933b04542138762931f263c3b2499b8a82140a3adc1150ec6136c26e84d70eb61ce43b385ab12a1229e27d88a6933315743ae47ff891209b429d45c18b8215ba0c9c4d10ffd06460c981910801265e08a855f0ec526561f08993899e0fe24c8c3e11102054c480489389a6224a4c7c1150aa21d8a4c6c49f0a4d234628186530c6e23424c5c4dd131307144094987813a1a021d5c62b075525c604e8970906320c43214875838a21d22e3c45d1172171c3fc863711f9261626180f110dd260e26584f1041e25f621e8508822b04543b2834f12f926061078437113e1ba24bfc26b0a7a0cac0ff497d8aae1d72401c41b100525ee214815c90f70f841fc829d10f525e605c8925924a16924bbc42912ed163e0ea84fb029e0812158c33d056116262c78589007525de0dc815c92eb0bf41904973840223860eb81d5052d23262ef85a90169098604d819504c1231e43c88de9137231c05a46e989da10dc2844115869e1d7408a85630ea5045644d84350ec20d3c08a84910eb9045638e823d0e06226c20c81150dd210f43af846107ae21cc1f7411589d62324354834f0eba08fc36580fd0e3a08f4381889b083206d408a81e70e72177c2ee820b04d616a42bb80b511c20572464c33d0eb60d3c3ae834d0eb20bf411f871d0d960dfc46444918a9a1d9a08ac89b083210d43b084e7027e10ec3af83d7101604542eb85dd0c7e2054200849107dd25c605b880f0b4925be17e831312da0c8244dc71d0992247439c81c5069e1d741aa86a906920cf43ac889b0eb525b6403862092d7) (ReplayFast.packedGroup 6 0x135444388d511b21eec0e0c4371366070246cc43709aa1a6c3d981c191b207044c0488784c2132417587f30efe156c4434a118f3a0984264820f042a1ecc3ddc5590f751e7613084c90f3a1bec1a785570de51e763ce834f04c2132c50885570e821f5a508c261099a132c264849d0fba1f943e987c713ee078436f85dd047620542fd87168f3b098426484cb14221e743754a11869e098426488438ac61ede2ac87dc8f571ef4274874284c30984421479d8f561df2130c2610f6e1e7248dc26b1342130c0ff81fd065614fc0d28a2090ab007c42a479d86920cf4384c91b0e121e724efc26b10d214f419583b710ce12341638447074621b24d0c26b0a7a0cac0ff81fb03aa06740aa4261867a1edc1a482611236234c1bf823f134109863db8261067a277a42ec5570ef9215601081fa84c30984421c7b70bfd09863db884310ba135413085090832126c24e833d0692246c2ad81e30bbe1774410881506260dbc42a485d85d62172421c4d504c210ec28447b789aa098421a850885871fb427287d484c3098410782c304c20854107833d0ac61eea130c49b093a210c0f085df1042098430b87b684c3098416147b7908612740f085df1042126c05882610436242419e87b3047e1eda421c26106921d0c27486ad867a1ef2283c37d05870cf41a787b884c3082c283826104160b0c24d8499093a28440f088b50bbe17741b78821102a210c3bb834f0eea185c356877c9087156424d849d142222d41b781e10bba2054421492d8a2e14e2421c2610586158c1a784990fae1f74356c4290d5a21b2130c2611085246e3e184e50f79210e48d833d1085246e2b185ff867a0d3c48d426184c2082c283c6eb0ac60d3c37942618416126c24e8a1103c2177c41082610c2e15641a7877484c30f84283849b093a07842ef8821062a0a741fc8455126e17742ea85a907d2082c0f482610efa11d42c88705031a004c1a782a70eea17fc48481010b1a00ea130c3e10a0e126c24e81e10bbe208418a829d04c20fe241bc92d0b1509861a7845507d206e42b187a7082209843ee84750e1d098624e81e10bbe16a449f849b104224dc18a8933122e17742ea88b505d6062c0c68013054e17fc2c6891501f60ddc41b80b5124e0982508c20b069228443b84a178ab61efa508c34914170d3c2b187be9413158c3794855893221541f7845510da1e72421c9df0416203c42149df8ee613943bc49b78fba08f438749a38eea082c3a349a18daa139436d491b8fb213943e548558f9a13943f0480f89ce203a421c74b09d21f3a3cec79d0fa5203e27287448f731f2c27487468f3b13943f542c385d6221c17582c30fe6210c3a8820b0ab61dfa161c2eb10aa0bac2d5880f0e321ee43ce84ff0936127437e81df0bbe17742d488210baa246c3e488b5126e0dc4484810106de1b84297823f047211543bf87630362040c161856492370bac2b1877f04161d4427483350fa92156107875109d222aa407c2eb101e082c3a8823d10870bac27487d506720bac42187f2901f0bac4078a090fe5013e02788548bc3013c2f04203809e080a14dc04f053523ee02789a091bb013c47d48d9809e26da453c04f114d002602780088017013c00548bd809e2372033c04f00cd09d6027827490ff013c43f487d809e21f2414c04f1051014e027805290bb1fb427288aa901f0bac12086e1093a07842ef882105d6126c1a4834f0f9224243ef47bb8e7613a43b947b78d9213a436a47b38e9e13a43e9405180a21c52034c23f01110196032806902dd1ebe3d785fb0f3d1ebe24e88608f571d043bb47a993be18b23d2c6b10fb51bb628c851b0e790bae26b87a50dda0c4427082ea8f4b0d24376476f867a1f3a3abc23f0fd51bb62a686ed09c20d3c208474189321274214845d11891c9e19e87728e130df446946ed8a9e135c24d849d0ef61f142a187ef0dda1f6c0f185df1042242441246ed89ae1384358c3370fa117ee24c8461097310a41f7443391a60dfc4124411867a1f2a1cfc1350b910c6e3f487d111021f8a175c7d105930ccc3e242c3893a009c0ee41f7873e0e441ce85fa809f013c0fb87b310ba137c27187af08221d020fbc1f7009f013c3d982c30842109c3d787ab05d613cc2a387ba8587013c3d98a1f0a05013e42e804f0a9e1dba027c85d0586268c42e880f009e110416487ab0d6210cc3ab87a90f6e132402782150dd21ebc42e891d0e82096411e88d90e12179431b88028593013c10a87a90f6e132421e897d117a12e429783f9047e0c6c04742c388661d5c3d487b7009e085442e82c9058608f423d897d130613bc3a087a504b21c9c376880f10b923663a08a010e4d21763d487b70f76145c50540018002181a219c7a914310bbe210898a85d7013c17582ef08651ea63d488d888670f84219840c8f53013c2ac876f042a0bac17787a90f5e13b421b840d09621ba23d4c7270ab21dbc2a187bb10ba285c125874109ce155c3d4833906a61e94376c9870d61013e02786ec8823013c376814d086e104246cc5510f65013e02787b30aa2013c3d988d90e8228943b787b7085a08d411e87270eae1c240da880d0bba15dc0ae8547027e246c3dd8a110f5d2366512876f009e1ecc2a388d893a307f44e881fa8b8317040a14a25809e157c3d94a2384661d8a510c11902a9))) (q (q (ReplayFast.packedGroup 6 0x126c0e087d10346221c3e2849d03c2177c4108315053a175c30f8697009e145c01e814d09aa14f429d88e9074a0ed424384890e7a014c17b843900620afc15681ed0645221e1a1804e90f7063c40447af890e0f9420b4303901211c439e41a385d607043f884db0faa0cdc027c30303461364443804f0f861f64469837d06fe273a069c0030c05013e44381a309ba136c069803d0f5e1f2c3a3814d04d6081c0fd801f009d1ebe44381a309ba0c0c3d7874311a60df41bf89c70e9d1ebe26a803d029a034c443826b040e07f426181fb003e024424e853d01e2178414580f311351c262b087788347070418187c50fb6068c38447418ac61dea2bec39307421cf2181c3030afa13643ec888709ba1d2c0698977007a081c26a826b0c1e127411f86db01fa07842ef85a9016a02440ff81d70c050c0e0e087db01a6221c2be83030bb519ae042862c860707043f484e70e9a09ac2fd849d09aa145c11e853d0e2a0edc0f085dd102a0c0c40187e28607145c3f484e70e9a17ec18184d511121cf44eb866a8bf717ec26c84db0f9d17ee3e884e50fd108b611681fc8afb0ccc2be41db80ea076a2bec88701a600f405884d50afa23cc0a6826b040e07f40fd84c303ae02bc078853c8afb00f40e084d50fa213a43a6814d04d6081c25ec9d703f910ce1f0822d098d0e6613881d3040908b60a688e1090907b604885fa81a70bac0e0857d0fe100f60e082eb01a600f437c86fd09b6137437886e704d607b444585170aa21bea0f6c1c1007a1be4056c55d0de500f6056803d0aa207043a087e2807b02b42a881ed038200f43f484e50d6100f60f68337015a034c0f684330f5e00f42918763101a177c410851f0382148439e84af09361f4427488df0e9a08b41b786dd021a10c4179887b07a611dc299897e807b070434b87af0936125c24e84d5007a092c135826504da21fc3a687631052139c274880d0fd21f442eb83b301ce14e41128487017a12f41d9894d05ee1cf4184836c807b070434b87af07d2126c24e84d5111623a429e853b0fa20ed427287e9045a1ffc24386dd00a61cf41cc8055007a0bdc16882a905c6115423b871503be06d42ef85dd1042175418a818d0026248c01d48b786621f423d7c1c106861f122fdc9d7040910ce05681c105d615443f8422d8936127446c40ad83da034c056822d09b610cc19b87d288670cdc26d849d05b31f340f185dd102a17ec4e5422d815a07043f787e303821eba056c49b093a135411684d909b6137421988b7129e130c25785170a3e14843a787eb0fa61a6c4a3826b076614fc2448829015a12f44a640ad85ee0b7416c805310e202b42048204929f137426d89510c17137426c84d5099e08fc412860b0766222c29c826b04de09943a583e1090e189c1c68309129e0db403e80cc8c17136c26c84d511e61f3c135886911d2121c3054825899e0e5c41248b789b622dc28b87c706621f4a45bc4dd09b622dc4a8c74f12a21f4a45bc4dd116e0cc4445826b0e8522de26d84d50f7a23cc444819304d611b4474860b8012002c3054433845a0bac26d83370fa908b60e082eb0fe21fbc11687c5047e1b740e082eb0fe2133c34a87950f62234c1b7837710da115423a82350e2a1d8c0da892683db126c24e81ed0866284445b85530dae23661c288b4916f034c24e88b7136e236245bc8b703da10cc26e84db09b2034c26a89b70fb21f2c3a387dd04d6145c26788690a7a121c1db8a1508e621b41b788d2942b0024005800c916f284421982eb093612743ef88b70dc128460f6855101a626dc11f87dc936f15740f649ad847e1fca4bbc9770fd52606005812e92ff2564097443383da10cc2ae87be92ef154c3ec48d98fae078c2ee88150bf626da46ac0090016180a219c43303d92226269839d104b11cc436443389b6157419987ca83db034c0e0849b093a1f6c0f681e30bbe208430b8909059320943f741a38936127421981a30fdd07b60f681c1059107b60e087db0fa207b40e087db0382176e2ab87ee83db0bac0e087f101a613a43a6826b09ca1fa424e823d047e1b740ef80fd0bbe16a405a80910b1e04ba069c0d3110e07b42ed45eb83a622222edc4db0a0f0cdc3b944998aa21df20f6c55f01a707043bd886b03821be43bd88870a0e034c24e85170fc617ac3e281e30bba205424d85df10420c4c1b785770b5202c410f849909aa06e421485fb12f60fbc38a813508aa14bc12084b50dba03ec05a85db03d917ae24c849d0326077c22a85dd102a12e2069c8870a0e07043bd86f9093a070411687c503c21ff42fa85dd0baa177c41085a9099e1e543d8849b09aa234c1b7886d127e0c5449b8455131e11d40dc835711d21c54125818d04fe004c06986dd0aca2852116c517092e127426a8193131e23a41d78649049602f411681df0bd61d8a443c709110e232e2af8774910f157438441ed8df21d340f689768f77148c0e984c68ab7156c3bd47ab8ac21bca3cec7730ac21f2a384c1c10ef617fe2b187da8a0f0bac3bf82eb038209862af87f08383070413084cd09920cf438485fe83830cf40e04283895e12d44bf41c184c2133426584c9096a12c417580b109aa1e7421b8a110f760a0c46a88d903821eac28388d285071354465814d135a0a0c0fe47bb94221e7421b82610996132425a84b10162) (ReplayFast.packedGroup 6 0x12ce27584b2873313dc1cc45eb89ee17aa141c4f305051e7627987ae815b13ec056478789d626923c0c0fb0169013e27d804e8b1312842c4475989fa228a384c4730f0d0fb6146829307d9018627e860f00c11ac627d88be8c17005c4fc460191ae168c05b458992761822007c00f0b11154e41088de874315343ba430187420e4c3c540c785fe0c040634389926e0d6c1c441cb8396154a148c291051a0c543c0428f91ae18041474579854615e22f7c2a30b7b078c41583188aa70c0445a4507827e1a4a280c80b0e510006000828e89ab0904387449f915a104a24ec14d09f61b4224dc077098d125e251849f118912161b4830e882f079c39841ab835619620fbc1f70da50efe041862c835720bc0d543bb86fe213a194c01700360ca21cfc75b0ebd0b6617285bc8403005c00d88d70d0906ae406875882ff20343b24151877e0cba05dc189025d02b61f38416807b02b405d84d902a21f6401e86bb09fe0cec2fd4151817613fc05685fb09b213743a5803d0d76029c40d84d502a209ac41881d703aa180a0a8c0bb09b21c24056c0bb09ba00f405688f3067e1a9a083c55f0e7502b605681070676135424280ad02a2041c1d9817f092d041e0a884850176136c01e84d50d6a08341dd826b020e17bc42a80a50935054605681510176136c01e86a106761bc2056c0bb09ba1ee42428151017600f435881ab0f6609ac0538107015906ae05d815109b613543ce80a7035608340a682011176075400685610c4506ae3d586ea82a302ec26d803d02a206ac442833b0aa21f4a0d5c1510176137401e81ab11e60cec35341ab8a0e054405d84850a2e182c26d849d04d6222c16c4151817613741cf81510e8e154c3a741518176136c1cf8847007a20a42808507090a1274135820910aa029c0fd8151026a0a2c0d585c8908f1f2c2a987d290531adc2a986be873f02ec26e803d0a021ac43d9839f0f7315743a3439f890a141c28b87ff093a09ac104885501a60a2c0d580a7073e07ea3d9c4db0aba1f2a358c55d0d6d170600586b08a0f02ec01e83bb0a0e0cec26b45078a0e0eec01e833f0d55141e1dd80bb0ac200f419f86b6877702ec26d803d0d6a0d441dd44df803217021ddc0bb09b61dcc1dd87ca89af157c3554497807a1aac2af80ba82a30824069815110c9121605d84d7007a1b0426d833f0fa911962a887f28777158405d42c3841a05344b98484820f08340a681fa817700f426a82c301761a5c35e81070bf61fa426f84e70fe21d341358209014e07fc0fd84c303aa14f40ce8155077617bc02942eb90161d32101c14d04050a0e28f88f48383150c3f74107807a02ec35e81070e9a13a442441a388ca00e40c641078586068c01e80bb0d7a082408341a3807a02ec35e87f109c2211a0a7c14d040605ba083c4d504d6041c051810f93ae18b40a781fc820f08244eb81fe81a7043c083805281770b0c1aa803d01760bac19c803d01760bac414820b066a034c26a86b70506246c2ab86bf0a2e08fc4ef40d38346034a05dc507068210d424b850703820d4c05d87b30aae1ee205dc26b0176258224bc507042e125a283c33d086a00f40e0850710a3082c1358961137a26ba15dc5570d7d070601e81c106720d0435b86c10576151435f41c1807a070215dc03d0576125e26a843513490aee10b820b05750b0e161849688ef04a4316446f88ee11bc39e484390ee1f12414c6a709ce1aea358c0090c65141e35384e90d69138e004800b0bed0b0e1618355007a1a9c274833d0d6912ce28b853a89370534106832300a6131424481ec85870b0c24bc77b0ac61f6c01e83510d79105e0a78412864726cc13a887c859f214413f42c3869e00f4167832305860d0435542c3864600f41a082c2864700f41aa82eb8d6a139435d42cf886a00f416782e386aa1aaa167c84309aa00f4264850904220b0e2b186b685771b0427186a683830d540e0422d810218b20e0c6c109c21ad20d1c3410586137c27087ce81a71b0426f86ba81570edc29e406193ae02aa027c14d045900f60e084d5007a013c03082cf09b213740d182bb0bf61d2c1d9826b040e14f430784c301a60b8a15dc061009e068c167803d01620cdc26a82bb11e50b3e030804f007a070417584d50fe21a5c16785fb0fd20ecc273874d04d6081c29e84c305c726c446e88290386240a167c061009e0bac0e087f1007a02c419b84d50fa213a43a682bb829a09ac103817f03f607f41da89b882ff0534135820711f214f2030c1c100c2013c19b85fa80c3013c030817f066e23ca0bfc061009e07043a684e90d61042e038862c80c3013c030810b09b6141c027833702fd07b620b82cf081d05fe26d85550fa5042e03081c1017b21ac3bd4061809e018419b84db0137157c3b94061809e0cdc0e0877b0d2e013c0d18517007a053424d8497093a13543e888870f8a078446985d70bbe1ff41b780e70c3e20842fa8937062a0a740f6824b04e209d43b18223044a02f41ad843905f2026c25884b31136103c29b83d306da03cc030873d04fe0b8c23c81b70e29026e28b852f0d2e09d402a82710ec60a740a6843900620be415f82ad013614dc1e9810b10f5026e26a889b0d2a1e543d8851709360aec29c83e1074a0ebc3f183230e7a0a8c04d809708f205fc4fd87149137121c1f282ba83db)) (q (ReplayFast.packedGroup 6 0x17419b81af93c213242ff41a18342132442f41a18fde132c3f240f78e9a13243a740678d9e1cca02ec54f00ce13fc02e80fb062202c407b81af036215644f083eb06c6015c3b18563004a1cb450181a0835f03dc01281b10ac606bc3a341b1867a019a0d7c24f0e590686167880c81ef0d3c033c55f00cd01fe1b7886280cf17fc2af806701ee22ec19b87d105fa01fc1b78397071a1cf4141827103421d8a03fc05d01ee22ec2a783eb09ee21b403f853d04e2034413c818f048501fe02e80f7117621b40688067075e263c03f873d057e0a0a03fc7e300ba03dc45d886d08aa009406880fb00ce0cdc3e887b10d2a09e4168827b0e2a06dc13f85f30bea201c31b85a711be212c3c083770546024404b8293036212e437c406781ee019c3e882fd00fe09c43b181af01ee01fc139854f11760fac27b886d08aa09f416c89110a710b6602e80d1075e0c0a15fc471101109f63f4805d117603ec012882504f61f8c38a81b704fe27042f9407f80ce1f4417e85fb0a9e017407b88bb07d613dc07d80d1062214ec29e83a5107a024403f844d088e1d8c29781af86de0686446873280ff13dc2a783eb0a7623a413c848d0e7a067413d81a080cf1ec434b854f00ba03dc45d83eb09ee07a418f83b3111614e4139827104ea12343b18055088e14bc1b7873301f6009440685d90bbe17cc2d285b504fe1e0403f81af00d9018e033806302dd06c60a681a18732090a07bc3370abe0094074405d80ba03dc2b186d681ef017445188d30a4a08e40d881150ac61354012880d0ffa17d42b186890f4e1e242ef88210bae039c0db80f680bb01742af834f0db9015e27b827100ad03fe2a0880480bb0f140d088a3007a234c292802506220e6c11c824110da265c40681c70bae177c3fe80e70c3e16a441085f50abe017419c80ff05fa237c49b829104f903fe451880d0ffa17d42ef88210bae039c1e288d30a4a009413c86850f461e14386896d01ef09fc07b80ff038e0984111822502ea16542d78629018e0e2445a405d878a153c1f58525004a1c543d88795036e09fc07980f701fe01743e882fd11be24dc1308223044a05f40ba835b12a501763ca87b10d2e0e6c1e284f70a4a222c1d98275125a0f4c22382f70e7a098441d805c84fb168c130859904460894221835b0ad9098628985150b11068645181a1036200942b18747067a093e3dc87ca8363157c2ff41a1804a0cdc2af834f01d10616412846d053505a60e281c70e7103a607487d0824b0ee429e412185d61cca074c7330f721d3206cc27103f90176184838e804b153c01288b100b901fe07d80d480bb00942a78260804b158c13e802480af14f4259807f01d203c411b822f015e001c0d040258622228c0b4854f004a246412588d307d614f41d282fd007a036418f84c909fe20f4048805700fe1d8c127880d038e175c2ef85dd116a06140ee861f0b5220842ea881506de0c84427893710da115402e834f06c61bcc387893f08ea26a416c405d84f2062412180d1001e063402e81b10afd01fe29e84b30992074c2f58399041e049411b830f0342102c03f405782d2228c17e803d0a9e009448c824b11a60fac29e83a5107a027406c84c90e8e23a40908627072e209413d886d0e921c0422a81b703ce25e415f85d70bba065430f85d5102a0c840c6880300ae0b62090c4b30992048215fc39710da115443e427b872e11e4436416b8ac61d1a0b4c025069e05a42b187ca82d30cf4012416785c211cc4ca4121888e0f34297402584fa157c01240ed8ff61eea012c8a311ea221401e82fd08a2153c46983eb049609e4058874d09ee09ec29e853b074a20f404880ed0ec6093c40681c70bae177c2ee81dd116a187c41085d5004a0dbc4ba884b126e0ab414e85630fb623a40908167096a21b422a844702d21cf423c824282d31ec40688241001e063438a416783fe08140b5821e82430f3c15f40ed8d2e0c7c05887ab0bd60e6410f81690292059c11c8237024208bc1b380ed00a60ef424682c7007e0f4247ac8f50abe1f4247ac5630496153c46983eb111623ce2af87da91a7156445d8563069e1f72462c80b0bae187c40e81c512321daa45fc419057d22ee2ac855f0fdd22b601a857e9147216c1a788a286c7083c2208786861f13dc29e8205033a0554092c007024a131c1b1830e9147158c396489b85fe0c4a3cdc1390f35221e1bf80d48b470b9c4274201863e08042d189168f57074c242821f0bd5114607080d8889b1144226807f845e01fc3d540d981b2037441e488590160274464487d9426079a43dc64f10ef25a4405446f88de1c52427c2e512ea1e8a423c0b11219033e1b380ce82431144090482b839e05e444a482983ce1bfa40dc0030c65204e0e68656849309e4124410f821e1fa2305c45510e6244a242c4fb029a0812036c0db00da182a22cc0d1011d01fe03f8484883f1d8c4068732829f13ec0a7401589b2107a007c015001d10ce2698432858713ec161444588b21112191c4f70645138627b89a0829f081c0a7441f883e2342007c057001d0a4e149895a821f13ec087443389f610ca222c51308890e9e27083a68f7700f44094323841a0c8a101c4fb04051ee627489868f6700f44f447af807a259a340c03d0d010b6600d82d88f5713dc3dd465d807a197220ac03d0829) (q (ReplayFast.packedGroup 6 0xe6434e80050006074c10282630a9e188a16ac677003e00840248043009619e41cc869d000a000c27882d504c60bc216ac6770092010c025867900060b5405880890cee0124021804b0cf208cc278801f00420e6434e800500060bc6311854b0d2d0b5642a84f10d2e007c01083990d3a001400186670412152c311416590420c5a04bc7f90ca606da03fc2d50fb20d4403f40938a9e16aa03fc731061e1fa401e807f0dee025c0db407f863a1f0c0b286bb004a1de418787e90e620b543ec803d025a1c4c19587eb099e0bdc2a3850303ce1fb411f83eb092612542ef85dd104a1b6c41085d50316063401a80370072024c46a83e308da14bc03f89d2812700943bc87310f5a1e44348835701260bc217bc6bb004a1de417b873086570c3c19541658e621f8418781650fd10cae2a887e8863b0b541a187d8849b0274126430f85aa0d3c3ec430389ee223a16ac30f05aa08d418142d5860615743f4831d0d761cc43b085630ef20b540e3832b0f8627dc4e6431d8a9a155c3f585ab0aba1fa418e87ed0ac61de41b7832b0f860d941b385df1042237c3b7436781621cc4405880d0e961d8410584e100ad0d962ab87eb0aba1fa42a689190ac61de41adc21508822692195c55d06921fa218ec31d0aba1fa218ec31d0f860cac35d808f004a1de42ab875686570c0c16a831d0f861cc42b18779046a08fc3b086db0643071c4fb431d8aba1fa426685630aae15343bc87eb0fda16ac1a6823f10da1aec36d80fd066a1aec39887cf110a1d2c1058869122201340d2890d10c90c3e2b187788607155c3f542f78cb220bc40682f1846a1d82175c1c513ed0b860da893885b3026407a80b485ab0d043e742cf923214f204bc659105e105a000c3250642025c00042bf81fa25e2147c097051d09fe01e81c70a22166213ec1b503ca214c0c6427b8a22089444a80bf01821c8a13ac3e9026509ce01e84db0e5509c621380ec84c311ac0c682d507e5093e1eb813f049d094e078832b015d094617e89e712161692127c4ab0bd207ca126c2590d0108be03b8770837706ec0d688448457001c04440d989ee036210fc00707ce0acc4df419f8a9e1f2401286c082371a0c141811b030708ac0cf818280ef1c7c03b86eb069207fe3bd81b983ce1fe4329803d036f10b4281418f807a266a0b6c55d0ef501de1a4877b00ee04a438f877702cb00f40f380858ff2194c42b4077843e1dec0db821f0ef6188c03b818f0e3e07fc042831d0371021638f81e70bbe16a404286cd01061aac03a816502da0cd41a285050ee6243c11741b983ce177c2d480850d9a020c355852f096e142419a8345041e06e2117c77513ce1cea03bc21f0ef6188c042813104860c7428e807500ee07fc29783f5098e0d141d08918843f15741a1877483ff13343bd84d1093106e63ba873b13ce1dca0dbc77d068a12020c9c1e50c72129c25c4171836a25ea0b5c4f3093d040e301841d0bed03ee07280ae81ef04644b140df81be1972067c6590af60bc2033c0670692009450540b3829a1ac4262841280f3075c47f40739192202a033c0250f8a019c03c84f710d617fc28b82370482134413d819308e21cf41d788e90c9201cc44c407980ce1d3443582370e661d8c12687b90fa2009405987c480cf019c1a48025019e019c03c86ef065a03dc38580b1130603ec28b805703fe1d8a07bc02501ee019a07dc0250f8e05ac033c079019e21ac01287c5016217fc39985170e2a13dc13c819308aa202412188e90a76263c22387e3036e079c2ee85d5102a062c40181710fd208bc244806681670cc42ff407980f202cc10f80fb020506be439880281f706bc0dc856301f60d14442872c8373158c0dc421f835e03ec01287430f7a221439441af804a0cd407bc56306721efa059c079019e00942b1821e80f303dc06787150dba17fc0db80fb004a1f143a687b10a2e01e40c984550e66071440585dd01661a042ea825104a606ba124c92513cd087e36983450dad06be0c68037115903de12480cf819e03dc0d78363004a1bbc1a28a0883ff1f0439489bb0f8506c60eb85ca835f158c07b81af068a1eda0d7c0f7004a1f1c0b5c025069e285a07bc0250f8a0d0c2ff40cf804a03dc067874302070d140b540cf819e03dc0d882390ec606bc08141b9868a1f2a081c1cd049a0d3c3968103067a1cac04e85e2835f158c1a28335035e1f2a0d8c0cf0ac6009439487bf04720cdc3b187bd035f09343dc40f7819e17fc3a682390ec61ccc01280790f65033e2b1886b069e1eda05cc7f910161cca03cc7c5013a22da033c27109ee14f429d80cf091a01e43d5405d8a06207c32b40258abe153c012861b0a9e0094452405186ca0f0a012c55f00ba15640d7834f00ba15640d781b10fa20bf42ac87ef0f2a1ec434b8695004a017403380f7034200f41e2805104e209d43b18055101a071c44685d70bbe1ff42bc80e70c3e16a441085f5126e02e42cc822507b60f641ad8801012e030449e8896817300944a482610b0e03ec05c827f037200b2028c4af095a12d413c80b10a7a0ed402887e9108e07fc242821e80a31f4417e803d07ae106c12785d70c6a20344018050849f12bc256853d0a760e9423f824e81ef03dc07487b909921f4a127c4ad096a187c31f83250b261002033c05d0ab2019a0d8c55f0ab2) (ReplayFast.packedGroup 6 0x1f2c40e865303de140c09a8421084e0e643eb40a7838a00f440585170ff2029c32987cb0a0613d420c8421084e14f414187d7076e133c22840a7813a175c3fc881d0c3e194c3b581f311ae140c1fe82f0814b0d8c3ed802f0fba0294101826b01a606f4053420386c61212069c207007a0a2c07981e10bbe1fe42d48653016a140c0488421029a07ea053c23f040e1134134899d060603c40fd80d3029902960e38470805f0d8c3ed87dd0d6e12043798213005e11340de80a70e8e08fc10180a51332034e28b886910de025c21984b5135621b2053c02f089a1f6c01e84850a2e09bc40587f90ca6140c20c8421084e0bc414187d70a7a133c1dc8450805f1f6c109803d046a1d740e380a70e8e202c2eb87f9103a194c2428517005e0a2c069864b07cd00be109803d049607bc09a8437005e05bc20c87ba890b26743ed40a7846a1d740e382130f7e1f6c053828b04d62672053c03d01a6219c04880a70f960bf40f285d70c3e0c941d28303133912061b187db085a00f43ee847988f21964281447f899e11b4436415d836a057223cc82f101a11c611a875c86c70d243df8363004a11ae1aa86b686c70d5419e836288a3059c50a43638fba0d2422887df0d6e16ac3ba87bf09921f2c462874706c6247402b86f3047a045421d81850e1e071c3eb8461141911463ba87bf08d61f5c1aa86b7046a08f408a870f067a1f2c17e84510992247411a8185022a0f5c13f86351005018e214806288d71dd411a811508760cf41aa89f50f961adc228c24d0e8d0dd6154843b13250abe10a83ce832308544be415f8d6e200c16e845d0f121e9c012818503ce1dd42eb85df0bba207430f88210aee17542a1815f042a268c37981c5085212e40da88db04fa116c25288b904c20dd41c286130052163448a415f804a1dd43ef803d108212bc19e87cb05fa057c3a381c50ed5057e135896111c60b3a031c13f07ae071401e87af1016100c2e4809d0132175c2ee82af0c7e15dc303819102be00a42b840038006018a101c0030405034e00180d2829f000c0a7444d80061782221c00311b90f3600183cc852b000c14a42cb80060b2a14cc003053110e600188bc886f000c43f40538006014a21ac11902050cee00b859e85ef0cec17b864486771554012864d069218b217bc2f70c5a0cec31180250692193219dc0b100d10bde058806905ed054627e80a7067605421fdc385033607942ef87fd1042198430485268337128c254861882d70fec0cd407f82d601fa10fc21f00fd046e08d807e88670fec48840b3816601fa0b3c16700fd10c64e2807e885f1ac403f441793ba01fa209c49d00fd103e24f807e8407080c03f440d87f617ea205c83900fd013e027807e85070a0c03f440990e201fa203c43300fd02b6056807e829f053c03f42c3858601fa0f6c1ed00fd1006368807e87cf1ffc03f432d865a01fa158c3fb05610f96480807e87c7241c03f43e1932a01fa1ecc58f00fd0f464c8807e879f1ba403f43cd914e01fa1e1c92900fd0e864ac807e8737241403f4399910201fa1c7c65b00fd052e0a5807e828f051c03f42b3856601fa1c4c40900fd0d9e244807e86cb121c03f432b87ce01fa0a6c14d00fd0c76203807e862f10bc03f42f189e601fa16fc4f900fd0b76276807e85b710dc03f42d5887201fa15ac4fb00fd061621a807e82ab10c403f410387f6055204bc3fb0919012e207807e8093104c03f4043881a01fa011c3fb091500861fd87f4803f0f9403f401d87c201fa002c83f00fd000e010801d0d2e010c0028003001a008c1a4833d0c9a007c34340238cce00741aa86968043007404b401f92d619ca00ec32b0006001402180230042007433981c50a8e17c43ce807f003e11c42368671136a1a3a00fc01f003a1464025852e803f000c2ae868b072a040a00ec01d056a00140018049030a19341af838d001a15242f8801f06de010c4768672803b012416d82df003a010c26e83170a050076011801d117d06161c882d4809301241784103863a0232025c003000a010c0118021096212b426786731316106420981028093010c26e86730092133c3478427131101262af867d0aba1a2c18e8049000621b411a80cd00960a141b282b5030a0b7429a83d286cb0c741d786490c8d06162af867d0a2e21b422a8235008619cc2ae868b03d20612025c5170abe19f4339855d0d16010c40585dd102a08f4338886d08aa08d40f4804b09e623a40c2c18504e21a3a025c04b00fe1234401853f0d1e0ebc41282b4863b0c74195c5510d350c760028003047e0bda17dc3751135007e011801f05f60bf434384f5065d0c5e02188110ce50c3e0e387ba85ab0e7415a4043800a000c021800d061e00140018043001a19dc16a85f104d62154105855d0d2d0b5600280030086153400640438086151c04bc34f0d2d010e00280030be20b5432680430cee0c5c34b855f0cfa09ac3398855007a071c10381e1012e19b218bc021000a007c1a9881b004a19f4105826b03f50c3e2b1862285ab0b541a4869685ab001400182d505ef157c31142d58cee008400f82d503f609ac178c5470d390b5616a86770412000c03442d58cee1a6c16a867d05e2154434b42f18042007c10581fb04d61a742a2834f0d150b562ac869a808719dc0258049008619e416a801f0042))))) (q (q (q (ReplayFast.packedGroup 6 0x25c412a805b0209084638f81c703c217742ea85df104216a438287690b2209f40c5817d04361cec10886ab067a09d43b9810105fa237c48a858d06f5086e0ab81e903bf0d5410d412d899e024c03b852f06de1dc40f385df10420c4c17e8726818f264c14e88790631024e29284bf096e142c28e85190a3616ac1b58529012613fc2a7811504e204b40c8843d07a60f143b887690e0a264c4d281c705a20a74107821903be1cec35582430bae177c12c868101a2039c41080990446089418a831902fa0bfc06384370b620dea138c3750256024c294851b0a3212fc21d82711326002414a43758a3614644c08271812614a425f83748127014404983ff0ef501fe03f827080c701fc031445180fe137a0ddc07f037510de03f856c886b01fc400406d80fe01b2007c07f001d0a4e03f829286f701fc1bd441180fe15aa082c07f020907c603f81f0880f01fc2dc425f80fe097a202c07f124d0ff603f8844864f01fc22f42f580fe1592160c07f05810aa603f85ba808301fc020427b80fe0c9a0cbc07f0c19054603f856e812b01fc04a411180fe15fa077c07f103101461fe81570a5216ac28d85190a3a133c11e898107fe1d8c39981c703ca175c40e80510e9a141c1e14051847a146428d83fd02ae260429484cf07860dac1ff87330a3a1d8c0e3823f0dba1f140f285df1042175c31f85190a360ff40ab823d130214ac29485ab0a2e133c13d8209007a130425f82a907f210642418051026a10d4202804d04ce065c156815105161f444cf811080a3082425b84c301de1d640fe87d100a210e4142899f05ea003213dc3ff0e6614743b181c7047e1b740f285dd0aee175c073823d0e2a146428d83fd02ae2604097852b0a5216ac25b84c3097e133c35e827b05020a2415483f9083205742a6813505e60814129800c84f701fc0e386950f2a0aa41fc8419036a057449c8161026a04e401481fd049609ea1fec5ab07fa151c37c412f800e04ba1fec3fd0a5212fc26782a913a50ffe2a385aa87fb16ac2a386ec821f20c4051810e87a71c7c0c88732878b153c3c5436b862e16aa1b4c36906d6131a1e0c6a3004a1c121a7c10900a50a66185829880ff1c9403f834f0f690ef60aa801d112501fe03f8724849f139c12742cf8a620b3a1d1c3c507450ee61e283bc876b0f141e0400d87a60032089c11300190426084800c871b0e34006438b87160032088c11100190cc6198800c866f0cdc006435186a2003217cc2f900190ece1da800c87630ec400643af875e00321cbc3b300190e561cb800c85e70bcc0064347868e00321a9c39500190d161a9800c86730ce40064343868a0032086c10d00190b9e2ae82e5868600320cac4cf077101fe03f87b10aba003417382e5007a0d4419b83430d5e1e8c3d0802512ea1db40ca8624871f0b7c1598048869f01fc2a887b080ff0d54357807f0eda00941a487a080ff01fc105873f05ce0b9401e83490f420cf43d1887712e901fe03f82dd071e142426684c90f420d3c3da438f80fe06121b1c55704e90d3e1b18275869e003203fc27500fe155c006436385ce0b9401e837d12de0cf43d1407f80fe0d3c3d842758f6a0d8c3d0803d05ce0e3c4278625105e01fc3d88275004a0d54357438f80fe0cf43d8436380fe0d243d8431786861534006407f884201fc25387ba832b20bc0ca407f80fe157c3b6407f807a108403f8643105e15440ca87b485d300f428142758eda065611a880d0ea901fe17282e907fd016600e831713ea01fa006c0590eba09d43ed872d038e0e3c36b800d06921efc19e819481671484059405980b20d8c1188774871f01641b1823b0ee90d8e2ac800c860f08340f7c0a30bd506563e5815f85fa236202cc0590e59053e15a89d880670b54019814e80b3016413a87da814b074c06c405986aa1c3c13a87db00b210ec05240598e1e09d43ed8059014b1f5c00683490f7e21cc0af405980b209d43ed86b70e8e0d243df802513ea1dd202cc1ef038a0034387830704ea1f6c02c87d703be177440a815f06921efa02cc6b7001a118c0e281df0bae177430f85d50a86029437981b5031606340ca85590d6e00343d38689067a0d243e587bf07f6193c44280e100b20412052c0a503721dd2183c00d06aa15443ed41ef83de09d62a8800c83df27b43ed846b140210420dcc9190321049600e84c6814b13fc2a7802f0fbd0036006872c805f055c033400d8fba0d8c01781ef014a0e4428d84d10a5e1f6c0dc800c816710dc0928052801b1bcc16282cd08f6063c182851b09a2108400e8129001a01d426382f1133902960f780a5005e0d8c3ee80b30e8e0e3c379830707fa007c13a87d708da055444943fd871e1bcc3a38a1507fa1f5c47787da87fb13441dcc47307850e3e3a387db0eea2674268803d0a2e202c3fc86530a06106421084270fae059c1c78a1481671f6c3ba803d07721bcc0f387f90ca6140c20c8207133a108427b826b0166238421743b98fb61dd401e842d08f10c1e0e281ef0e1e0d8c3ed8425027e278a141c2b5029a101c183840084e320ac13d420388c209c20f7c0a50eea08f43ee40d390c20fca053c4d10a3627c2052c36311e500be017836311961f6a017c02f0de60d8c0dc87da805f0d8c3ed802f0f7e00f43ee80a50e8e071424280a70496202c3dc85d70ff2) (ReplayFast.packedGroup 6 0x19e0a682d500cd058e0b181c38e3206a62a3804482c71c2c0b181c30a2e06a20e1c131008a06fc38b830310d215740ef83af01f6111c23d41bf8aa201120d4c045030f154438b416382c61c2a0b7c44d00e1058e09880450aa21c5c4448711046a109c1878702828b109c02241318e0a049e2af8044824b0b541e9411f899e0492085c7f91051039643a882c808b011438b855701c9018609f837a808b039402285630e09011637f80e50a9a01840858715099202c42d5804503ce14bc2ef836f067a0d24410870d11be1c2a085c6ff00c2042c3808715047e1b1407280b1069209c419e837f0e1a046643a88de82171c5421d89f481f711b438440e584ea1c5206cc09d0f5d029617e809d10161ebc2eb81350c3e2334024406180c21a8a047c26b059e14fc261851f012e06940fe406186aa1c52022c52d008a1b8c38a86a300c21c1411a82150e06023c38c84411081023e1ad84f109de1c04126870c80c3153c0178718808b1c54296845500c202940f3808f04f208d438183550d4606142ee88150bbe2084388866f123e10a41f784a5008a09ec38583350e19023e0478714814b1c54362823f011f0d541e083490e1501863058710808b242413a4033806e00d4011c1cd00fd000e37c8003023200cc0308023008a2434103808e80471be408c8023006613dc0a28149040e049a030c20704d60182047c9d71121023613588690a7e14841dc40338df2000c06c80330232008c05487ef047a023405487ef0f8a1ccc38a843709a20524103835300e208d40fc81f50ec626ec3f180930a5e263c18283f5098d02360468443011a1fbc0a4826b040e0a2c2ab82d0811b0c4411f808e80e302941a7828a8047046401980d900061be403887c513ae008c1318763011a03943f1843f00cd039639989bb0f3d0236135845e8047081c0fe84f70fe2008c11e81c08047081c0fe84fd0fa20bf44e88733011a008c1b7846b0625023610381fd09ee1fc43f7850d03f6024427e87d1074e0a2c38a87ef0fa2043436e84631385008e27e84f7096e12ec256820703f61ccc14580e501f608d42978763000e1c544dd87e303a611b41b6818700460ed40d482b080e31be408c803301b2000c038808d0216275c10381fb0672047a085c08d040e01140fd84bd09fa2432052c113051502363f78733011a098c3b18439040e08f438a803102de26ec3f1809307ee077a038c6f9023200cc06c8003014a081c038871503f608ec115810a80e301c4052c26b015101c610380a50fc607ec0388476814b1ccc1038469014a1f4427e89d90ec6205c1eb83e90312081c1f7841900ce03dc09840a5863e02940b1826b0a8a1fc20b1c20703f6047e145807101f502960c48525040e0294054c5430fe1029613580a505160434123403380061af401986f902c61be406c81c3089a06fc38a82070152047c401863d046a20bc20f41c383821fc42268269040e13dc30781c3037a049e47d862c823f11dc3f14119800600cc35e40d980061af406c803380661dea06cc6f9040e053416a89d500cf081c1348439089a233a032c36906d900ce2a780670fe1000e37c80d913ae09fc37c80330006001c116824280071be413f862d0e2a11dc3f180330ef6049c3b189bb0066091408f80330ef6153c3f884f7028a046418f832303da083430783650a6e0b540018065048615f42b1800c81b3275c019877b0a9e1fc410681ef13b6036213fc6f904fe00cc3bd854f0fe2046431683070ec608b436e83bf024e0c841a8427f800e269a0e9c47308da00220ccc38d0019049e2b1834510b5030e49b835905520eaa05fc0c3017e0ff208cc33f0232020c04d41198fa2020c3b980a38ac60d12046c26b086d020e1a8855d00670d540468087011a020c39984770fc600cc1eb833f0fa21f1417e822d024e1c544018635014609ac13187f104fe1d8a051c033010611dc3f1808d0f8a08b40938715100618d430f833f0fa20bf4206820d03320d44307809111ee0c92046c08301461d8c04680830e66071c23b87e300660c441df8127136a1c52051c0830c5a074c106811901b208d422f4083867e1f44106808303ae028c39987c511221fc41a8854501021fbc36e899f08d71874417880d05d90efe1df87c488cb1cdc4f587e68887110c22fc1c10fe1110e2a38464886f15742a687f088270be400643d38656051c1c7405b80b604420a7c207029a053a1e2c57510150dd63f98235047e08f43b386e10e6e1c640e381e70bbe16a41e2833d123a0dd413a43c5887606144da87e686f700f446143758ea2279c3ea436b838e08d43b3433989fa10e44728442862b20343ad41df89a20d4c297400583be0012161c2c30146104a08dc46d023502a613480a903f50c061ca852e81830304061843485a30424158c11300a507562808742820707ec0ea810284e310ec4fa87430d5a086e12486b284330a940cbc5fd032d08462b18274825b158c1a140ab815608ba065c56902a102ae38f80ab067a1dcc0f385df1042267c13a40ab8e3e04b4239846d0f1611d422a867b01261b341808239022a071c0f085d7103a0844375820f04321cec35581050ee613bc18480ab0d021054048813504360cbc1b682b10196100210dc339076e27fa055c24b04b202ac3bf4105807a071c0f085d7103a24bc1e48657110a)) (q (ReplayFast.packedGroup 6 0x6240c1403f831200fa070c1890265011623a804481bf00a40d94097834e025a008c2fd039a22143dc897101f203d412a8011022102e607080de81670acc207407185660f8a02bc06700e21af402b84c90172082c48e80b30a2e0c0c1358869071207f40fd81d704a5015e03886bd00ae082c05cc1d30d55015e03886bd0992142402b81a8811f023c43440b38a9a1b0202bc0710d7a0cf41a4805701661aaa02bc6b50d6606c435080710d7a067c4b280570d5202e40228461141e1a9205cc067048202e435241d38ac6019a0d8c06700e21af410784c9079e25f435c80b30ac61aaa059c2350d521a940e381b080e31574033c6a500ce1a9c13a86bd0166133c35c84271315019e13a86bd0d4a135c05984af095a12d40f686c104d6019c10389b100e1019e05984d10d6609d435e81ed0d82076c35a8303074a09ac26786b9084e12b425a803d0d42140c32886590c3e16744a28091040a04d40ae8144809f019c02740b383a609d435e80b303870ffc29740b3838609d435e82350d5207e435c8573016507e611e8203008902ce0e981c303da1b0429482750d7a00f4239846d0b82140c1d7842107ce0bc41688413016507b613a85470d79074e0e183530d660dbc11a81d30d51076e1cb830283a7071c0f085df1042237c19b86b4838709d426b86bc835310ec35c41658ac21af20a0c2550282105208fc7cd0e561f44478874481130bc428b811e800b10b4044805902ca1534002416584ea022205bc33d0f990016044880b04ea059400287c9016e02241e488aa82cb0d2404440b7816e023404440b7811200144f74089811202a621487e2811300140548089000a1fc43f7809307d206842a7877b0f2a04fc00c81e9038608d411e84550ec60114399823f039a096440686dd0bae039c019827c81130fa400287f1083204fc09a80890f8a0c6c17e87330a861fbc0d08093131e0f84297829d06de079c0b285de8113001409f84d30262263c2214005800a02dc04482e50f8a00940adc3510d7902262b180b680eb01d4044412b84820112002c0b704f204fc0d481e902ae001205bc1a9016e0d8c20c812b0efa02ac3c3412b899604fc20c82f1026a0074025836500920ab44208349042e01640ad851702ce04ac0dcc00b00120a5a0adc03d02b604fc09a87c70d7e06e41cc87d282570bc400e804b06ce02cc024823d058a132c42082bd057208fc1448287114102e6190869e816f04fc20c82f1026a06a400e804b06ca0fa43bd831b063e02dc35e8351017204ac3f7834b0e66071411f81da8387070c297412b8a4a04ac17e837d11da1cca095c2c50f8a134c098847d02560efa05cc13f08320bc409a81a9003a012c05b86bd06a20d9439e81950bb502de09a81a907d204fc18d809d02b602dc05c85a4835310a40d441b9813a18020d4c7e306921f0413a833d06aa1f3435c896b00b104b611e89e30089042e085804482070f74222407180e207e429e40a181420cec2d083df027218144a540f187c6111c021405980b21cdc046c54d04e9016602c83550d49016613a8349067a1ca439582fd011a2574078871b00b20ab43fb86250c4215ec403871b05fa04b44f386c7047e185c39a4059825a01644ae871b09d2027439482fd025a13ac39785570e6a145c0e981a90dca08d438e81030c3a1894192819d878e237a081c5e9039a13a404e81f30ed604d431080490c6e0f5425c40f1825a02c4428408d867a0d24096808d0882074c2ab8734811b1cac394812d01620234047871b04a21b1c2ab8882811f13ac105826b011e14cc07883b9059a025c0ce886503fa01ec05740f184d60134078810311210236372872b0e520bf409684eb03721c740f6872f011a04b404e81cd049e20d428789c883db13ac09681b90e3a1b9427280b1087627d438d809d027e07340f985e70b3607b42ab83a5125a1cd20dcc52304ca14ea02cc53103720162046c71b041621a40468985011d04b638f8025025a1ca20fcc3b3089907de118804483eb11840f7c237008907b635283490c9e1ca20edc7330dba1f144fb87d083a708543c341c386c2024c11a81c305e2047c08e81da83870554166801d03860e6c1f2838f0296123a0e1c235071a12440e1854d0fa9070e11a8391071a0e4c0e186c90e361d0c0b489f683870e441c68393059a07340e187c903ee1ca42a487c506aa086a0e1c1c30a9a1cda0e1c96b13ee1a7c37083550a921b720dfc23b0089061e0c386dd0d8e071c1b186df0db21b7426482af036308f44da8044835311840a241878d8e15cc4024145847a0112093c80d073d042e118823d0ec9005600a86e481f7000c3a6407986e210d2022c1a900f21c0402286ff038a042c38581270e0a137438c81b10e1a0bf40df871707d6061c362880b13ee22d43fc836f0ca6140c0a28711099e21b421080fb05e20f9c05983af05a2104a0d8c04502c7157419b413185560554204410b85ce011203cc07902c604c437f86590cbe20bc4068703046a08cc38b83850d8901e609880790dfe00f410386e3036e011207bc093023d01e60e1810b09fa03dc03c85ca821701142a3810b0386074c0c38247008a1c3426d81630262188417e871909ee0c0c07b83a5064a02440d88890838704c413581c2830f04c4022823f030d074e0988045046a061a0b1c1630dfd) (ReplayFast.packedGroup 6 0x20840ce800084db0e94131426b885200f42eb85df0bba187c410881505f6244c25c8327051e0a4a0fcc27510ba023413a84410e3e0d540fc833d0d561cec4b5877280d70be40354269811a2462133c3630ef9025e08a809704c5034606883a2807f034401f40cd81a20332132c531091d045629c811484c714f408a42538a760452128c53f0229093e1d98114849b0d9408a424584de0452121c26d022908fe1db8114847b0d9c08a423784d60452118c5370229089e1788114844b148408a42198a3e04520e8c4f50229041627b811480030ca400040c39266030a00ac01504190096012810481e30dfc07841cf851a08620b3c4cf02cd02ee05d877082cb00f4010822482b3108c3a689e50419054601280bb0ac60b92098c7b90fa104761a487ee822f0ebc08a40d7817600940b2806681ab035406b8037018103c607e80d6800f001c2698423003a0bc407883050a42131c03ac11d06220efc03a40f185ca134c2118131131e176a00bc01700320dec33a40bb8abe08443e240a9872e045204ac4c30cc501c6216898b0e5d014625084a901ae088c01a817902ea0252023c3db02f2073c4aa811702b2062a004c15107fa15a40be81d1044d001e003824d085a02a2003c24d085a001c3a68005046e1dec106874d022a117c11f82ec800f001c267824d085a117a003c423046e10b4126877b047a1064003804700e20ad420489d7052a02b41d08009091e0b34227821e808f093421680070832108c0238242809b06d40e3888d101a101413e82d70bba175417a40478832108c00e82b501e20934216800700e208dc3bd8447091e18b4004c267009a011c1228230800f075c126842d08460ad411b877b003a001c18684c700a2110a003c24d085a001c211815700120f0c05d846e8013093c20c84230012094422582b708110946211801d03ae0ad424d424f83ae106421182b5003a010c1f1844f093501c615a801d05660f94056862d13ae0c2c263844f00e102ae05589a4849b023408a42478c2a1af2122c8e10799090e1d0862c8483079c1064075823a19ac03a423d869208f211fc80b0cfe1a4a11ec43705c908ee1a386bc847305f405f407185be01c20bfc1b102fd08de2a78114846710b43dd4231800e02bc1ec422d8f7a02743a1422b876220ca00ac0150e5d0896413812684371c6c0b487ba817f088c1128175017d083e20e84d911a1066e17e819b1169083602c873282c3058437d4205807a250a0fdc5570df507b62a7877a837f08d43b181c703f5006e511801a836f132426687c6822b04543e488c103d906ce0df801a822b06cc36081b70fe20d142ab81b30d821fcc45481b70fe21cdc08a81c506821f540fdc23f13ee006a0d9c0250efe06cc00d820d03db06dc13a87f0836700943bf8737036e1fc408a81b3070a202c2ef8821115d06ce0db81b30fe106b622e81ac836f15740fd81830d8213fc22187370abe1dfc2ae8115046a1d9c11f801b036e004419b87d4830715741a84115822a1fcc2ab8182836308cc00d4115822a1b0410281ed0a4a06c2102c8a9030507be32c81ef105e049a0fcc919041e269208ac1150dfa0d543f8875101061dfc2b08182810f021c00d41ed886e060a027c207009d0206040801a831308e400d4183822a1d440c187f30aa209d4001418383da1d9c39b81890efe05140c187f1101a1fe43298751022a1bf439b8207007a140c1018421009e1f9a0c1c751022a1bf40c4877f0e6e08fc0a281ed0ece071c4c181830659062608a81890ea107b608a875103f208d43bf81898abe0624001411583da1dfc1028115003608362ab89ac840b07b408a801b0efe08fc0fcc275088507c611f801a822b07b43bf81f10d821cdc08a81f9086e0d341a087c90faa0dac4fb41f9868a1fc421681f883f70b943e441f9831e1cda08ac7f3022a110a0f8c1ed0efe06dc3f98363088506de39b81e70ff2194c01e8525036606dc3f841ed8abe22ca0d6c3850c75068e0da81a2825704ac00d410d821a006a07fc6bf0fa6204c3b240a38eb61c72047c1ad028500be289866480371b1c00d80ff0db9006e00d808d0dc1006e13a83630dbe145c051878703da00bc361843b06aa0d2419e86d90d3e1b4c01286cd00b2006c04786c883db0d8c36f84c90146076e16e8187830a142208ac5570689028e05182170d9a158c1a280a38d3e045410586cd004a1b4c0518342822b1b2434f83490da609d402c833d12d61b52017c275005e028e2b186cc805f09d42ab802f030e1b2c11a86de805f13fc08a86cd0a9e1b8401780a30d3d045602c843d099619a413c821510821b840ed811503da1b7c4d284f109de1b2436a854d068a0d0c34f81050da507b62658215087a21042a186e083b7153c36682350a861b7a0e9c1cd03e106ce3f981b189920dd20d4c467053e0e0c4c683f0834f027409f87ae81cb1bc437d80e50dcd018e4b586f08037100c00d8062833f1f344b586b88237002c0cf405d89ba0172044c5470abe1dfc2ae85510efa11fc28b84cf0a5e11cc3c583af031e157c2a8877d0a8e1dfc28b84cf0842022417882290a7902262af85510efa07bc2a3877f0a2e1064216842102ce1bac044811b0f160c3409482ca833f002417b863283130d0c1a2819e8237062408d418383121192099c189130104be0c4812e81f3))) (q (q (ReplayFast.packedGroup 6 0x208419b87d1113e02fa012c00502ae025413a80fb041a029c34a83370fa206c43b18025017f0b943e240a786a209d435e4005804202fc002408789b610ac28186530c6e19642ce86510c3e118417084b9094a029a002c087012a1cd401e80050df6008421585030cb220bc406810a81cf118413384970bda174c11181a30471023e1138219049a094a043c551000b04d404380e70fde05940a48005004211a437c83110482177440a808e800b0084188816f0df211a41068241007a07142eb85dd103a15dc40a81f3000a0fcc08483c482cb04d43f780e70622021c0a48165140a1be410681e70bba2054010808f92261be401084290f2a083431d81e706f20e1c2ee8577102a0fcc4aa8457055216fc0e78797011e24e20b2c165041905be04e816b86661f420b2c13502921fbc0738087140a1be4010880b0bba20542bb85d7103a00f434a87950622025421489fd08ae0f141bc8387039e24e40dd81f7125e1d8a0a4c1350476039a09ac34301cd042622d82d306f20b840e740e7810e09d43f787c50df20084073820c81f30cf437840e7885206b2043c0f90622039c010820d02121be43ca86950fde021c35e8469085206d431d82670b8e174c0148027031a0b5c01d858b0bfa072415280d282130d0c07cc0e70042083413a86f90f2a1a543f787c508d20d4435e81e70bbe17743fe83371042205433087d10352212c151826a81df030c32740e783660252057c2190e79025e01e82010049025604a855f012a02bc1a88096815f02bc0738094817b0d4403340af86aa02f204ac0af012a020a057c0af0efa1c7c01e80830042109c0f7850281cf156405440b78abe02da068c5c30b0a00aa05bc1e30e3d02be2a880828153054403386be814f136c215820f12aa000204bc15100cd025638f8203004102362148020810702ac3bd4071846e081c041810502120b440a4886703fa02540eb81f9015202ba028c105021a08dc103828b089a093c1318251009b130c10c816b085d008602680210fca09d42a887e2809b00842ab87e4804300843bb856300421ddc2af808c8067112422383e4804300842ae8050804301442a3802105ca1f02010c2350ebe00cc2948051009a1cbc187802100e21d2410381f904aa08dc127823d02dd01c60f883510d721cbc11a875f009a055c04b40518fc603440468145009a14940d087e303e208d43af80510e92110448e405186fe0142026c0a70dea01c435c81450066115429287e30342023405b874901a2247420c872f0f1a1a340f385df0bba16a4410857702020dc4170815d026a0cf450387cd0ebe0bf402640b7811a1f8c03880b681a30d243e040b78e5e0d2419e819f0f81023613a87e280e3029c1aa87e280670234019851900e2077a053c6f50e5e08d43af81c7046501c62ae8070811b01c4397808d095a12c40198519028a08d43af81c7061e08cc20c80210a8e1bd4126843101f102363e080710066146416682c70e5e08d4297875f03e20dbc06881c7061e008445a854705fa093411787cc80e31f8c01985190a4a068429781f1059a0b1c04680d104e900ce03887c1006602361a487e2806701c43e084d10066138c1ce81c280e3149404684b50342151c2ae81f10e5e08d43af81c700e21d2411b82330dea081c0b2842e80e301c439783510d72025e00883370f99023604b808d0a8e1f8a04bc72f0066138c0f882350ebe071c2d5852f072a15743f189f7016d014639781c70f1a1a344fb880b0f9a175c2ef85dd0682039c2d485b510421ae407e861501e224244438037006a129402881eb01de08842cb403383e209bc13c8749012e051411a875f014e1f0439785490fc609640e2878d0d1a27dc40587cd0bae177c1a080e70b6a1ae401980f0812f07c439789f30f8209e43a481c504de146c292827b0fc6068448c852f06c20d7c04b8263022a092c1408681134a27dc048831d065e1f3213dc55d04dd09e6137851b03e21cbc13c81f913e608fc3e087cd046a0c843af42798a9a09be28d8525071a14bc256826f034109c608b81f884df151c08b8263050a104c029426989ba0274281881f03e5095611b810504a503be12a80ee82c7093c226414f8152098a07cc25301f2114a0a3c2370515020637d87e5087e036400e8081071e1f4c26d814705861d3c4c48734828f1bec06c86bf0e6a05443be80e10f75020637d81630fa6051c06c814f06960d443e383bb0101053e0a6874f026a036435f809d09ba140c328881d06f61cd206cc421085a1bec2ae81830d7e053c09a814d0e9e1cd406c83370fa5053e21084270fca007420c838f0fa6157421686fb0d7e1cd40a8877d009e1d3c0a782e50f8d053e26d801d029e0ab40248547044d053e04e887711ad0206040864481c3071c0e28765029e1d3a05fc3e901c1008e12c8023054202fa133c7fd0c7223f20f1c1e30dd508be05481d1022901760e6805c83ff089c1294053848a090c029411b82361e2a0fcc105046e098a091c32b024507d63e287d10ec60c8410640898a06109c044877682db02ac0b641e3815607fa0cec117012d02ae1178267033a1ddc21d8269015506761718275033a11743be81f50ea6118438f833d0ee60c84095419d8e3e07e43758429007a1da4439891309720fcc4aa8275067a129c25282a30ee6078c2eb85df0c3e) (ReplayFast.packedGroup 6 0x20c01a82ec80bb1ff40c9405b80b60154172405b8f8a083402a80fb06a21af43d281c5000a008417e887b0f7225c444285790752097402d40338066150c002403380aa09d402e402587ca00cc1c781a504c9007e00f802480bb00142a782c9010501562a68004804700140118020806b283c0104009844a02ba002c0050aae0022012c2150dcd007e1058002803701c435082150d790026002855d00110056113801f049a012a004c0150012047200ac0050036002439a8035002a1f1c00286bf06fe00943f7808b0bb2169430a8091008e08dc4b040478e9e04643c140358aba0d543f7400980120514012401b801206cc012400f8cb220bc0bf4009802a0014010820d006a003c0238009085206d423082670aae174c34c8799034606340f380370bbe17741a48821102a1f1c4aa845b00bd00662ab87c6801316ac106800f006a008401e805d044e001423081b50852099c24b85d303461e4c0c6818b006e006c0518315038e05e40be81750bae17744988577102a05c425c8019094a002407380c108a2050c06e85bf00de159a023c20d006a003c02387ef000a0e040108469085218ea023c6950f2a08340078035004200142308429008e1af407e824104ce177c2ee85b30ba620842bb881503460b844aa84b907e6116c252801b1212028c0e7837301a9011e05880350042017421481b508c216ac34a8795041a003c113800504ce174c3c9818d031600dc00d80a3062a05e40ba80090bba15dc0b888b901a2050a00dc23500490026230880b0bba205425c84a50aee05c409d842908b606d438385d7038a099c2e9818d006e068c3c985ed092e039c060824b04ae098c00483a506e60d72007c02500360084002805d041a00d402a80790aae10a40da846102ae00f435f880d04ce175c2ee85d3103a15dc40a8047031a062c130816102e20b8406f8175001e00ec497883680f30d54012801b041a01543f78021000a208c4214035800a00d40fd8085006a0084106805d004a001403c82af08c202341fd80e113ee1e0a042c035000a07ec01a8021041a01740128005010a01e415781b10ec60d54043808d8aae06da043c1c7055e12bc25a82270576079441185d7103a021c131842f074a1d3c19e887b0fa5021e12582370e9e0cf407f4079806a01e2042c035004a085403cc7ef0aae001201ac20d00ba089c03c8055006a13240c3802500ba132415786a1000a082c373824901f100d610680fb00aa008403c86bd000a1e5434a80350f8a09240b5403583ce177c31888210b6a16a42eb881d0492071407e837f01e2221c0ee81cb0bde0b641b88035005a04442d685670282032203cc02505da015410681c7109a00144fb884880e3084c10b86f880bf0dfc3c7807880bb005401081af0419015e48c835a80ab07c4012402d8b0218ac01683ad00be0f2a026c227061208fc159832e805f041402b4025804a158c0024025810600562ae80058042025400285ab002a02140a282350146009407982d100e20a1405f80870042106c40789bb041a1c6c39580cf0a05009600a802f000a16ac04a804d03be0094145844d037a093c12882630866089a012c095000a013404285ab005e005402a83310686008411a80a3028a092c02e802502690176106874d02de1a02026c095000a16ac017801500aa0214026802080ab07e40b18146809b07c411a80a3028a055c2d5804d017e0a2c22681bd049e094413184ad1232089c20d8433137603a4297872b14361ca2026c145046a092c02684ff00a9013612582350146051410689bb044e013402ac33700b9013616d89a4802b00142d58095004205140f882350146013405f801503f20e9402a84ff004a09cc1a880670216077c22a8108802b02540028021028a01541018014810f08f40ff4015800a16ac04a808d03be11540428055009a02fc0a280210dca1c843958015010e089c136408d810a02540028055004a008427f85ab009a02fc11a81f10146051410d810b039a0e9408f898b04c609a4372813f044d01561728095000a0d440338021046a07c4051814504ea029a026c021000a025411a80a3028a092c11b805300aa01340128205017a140c3288659103a20bc2ce880d0dca1c8438d82e103a5013604a805300aa08dc1258005046a07c40a282750099021605e8004809b008405186f90f2a1a54106808d02d2039a017c2e5012a00142d58281017e08d4010808502ae07c4051804d0426019c103821500ba03a401282050a06080c32886530e361cac394861f100e073412b809d05fa251401780c281d31f44106874d00221f1202ec0e908c2109c076805d0e39025e3b187d1041a1d3404b87c4826b080c02ec71b00ba1caa093c7d1041a1d3408c87c4810b00142d580950042021411b820b041207e405f8067074a01340f8823501460b9408541098a061964329882f0c6e20341f681090dc9042e01080a7004a09cc2818659105e203437287210213021c39540a78df21e5434a820d0f8a09040da84610bae177c2028821126902161a88275043901360028145012900962138020800b02540028025046e081c0388147089a093c128804d03f100960128021014e1cd41018021012a00943a78735014e13740fb8085024d02fe0e8814e814f09d43f740258aa200140ab827501f60834012880b0bbe)) (q (ReplayFast.packedGroup 6 0x8c0cb4007800e00040c2805d123a0352003c0010012001c13a400986aa0002003c00100b20cf400385570e9e1afc4b587d2800f008400c4001801a002c00980150012001c0058003000200340da820d00421f143ca8695046a1d8c0128455012a0d5c202815a804b001c005800302ae0024000812f014200340498065056a008400e852f00de0e3414a89d7043e02b200ac00d0002002c0f88012801b002c3a0800b041a000401087c5004a08d43b181c7002a27dc00640258012001c0058003000206d410680210f8a07a400e86bd002a079c1bf80fd057e02842ef85dd018600a401385a90b6a20842ea8455048e221c484899f0316036c2fc817300d900560f88000801300040058009028a004e1a880ce8013008400587c500120dfc1068001008a007405080c2801304ac000c00100161fbc0048350801b002c42440098016156c0058007056a016c2a282368003002c3f7820d00421f14009850b002a079c3fe86610002118c42c40018016083400a86bd00421f14003800303ce1ff433085dd0baa177c41085d70c3e142c2ab80cf007a1e540868463036a150c293818b031a06c4004833706de1d8c17987d10002003200ac4af0aae002c06780070a86015400480c90139004e00587ef0aae083401087c5002a079c2ef88210026227c3d240138016083435e80210f8a001c00181e70bba17542ef88210bae187c2ab80cf007a1e5415a8463036a150c0c5818d046e06c419b82630ec61f44000c3a502f20bf44258013000100562ab800b041a001c06780210f8a00542a1823703ee02fc3b187d1038e057a00ac00b0366033a005c025000e002c060804103c615841a8400b8042009400580d70e3e002c00382b5014202e42a381e3029a02bc00a88e10372031c1868090804b002c003804f017205142a38237011e157402a81328017154439a80d9031d001e005835100160cdc0508007041a008435e874d007a1f140128227003a02943e8402580160d44003820d0d7a002c010802506de0cdc09340258142001c0f6802f012601943a6801d046a14bc3b1802504b204c2017c1c1000f002c0038547006202dc01f822701260194021804b005e09dc1278115049a0a6c1c6822b061a0122025c205020e0cdc01080bb0082202c2ef87f91042194c04d855f11be0dbc04440418abe1c7a01fc09300ca01c418040318016001c2a38031014202e411a802f00a6090c08982f9113a00bc113809300ca0074020804b053608c40cc403183e2051404982d50086028c1688235005e0914029844d007e00c4035402f844e024c0328263011e045c14d4007805e001c2a8874f0df60714119402f8aa21cd2003c1570aa2001a005c55d0a9a089c01a809300ca008400e80a1017201a403a804d03ea0f9404f802f049a002a026c55d041a01a403a80210f8a0dfc3a681c50a9a00d403f809503ea013403e812500f618b2017c0a105660c2401740758aba00d40f8874080d31574106874d00ea00843e280a700d20bac3e84075804215743e280a706fe083401a874d00ea04643e840a7831200d203fc2d5014e0a742de407d85be0c24063407585be049414c80750c59010e113823d008501d60ec80c680d30b7c034402f803a00ba024c07f059500be0248123005d01a600e80a10165016e10489d7021d010e0a580b08083028400a40358aba176a017c01d0092054c021402186960d2401a8021008200bc02d815100d2024c06581e280d3010401a81450126032c097806880b700d40108041005e016c2ae820c80b70ad403e404185ce034c3f74021806a0ad401080dd008100d60698317044e00d43f78041818a02541828075018d00d618b822700b6007401a80930aba019c0ef8071010a054403b823503e20a6c08b804104c6192407580d080fb007404981df010e045c02082630c92054411480eb00fa1c7c06681f0806b00d4069874f038a08cc00340dd8a920b9206ac2110155034e2ab82e481a301f406640cf8d7a05443bd40218a860082040c07f0f5100862a387ee800f00840404005800e0012065c283000901160228004819311bc00240c781ee0012062c3bd0009024e04980048187031c00240c18586001205ec191000902e60ca80048163102c00240af882e001200ec01d0009029e1f080048147059c00240a182aa001204fc3d1000902761e18004812b263c002409188020012046c02112ad022e0108406810f1844002408588da001203fc129000901e601082a680e311cc002406f87f20012032c4cf0009017e21d800480bb132c002405b89a6001202ac22504e1013e0278004806b00d439a4041800a134c112811707160c1403240358aa20832010c3e9000b00142a680208057257c0504021800a008401580338a9e020a010c021000a09d40a281c10057151c0024021800a151c010402382ee05ec06540218042015413a4021800a150c106805b0fde00142a78083006a0bb401987950d2a008c0108461036a01742e9818d006e062c3c985ed000a071c406817502f201fc2ee825b0aee11444bd4023804211840da805d0ba6063401b818b0f26068c2f68429000a202c0e285c9092e034c2eb85dd027604dc40e8577102a22e422d80230302173c2e885cd0b0615a402082c104be00ac04f80c501ea02e407140358042118410680050a9e) (q (ReplayFast.packedGroup 5 0xc2a38032800f000c03b400580020b340ce4003800609d4000800300b2001c19e814500ca017c48e80050a9a002c02b800d036a108c007837f03ce00242ef85530e8900360028003067a13fc009801a801323ac00040058002000c003833d00be0d541a4814500ca24743598743045a153402b86ef027e108c03085c502b9000e00283510005001600180070aba08341a5833f0f8a06fc3e8400380020014172800703e20514033809300ca002434a8795041a1f1411a8763038e00340018423036a079c09685df0bba04f409c85b5104215dc17080df0116257c1b783770a5e1154202400d800200241068007000a08d43b181f1028a0b943e280670e9a056400887a480130004003800505ca00242108547066e0034000809304e2136403285030cb220bc11a8941061e021c50e872a801b000426c87290a0608d40d5400980021364003800500ce0b942a384210a06194432c86530caa187c417857b100e075419b80090e36078411a8168801300040f8814510160b6411a871d0e56040c0064005800e07c4002855d041a1f141bf8009118e1f42004c001000e15340f880050aba1f141bf86bd028a083401e80fd0f2a0c7c00481e90006108c0f381cb0bb225e42ef82350c82169401385b50ec600ac30a400980021f141bf86bd041a03f43a6812102b217640e280730bbe18bc45a81dd013216d44108008800b000400381f1028a15743ca86bd041a03f419987d1049203ec00281e712f2175c2ef85dd046a009c01485a90aee1d8c05a815d0f3604f4208400f83e2001a006c2fd01dd001e003800d06a1001e003845905ca003601a8059000e155c00687c706fe00d4007820b008d003e01a805f0a9a002a006c3490069002617f80f1063200dc01c802d0b6e01e2003c00706aa001c00482748017017448c850880130004003805f00ba01642a68919123a02f419e83490012155c35f874f034e1f4a004c0e50ddd001e01a8351000200d400387ef0d7a08340d9800908c606d421183370fa20b943e281e70336177c2ee8383104215dc2ea884b1272037c0c6808d124200ea004c6f9000602040d88337012d001e01a85510e6a000400486fb084a001a004c0090e9e151c028400985de0002003c00f05d1000600080d500020b740c2805d000e076c02c8145004202f4105827506aa00740f8833d00160dfc06185d9039611542f285a5002e003407e8615002606d40f381011256177c2ee85b510421754443829106320dc40d1818b01b60022009c05909fe018c00f400d8d4e0bac35a400b8002001c02e81db00b2082c0f8833d004209d41aa86b30f7a09243a1400980f2) (ReplayFast.packedGroup 2 0x2158c0028003010500061a88000800b060c000c0050002155400380a90001001e2ae80058006000410880ce80030004001800b01561dec21084d900121c7c2a8877d012600fc00380650176140c473865906de20bc297880b010a1cec08280050235002e001816c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485729 : (runProg 6 (evenMask 217) (s2485729,get4 s2485729 0) p2485729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h64 h74 h82 h94 h100 h108 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2485729 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1391,Z2616,Z3644⟩,⟨(R u74 Z467 74),(R u94 Z1633 94),(R u56 Z2807 56),Z3920⟩,⟨Z776,(R u57 Z2074 57),(R u64 Z3057 64),Z4000⟩,⟨(R Z1049 u5 5),Z2345,Z3352,Z4085⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1461,(R u56 Z2652 56),Z3718⟩,⟨Z519,Z1731,(R u57 Z2924 57),Z3940⟩,⟨(R u65 Z849 65),(R Z2191 u44 44),(R u121 Z3143 121),(R Z4020 u90 90)⟩,⟨(R u71 Z1171 71),Z2375,Z3427,Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1546 94),(R u100 Z2693 100),Z3786⟩,⟨Z605,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3959⟩,⟨Z928,(R u108 Z2259 108),(R Z3262 u128 128),Z4040⟩,⟨Z1220,Z2433,Z3501,Z4134⟩⟩,⟨⟨(R u71 Z362 71),Z1579,(R u56 Z2766 56),Z3876⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),(R u57 Z3011 57),Z3979⟩,⟨(R (R Z996 u18 18) u28 28),(R u101 Z2307 101),(R u64 Z3283 64),Z4060⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3570,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1426,Z2627,Z3661⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 Z1644 94),Z2850,Z3925⟩,⟨Z794,(R u121 Z2102 121),(R Z3100 u128 128),Z4007⟩,⟨Z1076,Z2353,Z3372,Z4089⟩⟩,⟨⟨Z158,(R u94 Z1474 94),(R u56 Z2660 56),Z3746⟩,⟨Z531,(R u100 Z1750 100),(R u57 Z2928 57),Z3944⟩,⟨(R u82 Z894 82),(R Z2195 u44 44),(R u94 Z3193 94),(R Z4025 u90 90)⟩,⟨Z1177,Z2401,Z3437,Z4119⟩⟩,⟨⟨(R u71 Z327 71),(R u94 (R Z1552 u90 90) 94),(R u101 Z2732 101),Z3830⟩,⟨(R Z625 u5 5),(R u101 Z1896 101),(R u121 Z2973 121),Z3963⟩,⟨Z948,(R u108 (R u100 Z2263 100) 108),(R u64 Z3270 64),Z4044⟩,⟨(R u57 Z1244 57),Z2439,Z3512,Z4139⟩⟩,⟨⟨(R u71 Z370 71),Z1585,Z2771,Z3897⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57),Z3983⟩,⟨Z1004,(R u101 Z2320 101),Z3321,Z4065⟩,⟨Z1341,Z2541,Z3579,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1430,Z2643,Z3668⟩,⟨Z493,(R u37 (R u1 Z1677 1) 37),(R u56 Z2863 56),Z3929⟩,⟨Z803,Z2117,(R u57 Z3118 57),Z4011⟩,⟨(R u7 Z1135 7),Z2361,Z3384,Z4093⟩⟩,⟨⟨(R u100 Z186 100),(R u94 Z1528 94),(R u100 Z2676 100),Z3762⟩,⟨Z546,(R Z1788 u36 36),(R u121 Z2932 121),Z3950⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u108 Z2250 108),Z3211,(R Z4029 u90 90)⟩,⟨Z1193,Z2412,Z3449,Z4126⟩⟩,⟨⟨(R u71 Z332 71),Z1558,(R u101 Z2742 101),Z3858⟩,⟨Z652,Z1905,(R u121 Z2978 121),Z3970⟩,⟨Z961,(R u108 (R u100 Z2267 100) 108),(R u64 (R u56 Z3275 56) 64),Z4049⟩,⟨(R u57 Z1254 57),(R u108 Z2468 108),Z3524,Z4144⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1592,Z2788,Z3902⟩,⟨(R u71 Z749 71),(R u56 Z2031 56),(R u121 Z3029 121),Z3991⟩,⟨Z1023,Z2330,Z3328,Z4070⟩,⟨(R Z1364 u28 28),(R (R Z2566 u18 18) u58 58),Z3613,Z4166⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1440,Z2647,Z3710⟩,⟨Z499,(R u101 (R u65 Z1703 65) 101),(R u57 Z2920 57),Z3935⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3136 121),Z4016⟩,⟨(R u71 Z1163 71),Z2370,Z3390,Z4099⟩⟩,⟨⟨Z267,(R u94 Z1536 94),(R u100 Z2683 100),Z3778⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u108 (R u100 Z1849 100) 108),(R u121 Z2936 121),Z3954⟩,⟨Z921,(R u108 Z2255 108),(R Z3258 u128 128),Z4034⟩,⟨(R u56 Z1200 56),Z2424,Z3469,Z4130⟩⟩,⟨⟨(R u7 Z336 7),Z1566,(R u56 Z2757 56),Z3864⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),(R u57 Z3001 57),Z3974⟩,⟨Z977,(R u37 Z2278 37),(R u64 (R u56 Z3279 56) 64),Z4056⟩,⟨(R u121 Z1280 121),(R u57 Z2493 57),Z3564,Z4148⟩⟩,⟨⟨(R u65 Z424 65),Z1606,Z2799,Z3908⟩,⟨Z769,(R u100 Z2055 100),(R u121 Z3039 121),Z3996⟩,⟨Z1028,Z2339,Z3337,Z4074⟩,⟨Z1385,Z2588,Z3632,Z1385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1392,Z2618,Z3645⟩,⟨(R u74 Z470 74),(R u94 Z1634 94),(R u56 Z2811 56),Z3922⟩,⟨Z777,(R u121 Z2093 121),(R (R (R Z3076 u28 28) u44 44) u58 58),Z4001⟩,⟨(R Z1070 u69 69),Z2346,Z3353,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1469 u30 30),(R u56 Z2654 56),Z3722⟩,⟨Z522,Z1732,(R u57 Z2925 57),Z3941⟩,⟨(R u65 Z851 65),(R Z2192 u44 44),(R u121 Z3144 121),(R Z4021 u90 90)⟩,⟨(R u71 Z1172 71),Z2377,Z3432,Z4116⟩⟩,⟨⟨(R u71 Z319 71),(R u94 (R Z1547 u90 90) 94),(R u37 Z2719 37),Z3792⟩,⟨Z609,(R u101 Z1889 101),(R u121 Z2941 121),Z3960⟩,⟨Z943,(R u108 (R u100 Z2260 100) 108),(R u64 (R u56 Z3266 56) 64),Z4041⟩,⟨Z1225,Z2434,Z3505,Z4135⟩⟩,⟨⟨(R u71 Z365 71),Z1580,(R u56 Z2768 56),Z3877⟩,⟨Z728,Z1957,(R u57 Z3012 57),Z3980⟩,⟨(R u82 Z997 82),(R u101 Z2313 101),(R u64 (R u56 Z3284 56) 64),Z4062⟩,⟨(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R u121 Z2519 121),Z3572,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1427,Z2633,Z3663⟩,⟨(R (R u74 Z489 74) u90 90),(R Z1657 u128 128),(R Z2853 u120 120),Z3926⟩,⟨Z799,(R u121 Z2106 121),Z3105,Z4008⟩,⟨(R (R Z1098 u18 18) u30 30),Z2356,Z3375,Z4090⟩⟩,⟨⟨(R Z163 u36 36),(R u94 Z1475 94),Z2662,Z3752⟩,⟨Z535,(R u100 Z1752 100),(R (R u57 Z2929 57) u58 58),Z3945⟩,⟨(R u82 Z897 82),(R u108 Z2203 108),(R u94 Z3194 94),(R Z4026 u90 90)⟩,⟨Z1182,Z2406,Z3439,Z4121⟩⟩,⟨⟨(R u71 Z328 71),Z1553,(R u101 Z2734 101),Z3833⟩,⟨Z632,(R u101 Z1898 101),(R u121 Z2974 121),Z3964⟩,⟨Z950,(R u108 (R u100 Z2264 100) 108),(R u64 Z3271 64),Z4045⟩,⟨(R u57 Z1245 57),(R Z2457 u44 44),Z3515,Z4140⟩⟩,⟨⟨Z386,Z1586,Z2772,Z3898⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z3026 121),Z3984⟩,⟨Z1005,(R u101 Z2322 101),Z3322,Z4066⟩,⟨Z1358,Z2544,Z3589,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1437,Z2644,Z3670⟩,⟨Z494,(R u37 (R u1 Z1678 1) 37),(R u64 (R u56 Z2870 56) 64),Z3930⟩,⟨Z804,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3123 57),Z4012⟩,⟨(R u7 Z1139 7),Z2365,Z3385,Z4094⟩⟩,⟨⟨(R u100 Z187 100),(R u94 Z1529 94),Z2677,Z3763⟩,⟨(R (R Z567 u10 10) u28 28),(R u100 Z1799 100),(R u121 Z2933 121),Z3951⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u108 (R u100 Z2251 100) 108),Z3251,(R Z4031 u90 90)⟩,⟨Z1194,Z2414,Z3454,Z4127⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1559,Z2748,Z3859⟩,⟨Z667,(R u37 Z1910 37),(R u121 Z2980 121),Z3971⟩,⟨Z964,(R u108 Z2268 108),(R u64 Z3276 64),Z4050⟩,⟨(R u121 Z1274 121),(R Z2485 u128 128),Z3530,Z4145⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1597,Z2796,(R Z3904 u90 90)⟩,⟨Z758,(R u100 Z2048 100),(R u121 Z3036 121),Z3992⟩,⟨Z1024,Z2333,Z3331,Z4071⟩,⟨(R Z1365 u28 28),(R (R Z2567 u18 18) u58 58),Z3615,Z4167⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1441 u90 90),(R u56 Z2648 56),Z3713⟩,⟨Z500,(R u101 (R u65 Z1704 65) 101),(R u57 Z2921 57),Z3936⟩,⟨(R u82 (R u65 Z843 65) 82),(R u108 Z2154 108),(R u121 Z3137 121),(R Z4017 u90 90)⟩,⟨(R u71 Z1165 71),Z2371,Z3401,Z4100⟩⟩,⟨⟨(R Z269 u5 5),(R u94 Z1540 94),(R u100 Z2687 100),Z3780⟩,⟨(R u108 (R u74 Z576 74) 108),(R u108 (R u100 Z1852 100) 108),(R u121 Z2937 121),Z3955⟩,⟨Z922,(R u108 Z2256 108),(R Z3259 u128 128),Z4035⟩,⟨(R u56 Z1201 56),Z2427,Z3477,Z4131⟩⟩,⟨⟨(R u7 Z339 7),Z1569,Z2760,Z3866⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),(R u57 Z3002 57),Z3975⟩,⟨Z980,(R u37 Z2285 37),(R u64 Z3280 64),Z4057⟩,⟨(R Z1282 u90 90),(R u57 Z2497 57),Z3566,Z4150⟩⟩,⟨⟨(R u65 Z427 65),(R u64 Z1615 64),(R Z2802 u120 120),Z3909⟩,⟨Z770,Z2064,(R u121 Z3040 121),Z3997⟩,⟨Z1030,Z2340,Z3339,Z4076⟩,⟨Z1388,Z2594,Z3633,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1393,Z2619,Z3647⟩,⟨(R u74 Z473 74),(R u94 Z1635 94),(R u56 Z2813 56),Z3923⟩,⟨Z782,(R u121 Z2096 121),(R u108 Z3086 108),Z4002⟩,⟨(R Z1072 u69 69),Z2348,Z3357,Z4087⟩⟩,⟨⟨Z141,(R Z1470 u30 30),Z2656,Z3724⟩,⟨Z525,(R Z1734 u36 36),(R u57 Z2926 57),(R Z3942 u90 90)⟩,⟨(R u65 Z853 65),(R Z2193 u44 44),Z3158,(R Z4023 u90 90)⟩,⟨(R u71 Z1174 71),Z2382,Z3433,Z4117⟩⟩,⟨⟨(R u71 Z320 71),(R u94 (R Z1548 u90 90) 94),Z2722,Z3805⟩,⟨Z612,(R u101 Z1891 101),(R u121 Z2943 121),Z3961⟩,⟨Z945,(R u108 Z2261 108),(R u64 Z3267 64),Z4042⟩,⟨(R u57 Z1239 57),Z2435,Z3508,Z4137⟩⟩,⟨⟨(R u71 Z367 71),Z1583,(R u56 Z2769 56),Z3881⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57),(R Z3981 u90 90)⟩,⟨(R u82 Z1000 82),(R u101 Z2316 101),Z3318,Z4063⟩,⟨(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),(R u121 Z2525 121),Z3574,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1428,Z2641,Z3665⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u37 (R u1 Z1666 1) 37),(R Z2855 u120 120),Z3927⟩,⟨Z800,(R u121 Z2109 121),(R u57 Z3106 57),Z4009⟩,⟨(R (R Z1102 u18 18) u30 30),Z2358,Z3380,Z4091⟩⟩,⟨⟨(R Z164 u36 36),(R u94 Z1476 94),(R u56 Z2665 56),Z3756⟩,⟨Z538,Z1765,(R u121 Z2930 121),Z3947⟩,⟨(R u82 Z903 82),(R u108 Z2205 108),(R u94 Z3202 94),(R Z4027 u90 90)⟩,⟨(R u56 Z1189 56),Z2408,Z3443,Z4122⟩⟩,⟨⟨(R u71 Z330 71),Z1554,(R u101 Z2738 101),Z3841⟩,⟨(R Z646 u69 69),(R u101 Z1901 101),(R u121 Z2975 121),Z3965⟩,⟨Z952,(R u108 Z2265 108),(R u64 (R u56 Z3272 56) 64),Z4047⟩,⟨(R u57 Z1248 57),(R u108 Z2462 108),Z3519,Z4141⟩⟩,⟨⟨(R u1 Z398 1),Z1588,Z2784,Z3900⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z3027 121),Z3989⟩,⟨(R u82 Z1011 82),Z2325,Z3324,Z4068⟩,⟨Z1361,(R Z2562 u58 58),Z3593,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1438,Z2645,Z3707⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),(R u64 (R u56 Z2877 56) 64),Z3933⟩,⟨Z811,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3124 57),Z4014⟩,⟨(R u7 Z1143 7),Z2367,Z3386,Z4097⟩⟩,⟨⟨Z261,(R u94 Z1530 94),(R u100 Z2681 100),Z3775⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1817,(R u121 Z2934 121),Z3952⟩,⟨Z917,(R u108 Z2252 108),Z3256,(R Z4032 u90 90)⟩,⟨(R u56 Z1195 56),Z2418,Z3456,Z4128⟩⟩,⟨⟨Z334,Z1564,Z2753,Z3860⟩,⟨(R (R Z675 u10 10) u30 30),(R u37 Z1912 37),Z2999,Z3972⟩,⟨Z966,(R u108 (R u100 Z2269 100) 108),(R u64 Z3277 64),Z4054⟩,⟨(R u121 Z1276 121),Z2488,Z3531,Z4146⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1598,Z2797,Z3905⟩,⟨Z759,(R u100 Z2050 100),(R u121 Z3037 121),Z3993⟩,⟨Z1025,Z2335,Z3333,Z4072⟩,⟨Z1378,(R u82 Z2574 82),Z3616,Z1378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1444 u90 90),Z2649,Z3715⟩,⟨Z503,Z1712,(R u57 Z2922 57),Z3938⟩,⟨(R u82 (R u65 Z845 65) 82),(R u108 (R u74 Z2156 74) 108),(R u121 Z3138 121),(R Z4018 u90 90)⟩,⟨(R u71 Z1167 71),Z2372,Z3408,Z4101⟩⟩,⟨⟨Z288,(R u94 Z1541 94),Z2688,Z3783⟩,⟨Z599,(R u108 (R u100 Z1853 100) 108),(R u121 Z2938 121),Z3957⟩,⟨Z924,(R u108 (R u100 Z2257 100) 108),(R Z3260 u128 128),Z4037⟩,⟨Z1213,Z2430,Z3483,Z4132⟩⟩,⟨⟨(R u7 Z340 7),Z1571,(R u56 Z2764 56),Z3868⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),(R u57 Z3003 57),Z3977⟩,⟨(R (R Z992 u18 18) u28 28),Z2299,(R u64 (R u56 Z3281 56) 64),Z4058⟩,⟨(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),(R u57 Z2499 57),Z3568,Z4151⟩⟩,⟨⟨(R u65 Z430 65),(R u64 Z1616 64),(R Z2803 u120 120),Z3910⟩,⟨Z771,(R u57 Z2067 57),(R u121 Z3041 121),Z3998⟩,⟨Z1032,Z2341,Z3341,Z4077⟩,⟨Z1389,Z2604,Z3635,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1425,Z2626,Z3651⟩,⟨(R u74 Z479 74),(R u94 Z1643 94),Z2843,Z3924⟩,⟨Z790,(R u121 Z2100 121),(R u108 Z3098 108),Z4004⟩,⟨(R Z1074 u69 69),Z2349,Z3359,Z4088⟩⟩,⟨⟨Z155,(R Z1472 u30 30),(R u56 Z2658 56),Z3733⟩,⟨Z529,(R Z1735 u36 36),(R u57 Z2927 57),Z3943⟩,⟨(R u82 Z891 82),(R Z2194 u44 44),(R (R Z3183 u30 30) u58 58),(R Z4024 u90 90)⟩,⟨(R u71 Z1175 71),Z2388,Z3434,Z4118⟩⟩,⟨⟨(R u71 Z321 71),(R u94 (R Z1551 u90 90) 94),(R u101 Z2729 101),Z3823⟩,⟨(R Z621 u5 5),(R u101 Z1892 101),(R u121 Z2945 121),(R Z3962 u90 90)⟩,⟨Z947,(R u108 Z2262 108),(R u64 (R u56 Z3269 56) 64),Z4043⟩,⟨(R u57 Z1242 57),(R u64 Z2438 64),Z3509,Z4138⟩⟩,⟨⟨(R u71 Z368 71),Z1584,Z2770,Z3896⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3014 57),Z3982⟩,⟨Z1001,(R u101 Z2317 101),Z3319,Z4064⟩,⟨(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3578,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1429,Z2642,Z3666⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u37 (R u1 Z1672 1) 37),(R Z2856 u120 120),Z3928⟩,⟨Z801,Z2112,(R u57 Z3112 57),Z4010⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2359,Z3382,Z4092⟩⟩,⟨⟨Z184,Z1499,Z2675,Z3759⟩,⟨Z541,(R Z1787 u36 36),(R u121 Z2931 121),Z3949⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2222,(R Z3205 u128 128),(R Z4028 u90 90)⟩,⟨(R u56 Z1191 56),Z2411,Z3446,Z4123⟩⟩,⟨⟨(R u71 Z331 71),Z1555,(R u101 Z2740 101),Z3854⟩,⟨(R Z647 u69 69),(R u101 (R Z1904 u69 69) 101),(R u121 Z2977 121),Z3967⟩,⟨Z958,(R u108 (R u100 Z2266 100) 108),(R u64 (R u56 Z3273 56) 64),Z4048⟩,⟨(R u57 Z1253 57),(R u108 Z2466 108),Z3521,Z4142⟩⟩,⟨⟨(R Z410 u10 10),Z1589,Z2786,Z3901⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3028 121),Z3990⟩,⟨Z1021,Z2329,Z3327,Z4069⟩,⟨(R Z1363 u28 28),(R (R Z2563 u18 18) u58 58),Z3610,Z4165⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1439,Z2646,Z3708⟩,⟨Z497,(R u101 (R u65 Z1698 65) 101),(R u57 Z2919 57),Z3934⟩,⟨(R Z833 u18 18),(R (R Z2142 u10 10) u58 58),(R u121 Z3132 121),Z4015⟩,⟨(R u71 Z1161 71),Z2369,Z3388,Z4098⟩⟩,⟨⟨Z264,(R u94 Z1535 94),Z2682,Z3776⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u108 (R u100 Z1846 100) 108),(R u121 Z2935 121),Z3953⟩,⟨Z919,(R u108 (R u100 Z2254 100) 108),Z3257,(R Z4033 u90 90)⟩,⟨(R u56 Z1197 56),Z2420,Z3463,Z4129⟩⟩,⟨⟨(R u7 Z335 7),Z1565,(R u56 Z2754 56),Z3861⟩,⟨(R (R Z678 u10 10) u30 30),(R u37 Z1914 37),(R u57 Z3000 57),Z3973⟩,⟨Z970,Z2276,(R u64 (R u56 Z3278 56) 64),Z4055⟩,⟨(R u121 Z1277 121),(R u57 Z2490 57),Z3563,Z4147⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1600,Z2798,Z3906⟩,⟨Z764,Z2052,(R u121 Z3038 121),Z3994⟩,⟨Z1027,Z2336,Z3335,Z4073⟩,⟨Z1384,(R u82 Z2580 82),Z3620,Z1384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1446 u90 90),Z2651,Z3716⟩,⟨Z505,Z1729,(R u57 Z2923 57),Z3939⟩,⟨(R u82 (R u65 Z847 65) 82),Z2170,(R u121 Z3142 121),(R Z4019 u90 90)⟩,⟨(R u71 Z1169 71),Z2374,Z3424,Z4102⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u94 Z1542 94),(R u100 Z2689 100),Z3784⟩,⟨Z602,(R u100 Z1867 100),(R u121 Z2939 121),Z3958⟩,⟨Z926,(R u108 (R u100 Z2258 100) 108),(R Z3261 u128 128),Z4039⟩,⟨Z1219,Z2432,Z3500,Z4133⟩⟩,⟨⟨(R u7 Z341 7),Z1572,(R u56 Z2765 56),Z3875⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),(R u57 Z3010 57),Z3978⟩,⟨(R (R Z994 u18 18) u28 28),(R u101 Z2304 101),(R u64 (R u56 Z3282 56) 64),Z4059⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3569,Z4152⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z1627 u28 28) u30 30),Z2806,Z3914⟩,⟨Z775,(R u57 Z2070 57),Z3052,(R Z3999 u90 90)⟩,⟨Z1038,Z2342,Z3351,Z4078⟩,⟨Z1390,Z2615,Z3641,Z1390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485729 ok2485729)
