import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2438809 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12013854883) (lf 1794255) (lf 16174915757)) (node (node (lf 1433745) (lf 125355869110316) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 9003002017000365523092) (lf 7986798647)) (node (node (lf 6641530511650192507012) (lf 13893173320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653868811560468630) (lf 51133398294557) (lf 3244303)) (node (lf 51131384569883) (lf 811075) (lf 15369789603) (lf 3539287))) (node (node (node (lf 78582687194285503361908741) (lf 1106044) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499043) (lf 1679501) (lf 140203773485287)) (node (node (lf 14027071633) (lf 16107601972) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 1777753) (lf 8523833435)) (node (node (lf 100615985488019) (lf 15436734566) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 123709890863261) (lf 3178785)) (node (lf 990879889489035404) (lf 97926681115943859833552900) (lf 15369543845) (lf 3539301))) (node (node (node (lf 1368199) (lf 125354526933016) (lf 1368199) (lf 1368199)) (lf 11745419427) (lf 123709085524113) (lf 811091)) (node (node (lf 15944596496403) (lf 139650191573046) (lf 15944596496403) (lf 15944596496403)) (lf 12282388643) (lf 6510288921) (lf 140204578693311)) (node (node (lf 10330573015638421438472) (lf 126458199326806) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723570745373) (lf 123710025162911) (lf 3424567)) (node (lf 12819095703) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3252619))) (node (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 127554490237064) (lf 14698569875) (lf 1859795)) (node (node (lf 86321931657363) (lf 647235) (lf 86321931657363) (lf 86321931657363)) (lf 1098977826827436180) (lf 1794139) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 1966204) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551866551) (lf 123709890961617) (lf 3490121)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 16175145161) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 14227767303) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1925339) (lf 131957100478636)) (node (node (lf 1433759) (lf 139649520484396) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 103367511432038939215151174) (lf 17114783927)) (node (node (lf 7822230220957885309060) (lf 125357748158536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12416639129) (lf 53332555702301) (lf 3358995)) (node (lf 88521223397525) (lf 1859779) (lf 1876069) (lf 3211615))) (node (node (node (lf 13221568645) (lf 94568200896536) (lf 13221568645) (lf 13221568645)) (lf 15369347237) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 6510288983) (lf 17114816747)) (node (node (lf 6715326495144419672198) (lf 1695868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1126004372998013082) (lf 1008927827197264028) (lf 3309861)) (node (lf 2080595991) (lf 117111478853765) (lf 57731273252903) (lf 3457383))) (node (node (node (lf 40133852209157) (lf 139648178307096) (lf 40133852209157) (lf 40133852209157)) (lf 15503581351) (lf 1728595) (lf 2023669)) (node (node (lf 46731190509587) (lf 12482895930) (lf 46731190509587) (lf 46731190509587)) (lf 6863008549520194945170) (lf 119311441764505) (lf 1148555360443678942)) (node (node (lf 119309428007061) (lf 125359358771296) (lf 119309428007061) (lf 119309428007061)) (lf 69823216705591) (lf 140202699579551) (lf 3359035)) (node (lf 1318945) (lf 48933166964805) (lf 57731273498697) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 12544200349672429731860) (lf 16443547861)) (node (node (lf 117108525670547) (lf 14362894422) (lf 117108525670547) (lf 117108525670547)) (lf 30239992635415) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 120407194837147) (lf 9371806279240076607646) (lf 1013431976714764448) (lf 3342667)) (node (lf 15100813465) (lf 8560262142083443753096) (lf 13355992209000575549482) (lf 10470088732)))) (node (node (node (node (lf 1597587) (lf 15033171975) (lf 1597587) (lf 1597587)) (lf 29140078338053) (lf 6241755205) (lf 61030076833839)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 103367511432038389123694614) (lf 1144050110474928310)) (node (node (lf 30238650343447) (lf 139651399532616) (lf 30238650343447) (lf 30238650343447)) (lf 12416622745) (lf 68725718491165) (lf 3408153)) (node (lf 88521223348365) (lf 55531042054213) (lf 1603338648727339076) (lf 3318163))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 1958095) (lf 132507124957392)) (node (node (lf 10403094675) (lf 13893025846) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 5973401625) (lf 16846119099)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 69825364418591) (lf 3375413)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 108203214782563847118569510) (lf 3441003))) (node (node (node (lf 9731907717) (lf 102265050841116) (lf 9731907717) (lf 9731907717)) (lf 12416508069) (lf 6107619411) (lf 2007219)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 123709622493385) (lf 1148553160883421374)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819325087) (lf 53332690051105) (lf 3277119)) (node (lf 10625756950164884652048) (lf 99135754527527676485877828) (lf 128108608659657) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 11543273516) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831877675) (lf 117112149942421) (lf 2023543)) (node (node (lf 117108525703317) (lf 15302418532) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503578646) (lf 14832853147) (lf 3482023)) (node (lf 102815008776339) (lf 12752191648) (lf 1859683) (lf 3391829)) (node (lf 2617548835) (lf 876623) (lf 1925291) (lf 12080701492)))) (node (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (lf 10773348923200854310916) (lf 14832738501) (lf 140203907735787)) (node (node (lf 10805715085) (lf 117659824472116) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 9076798002144061571222) (lf 8389615723)) (node (node (lf 118207768879251) (lf 15033172047) (lf 118207768879251) (lf 118207768879251)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 3244315)) (node (lf 8117288054694580748428) (lf 46734412128261) (lf 1603338648727093284) (lf 3391845))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 123709085556937) (lf 974899)) (node (node (lf 12013723795) (lf 125356540198966) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 5973385289) (lf 2089087)) (node (node (lf 84628054144109948558278664) (lf 14228095060) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570860061) (lf 123710025195735) (lf 3506485)) (node (lf 14966595743) (lf 56630687899719) (lf 9076870068535266394310) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 13892812828) (lf 110511187435657) (lf 110511187435657)) (lf 12416491657) (lf 14698586323) (lf 2023603)) (node (node (lf 29139004465157) (lf 12483264570) (lf 29139004465157) (lf 29139004465157)) (lf 828761849185206420) (lf 1008925627905638552) (lf 211114689265760)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 17114325175) (lf 123710025212065) (lf 3211591)) (node (lf 123705863954585) (lf 110514274869385) (lf 15638257865) (lf 3441021))) (node (node (node (lf 647215) (lf 13892943916) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 9003002018649834406084) (lf 974903)) (node (node (lf 99516339626117) (lf 1597564) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651925158) (lf 9224371956933029675162) (lf 3178761)) (node (lf 981871590655615122) (lf 1597507) (lf 7181492323) (lf 3539285)) (node (lf 11208532131) (lf 1695949) (lf 16175161517) (lf 12483354682))))) (node (node (node (node (node (lf 1106053) (lf 647175) (lf 1106053) (lf 1106053)) (lf 15235080355) (lf 1925327) (lf 15369609389)) (node (node (lf 1695889) (lf 126455380754476) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 9003002018649834291348) (lf 7986667575)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416639157) (lf 68725718605853) (lf 3260687)) (node (lf 85837127663781805736280084) (lf 1614019) (lf 15772475619) (lf 3359067))) (node (node (node (lf 9463472261) (lf 17046683655) (lf 9463472261) (lf 9463472261)) (lf 125906229436579) (lf 663631) (lf 140203773485231)) (node (node (lf 936836693155217544) (lf 12080611380) (lf 936836693155217544) (lf 936836693155217544)) (lf 1071961176664260774) (lf 48934106603593) (lf 8523833403)) (node (node (lf 118208171532435) (lf 1966159) (lf 118208171532435) (lf 118208171532435)) (lf 855786745484361882) (lf 121510330736797) (lf 3244321)) (node (lf 2214846491) (lf 117111747322053) (lf 9003056068993060733092) (lf 3359079))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (lf 12282290339) (lf 132505178546321) (lf 811059)) (node (node (lf 29138736029715) (lf 12482797626) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 5973286937) (lf 140204310388927)) (node (node (lf 88520954929301) (lf 16107880534) (lf 88520954929301) (lf 88520954929301)) (lf 1564735) (lf 140202833862815) (lf 3473719)) (node (lf 14966579351) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3375481))) (node (node (node (lf 24740957888517) (lf 126454307012636) (lf 24740957888517) (lf 24740957888517)) (lf 1044936279761125512) (lf 1744981) (lf 1859763)) (node (node (lf 99516071190675) (lf 1597519) (lf 99516071190675) (lf 99516071190675)) (lf 1098979476296204436) (lf 6376104027) (lf 3260675)) (node (node (lf 10404368998033204142098) (lf 17047617662) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551866543) (lf 123709890961569) (lf 3195211)) (node (lf 15100813469) (lf 8560226109437932765320) (lf 1925227) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 14228185172) (lf 1204359) (lf 1204359)) (lf 29140078338083) (lf 1053962173398220994) (lf 128658162942124)) (node (node (lf 1695903) (lf 100067638165556) (lf 1695903) (lf 1695903)) (lf 95119165653132) (lf 103367511432038939215151126) (lf 16577781975)) (node (node (lf 1237015) (lf 126457259802696) (lf 1237015) (lf 1237015)) (lf 12416639129) (lf 68725718556749) (lf 3522835)) (node (lf 88521223397517) (lf 1613893) (lf 57731139264581) (lf 3244383))) (node (node (node (lf 11074117765) (lf 98966247473176) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 1712335) (lf 16175194345)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 53332287348761) (lf 17114816731)) (node (node (lf 7895918115861830975622) (lf 17046683727) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126002723126591642) (lf 995415378645057692) (lf 3211559)) (node (lf 4228112411) (lf 125907571875973) (lf 108203214782563847118798918) (lf 3506535))) (node (node (node (lf 40133852274697) (lf 94568469331996) (lf 40133852274697) (lf 40133852274697)) (lf 15503646887) (lf 5839167571) (lf 2056437)) (node (node (lf 46732801122323) (lf 13893058618) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 123709622509769) (lf 1148555360443678910)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11732696719070832476190) (lf 8265145767599913156766) (lf 3391803)) (node (lf 18144022470681) (lf 40136939708425) (lf 7047274569) (lf 3473785))) (node (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 12544182333624451366932) (lf 16443547829)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 34638307581975) (lf 14967087323) (lf 3350935)) (node (lf 102814874558611) (lf 12819308705) (lf 1013431976714698912) (lf 3457357)) (node (lf 15100813457) (lf 647245) (lf 1958123) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (lf 55528894341157) (lf 12249052440094493409292) (lf 13503516619794991923246)) (node (node (lf 2214731785) (lf 12080242740) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 122610110881991) (lf 206716105719896)) (node (node (lf 47832447000599) (lf 14227767375) (lf 47832447000599) (lf 47832447000599)) (lf 1515673) (lf 105180088500219139439820828) (lf 3473689)) (node (lf 121506840682645) (lf 46734143692805) (lf 1603338648727339044) (lf 3490145))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 1712209) (lf 1007735)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 53332287332425) (lf 8389615709)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3391797)) (node (lf 10805829787) (lf 8412634141899923931268) (lf 131407143526599) (lf 3539307))) (node (node (node (lf 10268778629) (lf 13087506460) (lf 10268778629) (lf 10268778629)) (lf 15637733541) (lf 5839151123) (lf 2056439)) (node (node (lf 29138736029701) (lf 125356808634426) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 123709622493337) (lf 1040509)) (node (node (lf 7969822190145161576584) (lf 126459138850916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 17114325179) (lf 106389051217826615441096736) (lf 3547567)) (node (lf 10805829789) (lf 99135754527523827993837576) (lf 15638257893) (lf 3219847))) (node (node (node (lf 918828892453707908) (lf 13087637548) (lf 918828892453707908) (lf 918828892453707908)) (lf 96218878664867) (lf 119311307415701) (lf 1040503)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 11437512780695877238806) (lf 14967070931) (lf 3514795)) (node (lf 120407194820755) (lf 1556640) (lf 6913040483) (lf 3424597)) (node (lf 6644080675) (lf 876611) (lf 16040943787) (lf 12214255623)))) (node (node (node (node (lf 2483200005) (lf 1966087) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 1679557) (lf 140203907735783)) (node (node (lf 14026940557) (lf 123157382692916) (lf 14026940557) (lf 14026940557)) (lf 16040452267) (lf 9076770979996205891734) (lf 8389615707)) (node (node (lf 100615985504407) (lf 15034081376) (lf 100615985504407) (lf 100615985504407)) (lf 94905178124558541550665754) (lf 121510733455517) (lf 3277083)) (node (lf 990879889489084564) (lf 55531042021381) (lf 15638241445) (lf 3424613))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 132505178579145) (lf 1007715)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 48933972287513) (lf 8523604031)) (node (node (lf 10330573015638421454868) (lf 139652204838996) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 33538661785629) (lf 140202833862875) (lf 3522869)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 9076870068535266394278) (lf 3342703))) (node (node (node (lf 13490069641) (lf 116558702215196) (lf 13490069641) (lf 13490069641)) (lf 15637880969) (lf 14295916691) (lf 2056419)) (node (node (lf 46732801187861) (lf 139650460008506) (lf 46732801187861) (lf 46732801187861)) (lf 1098979476296319140) (lf 977398781112287384) (lf 3162371)) (node (node (lf 32437539397651) (lf 16108011622) (lf 32437539397651) (lf 32437539397651)) (lf 17114325167) (lf 123710025179345) (lf 3342663)) (node (lf 15100813471) (lf 119310502125705) (lf 132506789388489) (lf 3473789))) (node (node (node (lf 9961593105864873607174) (lf 116559775957036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 8117540287063797563540) (lf 8523800679)) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (lf 9076653869361651925142) (lf 1810525) (lf 3211529)) (node (lf 981886983952621714) (lf 565315) (lf 6913024035) (lf 3359063)) (node (lf 11476967587) (lf 1679555) (lf 15772459181) (lf 1105987))))) (node (node (node (node (node (lf 1204357) (lf 1105999) (lf 1204357) (lf 1204357)) (lf 15235113123) (lf 1794243) (lf 131957100675276)) (node (node (lf 1302663) (lf 16107536428) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 1761367) (lf 17114783975)) (node (node (lf 7822230220957885309074) (lf 117661166649416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12416639157) (lf 68725987057749) (lf 3293455)) (node (lf 85837127663780156267462668) (lf 1630403) (lf 15504007331) (lf 3490139))) (node (node (node (lf 10000343173) (lf 17046757502) (lf 10000343173) (lf 10000343173)) (lf 12148121765) (lf 647239) (lf 140203773452463)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 5973401685) (lf 8255266875)) (node (node (lf 118209782145171) (lf 1966287) (lf 118209782145171) (lf 118209782145171)) (lf 1126004372998078634) (lf 1008927827197329612) (lf 3522851)) (node (lf 4228128799) (lf 125907840344261) (lf 1892455) (lf 3408231))) (node (node (node (lf 1122313) (lf 16107372568) (lf 1122313) (lf 1122313)) (lf 15503515811) (lf 132506252353681) (lf 679987)) (node (node (lf 46730922074131) (lf 13087752250) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 123709622509781) (lf 140204310257855)) (node (node (lf 101715094462601) (lf 14362312790) (lf 101715094462601) (lf 101715094462601)) (lf 34638576148527) (lf 140202699612375) (lf 3506487)) (node (lf 14966841503) (lf 8486466157489704943750) (lf 1908841) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 16107405340) (lf 42334217805837) (lf 42334217805837)) (lf 127555698213000) (lf 51132995625029) (lf 1728691)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 6241869851) (lf 3285391)) (node (node (lf 87421711769747) (lf 17046683772) (lf 87421711769747) (lf 87421711769747)) (lf 140200551833775) (lf 123709890896033) (lf 3244363)) (node (lf 10805780625) (lf 8560262138234951729288) (lf 7449960547) (lf 3342721)))) (node (node (node (node (lf 1335431) (lf 14362001415) (lf 1335431) (lf 1335431)) (lf 55528357404707) (lf 1679437) (lf 131956697825452)) (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 103367511405016791359471638) (lf 16577781943)) (node (node (lf 30238247673875) (lf 16107765832) (lf 30238247673875) (lf 30238247673875)) (lf 1515701) (lf 51132995575837) (lf 3178773)) (node (lf 121506840682651) (lf 46734412161093) (lf 57731139264549) (lf 3277151))) (node (node (node (lf 13221601413) (lf 100065759117336) (lf 13221601413) (lf 13221601413)) (lf 15369412773) (lf 1695943) (lf 16175194321)) (node (node (lf 82814444134824463330082835) (lf 109963377180726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 5973401673) (lf 17114816699)) (node (node (lf 7896026205551489900678) (lf 17047347326) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9224227823600260169882) (lf 1008927826794610844) (lf 3227943)) (node (lf 4228112407) (lf 125908377247941) (lf 108203214782563847118798886) (lf 3539303))) (node (node (node (lf 9739988966106397196292) (lf 98966515908636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127005338427555) (lf 6107603027) (lf 2007267)) (node (node (lf 15944596496389) (lf 116560715481146) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125476) (lf 123709622509721) (lf 1148555360443547838)) (node (node (lf 7969714099905612644488) (lf 16107962464) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325111) (lf 9371950412022486253726) (lf 3440955)) (node (lf 18143888220177) (lf 57729259986953) (lf 7047258185) (lf 3506553))) (node (node (node (lf 112711552966797) (lf 100067101294636) (lf 112711552966797) (lf 112711552966797)) (lf 58827026571307) (lf 12544200349672429617172) (lf 16443416757)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 11437260579116744491030) (lf 14832853203) (lf 3416479)) (node (lf 120407060603027) (lf 12752191648) (lf 1013431976446263456) (lf 3342675)) (node (lf 8264866511433774596240) (lf 876621) (lf 1925347) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 15301640199) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357404677) (lf 14832771277) (lf 13503584176538449985582)) (node (node (lf 5435957257) (lf 13893009460) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 9076798002144061571270) (lf 2056315)) (node (node (lf 47832446984211) (lf 14228774996) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 105181121531399715726917660) (lf 3490073)) (node (lf 121506572181645) (lf 55530236715013) (lf 13134550210374361710628) (lf 3514795))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 8412526040113556504708) (lf 53331750395977) (lf 974947)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 6510288981) (lf 8389615677)) (node (node (lf 48929945346069) (lf 126458065109076) (lf 48929945346069) (lf 48929945346069)) (lf 33539064438813) (lf 105785658228184424664121374) (lf 3424565)) (node (lf 10805829783) (lf 8412670172895966150788) (lf 135805726941383) (lf 3244399))) (node (node (node (lf 13490004101) (lf 109961632350236) (lf 13490004101) (lf 13490004101)) (lf 12416508041) (lf 102157552558725185994768402) (lf 2023651)) (node (node (lf 46730922074117) (lf 126456320278586) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 119311307448473) (lf 1040481)) (node (node (lf 7969822190145161560200) (lf 16107995236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819292335) (lf 123710025212121) (lf 3178821)) (node (lf 123705863954589) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 647185) (lf 109962706092076) (lf 647185) (lf 647185)) (lf 102816082665643) (lf 134704738771093) (lf 974951)) (node (node (lf 117108257235077) (lf 1966275) (lf 117108257235077) (lf 117108257235077)) (lf 11437512784544503480342) (lf 16846151899) (lf 3522821)) (node (lf 120409073868947) (lf 12752191648) (lf 7181475939) (lf 3473749)) (node (lf 2886000675) (lf 876635) (lf 16846250155) (lf 12214919222)))) (node (node (node (node (lf 4630683653) (lf 1966215) (lf 4630683653) (lf 4630683653)) (lf 12148056227) (lf 13758931085) (lf 132507192058031)) (node (node (lf 10805715081) (lf 125356405981236) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 9076798002144061472918) (lf 8389615675)) (node (node (lf 118208171548823) (lf 15301640271) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124558541550600218) (lf 123709890928845) (lf 3490077)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 128108474179749) (lf 3457381))) (node (node (node (lf 1122439) (lf 117657945423896) (lf 1122439) (lf 1122439)) (lf 10846928735012479320070) (lf 132506252353741) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 16107618358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 5973385241) (lf 69826438225983)) (node (node (lf 10330573011789929414664) (lf 123159664394326) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 68723570810925) (lf 123710025195679) (lf 3359031)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 8781695141208057757862) (lf 3482023))) (node (node (node (lf 13490135177) (lf 117658213859356) (lf 13490135177) (lf 13490135177)) (lf 101166211170440) (lf 14698602707) (lf 2056403)) (node (node (lf 46732801122309) (lf 13422362691) (lf 46732801122309) (lf 46732801122309)) (lf 1098979476296319124) (lf 1008925627905540248) (lf 3195139)) (node (node (lf 50031738724379) (lf 15436054630) (lf 50031738724379) (lf 50031738724379)) (lf 17114325151) (lf 123710025179297) (lf 3375433)) (node (lf 10805813401) (lf 128107668906181) (lf 16175145189) (lf 3539325))) (node (node (node (lf 1187975) (lf 117659287601196) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 9003002018649834406036) (lf 8523800631)) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (lf 9076626847213796245654) (lf 53332555817045) (lf 3162383)) (node (lf 1286173) (lf 581699) (lf 15504023779) (lf 3473751)) (node (lf 15235063971) (lf 1794253) (lf 16175112397) (lf 1597575))))) (node (node (node (node (node (lf 1335429) (lf 1695879) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 1925315) (lf 131957100675244)) (node (node (lf 1433735) (lf 11543740460) (lf 1433735) (lf 1433735)) (lf 24741897609229) (lf 47834326425623) (lf 17114783959)) (node (node (lf 7822230218758660702340) (lf 123158724870216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1515703) (lf 53332555767837) (lf 3326223)) (node (lf 85837127663781805736230924) (lf 1728707) (lf 15772442787) (lf 3277149))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 11074084997) (lf 11074084997)) (lf 11611185285) (lf 778319) (lf 8855513644349823500462)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 48934106603545) (lf 8255135803)) (node (node (lf 118209782210711) (lf 1015887) (lf 118209782210711) (lf 118209782210711)) (lf 1126004372998078618) (lf 1008927827197329564) (lf 3178789)) (node (lf 6375612447) (lf 125908377215173) (lf 61029942616103) (lf 3424615))) (node (node (node (lf 13745036271621) (lf 10201563160) (lf 13745036271621) (lf 13745036271621)) (lf 12282355879) (lf 8265082710607389065360) (lf 13651140118577370775602)) (node (node (lf 29139004465171) (lf 109963645616186) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 119311441764553) (lf 140203773386943)) (node (node (lf 88520954912905) (lf 139652339056726) (lf 88520954912905) (lf 88520954912905)) (lf 34638576148511) (lf 140202699612319) (lf 3522871)) (node (lf 8191210140627843104918) (lf 1646665) (lf 7047274597) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 10469998620) (lf 95118293082253) (lf 95118293082253)) (lf 127555698196616) (lf 12544200349672429731908) (lf 9224480056518695862450)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 34638307680279) (lf 6107586587) (lf 3293443)) (node (lf 102815008792731) (lf 140200551833759) (lf 1013431976714764496) (lf 3260747)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 8255299691) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (lf 55528894275619) (lf 6241787981) (lf 1957999)) (node (node (lf 927837191354318982) (lf 13087703092) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 103367511432038939215052822) (lf 16577650871)) (node (node (lf 47830433718291) (lf 13422788680) (lf 47830433718291) (lf 47830433718291)) (lf 12416622745) (lf 68725718556701) (lf 3375385)) (node (lf 86322065875085) (lf 55530505183301) (lf 55531981545509) (lf 3293535))) (node (node (node (lf 11074183301) (lf 102264782405656) (lf 11074183301) (lf 11074183301)) (lf 15369281669) (lf 1827023) (lf 16175145169)) (node (node (lf 10134659219) (lf 12214460470) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 48934106505241) (lf 16846250171)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064504365) (lf 1826911) (lf 3309863)) (node (lf 6375596055) (lf 125908377182341) (lf 108203214755541699262988326) (lf 3359083))) (node (node (node (lf 9740205138888510980100) (lf 100066027552796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8486322024707295297670) (lf 5704933395) (lf 2007251)) (node (node (lf 29139004497941) (lf 117660227125306) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125460) (lf 119311441666201) (lf 1148555359906676926)) (node (node (lf 7969822190145161576596) (lf 15033401440) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819325103) (lf 1843297) (lf 3522875)) (node (lf 53328528777241) (lf 57729259970569) (lf 132506789404901) (lf 3539321))) (node (node (node (lf 918820095555379332) (lf 102266124582956) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438613270563) (lf 119311307530437) (lf 134705476960436)) (node (node (lf 99516339658901) (lf 15301640259) (lf 99516339658901) (lf 99516339658901)) (lf 11437512784544503578662) (lf 16846135515) (lf 3449251)) (node (lf 120409073885339) (lf 1556664) (lf 1013430876934635680) (lf 3375445)) (node (lf 1335331) (lf 745551) (lf 2056427) (lf 12080021511)))) (node (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 1712333) (lf 132507192090855)) (node (node (lf 9731940489) (lf 116560312827956) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 8191327264458147414166) (lf 8523849851)) (node (node (lf 100615582834835) (lf 14362001487) (lf 100615582834835) (lf 100615582834835)) (lf 94902964506261946789871642) (lf 123709890978005) (lf 3522841)) (node (lf 720662262378037388) (lf 55531042086981) (lf 1603336999258325028) (lf 3375461))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 1368103) (lf 53331750363153) (lf 974931)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 53332287332377) (lf 1711436586065559612)) (node (node (lf 18143619751945) (lf 16107864148) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860077) (lf 105785658223678075989245982) (lf 3473717)) (node (lf 12819112095) (lf 1630279) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 10268844169) (lf 10469629980) (lf 10268844169) (lf 10268844169)) (lf 15637880999) (lf 14430150867) (lf 2023635)) (node (node (lf 46732801155093) (lf 16107651130) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740181) (lf 123709622395033) (lf 1024097)) (node (node (lf 1269787) (lf 15301836900) (lf 1269787) (lf 1269787)) (lf 12819292319) (lf 123710025212113) (lf 3195205)) (node (lf 10805829785) (lf 99135754527527676485861384) (lf 16175145191) (lf 3416479))) (node (node (node (lf 647199) (lf 11543371820) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 121510330671253) (lf 974935)) (node (node (lf 117110136316053) (lf 1015875) (lf 117110136316053) (lf 117110136316053)) (lf 7010591510958326464662) (lf 14967070875) (lf 3547567)) (node (lf 837756402579759250) (lf 1507488) (lf 6778806307) (lf 3490133)) (node (lf 87650737709102135901454371) (lf 12175328519692063703106) (lf 16175161573) (lf 12482723847)))) (node (node (node (node (lf 4630814725) (lf 1015815) (lf 4630814725) (lf 4630814725)) (lf 15369281699) (lf 1810637) (lf 140203907735727)) (node (node (lf 14026940553) (lf 126455917625396) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 9076798001593970114710) (lf 8523833451)) (node (node (lf 118209782161559) (lf 15302516836) (lf 118209782161559) (lf 118209782161559)) (lf 94905178115550791936065562) (lf 123709890928797) (lf 3522845)) (node (lf 990878240020267148) (lf 97926681079912863791333380) (lf 16443547813) (lf 3506533))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 10847144907794593103878) (lf 132506252353737) (lf 1007667)) (node (node (lf 1220629) (lf 12214829110) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 6510288969) (lf 115457101795695841518534718)) (node (node (lf 10330573015638421454856) (lf 125358687682646) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 68723570810909) (lf 140202833862871) (lf 3408183)) (node (lf 14966579355) (lf 127008023060679) (lf 9076843046387410583718) (lf 3359091))) (node (node (node (lf 7379382255801213173892) (lf 123155772080156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127555698213028) (lf 14430134419) (lf 2056371)) (node (node (lf 83418980732527781374738436) (lf 13423370312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9002839869819446395028) (lf 1008925627771322520) (lf 3227907)) (node (node (lf 32437673615379) (lf 139653412798566) (lf 32437673615379) (lf 32437673615379)) (lf 105015911309487) (lf 123710025113761) (lf 3408201)) (node (lf 10805813393) (lf 8560262142083443769540) (lf 15638241481) (lf 3359103))) (node (node (node (lf 1302673) (lf 123156845821996) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 9002984002601856041108) (lf 7986798679)) (node (node (lf 117110136283269) (lf 13422420040) (lf 117110136283269) (lf 117110136283269)) (lf 9076653869361651826838) (lf 68725718605909) (lf 3211535)) (node (lf 51129237069845) (lf 680003) (lf 15772459235) (lf 3490135)) (node (lf 11476983971) (lf 1925325) (lf 16175112365) (lf 13422362631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x259e4aa85c712b5 0x24c24b4c3a708f1 0x20f24b5c92f0952 0x241a4b6c4a90982) (w 0x24124b7c93d095a 0x25be4b784a9097e 0x25c6245864505e1 0x7ec13f84070029)) (q (w 0x23341c88466880f 0x9924b9c8c711a6 0xdca4bac5d70496 0x1aac205497783c6) (w 0x1b5c48749798d52 0x25f63eb873292f7 0xd74047497f8f8a 0x260e3eb87c49303))) (q (q (w 0xc4c1bb49858faa 0x437586e8930f 0x262622286308dd3 0x93a4c5c6ef0e69) (w 0x2636132826703f2 0x263e22281eb0ad9 0x1f5437687c50d25 0x7941bb49918d6e)) (q (w 0x1b7c3e087649327 0x1dc24cac00107ee 0x42c17849978fae 0x266e15382ce9333) (w 0x1e724cec45d093d 0x1b8436f499f8f7a 0x1bfa370c0010dbf 0x403d86dd0fa6)))) (q (q (q (w 0x268e3f0873c9343 0x1e5c4d2c7e10f45 0x26a6186836e934f 0x15aa4d5c9a30f85) (w 0x1f5c3ea49ad888a 0x145c28e840a8fab 0x26c615482ce935f 0x1f624d9c6f30eed)) (q (w 0x26d635b82cf1316 0x26324dbc3590d99 0xc4c1ae808f00ae 0x1a4c37b87ce931b) (w 0x7ac04749b98e76 0x77c04749bb83b6 0x26fe10982cc937b 0x19c05149c1867a))) (q (q (w 0x75c0f2808e9387 0x1ec3758706938b 0x1c1e04e83768dd7 0x1be24e3c0fd05c1) (w 0x1ec02786fd0fa2 0x724022813e9393 0x27360eb83749397 0x271618789c506e9)) (q (w 0x26324e7c7bf0c8d 0x116c23e498d86b2 0x26cc39c49d181ca 0x1ccc3eb871093a7) (w 0x12324ebc13d13ab 0x12524ecc2f30b52 0x1bdc39d49db88ae 0x277e258890493bb))))) (q (q (q (q (w 0x278629085190815 0x12623a0c7c90e81 0x2dc09449e388ae 0x26943e149e58376) (w 0x15f42e985ba93cf 0x27ae3e487c693d3 0x1d1a3efc7e10fbd 0x1f243d347478dee)) (q (w 0xaf407582dc8f4f 0x27be22b849a93db 0x168a3c9c7950f25 0x4aa237c66108de) (w 0x27c617c82fd0382 0xfdc37f87d30ec5 0x1f8438746ff80f6 0x27d609d89f38e7a))) (q (q (w 0x168a4fbc1bf02f1 0x19b449c49f98cc6 0x27f625a846c93f7 0x524ffc1e91291) (w 0x1e6a500c8c50ff2 0x116c05e479b8f92 0x281607280149407 0x281e4058915011d)) (q (w 0x28262b985c70b29 0x52505c44b0c8d 0x89444048e591ca 0x283e4cb87c4941b) (w 0x27f2508c31304b9 0xc3412e49fd8a0e 0x1a4a50ac2251427 0x38c16e4a17941e)))) (q (q (q (w 0xefc2df4a19857a 0x287628786b69437 0x1a1c24c4a1f867e 0x1294225846a9443) (w 0x1604502847e9447 0x532502c6690cc2 0x116423e4a2583d2 0x28a615d82da944f)) (q (w 0x28ae1a0833511b1 0xb6a516c353064d 0x285c4fe4a2f843a 0x1f5c3cc49fd896a) (w 0x260e4c187989463 0x99238fc6f70e3d 0xd5417b4a33848e 0xbfe32c82fe946b))) (q (q (w 0x91c51aca3506aa 0x1e743de8774946f 0x28ee1a8808e9473 0x28f6145842100dd) (w 0x19e451fc2a705dd 0xe0c1c283e49483 0x1a243654a43802a 0xa9c1684a4586b2)) (q (w 0x29264ee82d0948f 0x86c525c24104c1 0x19a41d385a2949b 0x1f6e3de87da949f) (w 0x23a528c653064d 0x92c1314a538c3e 0x295e14c808e94ab 0xb1c52cc2c50029)))))) (q (q (q (q (q (w 0x29764e9846a94b7 0xbea52fc247011d 0x7e41334a61869a 0xd6c4c041f984ca) (w 0x298e330847c9303 0xca4192816b14b1 0x2966047827506c6 0xc9c19581b714ad)) (q (w 0x28ea532c1b314af 0x9e41954a3b869e 0x29a632e849894cf 0x29ae29f86870d99) (w 0x1c72536c68905f5 0xd7c19246f38de6 0x1d8e3b183f68e3b 0xbea537c3bf093d))) (q (q (w 0xa741324a718d1e 0x1c7613a871c94e7 0xbc253ac1e906ed 0x1dca53bc67d0692) (w 0x29e63ec87738f92 0xc6253dc61f0c61 0x19142354a7d8d46 0x29fe06b84bb059e)) (q (w 0x2a061e9809507a1 0xf02541c44b0915 0x2682542c3c50bb2 0xbbc08a823b0472) (w 0x15cc2c94a8785e2 0x209c25e885a9513 0x15b42b381e90a3a 0x23a545c4a1087a)))) (q (q (q (w 0x1b3430f835d131e 0x1fa454589790d92 0x2194250885910a6 0x23a4c7c6870a7e) (w 0x1b5c4334a8b8886 0x263c547c85f151b 0xf1401683e0931f 0x18c405185d500e6)) (q (w 0x216442987e900b2 0x2a4e18983749523 0x17e4548808f06b6 0x26bc30c88590fd2) (w 0x10fc0f4856f0a3a 0x21942a1885910a6 0x215425888270942 0x217c252885b095a))) (q (q (w 0x1a4c4c7885d0952 0x10fc0f4856c935f 0x209c42a89af10ca 0x12a425884ad10be) (w 0x1a4c250898f10ba 0x21a43698866931f 0x1b424c7c98f135f 0x14fc432861b06b2)) (q (w 0x218c33988690ce2 0x213c33b885d0cea 0x263e547898f0cf2 0x11fa547c65b0d95) (w 0x7a42b74a9181ea 0x2a5e29d86c8952b 0x26ba54cc61710c9 0x160c54c85b90d0a))))) (q (q (q (q (w 0x218254cc98f0b8a 0x218c2e388650bee 0x26ba54cc98f1532 0x2a763188a9b8c36) (w 0x217c2e28865087e 0x15b254fc98f151a 0x187c29d808f03b6 0x18c443386d310d2)) (q (w 0xf9c1d2805b0816 0x2194430843f07be 0x2a6454f88630b8e 0x171442c88530fd2) (w 0x2a664c78a8d10be 0x2a7e0ed81eb14a5 0x14e4369856d10d2 0x21842fe840b10ce))) (q (q (w 0x2a6c43183c50b8e 0x214c3f486310bd6 0x217c21f85c510b2 0x219454c898f151a) (w 0x2a6e1ae86ca9533 0xdca550c61b0c61 0x1ca551c1db06ba 0x16c05183e30756)) (q (w 0x17f4551808f03d6 0x171c4308a7b0bfe 0x10fc5508863078a 0x219c369886510d2) (w 0x214c3f48a990996 0x217c4c785c510b2 0x171454e4a99951a 0x21542e5886310ca)))) (q (q (q (w 0x126254ec98f1532 0x14fc3644aa3823a 0x1b2429f83c0954b 0x186c34289790b72) (w 0x2a7421e89af154f 0x218c2e688610afa 0x2a6442a88650b96 0x263c2e28a8d10be)) (q (w 0x263e3f4885310b2 0x19a411783af0b45 0xe9c2e885a29533 0x116424045d18afa) (w 0x1b6c3e8870c953b 0x98a06fc00101be 0x1edc3a8470d845e 0xae416d47518e06))) (q (q (w 0x2aae0f28a929553 0x102a556c4f102f1 0xb32557c41f0be2 0xd341934ab1867a) (w 0x1f843bd4ab3857e 0x2ade06b82d4956b 0xb8a55cc97f0599 0x26f216cc2d90ca2)) (q (w 0xb8e1b7837706ba 0xec24dec11f05f9 0x98c2d1841b0052 0x164a55dca99045e) (w 0x1e7455ec6b70c76 0x1cdc37786f10fb2 0xeac2d146ef8e6a 0x1c563ca87148de3))))))) (q (q (q (q (q (q (w 0x2afe14b81ff0505 0x192c1d184c708f1 0x1b943b34ac18cba 0x1d9e3c386e587ee) (w 0x1a4a561c24305f1 0x19d425c8ac58b96 0x2b2606b846a958f 0x11b2565c67512bd)) (q (w 0x14bc2a94acd8722 0x141c2598acc959f 0x4ea566c0db0967 0x1f843df45518aa2) (w 0x19fc2358a0b0ede 0x1642505c5730896 0x112c2334ad18ae6 0x1d963b283f695a7))) (q (q (w 0xbf256ac6791181 0x1e642cc4ad7824a 0xb82376c7c50dda 0xc3416d42318462) (w 0x283c2344ad9845a 0x2b6e33b844b0d26 0xbe256ec5e112c5 0x1f0c3494adf8496)) (q (w 0x2b8e0df817a95c3 0xdd255ccab90d25 0x84c55c4ae58686 0x2ba62b985aa95cf) (w 0x1c5a575c9d50281 0x1f6c3ce46f78dee 0x1f6e1dc85ae8f3b 0x2bb6089868305e1)))) (q (q (q (w 0x11a24f8c24313e1 0x11a253cc6b714f2 0x2bc61688aef8c8a 0x26c2568c39115a1) (w 0x4344d049b18666 0xa9c5584af38222 0x2b663358ad895eb 0x265257bc63d08d1)) (q (w 0x164a57cc5790af6 0x18fc32186b70f3a 0x2bee32982f88f3b 0x11ee23d864f0905) (w 0x11fa241c0d70281 0x2bf633682df0cca 0xf6e24c83db093d 0x2bfe0678331059d))) (q (q (w 0xbca580c65708f1 0x27541674b03854e 0xae41704b058282 0xfde3b483f6960f) (w 0x11a23b4c30d05b1 0x17a584c2cf13a6 0x51e04e8025028e 0x28da585c69d0d6d)) (q (w 0x186c2dc4a37860e 0x1741324b0d8d0a 0x2c46089813c961f 0x1b6e3e886db0001) (w 0x2c4e154833305a5 0x16ea58ac05b04c9 0x192432682490c3a 0x86c13c828a962f))))) (q (q (q (q (w 0x2c6e2f9827e9633 0x11b4022838b07d1 0x1e5438887770906 0x35c39987390fae) (w 0x25e258ec56d0392 0xdd258fc6ad118a 0x191453c4b21860e 0x13ec1678b238c7e)) (q (w 0x15f45864b25867a 0x17142658b1c964f 0x1ddc23486370d26 0x12f406b87390f2a) (w 0x2c7639987d70f8a 0x2ca6234863d0d6d 0x1f243ca87d90eee 0x2c94595c7350e72))) (q (q (w 0x35c25e833d09f6 0x18e431b8b08965b 0x2cc627d8b2a965f 0x2cce1a6830706dd) (w 0x149a386c0550e19 0x261a293c52d07fa 0x118c293852d83ba 0x16ea59acb2d107e)) (q (w 0x149259bc2490c4a 0x12321fdc3fb080a 0x10ac3184b398896 0x1b5c59a4b3b8862) (w 0x36c25c8ada966b 0x20f42e58519104e 0x186434388430816 0x260436786cd0c36)))) (q (q (q (w 0x20cc3f3883512f2 0x159421e8557130e 0x13ec2158445087e 0x187c4dd8372967b) (w 0x1b4432986ce967f 0xa8a368cb3f0d9f 0x187c53d8257155e 0x13ac2a18375011e)) (q (w 0x2102368c6d10ab2 0x17142ee8ab90426 0x107c30c840a955f 0x20f42528aaf0c62) (w 0x20e4419853f09d6 0x1b440f58372967f 0x1b4641c87e71066 0x209c39d80db1649))) (q (q (w 0x102c3ee85190ea6 0x18c420f86190d6e 0x1a742b684a1155e 0xd4c1ad882f1376) (w 0x19e41538b3f0da2 0x20cc3f38839105a 0x1b4659e833d09f6 0x1b44557c1e9130d)) (q (w 0x23a368cb35165a 0x10bc29f8543101e 0x2c9625084a50ada 0x1f0a59ec8f50815) (w 0x2abc59a4b3f956a 0x1b463688b2d108a 0x23a5a0c9810d99 0xdd21b3c36506ce)))))) (q (q (q (q (q (w 0xc2c0f48b4386b2 0x2d1e2ac8374968b 0xbe412389bb06e1 0xc1c5a386cd0cbe) (w 0x2d143f3883906b2 0x2cd459686d10d12 0x1b464c086ce86e3 0x2cd61c1838507bd)) (q (w 0x1b4622285570da1 0x10b4550843d154d 0x16ec5868041070a 0x186c34285cf0afa) (w 0x186c3688aa0954f 0x1e7437782cc8da3 0x11044bc8b408ddf 0x1a1c29f856d082a))) (q (q (w 0xd5c1aa808e8f3b 0x106420a83de9683 0x2b2e3398aca968b 0x149a5a3c6d312c5) (w 0x102a5a4c1dd03d2 0x2d2e318841f0bd6 0x2d2a5a6c24705f1 0x15b42758b4f8bc2)) (q (w 0x2544557884896a3 0x297a557c6d70da6 0x46e17d82f90236 0x11a252fc5191695) (w 0xdc45574b538896 0xd0c4cc4371965a 0x132c53486cc9333 0x1e72534c6870a7e)))) (q (q (q (w 0x12f44a188451692 0x249423184a1094a 0xb3a557c81d11ea 0x219406b8b1d067e) (w 0x1e740f481e3108a 0xa9c27d853f0996 0x1b5c4a686d312c6 0x2c7640e88f5124a)) (q (w 0x4f41db804507cd 0x1f5c3bd8711091a 0x17143b787710fc2 0x35c0898adb08d2) (w 0x2962596c44b0cf2 0x219435683ab00b2 0xcfc46b83df07ce 0x122416789b1076e))) (q (q (w 0x1f843ca877b0e72 0x11a42e2876f0eee 0x2494153867915b6 0x2114225881d11ea) (w 0x26041b94a59965a 0x2d5402c89c296ab 0x150c52c80db10ca 0x21145a4856d0a5e)) (q (w 0x207449284fb165a 0x250c4b1894d155e 0x1b5c36985ff163a 0x24c4e44a5988c6) (w 0xb4414881b1002e 0xbcc541813b027a 0x1dec388873915da 0x1f843eb87950e7a))))) (q (q (q (q (w 0x11a43b787710eee 0x135c42280d70226 0x2c744a1844b14b2 0xa9c33c83c709f6) (w 0x2534557881b1246 0x1b5c36985ff12c6 0x29e434e88d68e7b 0xa6c19f80db065a)) (q (w 0x13c428c862710ca 0x102c22586590d0a 0x17ec4a186cd0d9e 0x11043ce89791302) (w 0x15942b08557082a 0x23d440e8aaf0e7a 0x17fc4b1894d124a 0x17ee36986d709f6))) (q (q (w 0xb3c2c686b50c8d 0x1e543df873905a2 0x11a43b787770fc2 0x112c153867915b6) (w 0x21140f189868b1b 0x253406d80d710ca 0x159458e46478dae 0x16344a184cb0f3a)) (q (w 0x20744aa8aaf0c8e 0x258c4a6892511ea 0x17ec36986d709f6 0x260430f86ce8c8f) (w 0x1ad62ac81eb1376 0x1cf61538b2b059d 0x1cf23bbc4cb0f39 0x21723bdc33f01b6)))) (q (q (q (w 0x1e7621f85e114be 0x209a3dfc43f169d 0x13ac28c856d09ae 0x1e742c680d70f7e) (w 0x13ec3bd843f0eee 0x16c051458d8d6a 0x25dc4c080670f3b 0x10fc35a858d10a6)) (q (w 0x2cea2c6c4fb0ef6 0x27843f44a598bc2 0x1dec52c858d0ffa 0x2c222c6c5f909f6) (w 0x218452fc33f01b6 0x1ddc49f844b13c2 0x23c440b891f0d6a 0x17ec15384fb0b1a))) (q (q (w 0x1ad45a8458d8bf2 0x2d245924aaf887e 0x118c03e80870fce 0x14fc4744b1d897a) (w 0x10fc35a8aaf0ada 0x2cb60be852a955f 0x12842528b1d155d 0x163652c843f0b1a)) (q (w 0x21223dfc8fd0f7d 0x21a40f4877b097a 0x13ec27585190ada 0x12843bd4aaf8da6) (w 0x1efc28c8aaf10d2 0x13ec21f8a590b1a 0x186c4a5458d8da6 0x1efe2e285c70c62)))))))) (q (q (q (q (q (q (q (w 0x260452cc1c906e5 0x11402d883f0906 0xedc1c583e30626 0xb8c2b985ab0b22) (w 0x183c30d861f1296 0x1efc48d88130c62 0x1e8c38b87990bc2 0x1f143f087530fae)) (q (w 0x19e434987c30f9e 0x1b5c36989510f7e 0x26040a289c285c7 0x13bc27586cd0932) (w 0x5161bb868709da 0x2d240a286010a49 0x129425e893d107e 0x246c40982e30942))) (q (q (w 0x1b4c4a885fb1292 0x51623185270dae 0xdcc36781d314a5 0x110c292898109d6) (w 0x246c4a88145082a 0x191c2c685271026 0x51636986d708c6 0x146443c8873169d)) (q (w 0x297c42542e3887e 0x21f422584a505c6 0x21fc44286b50eee 0x222443987ed10f2) (w 0xdc427d82a7028a 0x1a4a0a2c6d30dae 0x163645d82e38b8e 0x16342fdc5d51541)))) (q (q (q (w 0x11a43b887d70f8a 0x19dc22584a501b6 0x1ddc4f088b5109e 0x1ad421f85f91172) (w 0x1fd445888b70bfe 0x21b445e88c11156 0x13ec36b86d3028a 0x2784428414586e2)) (q (w 0xd4c1b9458d918a 0xed61c183b48c8f 0x22d238bcb351695 0x14923ccc6770cf2) (w 0xc9a3d1c3f90802 0x296a3dfc4ef09e2 0x13c43df819700d6 0x12d4252893c9387))) (q (q (w 0x270c20f852494a7 0x20fa292c3fb0a4e 0x2b5252dc4b5097a 0x197c1914a5f8ce6) (w 0x23c13a83238652 0x1e8c292818d03a6 0x2a3c586418d8a4e 0x1edc38143298c36)) (q (w 0xd2c3a8807a8a4b 0xfe4200852a8697 0x125c32b849c8e07 0x23143bb88ce892f) (w 0x1884365449d8ff2 0x96e12d83e08ea3 0xf86040807f06d1 0x1c823bbc68b13d1))))) (q (q (q (q (w 0x241a37ec6fd0fa2 0x1ea390c4b9096a 0x2d244c346fd8dfa 0x77c0c9818c8fa3) (w 0x636293835306e6 0x23441998b311361 0x1f4441f80d7031a 0x1b5c369881312a2)) (q (w 0x6360a2872108c6 0xdc40c686d710fd 0x64e2fc89e0831b 0x25dc1a9896311fa) (w 0x23161a986ce8fa3 0x1f44218842f125a 0xccc06b873c8fa3 0x27842c688330e7b))) (q (q (w 0x2a3e0be84fb0bf2 0x2a3c46b873d1089 0x12e43e884fb0626 0x22f239ec1e306ee) (w 0x2432547c8ab0326 0x2a3c39e88df0326 0x1cf64c286b68327 0xccc59d85c51321)) (q (w 0x24b459286790d3a 0x23445888cb124a 0x1f440c9842b0106 0x21a20c9c4fb03c6) (w 0xc9a3e8c4b90ef6 0x19643df898582f2 0x76c35a86cd0016 0xd4c35683730ab2)))) (q (q (q (w 0x118c38184fb0fa2 0x2abe32c8324951f 0x15644dd86cd04ea 0x258c1a986ad06e6) (w 0x1ad43234ad5903a 0x2b5454788011222 0x2142547c4630e06 0x25ca56ac33f0666)) (q (w 0x1dc435b863d0d3a 0x1f143e487d70fb2 0x1b444a947c78f8e 0x1a4c56385c50b9a) (w 0x13ec23185ff0f8e 0x15c0a549738972 0x2c963e28ac6963b 0x1c0c56a867912e5))) (q (q (w 0x1dec3f4497388c6 0x13ec25c87d112e6 0x25ce3ec86b68fa3 0x26d2598c7350f92) (w 0x21544dac69d01b6 0xa9c27d87d1118e 0x21923e8ca8f15aa 0x2b543e888d7136a)) (q (w 0x1f4627d82a7151e 0x1a4c45d85c50da1 0x1ccc3eb87c5158e 0x1fd427d8b2f059e) (w 0x191c45382a90972 0x213c35a833f01b6 0x22b43fa88bd1182 0x1b4c0c987030fa2)))))) (q (q (q (q (q (w 0x64e0c6814508c6 0x191c368c6d31111 0xdc40c9818d03c6 0x26d62e686928fa3) (w 0x21d42fb88810f8e 0x22143e8886f0666 0x21b433c84fb08c6 0x27840a288750972)) (q (w 0xdc40c9887910e6 0x2abc365418d831a 0x1f1e35785eb0be2 0x12e40c6877b1095) (w 0x5140c9886d10ea 0x204a0a2c37109f6 0x1b5c4a8418d8dae 0xdc636b894c8327))) (q (q (w 0x187c365841f12f1 0x64c047868906e2 0xfec1b981df03a6 0x25420c9c4630f46) (w 0x1b5c369819306b2 0xdda0c6c18d028a 0x6340f18193860e 0xc241bb418d828a)) (q (w 0x1dee2318b4907f7 0x1f243d1c7d91615 0x35c39ac9b10e6a 0xd64369884911b6) (w 0x13ec1a68ad5069a 0x1f4632f82f88f93 0x10441286890601 0x107c2954301807e)))) (q (q (q (w 0xb3a295c2bf0f7e 0x1dc63b887bf95de 0x1f143a987d70e76 0x1ccc3b8473b8f9e) (w 0x13bc27586cc8e67 0x25e639d86928ee3 0x27863bd87c91641 0x42c3eb87110275)) (q (w 0x12f406b8a370e66 0x72441288491376 0xbe412389ba8e67 0x1a24366865f0602) (w 0x27842ac83070e66 0x1f24369852b15aa 0x1c0c29384fb0ef6 0x49c17d430188c6))) (q (q (w 0x63418045278d1e 0xc841454145828a 0x436f8718831b 0x1abc192430182c6) (w 0x14ae13c83248643 0x159a36fc7e1139d 0x1c0e29f843f0996 0x164a399c12505f5)) (q (w 0x196c2dd477b8c86 0x273e2c082068f93 0x1cc43a4c7e10e91 0x1d3a547c31b13c3) (w 0x2fc0cd474f8ea6 0x1b7636e8000955f 0x672585c2490545 0x149403d4b2f82ae))))) (q (q (q (q (w 0x112c089848a8a4b 0x1a2c1df85b8966b 0x2d2e29f85689693 0x2d3e46a85cb118d) (w 0x27925a8c5730b59 0xf40a349e5807e 0x2c6e14d8b1a828f 0x18a21e1c3850785)) (q (w 0xe141e046298862 0xf161c283c48783 0x15322a5c42f0a95 0xe0c1d9454d885e) (w 0x25ae529896a8767 0x189a127c041049d 0xfc09646278862 0x4a601f8128825b))) (q (q (w 0x4aa097c03f025d 0x10ac223412b807e 0x17e01e805e888f 0x27b21d8c3830761) (w 0x19a42e849ed8cda 0x294e2eb8b168ba3 0xef21ddc03b0775 0xd402643bd8076)) (q (w 0x13e01a804e809b 0xe821cec37b0739 0x109c29a43a186f6 0x14ce21385328a6b) (w 0x184a29bc4270a6d 0xdec1cf46138852 0x18562148614873f 0x8fa22ac37f08a9)))) (q (q (q (w 0xe411e423f8072 0x28ce1838a32847b 0x1c7253bc2af14ed 0xe14542471d857e) (w 0x2a262e38a88950b 0x2cda2c6c8cb0b19 0x178458a4b178d0a 0x273618989cc966f)) (q (w 0x2cd2241c4bd0905 0xd44e44b35894e 0x28161c48a049393 0x2b6a045c08b14c9) (w 0xe0457c4a65894a 0x2aee0048aba95b7 0x1c5a579c03715e5 0xc2c08d47179676))) (q (q (w 0x270e20289c28237 0x2543c67f150d 0x1b9c00046e38dc6 0x8637a80208003) (w 0x1ea373c70100f5 0x1c24056407b8e0a 0x2b638580ac8deb 0x104a0fbc72503ed)) (q (w 0x1db422a44138ed6 0x1c063c284e888ab 0x17a2274c78309d1 0x1ebc2f447058f66) (w 0x17a63d885e88e13 0x13a237ac7e10de9 0x1f8438444e98fc2 0x1c2e3de87a88e13))))))) (q (q (q (q (q (q (w 0x1d82209c7bd0825 0x1e543bf47258f2a 0x1c063ca87008ec3 0x823a5c7d70e95) (w 0x1d4c05640218ea6 0x7de3a981f6815b 0x1b723a9c7d30ead 0x1f4c3b146dd8fa6)) (q (w 0x1cb63e0872c8eaf 0x1e3a371c7b70dc5 0x1e4400047638f22 0x1ee3c8807a8003) (w 0x521c4c3890029 0xe1c00a43838706 0xde61bc8014870f 0x521c2c3850029))) (q (q (w 0x238c00a4405880a 0x1db646f80148ed7 0x523bfc8730029 0x23c400a478391fa) (w 0x1e3e42980148f0b 0x523c8c8f30029 0x223c00a479591d2 0x1ebe45580148f53)) (q (w 0x523d8c8330029 0x23b400a47b391f2 0x5647a80148f6f 0x102a008c0110815) (w 0x4c20540098012 0x102e3fe840a8027 0xef21ddc37d0775 0x10941dd437d86fa)))) (q (q (q (w 0xdf6212837c8777 0xf021dec42d0785 0x10b41e243c1885a 0xde63fd83788787) (w 0x1daa1c2c0430709 0x201c20543c5900a 0x1dae2168a848817 0x1dfa3b6c8010ed9)) (q (w 0x20943c1477f8fda 0x1e1640b87848f07 0x1e423c7c7e90f1d 0x203c3ca47919032) (w 0x1ef640588e48f2b 0x1eba3d4c7f10f51 0x1f9c3d847af8fea 0x1ece41087b28f63))) (q (q (w 0x523dbc8130f6d 0x1a0c59a4015903a 0x22e042808a8f83 0x263224ec8cb0939) (w 0xe0c24047d386b6 0x1f8600887bc8faf 0x17023f4c1750809 0xbc22dec5bd0caa)) (q (w 0x199424047fb854e 0x59c19147fd8ca2 0x2942402ca3b011e 0x1ab451648078cb2) (w 0x20ce35683249017 0xc9a1b0c2bf06c2 0x1202429c6b10fd2 0x1b82439c41f0836))))) (q (q (q (q (w 0x2aca447c2ab055a 0x25a2455c16f0d62 0xb1420248df8cd2 0x15fc33348e3858e) (w 0x1a2c1de48e58cd2 0x20d2474c4970932 0x241a476c4c1097e 0x23c6476883f0986)) (q (w 0x23ce25684c31079 0x23ce47989df1069 0x23d642484c31221 0x1cfa47cc6b109f1) (w 0x1fec16788fd92fa 0x12c441f4969854e 0x1e524c6c96d127a 0xc9a4efc7b10962))) (q (q (w 0x11ec23c80b10c96 0x20e2516c45b058e 0x4a528c91b0982 0x298a542c2790642) (w 0x9540a74a638c9a 0x8dc179810b029a 0x2be6222856e84ab 0x2cd6325865d08f9)) (q (w 0x2d5634286210b71 0xec233ec67d05dd 0x11b25abc5a30836 0x27cc53b43938726) (w 0x9ac4d04b59827a 0xd0c29786cc9343 0x1f825adcaed0f82 0x443c747e18026)))) (q (q (q (w 0x445004b5d8026 0x4c3bf4b5f8026 0x39c16e4b618022 0xaec3d94b63857a) (w 0x2abe0ab8aae96cb 0x1ea25b3c0d7059d 0x2da600980110012 0x2d825b5c44f08d1)) (q (w 0x43437a4b618012 0x71427c46f5889e 0x245af4b6d837a 0x7f60fe866696bf) (w 0x15463e0855108d1 0x15425b7c5730b5d 0x1ce455a87151366 0x44c22584b70e62))) (q (q (w 0x8ce11986f08aa3 0x1c3a5b8c99708d9 0x443d7470f956a 0x1ebe45880130012) (w 0x4f25b9c0af0255 0x22545b44b758216 0x16563d0859496d3 0x4f23afca310ebd)) (q (w 0x2d7201ac037006a 0x56c18f4b5d8012 0x1f8600487e096ef 0x13f622684fd08d1) (w 0x2de61bf83810dbd 0x11a237ec6fd03a1 0x14cc5bdc44d09c6 0x14045bd84e88a67)))))) (q (q (q (q (q (w 0x1452274c44d02ba 0x11aa28ac6e50f0e 0x199a372c4690822 0xb723c3c3870712) (w 0x14525bdc2b70606 0xc0c16d45158dca 0x222a5bec2b70dcb 0xaa45b34b7f8cf2)) (q (w 0x2e0e21f856a9703 0x16b2541c6771505 0x249459e4b85846e 0x1f8648a87e0967b) (w 0x4c00480110f65 0xd6417d4b879252 0x2e2634482b70606 0xc6a5c5c34705e1))) (q (q (w 0xc0c1bb4b8d855e 0x29be3458a6e971f 0x1bfa5c8c45d0ccd 0x2e4e48e88ef102a) (w 0x2e561bf837b08cd 0x217c07380f90f6d 0x29b61ac8a6c972f 0x240a289c7670a25)) (q (w 0x23ac37f47678986 0x11342334b999022 0x1d942bb86e09737 0x186435486c88ecb) (w 0xabc0888b8a973b 0x2e7e2ba85909717 0x1ef20d1c1a30635 0x15ba5d0c0f901ce)))) (q (q (q (w 0x24444a3843f0996 0x24645cc4ba392a2 0x17f42fb8b5e9733 0xd1c1a286e6974b) (w 0x17962f286de868f 0x1d125a9c4a716a5 0x19042334ba78ec2 0x188c3654ba98b22)) (q (w 0x1934330847e8c47 0x2eae29f89da8c9b 0x19a41d3864d0b45 0x145c29d85688c9b) (w 0x147421e856e975b 0x11f401883b2975f 0x1d0a5d9c4791763 0x10fc1f44bb58e16))) (q (q (w 0x2ee60da8128976f 0x298252eca5d05a1 0x265c53f4a61857e 0x7fc13f4a7f92fa) (w 0x2bb45d387c09777 0xb1c0b58326974f 0x14ae162852a977b 0x6600b801914b9)) (q (w 0x2eea52ec21705a1 0x1d641dd4297852e 0x112c22785af0dba 0x8b42d14bbb8c6e) (w 0x229c34e88be977f 0x2f0e1d783829783 0x1da25e2c4d508fd 0x15f42df4bc7845a))))) (q (q (q (q (w 0xaf415d8bc29793 0x1eaa5e1c2df15fa 0x73c09d4bcb8ec2 0xaec18289f0979b) (w 0x122c387813a979f 0x2f4e36f873097a3 0x119a5eac1b90a99 0x25a251cc5911472)) (q (w 0x27cc09e4bd781ae 0x77c1bb49f385e6 0x414002810897b3 0x4264d285aa820b) (w 0x199a5edc3a91521 0x19042d54bdd8b06 0x2f8622b847897bf 0x16ac5f1c9a50eb9))) (q (q (w 0x112c2444be587a2 0x70c057812897cf 0x1fea5f4c49b092a 0xbc13149f593ea) (w 0x27741664beb804a 0x2e163078b8497db 0xb523bdc77b0599 0x1c2c3ba4aeb95d6)) (q (w 0x2fc632b847e97df 0x1d7e2c8875f07a1 0x2ce25f9c60116bd 0x2fd634081130772) (w 0x12425fbc6450919 0x12460898aed0c8a 0x117c09481c10d99 0x14fc24a84970cba)))) (q (q (q (w 0xbcc32185ae892f 0x1e043be87470e16 0x2ed42d747478d02 0x1234322864105e6) (w 0x44c25783b90e8e 0xd6c4dd47478d02 0x2fe63c48534976b 0x1c4a5fdc3b9091d)) (q (w 0x275c5b34713933e 0x129c08982a701ae 0xd0c0e4837493af 0x2b445188b2497fb) (w 0x17742eb88d311aa 0x2a7c3674b258b8a 0x2c9446b4a9f86ea 0x232c2fc8bf2964b))) (q (q (w 0x2c942f088c697e7 0x2d6c4534b2591ae 0x2a7a5ffc3590d86 0x268c55a8bff061a) (w 0x2d4c53c876f0c7e 0x112c58f882f01a2 0x163425084d7111a 0x13ec0a2849d083e)) (q (w 0x187c4dd8b830ada 0x1fe421f86310c32 0x235c36b88d11196 0x127659286d311b6) (w 0x27164e28a6b09b5 0x268c4cb8aef05e1 0x2b1c08587c30f8a 0x20bc26d80d1093e))))))))) (q (q (q (q (q (q (q (q (w 0x19d446384b908c6 0xd6436188a70fa6 0x2d7c27689c50686 0x107c2c6888d163e) (w 0x15ac2b684fb028a 0xef430c861f1376 0x1fe4550863111aa 0x235c36b88d11196)) (q (w 0x163623186d311b6 0x2ad45fa8313105d 0x23544538ac70f86 0x29ac30d8689119e) (w 0x2c7c54f86cf0d9a 0x1634222843d1302 0x1fe424e88c70972 0x235c36b88d11196))) (q (q (w 0x127659286d311b6 0xe442b983b90ebd 0x1a1446988d5169e 0x2d7c30f86cb0bee) (w 0x10f44c0808f163e 0x232c3fc8433088a 0x2b1a2c6c8c7094a 0x122455a875f8f86)) (q (w 0x163455088d50772 0x14ec2a1852f118e 0x233c22584a50cee 0x16c1f1458d8a7e) (w 0x2d7c047841b138b 0x18c41e186190c3e 0x14fc2c6843f0bf6 0x1fe424e85430a76)))) (q (q (q (w 0x235c36b88d11196 0x127659286d311b6 0x1f542d5863b0d6d 0x16363e187c5134a) (w 0x10fc2b686b50acd 0x14fc26289db077a 0x178438b4a9f8d0e 0x2334268851715df)) (q (w 0x1b5c468843f093a 0x260c3494b2591ae 0x18c2600ca8917ff 0x301630f8c038bc2) (w 0x10fc592856f1376 0x236c24e88cd09a2 0x1b5c46888d70da6 0x15aa592c7f91196))) (q (q (w 0x14ec28b86cf176a 0x2e964658ba4976b 0x2ed646587f9176a 0x1224297862d0ad5) (w 0x16344dd864109f6 0x19d4307861f0b56 0x231c1dc84ad169e 0x236c2d28a9f119e)) (q (w 0x1b5c46888d70da6 0x269455a87f91196 0x12744668b250f86 0x20bc31f8aec8b1b) (w 0x15b427d84d30d6e 0x229c4dd8445135a 0xd0c1ac835b1302 0x234446587f90d9e))))) (q (q (q (q (w 0x1b4c46d88d70dae 0x20ba603c49d119a 0x1204175849101ee 0x2234395866d047a) (w 0xe540f882130dba 0x1644544886f0716 0x230c5da88d317e6 0x1f1451889a30fee)) (q (w 0xa4c2298449091e 0x122432085ab0b5e 0x1f0c4d283b9156a 0x233c25686750d26) (w 0x1fe446585a5153e 0x1b2c32484788923 0xf444c08b1f0716 0x10cc222843d0ab6))) (q (q (w 0x18f435b84fb0922 0x14bc29d84890892 0x1f54392858d180e 0x1f143e689a3156a) (w 0x2d3c33a86930f86 0x2c9446383b9095a 0x23342d28a9f119e 0x235c36988db093a)) (q (w 0x1fe446586d711a2 0x12762eb8aa08923 0x232c3658b1f087a 0x12722c6c6850c36) (w 0x23542c68981088a 0x234446587f90922 0x1b4c46d88d70dae 0x127618683768923)))) (q (q (q (w 0x2a6a2c6c16909f1 0x2c9a3fbc61b0d0a 0xd641b747f98b9e 0x2a6e186888c905f) (w 0x1fde2fd87f71515 0x1b2a545c43f0c61 0x2a7e3428b1f1302 0x296258fc1d3011d)) (q (w 0x160c2dd4a598686 0xc3412f4b258c2e 0x185c2c18b48964f 0x2c7e0ef8b1e9693) (w 0x2d3e14585f90505 0x2882586c5d71619 0x12525dac2fd0cca 0x124446c4bf38d0e))) (q (q (w 0x5540da8150980f 0x29561858a549813 0x302e312835b0d95 0xe72606c9830b25) (w 0x12421cec6db0eaa 0x302a607c8d9067e 0x110c54f4c0b8d0a 0x2a7e2fd861b082e)) (q (w 0x2b9a2bac5750ec9 0x1d9633c82a70676 0x18e43218c0d0d25 0x11ac320859095cf) (w 0x271e33689c6981b 0x1e1a608c0db14c9 0x44004840b0592 0xa9c33c8ab88593)))))) (q (q (q (q (q (w 0x4400481009827 0x118405884f8982b 0xb2600982c8982f 0xe1401f86871339) (w 0xc6a4cec4050f2a 0x88c5144c19866a 0x1a1c5c84a298cd6 0xce44344b918d56)) (q (w 0x1ac45c34c1b91b6 0x17641df85c0983b 0x2a3c55845c18d16 0xbda60fc2a90d3a) (w 0x21645ae42f785fe 0xb3431f86b685ff 0xb3a42cc97d0faa 0xe142df4b5d819e))) (q (q (w 0x30862be822f043e 0x20ea56bc2c315ad 0xe12611c0db019e 0x143c5a94c258582) (w 0x30a601483b4984f 0xc6a0ddc1bb0255 0x1c6c37f81630d4a 0x16c1334c2b8a4a)) (q (w 0x30be02e8266985b 0x18a2090c12105f5 0x4840474c318bd6 0x1b2a090c2c31682) (w 0x992619c35b0c3e 0xe0a61ac03d0082 0x30de23e847901d6 0x28ba1dac41b0769)))) (q (q (q (w 0x8ac3c14a2f8576 0x8bc1334c39843a 0x16c5a04c3b80aa 0x30d661a82f904ca) (w 0x21aa0ddc0b70375 0x221a61ec333066e 0x30f661e88a3065e 0x30fe02a83ab07c5)) (q (w 0x2a6407d86610901 0x2b0e1608ac29883 0x9924f8c2c113e1 0x1232621c25f004e) (w 0x18ec31e85af1796 0xd9417c4bcb8cfe 0x10417e4c45848e 0x10641d94c47807e))) (q (q (w 0x2220cc47f08fa 0x31042bf85230a36 0xe1a2bfca99075e 0x2ea2620c21d0456) (w 0x1adc3ec87730f36 0x312e161812a9893 0x112c28780d114f1 0xdbc1ad8b1e989b)) (q (w 0x9c42f44c4f86ee 0x105c050844698a3 0xc41d84c538c62 0xe3c1ca899498ab) (w 0xf5e21b83d698af 0x9401489f905bd 0x17242b987da93f3 0x1c2613887088fb7))))) (q (q (q (q (w 0x2dba4f8c00f13e1 0x9142dd4b6f8b92 0x3442594c598b0a 0x316e01282668967) (w 0x125262ec05104cd 0xd7c17c4c5f8cca 0x23a1afc2bf048e 0x28ca630cb410a4e)) (q (w 0xf02631c08100be 0x9c12f43c18086 0x9e519824718c6 0x2d025e4c5d31791) (w 0x1ea2631c36f17b2 0x30d2632c0fb01d2 0x198c32a824b0bb2 0x1c362ef870c986b))) (q (q (w 0x92c2ec8c351435 0x1a3c0dd4a1b8d1a 0xd3415f82f8986b 0x31a61c8846a98cf) (w 0x31ae125868d1791 0x2ad44d28bdf0919 0xcac1a7827e97bf 0x3c002840910a6)) (q (w 0x9fa0bac175058e 0x9fe1a7832b03f6 0x214e2b985c90b25 0x24b400980110f05) (w 0x145c28e801298db 0x44c2558bcc98df 0x31c613d832a8957 0x3cc639c22b05bd)))) (q (q (q (w 0x16bc5f7846a98eb 0x112c1dc84a30722 0x9d41924bef8ae6 0x24b40048c6c98ef) (w 0x1ac0b5878298db 0xef263cc1a10336 0x10c1e143bd8086 0x1dae021876a8787)) (q (w 0x2d7a60ec6af1839 0x21e45b04b5f9196 0x2d562c18b5490f3 0x2d225b0c0fd1741) (w 0x1a3c56b4b498baa 0x22e03f808a95af 0x2a92541c4a51505 0x1a246224aa58d0e))) (q (q (w 0x30ee2ef8c3a9743 0x2b4261fc5df187d 0x1ac40ba4ad18b92 0xac615886f482eb) (w 0xca237ac2a915fd 0x128c5fa43298d0a 0x9e183802695ff 0x27c22bfc6690afd)) (q (w 0x174c61049f1801a 0x1c363868aba97eb 0x2f0a542c2c51509 0x3c5e74abb8cd2) (w 0xe761bd839c9787 0x4825e7c30718c5 0x19b461b41218016 0x286e1838a1a9843))))))) (q (q (q (q (q (q (w 0x13a25efc67f17bd 0x37400c44e98d4e 0x25c634189708033 0x2eea61bc37b18ad) (w 0xffc3064bbb8c82 0x10c42de46078c0e 0x10c2de442d885a 0x2c0ba460d8082)) (q (w 0xac606282b082eb 0x2eea5e1c00d1785 0xc4c58e437f86fe 0x2eee0b788f8963b) (w 0x311630085f9170d 0x2e1a62bc30905f5 0xc82631c5fd0bee 0x1a1c2a543218be2))) (q (q (w 0x31f613a828a98f7 0x2c4a63fc6d7117d 0x22ca589c69d1662 0x84c5894b31828a) (w 0x1b4c4604c81867a 0x321636b88b69907 0x22fa578c99715e1 0x147c6424c879906)) (q (w 0xe446244c89917e 0x322459888be9917 0x322664288be9663 0x78c598849d1115) (w 0x18643674b319912 0xdcc4c08c86991b 0x222a647c7f51162 0x26046414c91861a)))) (q (q (q (w 0x29243e74c8386e6 0xe4425c8c0c9493 0x17ec61b88ac9927 0x15cc37f88bb02be) (w 0x17142cc85930822 0x139430585eb0c62 0x1fcc45485891902 0x57e45f886d115e)) (q (w 0x22ca550c5cf1541 0x15ac22c88b70a0a 0x14ec6424c8189f2 0x1ebc35b86ab1902) (w 0x84c0af4c818bee 0x1a404d8c811172 0x9ac1378157033a 0x1f6418c831b04e2))) (q (q (w 0x1cdc4c58749133e 0xd0c15489b10e62 0x191c1b988a71782 0x2fc64780911662) (w 0x57e45f886d067a 0x321a640c6d3117d 0xddc186888b02be 0x32164cf8a8882bf)) (q (w 0x66c27b856b1911 0x2cc40af81a10136 0x84c60f4c95991e 0x27ac3494c97866e) (w 0x22e464b8c909933 0x22fc64a87af0bee 0x191c1b988a70686 0x55c64088c1189e))))) (q (q (q (q (w 0x57c0d0819b00d2 0x1fd4458886d191e 0xd0c1b9415f9662 0x32460ab831b191f) (w 0x32563988749033a 0x3254641c0671905 0x1fd445880bf1362 0x222c19982a91782)) (q (w 0x2cc40af88bf093a 0x320c0d04c95914e 0x22fc3fa88b1192a 0x321a0afcb3102be) (w 0x32220afc15f0c8e 0x127a0afc15f03c6 0x105c3184b31877a 0x321e3568c329907))) (q (q (w 0xa2a64ac65f1865 0xd3c1914c9784e6 0x20ce1a988329937 0x11a20afc15f1179) (w 0x238c5334c9d81ae 0x19f2533c16f0d62 0x264038467d8692 0x271a64fc19b033e)) (q (w 0x19c51d42218442 0xa9c5764ca1801a 0xa2c10485929947 0x1b46508a84994b) (w 0x299e006800714ce 0x1b7237cc6db0df1 0xf02542cb950196 0x275409d4b958a7e)))) (q (q (q (w 0xbd431c82ec93ab 0xbd65338b1885db 0xdba533c1ad0275 0x246a5eccbd91476) (w 0x17c1bb81e90dae 0x20c12e825f0bc2 0x1b3c4964ca19252 0x1d3c18c83430692)) (q (w 0xaa434e842f0862 0x13ec2b3474f8666 0x1a4c35b84a114a2 0x19d43a787cf0fba) (w 0xc1c18988b10b8e 0x10ac21783331942 0x1d3e494891f0d3a 0x1784528c14706ed))) (q (q (w 0xc343b48a151943 0x1d3c44a8ca7964e 0x175c216474f8bfe 0x7fc3a78921085b) (w 0xa0c140800703f6 0x9a404684031196 0x10bc21888c483f7 0xa0c369892c8507)) (q (w 0x7ee494892503f6 0x1cda3a7c5dd1675 0x8b459348c5990a 0x1d3c30549298bba) (w 0x1d3e492840307f2 0x22c212bc2571675 0x19d433c89210496 0xa2c0c88a3c9677)))))) (q (q (q (q (q (w 0x93c003876906ee 0x175c12b808d0106 0x10c4215863104a6 0x1b4c417892c811b) (w 0x1a4a046c257011a 0x1f0c2c88b6f0792 0x1d0c4d18a310e16 0xdba129c5730e7e)) (q (w 0x94c51f83c98686 0x95c59d82371162 0x24042eb89210b8a 0x10c421586310bc2) (w 0x24b41ac86ce84a7 0x95e21784310da6 0x7ec046889504a6 0x17fc48f8401188a))) (q (q (w 0x329a046c9250e9e 0x232c1998895044a 0x234369892d0506 0x24943a78401188a) (w 0x51428f891484a7 0x10ac21781e30ad6 0x1bd2217c6d71236 0xc4c41c84c31372)) (q (w 0xbfc51e802304ba 0xa0c48088cb085e 0x1b4c318892d0bc2 0x100c21583f90862) (w 0x248433a84010106 0x329c44a828b085a 0x247c21689210b8e 0xa9c5f640238bfe)))) (q (q (q (w 0x89454488950f42 0x22c412980230412 0x234216892104ae 0x247c2008c4503f6) (w 0x8e492874f0bfe 0x125a041ca3115a1 0x1bb4349408d8d0e 0x19f20fdc4b90722)) (q (w 0x8943b44253855e 0x2fc104876884af 0xcc1ee83b28507 0xf76240847d0b3a) (w 0xb621fcc0ef05b1 0x116c1c3440181e6 0xbe461a82f68807 0x9fe13f83268857))) (q (q (w 0x1222118c66b0461 0x44c5eb442d8772 0x30c06986e8885f 0x125e0ee8a928863) (w 0x2b222cec33b1335 0x146c5c3467d8722 0x1bb649c88670a46 0x42c53047438812)) (q (w 0x1e8626388de8e9f 0x99241cc4f50ccd 0x2fd412f4895813e 0x11e4018847c9163) (w 0x24064e9867c9197 0x11ea458c5d31161 0x89c1308029004a 0x12ec4808b66922b))))) (q (q (q (q (w 0x107c01781a09203 0x5ea48dc06d0516 0x247e0cb81a109e2 0x2486444833d12c9) (w 0x1f4a047c023011d 0x8c51d47d38046 0x24b60118a56924b 0x46a4dcc0231375)) (q (w 0x8c35a411b8046 0x260601189808d6b 0x2d021b3c02306cd 0x8c00949bb8046) (w 0x201601188048027 0x22008c0230021 0x8c58f40098046 0x1fde01187f69477))) (q (q (w 0x15fa51ec023179d 0x8c630457f8046 0x4860118120947f 0xb2252bc023153d) (w 0x8c60a42c98046 0x2b260118c6e953f 0x286a568c023189d 0x8c17a4a1b8046)) (q (w 0x8e0118bd885eb 0x147c3d0c4570f41 0x81e2fa8206963f 0x16ea2fac4bb0cf9) (w 0x6b409f467d8c36 0xfc02082f6835b 0x2d061de84949677 0x126a5b7c61f011d)))) (q (q (q (w 0x1db25e7c03f0086 0x2bc080476d8026 0x2fb630d8aa497b3 0x212a60ac4430e2d) (w 0x243c84c35819e 0x2912627c0110026 0x4c1c14a458c36 0x31be2058c618022)) (q (w 0x252a642c3af075a 0x4c3db4ca78dae 0x1e52654c0110012 0x32ae00480110026) (w 0x232656c33110cd 0x132c2b64caf877e 0x239428e82c89963 0x26e405c8b4b175a))) (q (q (w 0xd741a9835b0252 0x2f3c3348a6b06b2 0x2e6262853f1442 0x2eb62628c8517c1) (w 0x11fa659c0110029 0x13146428a9f953e 0x276a65ac51d0a3e 0x2b240048011070a)) (q (w 0x3092564c51d098a 0x19cc4b14c258586 0x310c383805e996f 0x4c465b85d704ca) (w 0x297c50d83070496 0x19cc33b89471596 0x32de36b89648e0f 0x1aac65ccc850b45)))))))) (q (q (q (q (q (q (q (w 0x92c6128bc89977 0x104620883d0997b 0x243265fc16f1951 0x199a660c9550b9a) (w 0x174c2be8a99197a 0x331635488e49987 0x92c2df8c431849 0xc1c4174c258cc6)) (q (w 0x22fc664c707198f 0x2532665c6d70cf2 0xc1c17c865f148a 0x332c45b824b06b2) (w 0x1c1e38386710cf2 0x291633a86771281 0x19d433c8cc91175 0x57c42747078e0e))) (q (q (w 0x2c001879082bf 0x18842c185c29993 0x2eb665a8bac9997 0x16f23e4c7c91549) (w 0x2b2265ac5d70c36 0x1dac2dd4ac98a2e 0x175c3e4476b8b86 0x1d9e25e87668f93)) (q (w 0x2eb23e4c61b0f91 0x2e433486a90d56 0xc1c3e886cc8173 0x4a23e8c24b06b2) (w 0x11ec5a580af03b6 0x164435b838b09f6 0x1cdc4c5899f0fb2 0x115c24c86350c66)))) (q (q (q (w 0x18ce338853f098a 0x13140f1851f1695 0xbe42a18c4a975b 0xd6418387d105ee) (w 0x132c6574c4b8496 0x2e844dc8b42995f 0x92c56b88b0999b 0x28f44344ccf860e)) (q (w 0x2402668c8250662 0x256448886370c72 0x251c50d8cd1199e 0x92c63388db0cee) (w 0x297c18386711596 0x27c2b649018ce6 0x92c4ba8c4300be 0x175c01389b9060e))) (q (q (w 0x14e46364c439436 0x9c4dc8c43175e 0x13144b185d7164a 0x92c50d89011276) (w 0x209452f8acb128e 0x1c1c33981310ce2 0x312c3cc49018cee 0xd4c4bb4baf8ce2)) (q (w 0xcfc453884f1887 0x14fc3e888bf0666 0x173431982ce9897 0x2e442788b9019e) (w 0xb2c31c8457175a 0x22fc6258caf115a 0x4c45d7853f0fa2 0x19e433889010e0e))))) (q (q (q (q (w 0x22e455388bc8173 0x2d9c39c89b30bea 0x22b462580b91166 0x2ebc29f87d1195e) (w 0x4c431b86390ce2 0x2e638389010cf2 0x2b0c32f8cc91999 0x14fc1ac83070d9a)) (q (w 0x240405c8a451176 0x19c438386750cf2 0x17d62a286cc8173 0xbf2319c5d30e19) (w 0x18e6185824b184a 0xd0c307852f0d9d 0x1c364728c848e0f 0x46e62383670235))) (q (q (w 0x2eea3e8c6ab1909 0x4c3c248e59386 0x23a480c0090022 0x53c0aa811d00ae) (w 0x270e00887b0823b 0x1b22553c249011d 0x10625d7c6ab0a8a 0x75c0474bbb8052)) (q (w 0x152404741d783ca 0x1d463548750988f 0x25ca2fac6ab0be9 0x110c2fd4c4b8a1e) (w 0x2a461d78a90995f 0x3326185824b05ed 0x258c08f85d70c71 0x2e44248a5f0ce2)))) (q (q (q (w 0x33363398677128e 0x4a548c6691521 0x270a667c6a90d56 0x168a4e1c0090026) (w 0x1b5c4234cd18062 0x251266ac83f19a7 0x332266bc93d0dae 0x18cc65e4cc9823e)) (q (w 0x18ce32886630496 0x1b3265ec3591991 0x33265558c47988e 0x13266bc67719ad) (w 0x335266cc3d31502 0x333405c8cd7197a 0x46a644c6791912 0x175c3b589890cc6))) (q (q (w 0x250c185824b0c36 0x19dc05c8671107a 0x211208dcc89199a 0x46c12587c90172) (w 0x1dae3388ccd1912 0x47c18584cd1769 0x92c08d853f0ed6 0x46e6448ccd0ce2)) (q (w 0x197414e8aa3011d 0x2fb43e489890d9e 0x133429f861b0bae 0x1e6441687f5117a) (w 0x19c46668c890236 0x332208dc6790172 0x315c59d865f146e 0x2b2c33883590612)))))) (q (q (q (q (q (w 0x22ec05c8843023e 0x46c52286750cf2 0x3ac07f87868173 0xb7c11584188237) (w 0x2ce4406411f8cda 0x1ea201dc0370076 0xee442a429d81da 0x25f44cb87be8617)) (q (w 0x1e1e36b895c8ed7 0x123a3d4c3870fad 0x2fc16f47bf967e 0x87411587bc8faf) (w 0x1b74395823c90ab 0x87411587b6948b 0x2b2e123825c9547 0x2ed622980a70919))) (q (q (w 0x2fb61d385db07bd 0xf9a5ccc5111731 0x241d84c578886 0x315e2f08c568763) (w 0x2a0c24783b91205 0xe9c2ef83e49913 0x2fd452a4cbd80ba 0x2956125868d0ba6)) (q (w 0x874620838308fd 0x54416f8c75007e 0x10620a8c0f70cda 0xb7c10e822d0806) (w 0x14c01e80f70cda 0x84c16a405380ba 0x1064019847e8807 0x2fd601683b28833)))) (q (q (q (w 0x31d601b803905d9 0x317a664c0db1335 0x1fc0384c5f8cb2 0x113e2278b08999b) (w 0xb1c0b58c710021 0x2dae0658b6a98e3 0x100266bc41d00e1 0x28bc50c87bd10aa)) (q (w 0x37452e4cdb8622 0x113e065844e99bb 0xe6c66e89d308d9 0x7c411f49d381ba) (w 0x2ba62e38ae899bb 0x47a5d8cbb117c1 0x116c08fc2df045a 0x14e07b805302a2))) (q (q (w 0x28120a8c6e908a9 0x1c941ea445581ea 0x38c079878299bf 0x30e4200878281c7) (w 0x3ce1888a2f1432 0x10062608a5b1075 0x2bc2227c2ad089d 0x1141304a1992fa)) (q (w 0x338615e877e95e3 0x338e115821d0029 0x11b228ac51515ed 0x8ac3bf4ce5803e) (w 0x2b7a673c225043a 0x12942344adf8d1a 0x1abc4c24ce98896 0x17245f749858812))))) (q (q (q (q (w 0x112c251842c97df 0x33b610e87b299d7 0x552070c0e10539 0x30b4047429d80ae) (w 0x91c12f4cef8bc2 0x1652678c5e119de 0x18c10a80490042 0x31c435780108043)) (q (w 0x66c28c85210b2b 0xe042c84c7182d6 0x7d411f437b86f6 0x44004876c83eb) (w 0x1db61538b66847f 0x14524dec68f1379 0x145634f86a10c7a 0x23a350c10b1671))) (q (q (w 0xb3a093c03f024e 0x32e06582ad855a 0x2fd2679c05704b9 0xaec1104bf5883a) (w 0xfe618783f88443 0x332a3a1c4630e85 0x1a143a84ccb8d0a 0x2ebe3438bae8ea3)) (q (w 0x382200c54f0801 0x2e43fd40e181de 0x1fee0f28b1c81df 0x11ba319c6590c65) (w 0x19fc3ed446f8cd2 0x2c7602d8c568fb7 0x33aa5edc4d517b5 0x2e45eb4c578cfe)))) (q (q (q (w 0x2c4e1998b1297af 0x10ba5f7c67f17dd 0x1a1c3e4442f8d06 0x309632c8c248f93) (w 0x25a255cc0b91571 0x2e44fa49698172 0x307e19b8c1e93eb 0x31e262dc22f18b5)) (q (w 0x19b408d4c7985ea 0x18e62e986388237 0x15d2661c68d1985 0x19fc64443818702) (w 0x14e18880528aeb 0x8208fc66d023d 0x1a5c28a4021872a 0x1a5e63a8a868a2b))) (q (q (w 0x330a31cc68d0c71 0x19b40294a878cd2 0x7ee2e681fa80a7 0x8206ec0dd1509) (w 0x2abc18d4021819a 0x1c062268700819b 0x2d5a1ccc39908d9 0xc145384a8599a2)) (q (w 0x2abe1158cec94e3 0x31d62e585c71211 0x1932644c5e103f1 0xe9c2ef8a4f08aa) (w 0xb6c15d8b6088ab 0x11442444cc385b2 0x3ac00a44e389c6 0x3a41c14cd181fe))))))) (q (q (q (q (q (q (w 0x3082675c4791196 0x2fdc5764c219196 0x27b407f87b297ef 0x33d65fa847a99db) (w 0x11f267bc0fb0341 0x33c4b44ceb99d6 0x268c55a8bf699f3 0x1ac46424bf78226)) (q (w 0x127c4f284f899f7 0x33fe1578aec99fb 0x232c23c83a318dd 0x8ec11c8af298df) (w 0x1f0a579c2ef05e2 0xc3d841098212 0x13fc5cd47b18016 0x223c1058ab09737))) (q (q (w 0x2f4c4d8488f8dc2 0xc146784bd38552 0xacc1378a7c9a03 0x34163568a6a9a07) (w 0x1c02683c52f0f81 0xe62380c69b09fe 0x203437f439981aa 0x19ac5ab480d91ce)) (q (w 0x3e4674879491cf 0x13dc4fb4d09817e 0x4960928a7093ef 0x1b34365854316dd) (w 0x10945f3891694e3 0x19745348b3096df 0x32ca534c53f0ca6 0x1aa43558009199e)))) (q (q (q (w 0x2f460898bd09663 0x32ce3988ab50f81 0x129c685c11313a9 0x2032686c0d70eda) (w 0x694533480d922e 0xec387803494cf 0x2dba01ac4a7090a 0x13dc2a5403b884e)) (q (w 0x2dc43e2470f837e 0x343e226846896e3 0x17ce2f9829b0c4d 0x324a313cae71571) (w 0x260e2e686931306 0x34465c184db0ad1 0xb6a372c2250dc9 0xadc3724d1399ce))) (q (q (w 0x99c04f86308dcb 0x22ea68ac22d0bba 0x32c268bc89f085e 0x1b32658c43f0a7e) (w 0x1a745e94d198a8e 0x1a0e3418bf697a7 0x2fde22e854519f9 0x33f615382a9114d)) (q (w 0xd9e344836714e1 0x2502538c0d1184d 0x279c3494c279a2e 0x2d0626f8b4093cf) (w 0x153268bc4f30a99 0x29fc3e24d1b89ea 0x12f42e683910d26 0x151424c4a7f8172))))) (q (q (q (q (w 0x44c4fa4d1d88ba 0x67c04c819a93eb 0x18166778604833f 0x347e29085190815) (w 0x1a4c690c9ab15d9 0x151e2a3858c9a47 0x39e07c80e70f05 0x2eaa07ccd0b1335)) (q (w 0x1b1c4d6458d898a 0x19a432d8cba9757 0x342e10f825e9977 0x32d220ac4150e2d) (w 0x14bc2474cb58496 0x13145a54d258216 0x27564ea899a9697 0x339a399c2c30e65))) (q (q (w 0x2a9c3e44ce793da 0x159c0da83bd088a 0x2e745648b4b0e06 0x28843438bcf0b1a) (w 0x1f26262853f08ae 0x12b433a89e70fb5 0x6960d281ac93cf 0x6b615b830305f1)) (q (w 0x19dc1dc85cb0b5d 0xd9c32f8ba0954f 0x2b265a181eb1372 0x8b45a5c5dd04cd) (w 0x116c22c817a979f 0x34a635584f89a4f 0x7f25eec6a917b9 0x171c3c241fd999e)))) (q (q (q (w 0xc1463947858f22 0x5ea639c66d056e 0x34ae35586a90022 0x120466287d10ccd) (w 0x349c0158ccc8fa3 0x14a662c19b0342 0x99a029c47d0cca 0xadc0924ccd8052)) (q (w 0x123c59f8692824b 0x34be2618ab89a5b 0x10243054d318b9a 0x1af45ef4d3387fa) (w 0x1a1433e4d35891e 0x26d269bc5d70cfb 0x130434949b58986 0x34ee06884aa9a73))) (q (q (w 0x326e51d82751935 0xaa4109832f0599 0x2a5e3558a969a7b 0x192c328834f18ed) (w 0x34fe07e81a098ef 0x33ea6a0c4430c61 0xd0c5204cfb8d5e 0x2f7c383848e9a87)) (q (w 0x1c1e0898ab50d06 0x71a54ec38b1539 0x3541c9417382e6 0x124e24983c08727) (w 0x1b7a5fdc52f17f5 0x142c2334d458d3a 0xe0c1c384789a8f 0x102c00980090022)))))) (q (q (q (q (q (w 0x19842c38c6e9a93 0x2e433b889898df 0x33e60898cf89a97 0x353645183391099) (w 0x2b566a68ad51959 0x32f454c821f0709 0x188a656c4550bbe 0xe8c63046238d52)) (q (w 0x33f41664c618752 0x50c0578bb89a9b 0x2c063248b008287 0x1a4a12dc25b07bd) (w 0x3ac08f4bb98962 0xa84629411f857a 0x353e1b7837703ae 0x1f6e3ed89a710a5))) (q (q (w 0x114c2288c370b21 0x5640ad89a09aa3 0x566351831b14fa 0xddc1b781e51249) (w 0x175c6128ade9343 0x31761178c5c9aa7 0x1ec1dc872f19b9 0xa4400b80931392)) (q (w 0xb4409e813b14ce 0x1bdc65182f31672 0x1de44d18ab513ba 0x35c15380b90ede) (w 0x13dc57140178226 0x1742ec826280f7 0xab606182ac84c7 0x2af2168c68517b9)))) (q (q (q (w 0x1c1a4e4ca310faa 0x1c1e33a85cb0772 0x2254fc517153d 0x26e255ec5f70bfa) (w 0x1abc6274ae38c3e 0x1aa462746af8d62 0x1b4c4af4bdd8d56 0x355664d819c99bb)) (q (w 0x33da6abc6d312b9 0x3a46384cf780d6 0x147c17a8cf70f22 0x220c43188d503c6) (w 0x257419e833f0666 0xff43028b4098e3 0x2acc4c2817913ee 0x149c1b681eb0e66))) (q (q (w 0x49e34782fb024e 0x1b9411580b1080d 0x8ae1818aa916f6 0x1b2a203c0ff05b1) (w 0x29d465345278d0e 0x78c1bb460592ba 0xb6c3318a848dcb 0x26e41bb498585b2)) (q (w 0x355c4af4a7586b6 0xdbc40c8a75150b 0x29d43c3894a94eb 0x32c435a870294eb) (w 0x329e1a98d048d6b 0x72e08881cb0275 0x4ec53381a712e1 0x1bdc3e18ab51346))))) (q (q (q (q (w 0x1b320d3c1110f9e 0x299e343853f14d2 0x2fb2299c7630a65 0x20ca3b1c43f09a2) (w 0x2240f64a698572 0xc3453a4cb18102 0xc7e154831e94eb 0x341622b84c908f9)) (q (w 0x24943c886af1779 0x1abe033806b00da 0x342a5dec33111a9 0x17746a74d0b8486) (w 0x178461886309a9f 0x34c2618c4430102 0x34c26abc2a90426 0x311a6acc5cd15ce))) (q (q (w 0x2682623c6871302 0xccc16649a18626 0x62464d4d5b8552 0xbc0c683729abb) (w 0x3574058818f020e 0xc4c1334107820a 0x5bc64f418d80ba 0x32f626a8cbc831f)) (q (w 0xe8400e801f05a5 0xbd440c86ae803f 0xd3415f83248743 0x6840838d548d5f) (w 0x218c01188d4820f 0x227c40c833f0666 0x26e4572402394ea 0x1c0c5648a7b184e)))) (q (q (q (w 0x10fc2f086d312be 0x5143c3894b1032 0x210c0118a75113e 0x8c53f890b12b6) (w 0x25744218a75113e 0xd3c5de402392a6 0xddc37289b910c6 0x29d444f881906de)) (q (w 0x299a1a7c7871296 0x250408589a31a86 0x1db44eb89f30e62 0x206456488bb054e) (w 0x35c3c3894b0172 0x210c25e8a75113e 0x99c11b804519ba 0xd3c2ee895d04be))) (q (q (w 0x2c4a1a7c02312b6 0x5b446a88630a1e 0x14ec2308d290fd2 0x257c2fb85fd189e) (w 0x20644ae81450da6 0x227c06b87871296 0x1e44104884314ea 0x8c1a7822f043e)) (q (w 0x3e2011c95b126a 0x1f2445d89410962 0x1b4c4ad895f1592 0x33c0e480231032) (w 0x252c1bb81e310c6 0x29d444f88430f0e 0x29d444f8c7112ba 0x8e01187871296)))))))))) (q (q (q (q (q (w 0xd3e19f850f0ed5 0x2e44c18a0f1369 0x41a230c4bd01ae 0x51423188190742) (w 0x1f3c4ee89b111aa 0x1f141a7886303c6 0x227c06b84bd12ba 0x210c3c3894b14ea)) (q (w 0x84c19e8ab6820f 0x1f3c4ee81071106 0x25744218a75113e 0x1b1c5c1410792a6) (w 0x29ec4dc8a8b06e6 0x17144b3895f087e 0x206408386930da6 0x12f43c3894b0172))) (q (q (w 0x254c230890b028a 0x29d444f884312ba 0x1b3c5718d10820f 0x26b44c043a194d6) (w 0x313c29d83a106d6 0x20642fe85f717ba 0x118c01187871296 0x257c4ad8107028a)) (q (w 0x257453a889f0da6 0x1ab41b388ba820f 0x1bd409d88d50226 0x1a4c3e789dd0dee) (w 0x250431884b10b8a 0x1b3c067853f0abe 0x7ac0f1861f10c6 0x20641b981c91372)))) (q (q (q (w 0x29d444f88430172 0x18c21b3c7871296 0x218c2e2851f1756 0x25f43e186f50d26) (w 0x12c4576873f1346 0x111445d87c91282 0x26041ac88d519fa 0xd9c1a1836b06a6)) (q (w 0x227c42180b91032 0x41c49a802314ea 0x18a2011c7871296 0x8c54241078542) (w 0x27dc193402392b6 0x27da1b3c00f058a 0x2c6c1928323058e 0x1ab436586cd06ce))) (q (q (w 0x8c189860486cf 0xe86058807a8047 0x203c5d686d31049 0x2002302c9a315da) (w 0x1f142f086930986 0x33c167897d103a 0x2cea372c5c5067e 0x7a44094703860e)) (q (w 0xfc25084a902a6 0xd6438144a9807a 0x2c41086d30f06 0x1c0e3fa800d0006) (w 0x99412e859b0469 0x12a625489de846b 0x170a2cdc6d31041 0x34c52e47878c36))))) (q (q (q (w 0x1fd6343849e8f23 0x66c036816f0815 0xf450848198342 0xc3c0a548258082) (w 0xfc3f880e10297 0x3860ee803d001a 0x112422587f5101d 0xf8a3fac043007e)) (q (w 0xf8e021803d087e 0x2892421c3311991 0x33c50387e709a6 0x1f401e803f01b6) (w 0x21e05f8087010a 0x1c2431c4ff1a1d 0x1f400181a10842 0x1a1430d8a969107))) (q (q (w 0xc6c19987f0913f 0x1a4c3e18749061a 0xddc40080230b96 0xdcc5c1889f0686) (w 0x1b4c34e8783103a 0x5ec2b484a11042 0xabc0cd815700f6 0x2c44188191402)) (q (w 0x19e4042800d0006 0xd4c0bd48198e06 0x21400583730336 0xc00586d30f06) (w 0x208440c8409001a 0x1b4c32387829033 0x78c00680030016 0x8839042))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,131952268165252),(11,6916519578589406715916121169666054),(12,26599504347338682325344261),(15,6572263312873585897289868707799090),(16,257522057164194992526507319301),(17,1884262),(19,1044945076995088536),(26,4353823461293957480455),(29,12618536781614682906703),(38,1188963496839159812),(39,1188989885118226436),(41,604181238061297195281848410260),(47,900803498022609028),(61,122608030015634),(65,1878057676241018953),(67,1013384136750243861),(69,1126002723126517919),(70,77077323008161509486805144),(71,95668115996806),(86,130869245464505973024653331),(92,974901),(101,1387155418501259283),(102,52176661360859018789994067825449648149),(110,7971828801270361396126752725704710),(111,1703885825068828578298268649308164),(112,86321931542580),(113,9371761230047717007486),(115,9371761230047985442942),(119,1396149973036736534),(121,1144048457918652542),(124,217903743264660562530653118484),(130,954862087519273109),(131,1144045712696983743),(132,113945612425733335698653254),(141,619044376439724661944037318790),(142,534855083523274098506038673542),(143,65289853518031260963217555),(144,9076626847213527654544),(146,968378385771700371),(147,12555613537300454573298045398486833180540876262134062257471622),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(151,963870386419851410),(161,100066363891861),(162,121504424173621),(163,109961968525449),(165,6678442014745944031368),(168,1825629815405912092242252031639556),(172,234974296769479821985978733210093401540263387787739140),(175,12214255644),(185,67103463518288104781955219),(186,120409074008211),(198,127556839047321),(199,544759813501305071675282456708),(201,1499296),(207,990878240020267153),(209,777463219196383572383053914143),(210,10330573032681254363144),(211,113944505517479178828718100),(214,1107989974220185766),(221,117658147291287),(229,84628054247696038992486420),(235,95668317397126),(250,1324114368627302439),(251,130869835760325128897200163),(252,127555698188424),(253,531480287071772708),(254,631423777976407215946939539619),(259,75868766168444007664091299),(272,959366238043398301),(277,604171263205656136243928588422),(280,1031423832416952468),(281,73753035317191153861173381),(282,55617229304849883720646788),(286,1324087980348203042),(287,1053962173263970376),(295,1035927981531652258),(297,1396185707433091110),(298,6288081817707545731848874188267570),(299,12148121748),(301,7969930299079227113657),(305,8523301086745125486745),(319,75566497644411817886523546),(321,12147007509),(331,128654404575399),(334,7969822190145161560209),(342,1387141674135920659),(344,15237393441090730926099),(356,5071211541165355067697820354396340),(360,9408938485109069856946),(364,101167217803412),(369,1693418337990385752),(374,1396149973036613654),(378,102815948365981),(379,855785096552431766),(383,1053962173263609884),(384,1825580282690812405835944039596036),(389,7379400247656378327068),(399,94905178115550792137392154),(400,129205368479922),(401,104466155389082),(404,9408924972660920205502),(419,119686534117683002794442758),(421,311984466277949301900057903110),(423,126035128777207018860814356),(431,1107988325019869359),(432,140200283398314),(435,9408947467566359871644),(440,16107962493),(444,89070240825411),(445,195720049893443),(446,179227241021511),(447,59485062437015105915108400262820184068),(448,250093812170447533423001124868),(449,887298196832829572),(450,109412279795844),(451,950348591616016516),(452,1022406185653944452),(457,102762089264516543759458309),(460,102762089264516544027893765),(462,207996898847158477818741964804),(463,11953940561512800755716),(464,122608030015637),(472,8634058127776761315525),(473,1026932878649892996),(474,125358554259588),(477,179226167279687),(478,15436677319),(480,14362935495),(481,15436792007),(482,89070240825423),(484,1507391),(491,812120101421584147895967424520),(493,74357129229057803381031049),(494,604185167217784900915444359316),(496,1144019321196298385),(497,8892375602350102446215),(507,15053020595190753755202),(508,99516809453721),(509,12282232985),(512,116558433886297),(513,11363649245956354187284),(514,986377388634980484),(515,959367887847719045),(517,128657491853447),(520,812120101274010199155186147398),(521,15680146837804470009868),(522,72846340916446987921498313),(524,604183655912936430039031128212),(533,57430765657770610398552216),(534,846786653983331405525146026057),(535,26297272802366881110859801),(536,123615100264523036400721926),(547,1008921229187940496),(551,3394597273063037247507),(554,69218973125754595333841030),(560,454910296507981849),(567,8560320693827207323812),(573,990910679573102740),(577,10330559516384881221640),(584,102262970482746),(585,122610110759111),(587,12751970457),(590,1482912),(596,529893953379247710252246442071),(597,84628386433217747979804692),(601,102762421346442267177754649),(625,103367511427536988922372166),(628,1022641234502095135462077472788),(638,12544222869320035377172),(649,2150173130585465956269840052797468),(650,56494765991440855491439745914795950100),(658,14794640053176776130566),(659,1148555359906619582),(661,1126004372998037667),(662,1286297),(665,8215217717723365528774725096161300),(666,12913288357932669026334),(667,12913288357382577635358),(675,77078245363381793302241437),(677,1008928926708973726),(678,1144036915530088606),(680,93393098625440303915671572),(698,846815067318801235305653002262),(703,1044961021926809733),(710,9408947486809692741830),(714,8043699253277296402579),(717,1106047),(718,11363442076524667445268),(734,1071984270166769830),(736,1071983719337238694),(744,1040457422299799716),(754,124826092412250233525387314),(756,15495814521550883536938),(761,131957436235947),(762,1148553159608295614),(765,1148550411634475209),(770,68625959351967015619680182864198385689),(771,16107995308),(774,130857454854279),(777,1648378493627318318),(778,1648386740300103726),(785,1148553160681832623),(787,3837377679276489744420),(788,1144045712696983726),(793,1040457420353495219),(796,1040457420286140566),(803,17114292384),(806,70126147119328882098208916),(830,9408924972660920434854),(833,124824837894019089818902553),(843,421967250557172199599835663569579493425156),(848,103368729025234195102474310),(855,137451504328874),(858,9408924968811555790982),(871,140203706269886),(872,139649520476204),(877,14351864145614343290884),(878,14499438098204019703812),(879,15237560108916392214578),(880,14647012050793696116740),(881,14794586003383372529668),(882,576920864165616674161469661209),(883,14610172612439680614406),(884,15089733908562725355524),(885,15089787958356128956422),(886,1053963817161752604),(887,37782769240638637222567972),(888,73753035317191153861034117),(889,3514653),(890,1387141124380139545),(891,3547417),(892,9777071615334374490116),(894,237708063293524588113074192390),(895,2150158270771006118235229424582662),(896,15827869416879370706970),(897,1105974),(898,15938536379319912775722),(899,1022615545271150183461595570201),(900,124826092376219236878999597),(901,3481959),(902,619044377030187124733630783666),(903,123160269340827),(905,2924825),(906,3514649),(907,72846340916446987921522889),(910,1126002723462176941),(911,3547421),(912,123158724812885),(914,3514697),(918,3252519),(921,9076766462650938220691),(922,4612100382582414680084),(925,113944653095951862753304596),(926,1697925787183448124),(928,3449143),(929,995415928467324956),(931,31435871731112846156939289),(932,3383611),(933,3416379),(935,1107988325019869207),(936,140203505017022),(937,3219781),(939,14499618272979467206722),(943,226506308231241),(944,3514711),(945,8892362091552025682118),(946,31435797948630255207292957),(947,116561655046169),(948,12148048020),(949,126033911292098154500366356),(950,11363577188362450542617),(952,1148553159742546110),(953,3449173),(955,1071983720276877478),(957,107605761608481292243345444),(959,774708206148550700),(961,1144003375592931454),(962,8486529183691675041897),(963,77078097884011393944436902),(967,729668911339962396),(968,11363649242107861999621),(969,3514721),(970,963859390498111574),(972,14362787959),(973,3449189),(974,936859234150260876),(976,1031445275377049801),(977,1891580569146851387),(979,3449191),(980,604181237950387018668943917188),(983,1053962173263822902),(984,89070643503128),(985,89070240825468),(987,1008895386771816544),(990,954852191243370580),(991,113945612353666944493731862),(992,12617996332616766644249),(995,140203504681147),(996,1148550411231879381),(1000,42374132442590650273090883088098410644),(1001,9408884439162077520006),(1002,3416445),(1003,9002839869819446394901),(1005,3800484190580187119652),(1007,3383679),(1008,1053962173800874068),(1012,8080516166485946712196),(1018,1148539959830552659),(1019,77078245457963981942931590),(1020,1148550411634647238),(1021,84122707067025),(1022,990909029164671124),(1026,6899866003371560403078),(1027,135802438246554),(1029,140200283357338),(1030,529870376669163829950157144080),(1036,8302025713058787262599),(1042,11007107207),(1047,17114267831),(1049,140200283357354),(1052,74357940935343790536409266),(1057,11363577187812694728733),(1065,1603338098971320356),(1066,954862637879017556),(1068,15385147558008749203492),(1073,12544348970109601751060),(1081,1098995421161300116),(1084,1053962173263740972),(1089,123707608768647),(1095,8052879221495280024446808461721604),(1098,1044950024864448657),(1103,1148550411634614491),(1109,120409074098333),(1112,9076838541685452750994),(1122,169881459531812),(1125,9003002018649834406021),(1135,8449599696438547857609),(1137,986391134744920196),(1138,36890519250726862565056394988616843398),(1139,574473397570472579474476269700),(1140,67103352950441143751065734),(1142,109961364119641),(1144,123158725328985),(1145,117661167190105),(1146,1144024266716463193),(1148,8191345281055680061594),(1150,2548021),(1152,1053967671761666148),(1162,70125815077935553447248005),(1165,7563944286425678323845),(1167,56220954281838906400981132),(1168,1144008871808311349),(1170,105015910989958),(1172,132506520559782),(1174,75564763609927145485369478),(1203,131956832239721),(1204,2287666511357753344020),(1205,123159665344601),(1206,117657945514073),(1207,123159665246297),(1208,846844682090604492249562013718),(1209,1891580571160379452),(1210,1085494516138827912),(1211,15101051037),(1212,292185284737256998297772924948),(1213,13422567496),(1214,3416373),(1215,3088693),(1216,140200551514246),(1217,102763048553756821885100052),(1218,604184865318366881486395056292),(1219,1310873),(1220,1085498367651094673),(1221,3449141),(1222,123159664853081),(1223,25234210844),(1224,37783433399993083649261628),(1225,12349284497),(1226,2150158270771006118228631549427716),(1227,3416405),(1228,11437841596249796960306),(1229,1387141674270367764),(1230,77077212341178725563400278),(1231,3481957),(1232,12550611078),(1233,3383607),(1234,3383655),(1235,2941285),(1236,1556661),(1237,3088695),(1239,17046929436),(1240,1387177408666705940),(1241,3514709),(1242,1693418337855938585),(1243,1148555360443547831),(1244,123706736386182),(1245,105015642554502),(1246,7932928714643804045465),(1247,11363649245956354228269),(1248,11363757354887399489581),(1249,1053962173263577112),(1250,8560226109437932765329),(1251,959366238378950813),(1252,126035128849273411609264164),(1253,10330901836139807842326),(1254,12751986841),(1255,8449410519962276364451),(1256,9003002018649833939091),(1257,30528771542542449228791813),(1258,217895582830901704302031716372),(1259,26297272793356932942602248),(1260,465557787926264815280205399265674623598614),(1261,9076798002144061595846),(1262,3547445),(1263,7895936130260004798553),(1264,2580789),(1265,9076798002144061595798),(1266,100065961246871),(1267,3837386693624382169126),(1268,1108016365720871078),(1269,3449209),(1270,117110337872019),(1271,9076770979996407218326),(1272,9076761955752708694168),(1274,217903743338447538825491324948),(1275,122606016749714),(1276,604184865318240770250125680773),(1277,134702322122836),(1278,35667149038294789903327252),(1279,1026909235994984544),(1280,837758600931737658),(1281,7859114700806403817619),(1282,567045152502920110435027959940),(1284,1603338098971279396),(1285,2474709017822220544144454808125460),(1286,1026920231916568620),(1288,91270472212616),(1289,99516943728776),(1290,99517413507208),(1291,187474652233816),(1292,126033911292098154030465044),(1293,127008023060663),(1294,14020088513048594579485),(1295,14020088513048594522141),(1296,9408839395470833500310),(1297,1531271707766587412),(1299,9003002020299303198868),(1300,125906430894243),(1301,102258675392541),(1302,66498890031618932656791699),(1303,134152768102563),(1304,3416421),(1305,127555631177864),(1306,828762948495523990),(1307,12282355862),(1308,257522057164280584562685919300),(1309,95668317429894),(1310,12282208390),(1311,64986552030362043277246598),(1312,1396149973036736550),(1313,574469467638996418572978274436),(1314,163424407381511107640194809860),(1315,1387138925356941332),(1316,1697886199932551188),(1317,1044931331824574600),(1318,1044931332428554376),(1319,8560320698775009566884),(1320,109963512029321),(1321,134706349531311),(1322,8523427186984063484040),(1323,9408924972109150601274),(1324,516129),(1325,123155503587413),(1327,17047142519),(1328,1107988325019869334),(1329,1022438076189417620),(1330,468424944620576788),(1332,140200283381930),(1334,1148519072331612310),(1335,8523395679382683590806),(1336,12544348967910376710169),(1337,1044940129259872392),(1339,1396185707433091094),(1340,309521885453440587979123294228),(1341,1148550411701584047),(1342,94905362591999278646181930),(1343,3726625148993857298457),(1344,99135754527523827993837585),(1345,1540282755446382614),(1347,9224412494277075681463),(1348,195719982784548),(1350,10469777436),(1351,93394020850040255082283034),(1352,8449581680390569140357),(1353,12751995033),(1354,1013430876934635673),(1356,1044961022799683717),(1357,102266996998196),(1358,9003002020299101339717),(1359,2721009455905194350496805312209032957884858520),(1360,1148550411634647248),(1361,1008905833407463520),(1362,1148555359906701527),(1363,13208332681419566948390),(1364,1098981125765111972),(1365,12751937681),(1366,995382389537726610),(1367,99516876472444),(1368,11363757328498919055396),(1369,137451504328858),(1370,3383639),(1372,3837319117087701352484),(1373,567041827846105093127747567750),(1374,132506520862853),(1375,128655344099495),(1376,9261256435132012273865),(1377,1107989974287311011),(1378,1693418337990279241),(1379,206715098931273),(1380,9408924968809475268742),(1381,828762948495507592),(1382,102762421346442267177951261),(1383,106393699810843989130215456),(1384,140200081858694),(1385,12544200349672563974212),(1386,837768497206894651),(1387,968375087236694163),(1388,15369412786),(1389,255045572327589054522597621764),(1390,139653614739582),(1391,1040435979876753586),(1392,226507315019864),(1395,468429892489732132),(1396,13208400242012121243718),(1397,217895582757038166813528195080),(1398,11437373172956055093273),(1399,8892326058906917404873),(1400,127554490236937),(1401,421969743184182849975524084990973204103172),(1402,11363757329598632009764),(1403,12544339963460102823956),(1404,8892344074404938121361),(1405,9261121310098747441318),(1406,65289853454972069885542548),(1407,103366957998189880329822233),(1408,1112510068736827588),(1409,11437512780696078565398),(1410,217895582757101217208311382024),(1411,1098981125563646100),(1412,227807566732857313112256561172),(1413,1071983717659304106),(1414,1148550411634622662),(1415,1044945626817937561),(1416,84628054391824420939399176),(1418,1044945626817937553),(1419,1148545463832297647),(1420,102815948365964),(1421,131403183644834),(1422,1085486270942593169),(1423,8449622213886928822429),(1424,12752183456),(1425,37782326460230224746799124),(1426,9076883580983483097254),(1427,127555496886436),(1428,940937193163656650380506791956),(1429,93394131665628081068408852),(1430,995415378645057565),(1431,990879889488969755),(1432,140204578832588),(1433,1532087),(1434,1130524467246309524),(1435,1085478023464272017),(1436,103367511405016791560798230),(1438,131957100593356),(1439,3088727),(1440,4990042282624419420395920449667224),(1441,140200082071712),(1442,8560284664479895593158),(1443,17047617661),(1444,1085496718316462281),(1445,1085493416627044488),(1446,9076653869361651925167),(1447,72844643604298281654698124),(1448,108203214782563847118823462),(1449,12544200349122673451028),(1450,1148547113166889158),(1451,604184865318429938479321612420),(1452,314463368523481624088825462792),(1453,56830784998207272559928974162472091673),(1454,11363464594523139842073),(1455,1053962173263855674),(1456,815240603533221972),(1457,1098979476296147091),(1458,815249948643721340),(1459,11363577188362316300313),(1460,1053962173263806516),(1461,12544200349672429494291),(1462,9224362949183414984863),(1463,103371053314990781107970127),(1464,13909259411126936436756),(1465,963857191877664917),(1466,10330856773201271357448),(1467,777463219122592087540249108499),(1468,1860053724232704050),(1469,134152700993684),(1470,134152700993700),(1471,100067638698036),(1472,11363577188362718978073),(1473,8892344075504718520480),(1474,108207679151342560238952546),(1475,128657491853436),(1476,140200014946454),(1477,11437512782895235981337),(1478,94905178124558541550706714),(1479,12282405024),(1480,9408938480160462266546),(1481,564532698138107373520033136656),(1482,1148541615004516551),(1483,8264956585624875040796),(1484,37220919445650406879780707440288571408),(1485,12544348970109601751108),(1486,1148553161084854494),(1487,1603340298196131908),(1488,1148519072331612335),(1489,628946385854892998704788848712),(1490,1085493418908926010),(1491,28412966877252667945926681),(1492,881516070503235680685418782788),(1495,140203706245335),(1496,4949472510447811757483962417119432),(1497,604183656060523895077528502472),(1498,103367511405016790553763859),(1499,72846340934460285912645768),(1500,1693418338057379865),(1501,4949472509238775234879745149796489),(1503,9003056068993060733109),(1504,102266796204086),(1505,9076761955202818662552),(1506,73752334255334215747051668),(1507,15369412756),(1508,1108012517295702182),(1509,304564685535939171768556896278),(1510,84628386437707053687554068),(1511,1085493416627183752),(1512,2393557092557860895833532154454036),(1513,37783285735956404582653972),(1514,1144036915530088609),(1515,25691961333322227715874838),(1516,6641530511650326749316),(1517,9002970490153102155909),(1519,1022571721747150195846537592854),(1520,9003002018649968648388),(1521,2941257),(1522,19608344260406572436250161416688418884),(1523,103367511432038939215175750),(1524,609131789255712101706524459157),(1525,1044936279761002629),(1526,72846230213461798211363014),(1527,31133566489239492302782484),(1528,9113790569483148492948),(1529,9408839395470833500358),(1530,125357748953229),(1531,5172633493307874108342654270357656),(1532,14462814860124271362078),(1533,846818388839539144148914872342),(1534,12348547105),(1535,196270745256024),(1536,4353900032388328259620),(1537,132507124760777),(1538,1148550410090913967),(1539,12482740282),(1540,7969822189595405746312),(1541,140204511649967),(1542,881516070503235678486194061332),(1543,102258474131485),(1544,3837337146331765317661),(1545,3837319117087835594788),(1546,72846340916446987921465489),(1547,9224371956933029175443),(1548,777463219196379063835288641562),(1549,9371783744745506840637),(1550,138002401026172),(1551,37781219524963819787157530),(1552,604181238061297200779406622854),(1553,954846687443263509),(1554,1044962119492493491),(1556,1026937276964839561),(1557,1924881752448672614255098183005977527084704378400391954438),(1558,1044945626817921169),(1559,1044945626817921177),(1560,1144046811939938449),(1561,1148555360443703471),(1562,6346382552037966684181),(1563,2150185509078721673959301611405318),(1564,1144013822228578430),(1565,125907571769477),(1566,98967589724219),(1567,1031438677367636101),(1568,950359038251647110),(1569,140202833567901),(1570,132505782296700),(1571,9408965495707892056198),(1572,2535603289261842402443279603367996),(1573,15495828038945358708765),(1574,309521885305862131788342861849),(1576,126941712560544837934735405),(1577,8892402627797700903073),(1578,954875284611965077),(1579,12618036868861838139465),(1580,1108016365787996323),(1581,1044961019980587141),(1582,1044961019980554373),(1583,999917878962077875),(1584,8634058128326315778182),(1585,132506520862844),(1586,7859123712404174839860),(1587,1107988325019869350),(1588,102762421305909871135760404),(1589,127008962560183),(1590,1144042962843959422),(1591,604183353829078000268958310563),(1593,959367338091774085),(1594,125357748199527),(1595,134702725193901),(1596,628940037776913478527738871934),(1597,9408951989860101210270),(1598,842269349196890252),(1599,12214607926),(1600,12214853686),(1601,132507124957389),(1602,1053968221517553861),(1603,1148553161084461231),(1604,1085478023464247432),(1605,2535603289261842402443279603408956),(1606,1148550411903025342),(1607,1310783),(1608,94906580495976993749688370),(1609,107606942200102011332534292),(1610,1148553161084395695),(1611,788225053552828556),(1612,231455117344856),(1613,6899861494824130789510),(1614,102762089264516544363667481),(1615,66498447125092136012382340),(1616,1085495615650177161),(1617,11437373172956055117849),(1618,107600781284840409500786786),(1619,140202833797307),(1620,1053965472738410592),(1621,1053962173935091798),(1622,567044850271465209526513451142),(1623,1148550411634417809),(1624,1008902534604226712),(1625,11400511223751936237593),(1626,1148550411634393271),(1627,17046683745),(1628,604185469892033728732838142116),(1629,77078282319927483605622948),(1630,1031441426146705561),(1631,70730425507637967457575008),(1632,131956697792617),(1633,9002839869818506813524),(1634,36558090559803122968849322293882757268),(1635,2089143),(1636,11363577188362450542621),(1637,1148547113099509926),(1638,1044943427794665605),(1639,140204578537635),(1640,1080981020705308821),(1641,10201341976),(1642,15033630744),(1643,887303694256808068),(1644,6653284013773808845578436851466244),(1645,1098994869458903124),(1647,129661131472797063147208712),(1648,6678527593585029709868),(1649,131953543389330),(1650,102762089264516541343498245),(1651,959367887847727148),(1652,1531274456680013844),(1653,604181238061297200778131513478),(1654,7859141737248380330108),(1655,72845197051657038970732678),(1656,72845197051661986773057670),(1657,828753601908383889),(1658,68916889258320926084333709),(1659,8117526754271327133829),(1660,26296424243129542303260697),(1661,1130529414847176891),(1662,102266795630643),(1663,11437373172956323569689),(1664,72845197047157287634059398),(1665,94905362591999278646140963),(1666,9003002018100078125204),(1667,12618577296968697438233),(1668,6896549158288252876688639224676437),(1669,1044961019980865699),(1670,26297272793356932942659609),(1672,596755109204251893699490087064),(1673,9002839869819446247468),(1674,8892402626145748951185),(1675,1144036915261628574),(1676,9408965512753342562463),(1677,1144052309028421790),(1678,9408947483511224983702),(1679,1053966022695166087),(1680,13909236878833135009817),(1681,292185284589678529463749853209),(1682,103371385505016089722675270),(1683,959382731590189211),(1685,9408969993261010895003),(1686,35667149024785641564061718),(1687,31434764804860238193000473),(1688,30528070440149266311970841),(1689,15302615212),(1690,562203297226368351743966718439428549238806),(1691,1148550411634622630),(1692,1693418338057461785),(1693,84628386433234242399084569),(1694,1387164214527172653),(1695,8117526758669373644940),(1696,1085498367650898065),(1698,124826203092707527279206450),(1699,102763306749625409194270788),(1700,73753109063630655013429452),(1701,14362771575),(1702,11364032118995359801380),(1703,72846230249483446793740422),(1704,484579704875981214396763475201325571260422),(1705,1085494516541489335),(1706,66497819940297229514932358),(1707,30528070440152565048254489),(1708,30528623901022121246359577),(1709,1387177408666705956),(1710,6899861494824130748550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438809,get4 s2438809 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438809 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102c0bd84210339 0x2c44181e3010a 0xc6c64c874c8843 0x323c38182af0cf2) (w 0x128440081570b96 0x15a45c18023033a 0xff429d889f00e2 0xcdc34e81e300fa)) (q (w 0x1e0c3f688831402 0x34001800b0da6 0x1c245dc821103a 0x5ec210819d07fe) (w 0xc00588831176 0x5ee0f1808500fa 0x10840bd85f91039 0x344430287c282f7))) (q (q (w 0x172c15786930f62 0x8c4008a010292 0x20841a1835306ee 0x19e41b9889f1706) (w 0x15a425088190e06 0x14ec4ce848503c6 0xc006859b0f06 0x52640e800b02f6)) (q (w 0x5ee020803d1429 0x108625e87070ebd 0x14bc48f83531919 0x2ad44cb87c11a12) (w 0x1c0c04287c30f8a 0x2a9440781e309f6 0x5ec03886a90c32 0x5143f880e10f62)))) (q (q (q (w 0x1e0c40e851f0f7a 0x2084006800b0da6 0x148403e80031a3e 0x17dc3c2407d8292) (w 0x1ec425e807d0d26 0x1e0c40e80e11996 0x20843de86d3028a 0x2c0a48d1f0a3e)) (q (w 0x10c020800d0006 0x183203ec7030cf2 0x291a070c7850c36 0x20820a4c0d70426) (w 0x2c03e87b70dae 0x38203ec00d0006 0x34001800b0b8a 0x26fc10988c481c3))) (q (q (w 0x12a4349417b854e 0x2c51887c5061a 0x1c0c33c800d0006 0x82450944a9901e) (w 0x1fc4020803d1512 0x1e3c410834102f6 0xc005800d00fa 0x1fc4254859b8e06)) (q (w 0x2a9440b80e102f6 0x332c30c85f70046 0x1e0c38180430082 0x207436b88130da6) (w 0x1f43c788210682 0x1816001800b001a 0x2a9401184a91511 0x384132862b0bae))))) (q (q (q (q (w 0x10401e822d102e 0xc00586d30f06 0x208440e86d71026 0xf412e8209001a) (w 0x2344ef44a98082 0x1c0c17280430942 0xc00586d30f06 0x208436b8813001a)) (q (w 0x12a618684a8811b 0x8c1f185cb1001 0x98407087f90b42 0x1ec404686e50d26) (w 0x10c020803d0626 0x207436987830cf2 0x266c4be87c5054e 0xd0436b8813010e))) (q (q (w 0x3403e878f0fda 0x1c0c41080030016 0x8d21f1c4a90fe2 0x10401e800d0006) (w 0x23211ac4a907c6 0x2a243498209104a 0x1cdc4be899f0f8a 0x19e419f80871336)) (q (w 0x3403e878f0e06 0x1b5c40980030016 0x28543f840879042 0x38444f8023010e) (w 0x18042ff840b102e 0x1e0c020803d0bf2 0x34001800b0da6 0x208440e86d71026)))) (q (q (q (w 0x128454a808c810f 0x23641086d71026 0x1e0c02180410f0d 0x34001800b0da6) (w 0x194c32d8821103a 0x8c5ff859a8083 0x205c070808d0082 0x1aa4205843d0bfa)) (q (w 0x21c3f682350d56 0x1b4c3c187030cf2 0x204c00680030016 0x106410881d0dae) (w 0x52a021c2b91015 0x2fc06887e703d2 0x1f43c7803d007e 0x204c001800b001a))) (q (q (w 0x1040a287f10dae 0x1a7419c8a791042 0x12943f880431402 0x1ef44ce87f5028a) (w 0x1e0c3c7851709d6 0x204c00680030da6 0x2ab427d88210dae 0x21403e800b0082)) (q (w 0x17e430287ec807b 0x1b4c3c186a9103a 0x34001800b1042 0xc20f840a8007) (w 0x149a001c041007a 0x1a42005c3530d5a 0x173c011400d8b4a 0xfe4ba8022807b)))))) (q (q (q (q (q (w 0x18a2020c5a50779 0x16941e1407d8b4a 0x21e2be8022810b 0x8a046c5830045) (w 0x186c01140e18b6a 0x8d62d289668297 0x8a1dec5b90045 0x16ec01143c38b7e)) (q (w 0x102e2de802287c7 0x93a254c5c30045 0x1754011424f8b4a 0x160e34680228afb) (w 0x8a2cdc5d90045 0x175c01145b58ba6 0x16ee2d287d28b73 0x8a2dec68b0045))) (q (q (w 0x92c01145bf8d0a 0x16162c280228497 0x8a2d9c5b30045 0x188401145c38c2e) (w 0x174e31280228b9f 0x8a2eac61d0045 0x91401143bf877e 0x16de2db8022848b)) (q (w 0x8a124c2490045 0x1744011424d849a 0x175e2fd80228ba3 0x8a2eccb170045) (w 0x294c01145fb9616 0x18365aa80228c0b 0x8a30bc7f90045 0x2d24011461b964a)))) (q (q (q (w 0xca619480228c3b 0x8a310c7f70045 0x302c011462594ae 0x1a165e480228c53) (w 0x8a2e0c5c10045 0x29bc011468b9542 0x1a4650d80228d1b 0x8a372c8b10045)) (q (w 0x2a1c01146398c72 0x1d463a880228e07 0x8a3afccaf0045 0x18cc0114785984a) (w 0x1e1e4f480228c67 0x8a3c7ca550045 0x2b7c01147b198d6 0x1f4e62c80228f7b))) (q (q (w 0x8a3bbc7770045 0x16945a047e7996a 0x19f633e80228fdb 0x8a3f8cd370045) (w 0x98c01147f59aa6 0xb46168802284c7 0x17ca011cb0d0045 0x169409345f38b4a)) (q (w 0x1fde2d28c30824f 0xb4a083c5a5020d 0x36c19f8b231656 0xd6c36742d38a1e) (w 0x14bc35f45a58c3e 0x200619f899a8ff3 0x110c4e2480b819e 0x33c5e6480f8bc2))))) (q (q (q (q (w 0x205e26384949027 0x1a4a40cc32f1aad 0xadc45e481d897a 0x208605c86791142) (w 0x319a0acc33502b1 0xc843448297060e 0x191a14bc361057e 0xdc41b0c0031372)) (q (w 0x258414b86ad0e3a 0x1c762568ac4852f 0x143c252844b1611 0x329c1b8482581b6) (w 0xa9c4b088251286 0x220c19f89609107 0xa5e1a98297117a 0xd4c36b89771299))) (q (q (w 0x24dc14b886512c2 0x220e56c8606852f 0xd8244fc37112c1 0x227c441836184ea) (w 0xa5c45082b914d2 0x25841b08370852f 0xc9c36582c51636 0xd861a986ad100e)) (q (w 0xdca1b8c6d712c1 0x220e1a9889f0aba 0x11ec4fb818906e5 0x107c20d8883145a) (w 0xd843e384f7167a 0x16fa0c4c353052e 0x62436786cd0be6 0x2cf20c4c3530d5a)))) (q (q (q (w 0x27dc27b80fb10e6 0xb1416386cd002a 0xc8c32886590cca 0x1ab43e381891066) (w 0x23a0c4c29706a6 0xc2dd408f8006 0xd860018a04852f 0x24b22ddc0031249)) (q (w 0xc4c045f38006 0x220e00189ba8f8f 0x201244fc00311d1 0xc1c348058006) (w 0x22c60018a42870f 0xe22202c0030809 0xc1c143898006 0x22ee00188e28707))) (q (q (w 0x2aea3f4c0030fd1 0xc51d48c58006 0x1886001862091ab 0x28fa471c0031479) (w 0xc31248e98006 0x242e0018c408c4b 0x46a48fc00315a1 0xc08e411b8006)) (q (w 0x75e00181d6823b 0x1ea2472c00311c9 0xc67847a98006 0x24b60018c20924b) (w 0x115249ac00319dd 0xc68044558006 0x252e0018cea9283 0x32b24a9c0031591))))))) (q (q (q (q (q (q (w 0xc630495b8006 0x257e0018c9a92bb 0x49a4b3c0031aa9 0xc11541278006) (w 0x1ad600186b48457 0x311a4bac0031a9d 0xc4d049818006 0xe0018d5c933b)) (q (w 0x25820c4c18911ad 0x1b4c4b049a1968e 0x3bc08587fa935b 0x6260c489a08ff7) (w 0x29da303c2850c0d 0x1f1c36649b98226 0xc261848b429377 0x75a201c33b0805))) (q (q (w 0xc4c1fd836f06aa 0x17141048ab887f7 0x54c132825d0942 0xd6c3e381d700ae) (w 0x25a4177810b046e 0x271618980b90686 0x2ce440e85a90b7d 0x2ad43e28b5b05e6)) (q (w 0x12f4398897d1346 0x16ec19349df8226 0xbf40228b74864f 0x92c2c18785007e) (w 0xbf64bf89b4807f 0x13544ad47858dea 0x27a602b815292b7 0x23a4f9cd0302b1)))) (q (q (q (w 0x101a4fbc7c71a32 0x28064f687b71546 0xb7416c82bd1545 0x52c2e0890685bb) (w 0x102a2e0c5c70b9a 0x52c3644a058b72 0xaec15e87b6940f 0x284e23982de941f)) (q (w 0x223a50dc50f1915 0x3534167801b014e 0x2e640b14a25867a 0xc6418d82710156) (w 0x1c6c51287310e92 0x23ac40885250dce 0x234434e833d1232 0x320c30540ab929e))) (q (q (w 0x52c3c3808d145b 0x2362df87f10b72 0x2a3a51dc2370476 0x1b9c0558a2509ca) (w 0xcf448c88eb1022 0x2ae4a788d10d3a 0x307c10480571421 0x2ac08881a919aa)) (q (w 0xbc452082371476 0xa9c17280b910fe 0x253c4a686d312a2 0x217a055c09111a2) (w 0x2fc0bf8157033e 0x25f43a582cf0636 0xd0c27d80ab0e7e 0x1f1c153887f067a))))) (q (q (q (q (w 0x25441a988d10d3a 0x327a508c94f0da6 0x24c44a685dd0afe 0xfdc42f840d0a16) (w 0x1ba427d84e502fe 0x9c40ab80a90d6e 0x204434e83190636 0x1f543a5891911d6)) (q (w 0x82c10889bf1292 0x25f416780bf1562 0x21fc19e82a70e7e 0x34144b740a9929e) (w 0x52c365417f91e2 0x11bc240440d8b7e 0x11be33483a70c9a 0x11bc483817f1589))) (q (q (w 0x75a0bfc0b90cd2 0x16ec1ba8c53053e 0x63412f826700ae 0x17f465444e58626) (w 0xff428d818e8c9b 0x17742fb857f0c9a 0x63c06b8930831f 0x2fc41f80cf10be)) (q (w 0xb3c4a685dd09ca 0x2ac410489bf1292 0x21fc19e873f12fa 0x2a446882a7129e) (w 0xf4043867c8153 0x241c6198620831f 0x1cdc4cf85930b9a 0x15c432d82131382)))) (q (q (q (w 0x16fc0c787f11292 0x2542272c2a7129e 0x253427289bf8da6 0x2c3a272c237129e) (w 0x188c0474a258626 0x10ec3e385491952 0x115c38b8c150932 0x296c68e89310f42)) (q (w 0x28ee2508a25131a 0x25bc02089ef1261 0x1b4c4a88a3b0e42 0x12844a7894d0216) (w 0x28f634389be9477 0x26324b7c94f12de 0x28ec4b78a25147a 0x25be4a685dd129e))) (q (q (w 0x23a0bdc33d02f5 0x152460a86951866 0x13ec24c8d1d0d6e 0x1a1c3d08457098e) (w 0x28f66418ca89477 0x71a311c6230c3e 0xc6c04781570a92 0x235432388d10156)) (q (w 0xb4c42f87310e92 0x35c5948a110d66 0x328c49e8a3b1262 0x172c4838a25107e) (w 0x177436989510d26 0x1ce44d9810b129a 0x5ec4a4896f067a 0x8dc272898b0fb2)))))) (q (q (q (q (q (w 0xa9c05482f11482 0x253c57a897d0f8a 0x188a055c0b910fe 0x2ac359c61f175e) (w 0x24c406b8b291422 0x26cc085833d1476 0x328c49e86870e72 0x172c4838a25107e)) (q (w 0x25444a685dd0d26 0x5ec4a4896f0da6 0x8dc272898b0fb2 0xa9c05482f11482) (w 0x21fc57a897d0f8a 0x1fb2055c94f0172 0x1aa465d854907b6 0x1a1c4c0808f0cba))) (q (q (w 0x26fc34387c70d66 0x328c579893d0122 0x97c1308313107e 0x42c48c88eb0bba) (w 0x13940bd8949046e 0x2e415382f11482 0x824108894d129e 0x2a643f80a90156)) (q (w 0x2ae06d850f1611 0x25440a587511459 0x25240bd85b90da6 0x2a44a68343129e) (w 0x1aac51e43db90fe 0x13960a5840d0ea2 0x13922a4cb911909 0x1ace4a789bf0bba)))) (q (q (q (w 0xf6a3f6c6d3129d 0x2a41a1894d0d66 0x25be27289508d67 0x22c422b80e508fd) (w 0x32f410f822f010a 0xe9c334805d08aa 0x10ec3548ca888ab 0x188c38b8c151302)) (q (w 0x1b4c4a886870ee2 0x17740548343129e 0x1e84458c94d07b6 0x25342ee8455131a) (w 0x28461ed84a10d66 0x23c44bac31312e9 0x28464a683db1422 0x25442fac6870be9))) (q (q (w 0x28961a1894f0da6 0x254430c86a90a4d 0x32a4293c94f0da6 0xe961a183a5144a) (w 0xfa421d85f71951 0xe94512805d0bba 0x24c44b58a5b0e42 0xf6c05484a11422)) (q (w 0x277c5b343a5929a 0x209442f8497107e 0x2e435585f5127a 0xa9c3698951067a) (w 0x44c4ec443b929e 0x149c32645f58896 0x1f1434985f5127a 0x1cc44be89a3156a))))) (q (q (q (q (w 0x149e15380b916ce 0x23c2d28c7b0c45 0x149c41f89cd1556 0xcf436989510876) (w 0x25d221dc5dd129e 0x149e2ee84c908aa 0x16ac14ac2950c29 0x168c1f685710da6)) (q (w 0x1d5466c838b003e 0x1b7436d87b50df6 0x82c1678bb5111e 0x277439282090422) (w 0x1f346098ab5134a 0x172c1dc87c30f9e 0x21465e89070e3a 0x20440988527127a))) (q (q (w 0x253c19e80b911d6 0x19a42ee8589054e 0x7e1a1843b1262 0xfb642f851b0c99) (w 0x2fc06785f708de 0x241c57a82cf0412 0x1f0c3e7870713ba 0x20fc153894f067a)) (q (w 0x17dc1f6817e8a4f 0xb3c10480bf019e 0xa9c4a7833d15ea 0x11c09e417f907e) (w 0x1e34370852501a6 0x114c0d885350f16 0x16a4246848f08a2 0x1c5417982910472)))) (q (q (q (w 0x1cc439c89a3156a 0x2544293869302fe 0x2e448c88eb1022 0x10ec49885dd054e) (w 0x7c41f81130686 0x25341ed86b3074a 0x193200fc87f0152 0x17dc65d86cd0a8a)) (q (w 0x1a1c4a78af50412 0x1e8426388b0808f 0x1f1434985cb120e 0x7c49e804712fa) (w 0x10ec49887ed12a2 0xf6c2ee86b3074a 0x21fc0548343129a 0x331c4a8401f8172))) (q (q (w 0x7c45b894f0da6 0x2cdc44187f4803f 0x171c023c24b060e 0x5fe46a86468153) (w 0xf020d8c9bf129d 0x7943e343a5975e 0xa721edc37706de 0xabc6a241e583ca)) (q (w 0x6c418883da853b 0x1bc21f6c01f1136 0x19b4081443b8bbe 0x1c007876905b6) (w 0x2802081c30d0576 0xb6e00f889b061a 0x11fc1d181fd05c1 0x4a20fec2bb0cda)))))))) (q (q (q (q (q (q (q (w 0x1fc2a28d1d136e 0x30cc333898118de 0x3c23b83a3199e 0x4a2292c68708ae) (w 0x1dc468e835906ba 0x107c29445278d0e 0x7f429284790a4e 0x263447884570d0e)) (q (w 0x5f433683ed0942 0x226c16d82bb001e 0xb7a0fec94d003e 0x149615d821d061a) (w 0x149e2c282450fe1 0xabc34989ab15e5 0x2d0c1ba88b70686 0x17c0a380210122))) (q (q (w 0x97459385e1120e 0x20fc43f891911d6 0x19d4186894d07da 0x15cc00f889b0b8e) (w 0x8542818150828f 0x2a2435b810d0226 0x1b7c51887d505e6 0x1a4c3e187c51346)) (q (w 0x8dc12188b7055e 0x19d42e38573028e 0x2aa4468869d0a4e 0x7f410e830d0a4a) (w 0xfb441f88eb1022 0x226c3368463129a 0x21fc4a78341003e 0x252416d81ef000e)))) (q (q (q (w 0x9142dc8b26828f 0x51c0d841fd843a 0x226c0fe894c828f 0x176c5274503803e) (w 0x25445c8893c8a4f 0x321445b86d30e8e 0x17dc2d18d0b046e 0x172c2ee8929061a)) (q (w 0x16042818527120e 0xb6c15d81470446 0x19b44a683ed107e 0x51e4a7801f1136) (w 0x3f418685251401 0x226c336814710be 0xc3416e4147803e 0xd9a111c01f1136))) (q (q (w 0xb620bfcc8702fe 0xc345188a890412 0x12f42e386930f8a 0x19ac4a481471262) (w 0x7c44d86790446 0x189216dc3ed107e 0x1b4c4e48951066e 0xe6c1cb838109fe)) (q (w 0x16642c980a5120e 0x1da41048aa303f6 0x204434987c51462 0x51c49884bd1232) (w 0x21fc111866b1292 0x7c44d8679129e 0x253416d83ed107e 0x241c31089be85bb))))) (q (q (q (q (w 0x253430282dd0b9a 0x88c33589490c96 0xb6c00f889b129e 0x253c41789be8447) (w 0x226c11188b70606 0x143c5944223803e 0x1f544cb834105b7 0xd9e11b8b2685bb)) (q (w 0xdfc137820d03ed 0x2c8c3d2839b0fba 0x31246458a790d6e 0xcdc34e850f05ba) (w 0x23541bb41f78ae6 0x7dc42f8b970482 0x24c425e8811046e 0x2fc1f6883f028e))) (q (q (w 0x253c43f830d0446 0x7de00f889b0b8e 0x88c12e8ca1164d 0x7c44d830d129a) (w 0x2e5c3cd8c4a84df 0x9bc104821d1512 0x7c44d894903ee 0x1a7411181471262)) (q (w 0x7de43f894f066e 0x2f3c56c8025141d 0x226c186894d0446 0x2074498421d803e) (w 0x19d41f6883f028e 0x9be10e89490b8e 0x2c9c0ff82411009 0x241c10485e1185a)))) (q (q (q (w 0x324c2c9885f172e 0x1f144cb8a3105ba 0x171c2b988d104de 0xc3410e894903ee) (w 0x12f44a6894f10fe 0x7c44d81471262 0x88c05f83ed107e 0x1b4c1a1896e83ef)) (q (w 0x92c45b867905de 0x25340fb85b9046e 0x10c4df421d929e 0x8745938aa30162) (w 0x143c59182dd0e7e 0x7f42dc8b970682 0x12f44a6894f10fe 0xfb441f81471262))) (q (q (w 0x226c0fb8223017e 0x160c6334043803e 0x9060fb824a8163 0x2e5c16e873f0439) (w 0x90445b82af03fa 0x12f44a6894f10fe 0x7c44d81471262 0x88c05f83ed107e)) (q (w 0x7e02188d103ee 0x253c369808d12a1 0x7e00f81f7129a 0x10e15b830505bd) (w 0x66a046c5e1185d 0x325a0a3c19f0be6 0x26fa0cfc8d50322 0x7de14580670f8e)))))) (q (q (q (q (q (w 0x2e5c0cf836d129e 0xc34112825702fa 0x170410c419f803e 0x1b4c394894d12a2) (w 0x4d449e80010d26 0x2bb4069823703e2 0x26c46ad82ef05e2 0x262c3a089eb055a)) (q (w 0x19e419983190e9a 0x23541bb830d1136 0x23ac40882690532 0x1a74296883f050a) (w 0x238c45b82af129e 0x7a09ac343003e 0x7de4a7813503ee 0x32a4346854512a1))) (q (q (w 0x18042fc8a890da6 0xccc6988907129a 0x1cdc4cf82291292 0x117c05c82f10216) (w 0x1cc44d18aed127a 0x67c44d82091ab6 0xabc1a1894f026a 0x14b441f88e3116e)) (q (w 0x7dc113821b0f6e 0x15146544135803e 0x180424385f9127a 0x8dc36f85af05e6) (w 0x17ec15185c70ae6 0x19e44a782af0d3a 0x187c2d288e3116e 0x17fc4a487ed12a2)))) (q (q (q (w 0x7c09a837311aa 0x32a20cfc9a51346 0x7de00f85450c02 0x30c31482390601) (w 0x138435582f301a6 0x26342a5811301f2 0x9dc18f81f7127a 0x1d245c5819f04d2)) (q (w 0x5f447588111346 0xabc34e852d107e 0x22dc33c81d30392 0xc3444d833311c6) (w 0x23542d2894f06de 0x254400f813506e6 0x263417140c38fda 0x17842fc81f709ca))) (q (q (w 0x30c3e189b5120e 0x20fc2d285ff1292 0x19e41b988d50a5a 0x7c47188b7026a) (w 0x30e4a687ed12a2 0x257c30085f9197d 0x191c4df4135803e 0x25344a78135033f)) (q (w 0x253a061c0c311a2 0xa241304135833e 0x15cc4838ca50bc2 0x17fc4a485c7136a) (w 0x67e00f809d0132 0x6e404586590d99 0x1034127819f03da 0x25344a886ad06a6))))) (q (q (q (q (w 0x25f44cf87c50da6 0x32c4067899b0e6e 0x217c19f80b9107e 0x22dc09a894f0186) (w 0xdba045cb33133a 0x253c369895106a6 0x22e045889b061a 0x9e416288330361)) (q (w 0x27da045c01f0116 0x17fc00f41358d56 0x2c046198980833f 0x13ec49884a1131a) (w 0x1adc50f86930716 0x267c3ec87c50b22 0x1bd439b898b12fa 0x253c19c869d107e))) (q (q (w 0x10342b985c70cea 0x180465486ab0f8e 0xf6a0fbc01f0bf2 0x226c0fb821d8626) (w 0x30c42f87c71352 0x67c4a4808b11a2 0x2e43c242238362 0x40c04c8b4e8483)) (q (w 0x20fc120889b06ee 0x7c49a890707b6 0x22c46880c310be 0x2040cf89490362) (w 0x2e12081c22300fe 0x18c413085c70ae6 0x178402d84430ebe 0x9043988907134a)))) (q (q (q (w 0x226c41f80b90dea 0x88c081830d0626 0x22c46880c310be 0x40e0cf89490362) (w 0x241c0fb8a890ebd 0x30c42f883f0482 0x267c0cf89490362 0x89444d8d5b0e6e)) (q (w 0x23440818209003e 0x6c410e894f0116 0x31f446a401f929a 0x30e3248bf08117) (w 0x40e1d384d506c1 0x67e21284290b55 0x2a7a0d8c4ad0859 0x21422b87a1163e))) (q (q (w 0xe9c3b184d10bee 0x130c56241f78cd2 0x22bc18389528447 0x1b4c4cd892b0483) (w 0x17fc43b8927067a 0x212137c91301ae 0x1d8c268851d17c2 0x9de33481f7074e)) (q (w 0x23fc09882cb04de 0x249a137c0b90446 0xa2600f82798dae 0x1ad4495426f84de) (w 0x244c25e803b0da6 0xb2c2fe892703ee 0x2e411188ff0262 0x9e400f8731156a))))))) (q (q (q (q (q (q (w 0x16840c641f784de 0x177426b805d176e 0xa66369892684df 0x245c3e482c59256) (w 0x23fc563871d1226 0x7dc41b80b904de 0x1ad401d41f78512 0x20dc13b8913097a)) (q (w 0xb2c495828904de 0x7dc3e18ab50172 0x67c2e588ff0532 0x2e40fb87c3134a) (w 0x1ad448b403b9246 0x2b1c252801f11fe 0x1f1c1ba41f7896a 0x20dc18981e903ca))) (q (q (w 0xcfc4cd80bf019e 0x25dc57c87c685c7 0x9021b0c1e30a3e 0x7c1b0885705c6) (w 0x7dc48989270dae 0x248c3d689dd1256 0x26943e186930942 0x24742e380b9033e)) (q (w 0x232201dc2990076 0x7de49383331886 0x7dc42b833f124d 0x6c459f871c83ef) (w 0x1b7437d804c8363 0x2d9c06583d50036 0x2ae44ee8725059e 0x2b1c25c87cf0f9a)))) (q (q (q (w 0x245c343858d1226 0x10447f85cb0362 0x109c21284230172 0x190c47080751006) (w 0x24ac0fb857b0c82 0x2dba026c03b0532 0x12f439886b5156a 0x32e21380b916ce)) (q (w 0x190c065826f106d 0x24ac491804d03ee 0xec2b9891d0532 0x9dc26a84548197) (w 0x1342ed80cb1226 0x15cc48e82cb1246 0x67a01dc2890076 0x2694244804d8c82))) (q (q (w 0xe445f240cb956a 0x109421185730b92 0x2e5436741f78852 0x26243e3814b0652) (w 0x16e414c892b0296 0x7c1e3803b1246 0x241e2424184f2 0x1c3a137c0130022)) (q (w 0x77c193861f0016 0x16943568c330cb2 0x2e32381e311aa 0x7a13bc4d1003d) (w 0x134c00f41e383c6 0xb8e2aa801e8513 0x7a0f0c1e1003d 0x10e400f43618a3e))))) (q (q (q (q (w 0xdfe290801e86db 0x7a1cdc51d003d 0x14fc00f43d5887a 0x10e629d801e87db) (w 0x7a21ec53d003d 0x150400f44558a86 0x13462ab801e890f 0x7a269c559003d)) (q (w 0x110400f443f887e 0x13562af801e8883 0x7a222c445003d 0x159400f44e58ac2) (w 0x140e2ad801e89ff 0x7a26bc4d7003d 0x133400f44cb8996 0x1316262801e899b))) (q (q (w 0x7a28ec55d003d 0x158c00f41e983d2 0x145e28b801e8a3f 0x7a28cc519003d) (w 0x76c00f45218a72 0x7660ec801e83b7 0x7a0eac1d5003d 0x79c00f41eb83d6)) (q (w 0x149e2b7801e83cf 0x7a29cc567003d 0x15ac00f453b8ad2 0x7e2b6801e8a7b) (w 0x111a29fc54f0a95 0x153c26e44478a9e 0x14a62a7852889bb 0x13620f6c54f03d9)))) (q (q (q (w 0x153c26f44d98a9e 0x150618a8ad489bf 0x7922a1c08103ad 0x17244f341e58626) (w 0x153e33f871c8a97 0x5fa216c67f0859 0x2e45e9417f86a6 0x155e01c8a448aab)) (q (w 0x6c2055c33f0155 0x12bc38341b18cfe 0x156e3408af28ab3 0x27ca01fc5b9007d) (w 0x7a4293455d866a 0x1754318455f89ae 0x6e40f58561811e 0x1b222b1c5390a4e))) (q (q (w 0xfb4406456587da 0x2694026842c8acf 0x13633f8427156a 0x1342b4c7c30a9d) (w 0x172c48b84ad009b 0x109c21280ca8ad7 0x172c02640cb8cfe 0xc3c0f48376809b)) (q (w 0x1a1c1f68b9c8adb 0x14ec05085388adf 0x9bc15d82d08ae3 0x3ac1cd8517078a) (w 0xe2c23f847901fe 0x1616369892a8af7 0x13602689270c2e 0x19dc06587c31369)))))) (q (q (q (q (q (w 0x19dc4da40cb8b9a 0x24ac3f388ae8b1b 0x2ad424782990226 0x32c2c685c18f86) (w 0xf0433b804d123a 0x9dc48b883711fe 0x109425084c50512 0x24aa2f9c923084e)) (q (w 0xa641e884490af6 0x1f3455a87250912 0x109c21284230f86 0x12b412088930cda) (w 0x15ee22287c68913 0x52c00f85f58d9e 0x1b4c41b892b03d2 0x173449384890b1a))) (q (q (w 0x14e22c6c5f31246 0x1612311c3d50736 0x249c28b826f173a 0x189649185f30c46) (w 0x1894326c4571761 0x1d42c6880d0b7a 0xfbc1f5807900ee 0x224c336862307e2)) (q (w 0x24742f989230482 0x2ebc137458d91fe 0x24ac4068b9d0296 0x163433886730cee) (w 0xfac03c807700ea 0x17cc31183f107de 0x145c38b458d9246 0x15f421f85390c4b)))) (q (q (q (w 0x163649185f30b1a 0x145c13786191805 0x17cc311843f0a72 0x19c614c892b1246) (w 0x19d40cf89a50ad1 0x2fca2b4c5c70ae6 0x15a4020880d08ae 0xa64495867111fe)) (q (w 0xfac03c807700ea 0x16342f983f107de 0x9f4419458d923a 0x3f40d98177011e) (w 0x15c427c800f0576 0x145c29d892d08fa 0x15aa0bbc6ab08b2 0x9bc5ce85bf0d0e))) (q (q (w 0x188c14c892b02ee 0x248c2f9858d0cd2 0x904449867111fe 0xf420bbc67111fe) (w 0x172c2d8838b17c6 0x91426185a30cea 0x20dc1e282370406 0x3fc07b80eb04be)) (q (w 0x10a42128423118a 0x904449822d0cd2 0x90418688928367 0x124c02689168407) (w 0x1361e384a1098a 0x1342ee82030365 0x159c495404d82ee 0x1dc03a86730cee))))) (q (q (q (q (w 0xfc41f783eb00f2 0x13ac27984788367 0x80c2fe826e8407 0x19a413b83a70bee) (w 0xf1402688fe878b 0x149a026c92302ee 0xf1621f81e90c4a 0x44c4958b89115d)) (q (w 0x2ad424782990216 0x2b842588427084a 0x15f41e288370962 0xf1649181770366) (w 0x5541ba80590f8d 0x20dc07b830f03d2 0x1f0c14c892b1772 0xf142b985ab134a))) (q (q (w 0x13448e8429084a 0x67a02cc1770366 0x7a40a7419f8ae6 0x15a42448692878b) (w 0x247402c88ff095a 0x245c0bb81b3009a 0x32c2e0869280b3 0x9dc249883711fe)) (q (w 0x245c02c84a10512 0x13448e8427084a 0x16649181770366 0x5dc02c83ed0589) (w 0x18744ae83de80b3 0x10fc13b8521077e 0x23c21e826e8197 0xe8c31885d50b86)))) (q (q (q (w 0x9dc0bb8b1d07be 0xe6c29341b3887e 0x23c10181b904de 0x9dc0bb805b07b2) (w 0x24b416b8c8887b3 0x13ac2798a270cce 0xf641f4895d09ea 0x5dc07085d50b66)) (q (w 0x6cc21f82770cda 0x18c2070c43f0c62 0x23fc21f80e10b86 0x17142e685c71246) (w 0x136026891d00b2 0x248c21f85d70b09 0x224c120803b11fe 0x1522026c927009a))) (q (q (w 0x16622b82d1010e 0x1f4a070c5c7033d 0x11641c3895d0b86 0x5de1d4865708b6) (w 0x175a026c2790099 0x249c36b8923087e 0x97a0cfc2991256 0x6ce2da822d0496)) (q (w 0x52c30b83a51579 0x2d5c14c892b1246 0x13404385b5045a 0x23fc12088930cd6) (w 0x10fc1ef419f833e 0xf7a120c3bf0996 0x2032168c3bf0996 0x1d425284b50482))))))))) (q (q (q (q (q (q (q (q (w 0xfbc1f5807900ee 0x15f4026891307e2 0xb5e1f685388483 0x1b4c495814b0c61) (w 0x10fa1d2c5b9124e 0xe9449383d98dae 0x2ebc5ce826e8913 0x19dc5b744f587da)) (q (w 0x1344898427122e 0xf540a584f48a93 0x15242de83a504f2 0x10941e8875d156a) (w 0x173402689130722 0x67c48e848911fe 0x30a2162c2c50846 0x10fc12083e70836))) (q (q (w 0x203447f83bf0afa 0x128425284b50972 0x1e403b8075058a 0x244c1f883ef07d6) (w 0x67e491819f009a 0x90622081eb003d 0x23a444182470359 0xadc34783050482)) (q (w 0x132c0cf803b1126 0xdb40ed801e858b 0x1aac24c826f0252 0x24ac366865d0d52) (w 0x9be16284cb0532 0x248a162c1e906e9 0x1264091808f0c3e 0x1b34367826f0cba)))) (q (q (q (w 0xb1414c892b0d0e 0x67c01d8893061a 0x1612091c4cb0482 0x249c12081230f8e) (w 0x337c3d541238996 0x8dc5e785b1008a 0x108c18689231252 0xec4498429084a)) (q (w 0x12e40fb8b930b96 0x134489819f0cea 0x1e41f583ef00ee 0x23fc0fbc3f100ea) (w 0xfb42c241238246 0x23a091c9270246 0xdd453d826f83b6 0x30b43e38923087e))) (q (q (w 0x8b40fb88ff0bbe 0x2e4c14c892b061a 0x2f9c3be870b01c2 0x244c0918917094a) (w 0x19d42128427009a 0x1e41f583ef00ee 0xec44983f100ea 0x283201dc279033e)) (q (w 0x34541b8404d845a 0x333c29386670d86 0x106c23b847308e2 0x14942c085a316ae) (w 0x93c04e809f0576 0xc3462e825f04ce 0x19ac3e3835b06b2 0x13cc41c4075845a))))) (q (q (q (q (w 0x1e619c82da80ef 0x2a9a070c0670b75 0x402091c64305d2 0x2d9c413419f82fa) (w 0x7ac44141f790b6 0x92c56b83c084f3 0xf5429342998f62 0xba625c869285b7)) (q (w 0xe9606b8a491039 0x2b6a1f5c03b0d2d 0xec37343ef8076 0x108e01d86ea87e3) (w 0x1d5a1fbc03b07ed 0xec28944258076 0x10a601d86fe884f 0xd1a244c03b0df9))) (q (q (w 0xec1a543478076 0x13ce01d8c2a8697 0xe0227ac03b186d 0xec28a43818076) (w 0x145601d855a8a27 0x562292c03b1329 0xec00b41598076 0x152601d8d50802f)) (q (w 0x122201dc03b0ab9 0x275c1a284898126 0x2e2c2a88aed1a1a 0xaa416787311346) (w 0x1b841f845518172 0x15762df8a068ab7 0x60a2b3c1eb06e5 0x32a2b4c15b0182)))) (q (q (q (w 0x16f41df88170afa 0x145c63640cb88ae 0x16162fb856b8736 0x145c46f458d8f42) (w 0x17dc65c45b188b2 0x76c2b045b38cd2 0x2d14614456183d6 0x1584168852707ce)) (q (w 0x10fc2be84cb077e 0x5545dd8afc8b83 0x3dc336830f0832 0x17ce2c285268833) (w 0x51e358816f028d 0x16ea30ec4b1125d 0x18961bb836f03d6 0x1f82338c33f01f1))) (q (q (w 0x982346c5f70bfa 0xfb4366469780b6 0x18b42fa46b38d0e 0x17e430087e08beb) (w 0x23c2d284390d6b 0x1b0e3e3837303b6 0x1b9e0f185190a79 0x171c19c869d1321)) (q (w 0x191c2ae88cd0cea 0x17fc49986d31276 0x13bc27d801f0942 0x1b9c42d853d1272) (w 0x78c1b946eb83d6 0x1bf6187836e8de3 0x24ea37fc6d71271 0x1c2e3e387078da6)))))) (q (q (q (q (q (w 0x23a387c9fb19b5 0x26a238ec1db03d6 0x132c29c472186a6 0x17d437586c28e53) (w 0x24ec36b86b50872 0x100416b46c38da6 0x24e4361893685af 0xb5e25082d68803)) (q (w 0x1b0e0f183ed0a79 0xdba375c3ed0929 0x574292474d8606 0x2d8c42a415d82b6) (w 0x7ac0c947559986 0x7ac1bb47579106 0x24ca3afc7c70ebb 0x33cc38547638a96))) (q (q (w 0x1c3c42986fd0412 0x123237ec3111266 0x1bf441d4115822a 0x1f0c3e285591462) (w 0x22cc3b182370a9e 0x2f7c35e85748dfb 0x26d43e18ab50d06 0xf1c2e386750226)) (q (w 0x1c3a3b1c3b9095a 0x24ec3b1883b0da6 0x1bf649988b30dfa 0x1d323b1c6d31271) (w 0x1b5413ccb8f04f2 0x314427a474d8dfa 0x23343ed8591041a 0x1b3436786ad0c1e)))) (q (q (q (w 0x1234297845108a6 0x1e9c51887610aea 0x2a9c5e587a50f56 0xd6408581ad046e) (w 0x24ec344830314da 0xee437e82b70e9a 0x100443d8809095a 0x24cc2e385730cea)) (q (w 0x2d424d4303878e 0x9e426f8855015e 0x27ec5be8b7b07f6 0x104417893b0da6) (w 0xc0c497868f078e 0x24428a40b5860a 0x9744e5837488a3 0xbcc17882370686))) (q (q (w 0x1b7c224849f0216 0xfb446682af0d3a 0x82449d8aa90d0e 0x1042b988530da6) (w 0xf1c181892f061a 0x1bdc3e189a30986 0x26d43e28a310f9e 0x2d445986751266)) (q (w 0x126e41d86ff1272 0x2fa40a1851d093d 0xc34020837705b2 0x19241e38303125e) (w 0x126c42982090c9e 0x19d44da87c51462 0x1b5c49980b51076 0x1c3a05ac49b13f6))))) (q (q (q (q (w 0x126e05a81438dae 0x1c2a26fc3ed0e0d 0xdd426f801f088a 0x1c3c24d84cd03d2) (w 0xc0c497830d016a 0x13ac57740b5926e 0x10fc0f48527003e 0x2d4481830389ae)) (q (w 0x26a20a1c143126e 0x10fc31885eb020e 0x24dc05a89030bc2 0xdbc0db81ec8937) (w 0xc344fd849d0eaa 0x24ec36a849a836f 0x2a24104836683db 0x1f144d28a310b5a))) (q (q (w 0x171c2b986750f86 0x90409a871686cf 0x24bc1f6868705ae 0x34e434984a10962) (w 0x18c4602860f06ce 0x20ec49985c70cea 0x2d448185e10286 0x6da09ac1ed126e)) (q (w 0x4d4221843f0dae 0x50c05a8903126e 0x1694137801e816b 0x4d621f83ed0482) (w 0x50e0ed8487003d 0x18841e086d707d9 0x17bc5ce860d0bb2 0x52c641860b0bda)))) (q (q (q (w 0x16e4369893b0b7e 0x24e405a89370802 0x11143e38750816b 0x52c64186310c16) (w 0x74c1a88372836f 0x1aac314862083db 0x2d42fe85f70fc2 0x185c0a58baf0782)) (q (w 0x2d434687631276 0xd4621c855c85af 0x2f3a200cb6105c1 0x135453d449b813a) (w 0x1b5c0ed808f0b4a 0x1d8c49d849b0bba 0x24d224dc0b51272 0xdd41ad807506ba))) (q (q (w 0x126c03ac22d0bba 0x2d416b87631276 0x4d62658134816b 0x2d649b830d0169) (w 0x172c2a783b90211 0x18e408b878e8213 0xb5e33580f2822f 0x2ea2079c66d01e5)) (q (w 0x26f224dc9971462 0x297c1258947056e 0x135618886750cee 0x137e2dc824b0c35) (w 0x173407982e91275 0xba626a82d712b2 0xe4464982830b31 0x24ec16b89590b9a))))))) (q (q (q (q (q (q (w 0x1f14518899701e6 0x140428683f68507 0x6c06484670dd2 0x16645cf86410aee) (w 0xa0e14182e887ef 0x3032174c4d517fd 0x208c174859107ee 0x2564079893b11f6)) (q (w 0x8241fc42e985ae 0x2ffc16b89590b32 0xba626a82e910d2 0x133c2828ad3128d) (w 0x92413243f789ae 0x174188826487f3 0x150c04744cf8b8a 0x9140718c0902aa))) (q (q (w 0x25642e383f9099e 0xc4402e85c505ae 0x38c1fb896481c7 0x2444079893b05d2) (w 0x32dc26b42e98506 0xfe6141891107ef 0x133e2f0843f07d1 0xe2c1fc8cb712c6)) (q (w 0xa0c488805d05d2 0x1354071869285d3 0xba44cb87c507ee 0x3332071c2831222) (w 0x178426783b50066 0x38c25084b512c6 0xc44141891100ba 0xce079893b05ae)))) (q (q (q (w 0x28bc61c80e705b1 0xdda071c30d16c6 0x11b428280f383c6 0x8240fd4283932e) (w 0x259414180bf05b2 0x143c4b241fb861a 0x7ea141c0d108da 0x2124141886914be)) (q (w 0x258a0fdc9970066 0x13ec28281e31746 0xb5e4cb846d1446 0x165c3208d470701) (w 0x35406282d90412 0x25945cd82d7017e 0xcc424830d1046 0x21a2062ca31132e))) (q (q (w 0x265c0fd80c50506 0xdda062c0331092 0x171c488843f0ac2 0x1a4c4da8b470b8a) (w 0x212418680d594be 0x1b5c06287c50066 0xf6431840c592ca 0x2b744b183670c1e)) (q (w 0x3141c8891112ca 0xddc30288d483f7 0x1702141c30d01c6 0x21a453889470dae) (w 0xcc42484630506 0x2072141c9970b12 0x258c14185c703f6 0xe4452f89651222))))) (q (q (q (q (w 0x3160198849018a 0x3143e286d701a9 0xcc424830d12ca 0x5045fe82ee818b) (w 0x1a740228a790c6e 0x8dc5e78c1b0a1e 0x21a4068892912ca 0x2aa446d82af01c6)) (q (w 0xcc424830d0cd6 0x258c388873f045a 0x1f5403c896481ab 0x2aa446d80d5132e) (w 0x21a4068822d061a 0x21244ac866b01c6 0x12f446080c50066 0x21a203cc0331092))) (q (q (w 0x101c3c140c586c2 0x19b44f68a2f1872 0x1e449d830d01ab 0x38e06a893a80f3) (w 0xc140198849097a 0x41c1b741fb80f2 0x11c21f86310bd6 0xa0e03c83050bc2)) (q (w 0xcc4248c4d01c5 0x1a740fd8079060a 0x286c07142d791b6 0x244418289590b9a) (w 0x1f431840e380f2 0x17742fb81b3004e 0x1e4182803301c6 0x23a2071c1fb0506)))) (q (q (q (w 0x38c222862f004e 0x1e415b83050066 0x2d3447440e38506 0x251a0d9c68f1106) (w 0x1a744b182d701c6 0x21a446d8c1b0dae 0x2dc61c812681c7 0x19243278a610376)) (q (w 0x1abc21582470456 0x2b6406a80331566 0xc1415b834d0f7a 0x2bc61c403380f2) (w 0x194c5548b7b14c2 0x259407180330c96 0x1e44718079060a 0x120413b83b28067))) (q (q (w 0x1400780eb125a 0x2ed406f400f8cda 0x177c52740798772 0x25940a2893a816f) (w 0x352071c51b01ab 0x22940718c6d0a46 0xbd40cb896701ce 0x9dc2b5852681ab)) (q (w 0x39e39d881c81c7 0xcfc05c850f097a 0xcc45240eb819e 0x6ee05c8b02824f) (w 0x31b20fdc08707c5 0x352115c16f083e 0x356115895f032a 0x35447280e1032d)))))) (q (q (q (q (q (w 0x107c63684ed09d6 0x1e0a06ac22b12be 0x62c0b5808b044e 0x35417a8c7912be) (w 0x105c051808e8117 0x1e0c48d802504ea 0x1b40ce816b02ce 0x22ec19340e185ea)) (q (w 0x5bc4b3806700d6 0xc0708c6d0d62 0xa2a001c0d50116 0x16543c1806b044e) (w 0xc1ff840904f6 0x16ec1b9400385ea 0xc9c0b8808e8117 0x148463640d5858e))) (q (q (w 0x102c3bb83c081c3 0x10fc04785d50492 0x16d40f5856103b6 0x236c001886882e3) (w 0x62e199833f1242 0x4f44ea80930695 0x266c39c87150396 0x24e1758291019e)) (q (w 0x2c6183824b0161 0x4f20cac2131ab1 0xdba0cbc13b0912 0x122a113c3070eae) (w 0x10ea115c64505ce 0x1b4c451427b845e 0xa460f489868507 0x16e216bc5610a79)))) (q (q (q (w 0x7fc03b8261001a 0x22ec13f832b040a 0x3ec0338097080a 0x5bc0cd819d01d2) (w 0x14f42a68d1b0812 0xdcc0f685bb088a 0x51a006c36103c6 0x14f4293854d08ea)) (q (w 0x7b42dd8651088a 0xd840f18373001a 0x14ec03d819a801b 0xd8414480f113a2) (w 0x3436988d880ef 0xb9435c84850daa 0xb43fe8400828f 0x3f423180070056))) (q (q (w 0x33141ea853c800f 0x1ff422d89c700f6 0x78c07e819b0902 0xf842b3402b86c2) (w 0x1c66b802a83db 0xae1b081e31a7e 0x349c15e8231001d 0x88403681bd0f52)) (q (w 0x66c003802b06e6 0xd840f180fd1a7e 0x17fc13b8bf4800f 0x6f4693847d0902) (w 0x78c1b983610336 0x319419987b2801f 0x1b4c423402b81d2 0x1a4c3e189a315da))))) (q (q (q (q (w 0x6f633c8a4d0b8a 0x1f0c369854f121d 0x8dc12282531346 0x20ac199884683ff) (w 0x1b9c21f81fe840b 0x6f41b481c504c2 0x17e40098b59008a 0xdcc05f802b0436)) (q (w 0x1a4c2e2811319ee 0xd2457689a30f86 0x8142588679055e 0x1dc0f6800706c2) (w 0xb9435c8485001a 0xae0a386d503c6 0xd840f1800f0341 0x3c300802a801f))) (q (q (w 0xb9435c8485001a 0x51c0038c3d0daa 0x1b54242800d03da 0x30f2003c2e50d72) (w 0x13dc0cd400f988a 0xd8414480f10a76 0x1de21f85268057 0x348410241bd84ee)) (q (w 0x12b42e6802b0d26 0x19e44ab890f001e 0x78c1b081bd055e 0x1c33686690da6) (w 0x1e36a81470692 0x14f429d843f09b5 0x169c2de81fa801f 0xae11b85c50c1e)))) (q (q (q (w 0x23a0a3c4390a75 0x116c1c341ed8882 0x79c0ec808e83f7 0x79e2ef846e83b3) (w 0x131422b86870dd5 0x14e41688bd483ff 0xff41b683a30a4e 0x86e36a8962840b)) (q (w 0x3d649c80f50f65 0x88602e84d702a5 0x89a0accd0302b1 0x21412542318daa) (w 0xc5c31f831c84ff 0xb662128bf885a3 0x12a2173c3b70d41 0x19f40a5857d0782))) (q (q (w 0xc1c58a888285d3 0x161c103866685df 0x34cc2f5895c840f 0x178421f863107be) (w 0x18c42f5810685eb 0xc5e2ee84450623 0x11f218ec42b100d 0xdd2195c8cb17b2)) (q (w 0x7ac1ba434b8a3e 0xd9c137837486cf 0xd9e26289ee84df 0x220a1c0c4430f39) (w 0xabc0ac43a38fee 0xbd613b82f482b3 0x1dfa1d9c2890789 0x221a1dac9ed01fe)))))))) (q (q (q (q (q (q (w 0x160405b43c58dae 0xf8621f853887b3 0xb7c07b89f10235 0x19b415b83051216) (w 0x197422b845b0cae 0xf8e3698886860b 0x16bc39582930479 0x2f821fbc6dd0b56)) (q (w 0x2d4412543f9898a 0x1c741b943fd846e 0x20a417e887487ff 0x2fc14482771362) (w 0xbf605c848108f2 0x10062d2871d0a79 0x17f420d82fd1101 0xe6c32e86ad10de))) (q (q (w 0xc1c1af826e85fb 0x6f2202c68906b2 0x21e2203c1e306c2 0x166c17744258bee) (w 0x16e431842ef8496 0x10ee5d0826e8857 0x7aa221c71d06ed 0xd6444488830daa)) (q (w 0x11be183836f0326 0x30f223ac00b10dd 0x5fc1bb886f061a 0x134335898482ff) (w 0x17744cd886b061a 0x27744cb89831102 0x21b433c87cf0f8a 0x13643a846308de)))) (q (q (q (w 0x52c5d78c8310f1 0x1343498ac70b8a 0x21d4237886d0cf2 0x4d42d2871d02fe) (w 0x1362b783ed0d0e 0xf042108617036d 0x21f4237886d10ea 0x21ac186807482ff)) (q (w 0x21e421c800f028a 0x17ac2e388810bfa 0x5fc21f85d70c62 0x1d641484630b8a) (w 0x2ad40bfcd07001d 0x1a4c53287c309f6 0x19e44c3882900ea 0x21f4231846f10da))) (q (q (w 0x14bc5e84075809a 0x1c740f485a51052 0x21f422580750392 0x11bc4368679009a) (w 0x13636b88850da2 0x212a03ac3db1111 0x1d441443db923e 0x1b4c44483db01a2)) (q (w 0x222203ac30d009a 0x1a2c0db43db87da 0x125c3e38297088a 0x1b5c34985c5110a) (w 0x212c06b88290cf2 0x1b4c444804d01b6 0x11bc436807510d6 0xd0c3fd87c6852f))))) (q (q (q (q (w 0x11bc43684970843 0x222414b87c31346 0x35c41480bf0da6 0x1d443580db1096) (w 0x1754151404d809a 0xa5e61e847480eb 0x78c1b08c910335 0x1aac17e88788547)) (q (w 0x1b5c20687510c96 0xd9e343836685fb 0xa8a23acaa710f9 0x11bc43682a70e92) (w 0x13443d86d7017e 0x2e005886f0d3a 0x220417e857b0d15 0x1f0c34985cd0b96))) (q (q (w 0x1b5c20388750016 0x21b4026887b0cf2 0x16e40db400b88de 0x21b45208237031e) (w 0x9dc24942a388de 0x1b3c32d8b350046 0x52c1518343081a 0x20a2151c0bf10f6)) (q (w 0x1314144887d0ab2 0x1e2244c46f10da 0x2cd4359887d0ab2 0x19e443887eb0912) (w 0x2fc43d846f10da 0x1acc23a4079956a 0x1e459a81f103e6 0x269405f887b0912)))) (q (q (q (w 0x156443e40798036 0x29c1b380df08eb 0x290407781f10216 0x21d402080790686) (w 0x1fac1b082a3080e 0x21b4026887b10e2 0x6c4d1817d08de 0x17dc65d86ca80f3)) (q (w 0x16b42ee83430c1e 0x7c40f988811482 0x11bc4368679041e 0xfb41e041f38412) (w 0x52c2dc86cf0652 0xcfc14b884a8547 0x12e402642978596 0x188c5d788788653))) (q (q (w 0x1a1c1f68b9d0296 0x125e28b887886cf 0xd9c44244a98736 0xfb434389db0082) (w 0x21f425f84a1078e 0x1b44194887b095a 0x106c3264367910e 0x1b4c1ed8538899f)) (q (w 0xf5444243db8dae 0x221c26486d707b6 0x11143e386b289ab 0x1b5c36983db1112) (w 0x1934325888709eb 0x221426483c709aa 0x13d4667888889ab 0x1dfc44288870da6)))))) (q (q (q (q (w 0x2a445f089d1075a 0x115c26484d50cd2 0x22242a7861689ab 0x266c4be86d30f8a) (w 0x2fc078884b067e 0x10b227ac46f10da 0x11f429d84490a5e 0xd9c36b828903d2)) (q (w 0x1f0c55a84d510fa 0x19a426a887d0a9e 0x10b430b86d0885b 0x21f41e383c109ea) (w 0x14a216c88709aa 0x19a436a80538512 0x14bc0d844f581ee 0x195c1d68879173a))) (q (q (w 0x11f423d8a270892 0x222430b86d70512 0x10b443580f709ea 0x13541e0887d0cd2) (w 0x14a216c887078e 0x1b5c07b866d078e 0x2222029c86b110e 0xcfc14b884b000e)) (q (w 0x1e443846f10da 0xee406386f919b1 0xe2c00580231096 0x21c41448a6308f6) (w 0x1c941e383c10262 0x266c00d80bf0f9a 0xb343698889041e 0x1a4c00387cf13ba)))) (q (q (w 0x14c15383670b9a 0x21f4443842d1102 0x11bc436867909aa 0x221444386d70fd6) (w 0x8040c78884800f 0x10402c80bb0efe 0x151434384f917ee 0x11bc00383c709ba)) (q (w 0x1aac22c83af0cd2 0x2bb41a186cc8047 0x1a12029c46f10da 0x14c4d187c30446) (w 0x16043e882a50402 0x21b400388290cf2 0x2cc66908de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,1144017121300422782),(3,8117526753721100869676),(4,128657491853445),(5,42374030852257501966054078277904334869),(6,628946385633770794141401456736),(7,596754202436073183732005273696),(8,128657491853459),(9,128657491853475),(10,131952268165252),(11,844301706370777174356961468422),(12,26599504347338682325344261),(15,999917878492004448),(16,257522057164194992526507319301),(17,347126067873408972082163375259029298815020),(19,1044945076995088536),(21,1031442519617773607),(25,17047134334),(26,4353823461293957480455),(29,427415755685924351888863206407067406483460),(30,132506789388390),(31,693319266569670769289208209428),(32,13423403111),(33,1098978926540390548),(35,132504641527910),(38,774687861290737708),(39,1188989885118226436),(41,51512757470158798022706102973808082969),(44,1563332546365926402594208079433944178734350691994404724780),(47,900803498022609028),(58,8892186423675881570406),(59,8892321554206771380320),(60,4605451011557315372183232033585145212215533589),(61,122608030015634),(62,1144045712696524903),(65,1878057676241018953),(66,14362927207),(67,15369789542),(69,12550668432),(70,1085478023464255641),(71,11678236816),(73,171516935714046995026365991337392745947142),(84,1085478023396663397),(85,37782178872765186451062813),(86,130869245464505973024653331),(88,12550856806),(90,14228562004),(91,1031448573777617060),(92,974901),(97,1112507869512106132),(98,9371941402068545962012),(101,8892299034559366611040),(102,52176661360859018789994067825449648149),(106,1126002722857967760),(110,7971828801270361396126752725704710),(111,1703885825068828578298268649308164),(112,76775423626176376758845536),(113,628944269976670470089894510688),(115,2393581852567609330055355801214996),(117,4612154439521435623449),(119,1396149973036736534),(121,12349317216),(122,5977434212548297588820),(124,217903743264660562530653118484),(129,8449631219985866236036),(130,954862087519273109),(131,1144045712696664167),(132,4353927053985891147849),(138,846786653429897554816791928851),(139,1031424930250555494),(141,75566940483364826897465493),(142,65289927187899670227787924),(143,65289853518031260963217555),(144,9076626847213527654544),(145,108202661276641798750887959),(146,968378385771700371),(147,17046683700),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(151,963870386419851410),(154,1148550410560675936),(161,972895730971959392),(162,121504424173621),(163,9408830389920912900192),(164,93091014735465544235196441),(165,140203907735654),(168,1825629815405912092242252031639556),(172,3501389870579092293152167917558535875079487492),(174,2150123604822501335320604474130436),(175,12214255644),(184,1085493415083032672),(185,67103463518288104781955219),(186,120409074008211),(187,72846340880414341605138534),(189,4612149944718035689517),(191,3813755497708559186556693778098266442171867161),(196,1966138),(197,1143983582973763637),(198,127556839047321),(201,1499296),(202,30528623901022121246433305),(203,46524927181685356780077201621201879046),(207,6641512495602214141981),(209,777463219196383572383053914143),(210,10330573032681254363144),(211,113944505517479178828718100),(214,1107989974220185766),(216,463922444504809545),(217,968375087236792464),(219,77077913376036607310479456),(221,1396146124611698710),(222,8892321552557503938656),(229,84628054247696038992486420),(234,88521357631584),(235,11678261401),(236,95668317397088),(237,10805829728),(240,88521223315552),(241,10805813344),(242,118757524668561),(243,8449599694788474732692),(244,10805780576),(245,10805715040),(246,941362834717261920),(249,32704556097913617950210133988528758973024430235683),(250,1324114368627302439),(251,762635143024302555813766381596),(252,127555698188424),(253,117112149655684),(254,132503299186790),(255,1148536116775272544),(257,9003015531098185310404),(258,5152306510004642735754036216905824),(259,609140252474319156062939545763),(269,17047617633),(270,2089113),(272,7416419867933875028064),(273,1693418337990156313),(275,1499232),(277,846786653651262990049243226163),(280,1499263),(281,73753035317191153861173381),(282,131956697014375),(286,1324087980348203042),(287,1053962173263970376),(288,999917878022119520),(290,11208515686),(292,11745419366),(293,12282290278),(294,96218475946086),(295,819750800901554279),(297,1396185707433091110),(298,6288081817707545731848874188267570),(299,12148121748),(301,7969930299079227113657),(305,7416419871233148133478),(311,104465954095200),(315,119311307448416),(316,12282404960),(317,1099004218328031365),(319,117661100335271),(321,12080635956),(324,119311307055200),(328,1253472),(330,1648386740300103743),(331,77077913105763997369933868),(332,8449509606851800621158),(334,124826203092707527279206455),(337,9408924955065981911136),(342,1387141674135920659),(344,15237393441090730926099),(354,104465953923168),(356,5071211541165355067697820354396340),(360,11584834534455803985946),(361,4612082381927397752861),(363,72846340920951686522781792),(364,311992929976338370547667189790),(365,8892321554207039815776),(366,126035128777207018323943444),(369,122610379333728),(371,103370500061300551664197717),(372,77078097884008644359798886),(374,1396149973036613654),(375,110513737883750),(378,72846193306456254169055328),(379,855785096552431766),(382,5172611200412421943313925868527660),(383,1053962173263609884),(384,1825580282690812405835944039596036),(385,132504641282144),(386,117112149827765),(388,140200014774425),(389,7379400247656378327068),(392,9372031484511957540967),(395,76775681907601808357646432),(398,611599810283320597202035064984),(399,94905178115550792137392154),(400,129205368479922),(401,104466155389082),(403,1126002723126460560),(404,774687861089312812),(405,4949452702198146668784348896100503),(419,14610105065593773359110),(421,995414827412684896),(423,126035128777207018860814356),(424,9408965510004562772064),(431,1107988325019869359),(432,121510330343520),(435,94563973275692),(438,114912724066400),(440,1966177),(444,89070240825411),(445,195720049893443),(446,179227241021511),(447,121509793472608),(448,1085478021853487244),(449,108312768168068),(450,109412279795844),(451,116009349562500),(452,124805442584708),(457,102762089264516543759458309),(460,102762089264516544027893765),(461,121510330736736),(462,207996898847158477818741964804),(463,11953940561512800755716),(464,122608030015637),(465,9372031467468386394215),(466,35667148984234000980934681),(472,8634058127776761315525),(473,7859141721854412226656),(474,64382089111544230095003692),(477,179226167279687),(478,9076870068534930620518),(479,118210990497894),(480,14362935495),(481,9076843043636752203878),(482,11543519276),(484,1507391),(490,132505178579040),(491,812120101421584147895967424520),(492,1031441426146427043),(493,66498890040632727772831788),(494,604185167217784900915444359316),(496,8892330563606056345696),(497,11543765036),(501,51509674140276182596399989975869947908),(502,140202699579488),(503,31133492715769044853112836),(504,1783450743219552262),(507,3991994021096221501340137090413143547923447812),(508,9003002018100078477408),(509,1499289),(510,108205613116006305171832933),(511,12752109664),(512,9408924967162623950944),(513,11363649242107526488084),(514,140200283398240),(515,1085484621674815584),(517,1071984267951915110),(518,1148555360107741286),(520,812120101274010199155186147398),(521,15680146837804470009868),(522,72846340916446987921498313),(524,564565947767651436614762365081),(528,93701159719883004310904885),(529,1841997538375368710),(530,8892362087703130767404),(531,262472305979671137239836409884),(532,262470491963644309505084358662),(533,132507124760678),(535,26297272802366881110859801),(536,123615100264523036400721926),(540,140202699612256),(541,9408695262688423854176),(542,122610244640864),(543,132505178546272),(544,114912455172192),(545,12349456480),(546,132505178087520),(547,941364485729419361),(551,3394597273063037247507),(552,6287906010875685696251216376569860),(554,140202699120736),(560,454910296507981849),(567,12282331180),(570,8377266580412052922285327751938073),(573,990910679573102740),(577,10330559516384881221640),(579,122609976205408),(580,8377266581320260230775213530882092),(584,102262970482746),(585,122610110759111),(587,70730314867715268701585452),(589,126034354072506568855429188),(590,1482912),(596,8634071639123250905132),(597,84628386433217747979804692),(601,102762421346442267177754649),(610,119311441764448),(613,119311441666144),(614,119311441272928),(615,604183656060523896177241424069),(616,122610379268192),(617,122610378874976),(619,119310501748832),(620,977398781111894113),(622,977398780306587745),(623,1108018015256371302),(625,103367511427536988922372166),(626,121510599204960),(628,1022641234502095135462077472788),(633,234970917024642749074449764047382063738605271225860102),(638,12544222869320035377172),(639,121510061940832),(641,122610110832736),(649,6896333739189557555107390053122068),(650,6287802012729674287392267459231748),(651,121510733455456),(652,121510732996704),(655,121510598811744),(656,122610245099616),(658,262470491963644302907209203716),(659,990910679237263456),(660,995415378107793505),(661,1126004372998037667),(662,1286297),(665,8215217717723365528774725096161300),(666,12913288357932669026334),(667,12913288357382577635358),(668,999920078052524128),(669,999920078052130912),(670,999920077515260000),(671,1004422578033639521),(672,98966515982395),(675,77078245363381793302241437),(676,59152796005368800585542416406075949062),(677,463926292795432998),(678,1144036915530088606),(679,206715098947657),(680,14457078607547908909280440348271869958),(682,4612127416274806808596),(683,19949268479188367631859716),(684,124830999178606649434103833),(685,163421989087109479419942584324),(687,990906280720932960),(688,8892375593001568485472),(689,72846340911942288244785248),(690,9408965512754617835616),(691,12751872096),(692,703177749821822151431014260755),(693,9371999953267587006560),(694,12147957856),(695,1148550411902967904),(696,999920078052008032),(702,132506789159014),(703,1044961021926809733),(705,16577388646),(706,76775681907618305595654240),(710,628946386187182137846868721760),(718,11363442076524667445268),(722,140203907596463),(728,8449595192838920413280),(729,72846340952480183121256612),(730,15638241382),(731,131404995551334),(732,16175145062),(733,12819325072),(734,16577650790),(735,17114783846),(736,72846193315469500938502240),(737,132507192090726),(743,140203773485158),(744,1031441426146426982),(745,140203772993638),(746,132507191599206),(754,124826092412250233525387314),(756,15495814521550883536938),(761,5152328795645432966733546560405600),(762,1148550411030503520),(765,1071961176664260710),(770,134706349072486),(771,16107995181),(777,1648378493627318318),(778,1648386740300103726),(779,1148550411500175462),(781,9076883580983482564710),(782,963886874463207449),(785,8892330561406831796320),(786,12550864992),(787,3837377679276489744420),(793,1031425482019987558),(803,17114292384),(806,604183656060523896177241456840),(824,2535519104199538987096455640195092),(833,124824837894019089818902553),(834,1108011415703437414),(840,118210990366822),(843,1044945625609961617),(857,1148555358362910816),(858,1085487371192213588),(865,9408830387721352749152),(871,140203706269886),(872,139649520476204),(877,14351864145614343290884),(878,14499438098204019703812),(879,15237560108916392214578),(880,14647012050793696116740),(881,14794586003383372529668),(882,9076829509745978261606),(883,999919527759421536),(886,1053963817161752604),(887,37782769240638637222567972),(888,12751970400),(889,3514653),(890,1387141124380139545),(891,3547417),(895,14227873876),(896,15827869416879370706970),(897,9224403478281526370406),(898,15938536379319912775722),(900,124826092376219236878999597),(902,619044377030187124733630783666),(905,2924825),(906,3514649),(907,72846340916446987921522889),(910,11678261344),(911,3547421),(912,17114292405),(914,3514697),(916,8191345278856522702944),(918,3252519),(921,9076766462650938220691),(922,4612100382582414680084),(925,113944653095951862753304596),(926,1697925787183448124),(928,3449143),(929,995415928467324956),(931,31435871731112846156939289),(932,3383611),(933,3416379),(935,1107988325019869207),(937,3219781),(942,12349218912),(943,140200551841888),(944,3514711),(945,14228119636),(946,31435797948630255207292957),(947,116561655046169),(948,12148048020),(949,126033911292098154500366356),(950,11363577188362450542617),(953,3449173),(955,1071982619825324134),(957,107605761608481292243345444),(959,774708206148550700),(961,1144003375592931454),(963,1108016365586137190),(968,11363649242107861999621),(969,3514721),(970,963859390498111574),(972,14362787959),(976,1031445275377049801),(977,1891580569146851387),(983,1053962173263822902),(984,125907370434662),(985,89070240825468),(990,855785096552530022),(991,113945612353666944493731862),(992,12617996332616766644249),(995,17114325136),(1000,42374132442590650273090883088098410644),(1002,3416445),(1003,9002839869819446394901),(1007,3383679),(1008,1053962173800874068),(1012,986391133604241540),(1018,1085471976150458470),(1019,1144046809993322599),(1020,115460643593078191449555006),(1024,11363757329598631878676),(1027,135802438246554),(1029,11363757329598631878681),(1031,1085478024404041873),(1033,84628386437720248095547414),(1036,3726571098101277630489),(1038,1693418338057363481),(1040,16107593847),(1047,17114267831),(1057,11363577187812694728733),(1068,15385147558008749203492),(1073,12544348970109601751060),(1081,1098995421161300116),(1084,1053962173263740972),(1089,12819292304),(1095,8052879221495280024446808461721604),(1098,1044950024864448657),(1103,8191327264458147430550),(1109,120409074098333),(1117,120409074065540),(1125,9003002018649834406021),(1139,574473397570472579474476269700),(1142,109961364119641),(1145,117661167190105),(1146,1144024266716463193),(1148,8191345281055680061594),(1150,2548021),(1152,1053967671761666148),(1162,70125815077935553447248005),(1167,17114267805),(1170,8892235968220457369758),(1172,132506520559782),(1174,73752592536779443454517410),(1184,8892235967670567338142),(1189,73752592536779443454361757),(1197,8449626716386238865554),(1198,1053962173867958469),(1204,2287666511357753344020),(1206,117657945514073),(1208,846844682090604492249562013718),(1209,1891580571160379452),(1212,292185284737256998297772924948),(1213,13422567496),(1214,3416373),(1215,3088693),(1217,102763048553756821885100052),(1221,3449141),(1223,25234210844),(1225,12349284497),(1227,3416405),(1228,11437841596249796960306),(1229,1387141674270367764),(1230,1532057),(1231,3481957),(1232,2081008),(1233,3383607),(1234,3383655),(1235,2941285),(1236,1556661),(1237,3088695),(1238,1966207),(1239,17046929436),(1240,1387177408666705940),(1241,3514709),(1242,1693418337855938585),(1244,11437553330685313736729),(1245,1148555360443547792),(1248,11363757354887399489581),(1249,1053962173263577112),(1250,6288178384283906235895162436206612),(1252,126035128849273411609264164),(1255,8449410519962276364451),(1256,9003002018649833939091),(1257,30528771542542449228791813),(1258,217895582830901704302031716372),(1261,9076798002144061595846),(1262,3547445),(1264,2580789),(1265,9076798002144061595798),(1266,100065961246871),(1268,7969822190145161576593),(1269,3449209),(1270,117110337872019),(1274,217903743338447538825491324948),(1276,604184865318240770250125680773),(1277,134702322122836),(1278,35667149038294789903327252),(1279,1026909235994984544),(1281,7859114700806403817619),(1282,1085498365368909926),(1284,1603338098971279396),(1285,2474709017822220544144454808125460),(1289,604180331256179953477579325604),(1290,99517413507208),(1291,187474652233816),(1292,126033911292098154030465044),(1294,14020088513048594579485),(1295,14020088513048594522141),(1296,9408839395470833500310),(1299,9003002020299303198868),(1300,125906430894243),(1301,102258675392541),(1303,134152768102563),(1304,3416421),(1305,127555631177864),(1306,828762948495523990),(1307,12282355862),(1308,257522057164280584562685919300),(1312,1396149973036736550),(1315,1387138925356941332),(1317,1044931331824574600),(1320,109963512029321),(1324,516129),(1330,468424944620576788),(1336,12544348967910376710169),(1337,1044940129259872392),(1339,1396185707433091094),(1342,94905362591999278646181930),(1343,3726625148993857298457),(1344,99135754527523827993837585),(1345,1540282755446382614),(1348,195719982784548),(1350,10469777436),(1353,12751995033),(1356,1044961022799683717),(1357,102266996998196),(1358,9003002020299101339717),(1367,99516876472444),(1368,11363757328498919055396),(1370,3383639),(1372,3837319117087701352484),(1374,132506520862853),(1375,128655344099495),(1376,9261256435132012273865),(1377,1107989974287311011),(1379,206715098931273),(1381,828762948495507592),(1382,102762421346442267177951261),(1383,106393699810843989130215456),(1388,15369412786),(1395,468429892489732132),(1396,13208400242012121243718),(1397,217895582757038166813528195080),(1398,11437373172956055093273),(1399,8892326058906917404873),(1400,127554490236937),(1403,12544339963460102823956),(1405,9261121310098747441318),(1407,103366957998189880329822233),(1410,217895582757101217208311382024),(1411,1098981125563646100),(1412,227807566732857313112256561172),(1416,84628054391824420939399176),(1420,102815948365964),(1421,131403183644834),(1424,12752183456),(1425,37782326460230224746799124),(1430,995415378645057565),(1431,990879889488969755),(1432,140204578832588),(1436,103367511405016791560798230),(1443,17047617661),(1445,1085493416627044488),(1449,12544200349122673451028),(1451,604184865318429938479321612420),(1454,11363464594523139842073),(1455,1053962173263855674),(1458,815249948643721340),(1459,11363577188362316300313),(1460,1053962173263806516),(1461,12544200349672429494291),(1462,9224362949183414984863),(1464,13909259411126936436756),(1465,963857191877664917),(1467,777463219122592087540249108499),(1468,1860053724232704050),(1471,100067638698036),(1472,11363577188362718978073),(1475,128657491853436),(1477,11437512782895235981337),(1478,94905178124558541550706714),(1488,1148519072331612335),(1489,628946385854892998704788848712),(1490,1085493418908926010),(1491,28412966877252667945926681),(1497,604183656060523895077528502472),(1498,103367511405016790553763859),(1503,9003056068993060733109),(1504,102266796204086),(1505,9076761955202818662552),(1506,73752334255334215747051668),(1507,15369412756),(1511,1085493416627183752),(1515,25691961333322227715874838),(1517,9002970490153102155909),(1519,1022571721747150195846537592854),(1520,9003002018649968648388),(1524,609131789255712101706524459157),(1525,1044936279761002629),(1526,72846230213461798211363014),(1527,31133566489239492302782484),(1533,846818388839539144148914872342),(1535,196270745256024),(1536,4353900032388328259620),(1537,132507124760777),(1538,1148550410090913967),(1539,12482740282),(1542,881516070503235678486194061332),(1543,102258474131485),(1544,3837337146331765317661),(1545,3837319117087835594788),(1547,9224371956933029175443),(1548,777463219196379063835288641562),(1550,138002401026172),(1553,954846687443263509),(1558,1044945626817921169),(1562,6346382552037966684181),(1565,125907571769477),(1566,98967589724219),(1567,1031438677367636101),(1570,132505782296700),(1578,954875284611965077),(1579,12618036868861838139465),(1581,1044961019980587141),(1583,999917878962077875),(1585,132506520862844),(1588,102762421305909871135760404),(1590,1144042962843959422),(1593,959367338091774085),(1594,125357748199527),(1595,134702725193901),(1598,842269349196890252),(1599,12214607926),(1600,12214853686),(1601,132507124957389),(1602,1053968221517553861),(1606,1148550411903025342),(1607,1310783),(1610,1148553161084395695),(1614,102762089264516544363667481),(1618,107600781284840409500786786),(1621,1053962173935091798),(1625,11400511223751936237593),(1627,17046683745),(1632,131956697792617),(1636,11363577188362450542621),(1640,1080981020705308821),(1641,10201341976),(1644,6653284013773808845578436851466244),(1648,6678527593585029709868),(1649,131953543389330),(1650,102762089264516541343498245),(1651,959367887847727148),(1652,1531274456680013844),(1654,7859141737248380330108),(1658,68916889258320926084333709),(1660,26296424243129542303260697),(1661,1130529414847176891),(1662,102266795630643),(1663,11437373172956323569689),(1665,94905362591999278646140963),(1670,26297272793356932942659609),(1673,9002839869819446247468),(1675,1144036915261628574),(1677,1144052309028421790),(1678,9408947483511224983702),(1681,292185284589678529463749853209),(1682,103371385505016089722675270),(1683,959382731590189211),(1685,9408969993261010895003),(1686,35667149024785641564061718),(1687,31434764804860238193000473),(1689,15302615212),(1690,562203297226368351743966718439428549238806),(1692,1693418338057461785),(1693,84628386433234242399084569),(1694,1387164214527172653),(1696,1085498367650898065),(1700,73753109063630655013429452),(1701,14362771575),(1702,11364032118995359801380),(1708,30528623901022121246359577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438809 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c4d187c30445 0x21bc3e882af00a6 0x1643bf87e90176 0x13e41e383c10cf2) (w 0x21f435584590872 0x20a43348a27098a 0x14e237886d000e 0x11bc43686790445)) (q (w 0x16424487c280b3 0x289c01180530b7e 0xebc33480071052 0x114c024855a8047) (w 0x1c94246813d1502 0x1f340d38ab50dee 0x8ec02c87c30f9e 0x44c1dc87470472))) (q (q (w 0x16fc34385cb10fa 0x21b433c88710fd6 0x1efc111404988de 0x21f429781130772) (w 0x1043bf8be9182e 0xf1c33c80870b02 0x21b4003882906ce 0x51a029c45908de)) (q (w 0x30f44ea81c90dae 0x347443e8113110e 0x21ac08085470252 0x22ec3bf886f0576) (w 0x12402986670166 0x1aac01180bf08e6 0x21b4003882906ce 0xebc1c5866908de)))) (q (q (q (w 0xaec670402388b2 0x14e1f188888093 0x279447c40238046 0x11642628521113e) (w 0x8e0118c8480b3 0x21c2d1803d0c11 0x51e2ac87c28167 0x21f41e086170446)) (q (w 0x221c36b83f9110a 0x1c41483c70cf2 0x8c334846f10da 0x1314267402380a6) (w 0x33fc437418f87f2 0x1b5c2038884834f 0x2ffc5044201910e 0x10fc00f42398b8e))) (q (q (w 0x3746728a46854b 0x179206ecb6b0dba 0x9dc2d842bb8bce 0x112625a804c885b) (w 0x133e22b84c508f9 0x11d635984750819 0x14e226ac4a50099 0xfb42b78623092e)) (q (w 0x13d6263843f092f 0x6c410c86410a91 0x1b2436d852f0e4e 0x268c43887eb03e6) (w 0x1f1451887c3134a 0x19e41b385cb0d26 0x5320f9c46f10da 0x10cc022801f1a4a))))) (q (q (q (q (w 0x7ca0a6c3d107a6 0x534354838b0186 0x20a443e81e90772 0x31c2f1856f0c32) (w 0x145c4258879019e 0xf1424480790736 0x1c943e18ab5110e 0x266c00d80bf0f9a)) (q (w 0x19e434987cf13ba 0x21d41b385cb1572 0x2214237886d054e 0x20a200dc3e31112) (w 0x6c003800b186a 0x221c1f18889110a 0x1a4c3e789dd1336 0x19e443a83670b96))) (q (q (w 0x10aa005c46f10da 0x1b5c17e87c7088a 0x2c442814b110e 0x21e2005c3e31112) (w 0x10b444285f70bfa 0xbd200dc8870dae 0x222427a801b010a 0x221c36b888507c6)) (q (w 0x15f40db40798016 0x221c36b888500f2 0xf8c444800b0036 0x149c22a81ec8017) (w 0x14fa00dc71d0a76 0x11fa03cc4f7037e 0x30e33683a901fe 0x21b41a18353034d)))) (q (q (q (w 0x30c024414d88de 0x1b5c13b40498cca 0x27b468940c3910e 0x12618680490cda) (w 0x30e005886b0186 0x14c442843f1809 0x14e44281bd0e3a 0x4be22d8457025d)) (q (w 0x70c09785f70831 0xe6c28b801f10f2 0x1c14481e90766 0x21d4237830f01ee) (w 0xe6c28b842481ef 0x4bc2fb8022825f 0xa8a097c0c310ea 0x222443e87c70ab2))) (q (q (w 0x134c44386d307b6 0x21d44da87c303d6 0x3dc41486791102 0x10320d3c46f10da) (w 0x21f42ac814d829a 0x1b4c44484970d52 0xe6c28b888710f2 0x1f0c4d181a70a4e)) (q (w 0x19e40978881136a 0x30c07b882910ea 0x11bc436800b10d6 0x103432d82e8825f) (w 0x221c36988890b7e 0x8ac1dc82f3046e 0x2ad44b8848f0686 0x11bc43686791346)))))) (q (q (q (q (q (w 0x69e43e852f06ce 0x19e401189b51101 0x2202011c46f10da 0x153c4da88890c2e) (w 0x11bc43686790da6 0x69c3e18887036f 0x1314249887d0226 0x3dc4148875025e)) (q (w 0x21b4005886b0186 0x12240a6412f88de 0x268c36988890d52 0x21f444381b70f86) (w 0x3dc41484c50782 0x30c43a800b10d6 0x12a420086d08017 0x169436840f7910e))) (q (q (w 0x3dc005801f0e3a 0x3232005c887025e 0x134436988890f8e 0x3de0058445110e) (w 0xf042068147036d 0x15bc35487c710fa 0x1b4443a846f10da 0x221c07b80071052)) (q (w 0x2c22280c310ea 0x1f1c355847481ef 0x1b4c01188890f86 0x12a443c80071052) (w 0x2c1ea844501ee 0x21d4237886d110e 0x221c36b88850186 0x135c0f48154800f)))) (q (q (q (w 0x7c2908aee8017 0x2214011c43f0a4e 0x21f4250832910ea 0x12f441481e9094a) (w 0x21ec4438449009a 0x9043e34007800e 0x30e26583ed0d66 0x21aa07bc04d110d)) (q (w 0xcfc44340498092 0x212c0248007025f 0x19b4097886a8093 0x804024412f800e) (w 0x51e3e383728093 0x1aac00f836d10f1 0x7a41f680c30d52 0x112402684bd1052))) (q (q (w 0x1b44024887b110e 0x3dc43d4049910e 0x12602484a1098e 0x221c02484d510f9) (w 0x221421f8aee8093 0x12443d851704ee 0x124029887a809b 0x1da2024c3c5009a)) (q (w 0xed4026c30d19ce 0xcfc435830d145e 0x212c443812f000e 0x21ec194888680a7) (w 0x14e024887500a6 0x21ec43580fd0099 0x14c02488750652 0x221414b86d08093))))) (q (q (q (q (w 0x1e44380070092 0x120423d845709b9 0xc640d583008093 0xfd413886a5063e) (w 0x87c1ec404d8552 0x3de26289da80a7 0x303a07ec0cf0805 0x9044dd412f8dea)) (q (w 0x69e3008006829b 0x6ae14c824b0dc9 0x1aac5b4839b1581 0xa0c45280c30d52) (w 0x225c25888990982 0x6de2618891097a 0x6fe157834914f9 0x1ef20e1c1d9003d))) (q (q (w 0xc4c16241ed8c66 0x7e60fc824e83e7 0x111c44a8081013e 0x1a04fc6311906) (w 0x21c4aa42018452 0x8662df814b0786 0x53635584390299 0x4c00480110709)) (q (w 0x16f41e0840a8457 0x157a14bc61b0b86 0x132c00f4299887e 0x177c114818c858b) (w 0x184413685e8831b 0x70e21f81c28453 0x1a5a136c67515d1 0x145c5b442e9846e)))) (q (q (q (w 0xbf62ff800685eb 0xc0625c873b158d 0xc7e1f484cb0109 0x1582194c3a305dd) (w 0x7b21b3c43f0afa 0x148429d41ed85de 0xece15786de8747 0x2cc21dac75f1351)) (q (w 0x2d444b43c58736 0x19845ed810287a3 0x2bc0aa41038cd2 0x44c42e40af82a6) (w 0xfb424c4153904e 0x55622b84c50d0e 0x22920dbc1b71055 0xd0c36b86d30d66))) (q (q (w 0xbb60dd82ed1146 0x1a145c28b000d 0x338c3b4427584ea 0x12321e9c9ed19a2) (w 0x30422980ad0f02 0x2d1a056c2b502b6 0x6840338147828e 0x56e36b836103c6)) (q (w 0xf6626283ed0a75 0xb420e809b00e1 0x1c321edc47b0a4e 0x1b1421c807b0176) (w 0x34ac1b9853d0902 0x1fc04d80691a4e 0x6544aa8669028e 0x12c41ed8277121a))))))) (q (q (q (q (q (q (w 0x66c5a383d91286 0xccc29688450342 0x56c003830d1142 0x25840f1836111ae) (w 0x65a034c9610dae 0x44c2588aed068a 0xd840f183d91286 0x1c545c586d7168e)) (q (w 0xb3c39887391346 0x25841998069017e 0x14b4422817d1036 0xc1c45e82a70172) (w 0x1a646b830d1142 0x1b5c5a383530de1 0x1a418a818880f7 0x1ee03d896080d3))) (q (q (w 0xd0c04d8b2f0635 0x1b0c34e8373028e 0x78c5a389430e92 0x26c436b85510e62) (w 0x5f440d81450666 0x35c18388bd054e 0x14b44228069126e 0x1ec46b830d1142)) (q (w 0x86c48f806992c2 0x2882034c06901e6 0x28bc1e9407b898a 0x8d417787bc8177) (w 0x86a079c3071982 0x20720a3c307105e 0x10ea0adc6f512fe 0x19440c4c30706b2)))) (q (q (q (w 0x26820a3c1471342 0x172c48641898312 0x22f436b8188832b 0x9ec0ca419792c2) (w 0x18cc450801502b6 0xadc16082c31042 0x1a443281970cc6 0xfec422830711ae)) (q (w 0x51e49b88bd028e 0xbdc1e182e71285 0x2ad412582ef0d22 0x1cc448685c5046a) (w 0xcc437a8a7f02b6 0x196415b88211142 0x235c03488650cc6 0xfec42284bd060e))) (q (q (w 0x2e40ad419592aa 0x65e118896282b7 0x22840cb83591351 0x51c0ca80f302b6) (w 0x24dc45e83fb108a 0x3ce034886511ae 0xed20a3c0d114c9 0xed44d04195861a)) (q (w 0x28720cbc371061a 0xb3c4c587d90d3a 0x1a443280db0662 0x24dc46b80f3055e) (w 0x14ea079c1971142 0x3cc4b04197899a 0x2cc41cd832a81e7 0xfb4061807b0c96))))) (q (q (q (q (w 0x12c4486894308ae 0x3cc03484a10986 0xf141ec421b8262 0x27541a181c90d66) (w 0xfb403d810b12d2 0x13ec35b407b88ae 0x862118c98b0fb2 0x24341e085cb0b9a)) (q (w 0x1b3c118853b04ee 0x16a41be42198b8a 0x864297848f079a 0x1d6c3f286d90d3a) (w 0x1cc455a80f311ae 0x25f43e2869312c6 0x108a10cc2371286 0x7240e68219068a))) (q (q (w 0x3e41a182f3027a 0x1ec4a18aed0226 0x2e2c4d689630436 0xb2c33c80f31036) (w 0x1ce438a87311346 0x1a44328331059e 0x7ca03dc8d7055e 0xb3c39889a3138a)) (q (w 0xabc03d88451342 0x235c03488650662 0xdd43e389a080f7 0x7a4189828903ca) (w 0x1a443280cf108a 0x1ee079807b017e 0x2284186866d0175 0x22f203dc0f300f6)))) (q (q (q (w 0x9ba05dc07b0312 0x944d08acb06b2 0xadc1618101005e 0xfec18380690176) (w 0x2552012c07b117a 0x1f144da82230e06 0x208445086f512fa 0x219432f8665056e)) (q (w 0x211407988d700d2 0x160c0d5402f87f6 0xea413b847e8203 0xb0c0178015121a) (w 0x2ec32886650582 0x3cc03d88bd004a 0x11442dd401586e2 0x268c0dd40258686))) (q (q (w 0x44c017c0930e62 0x206c45e899b19f2 0x21940678015062a 0xcfc20284b100d2) (w 0xd4c35988a11286 0x2d1c36986ad0e42 0x5403488650dae 0x564ce801480d3)) (q (w 0x5600a80691089 0x1a64da839116e1 0x159200ac01512c1 0x894003407b8d0e) (w 0x2ee2fc80068127 0x1a079c603000d 0xa14140406d80da 0x1c614280708313)))))) (q (q (q (q (q (w 0x182a035c06b000d 0xa140394219850a 0x86e139800680e7 0x1a033c067000d) (w 0xa1458d4225942a 0x8d658c80068463 0x1a0bac28502e9 0x329400342738a56)) (q (w 0xa06622800684f7 0x1a160c915000d 0x31f4003425784ae 0xbbe1428d3285cf) (w 0x1a17bcc77000d 0xa1461e43158d6a 0xe00180068657 0x1a059c2850165))) (q (q (w 0x107c23c4007831a 0x19e4691418d8836 0xc461888374850b 0x9921a2c0cf0ce1) (w 0x5b40cc41f983f2 0xdc606b855084cb 0x57a1beca130b45 0x101c43443a9854e)) (q (w 0x12f449d83b5819e 0xf0e09888f50982 0x4bc46083070c49 0x96c12f43c59336) (w 0x9b4104838b076e 0x183c14f8a890b22 0x17843fb8631011e 0x1cc439b89a5133e)))) (q (q (q (w 0x50c2038869078a 0x15cc2e3843f0942 0x12c44a380cb12b2 0x23d426084bd1276) (w 0x24ec2c683c30262 0x12c425e88f5128e 0x31b20a1c1310982 0x96e21685f70bfa)) (q (w 0x2fc06780c508f5 0x69c05d8c6c8787 0x1141e18aeb0426 0x9dc21f814307d2) (w 0x137a1e1c25b12b2 0x31423e43d38b06 0x3e405f80cf02ee 0xf0c4ae83d31182))) (q (q (w 0x3164a382770286 0x257411c82130175 0x2e404283df0716 0x256413b843f0286) (w 0xed407c417784b6 0x92c46043c38286 0x31b21e1c61b0786 0x19241e1856b040a)) (q (w 0x251c13b8177018a 0x171c1b380e2818b 0x96c4ac843f0d26 0xf9c13f826082ef) (w 0xb540a08209008a 0x251c0a180f91182 0x1f3c1da86f713ba 0x10fc0a180b902ee))))) (q (q (q (q (w 0x316062840904ee 0xeec2d5860f0c61 0x83c10b86dd0eb2 0x277451882ad0ef6) (w 0x1f0c3e787c5134a 0x32c2e385730d26 0x25642f080c5090a 0x208c1e3843f04b6)) (q (w 0x3160a180b911f6 0x1c744ed80410c09 0x1484326853b0c92 0x23020bbc4c50a2e) (w 0x189a102c99b044e 0xf1213fc5cd0426 0x3344d843b5819e 0x236c1a182a90d3a))) (q (q (w 0xd840f1800306e6 0x9fc4b283b510d2 0x1f0c3e7874913ba 0x24440a180b9136a) (w 0xbf44ac4003818a 0x22ac00640cd8006 0x2fc06784cf10d2 0x1141838b4a84ff)) (q (w 0x88c05843b58282 0x8241da87150f9a 0x2e44cd82d51182 0x3e44a343b58286) (w 0x16609888c100b2 0x1774183802704dd 0x1641e1c34d0777 0x17dc2b58c6d04fe)))) (q (q (q (w 0x3140a181310bfa 0x16600189590cd2 0x321213fc8bb0659 0x17c52543c58bee) (w 0x1e0c222821f011e 0xf1427b816d0dce 0x17742bf8d270902 0x16ca1e9c66906c2)) (q (w 0x5943c18581043e 0x17742bf83d302d2 0x123c1e6869282cb 0x1c543b087c3027e) (w 0x44c0dd87451346 0x1c0c13088c1046e 0x17dc240807d0b42 0x18c42978d171a36))) (q (q (w 0x1fc22280970a7a 0x5940cc80710102 0x78c2bf84cf128e 0x2fc067886906c2) (w 0x17f433480b90262 0x230204bc9110bba 0x251c1e080f90f62 0x31b4124861a82cb)) (q (w 0x11142438521011e 0x115c2de85f3113e 0x42c0b88165098a 0x1c543e2813b0446) (w 0x25c167873912fa 0x236c15485dd0bfa 0xc4ac80cd00b2 0x50c05c80c51222)))))))) (q (q (q (q (q (q (q (w 0x175412487868007 0x25e316877680b3 0x31b41a18169038d 0x92c46085f71482) (w 0x121c29e8097046e 0x38429e40c58bfa 0x23c066c4450bee 0x143c4348059018a)) (q (w 0x11b44b285bd09f6 0x2b1c1e7817102ca 0xaa458285fd1222 0x1a4c4d987311346) (w 0x42c05c897d0f8a 0x2e0439c87150276 0x50c001893b01ae 0x23041f7804681c3))) (q (q (w 0xdc408785550032 0x21a40f18ba30896 0x5144318a1f0a16 0xf1c4b2869d0e6a) (w 0x26cc3ec813b01c2 0x2c1439c898b0e2a 0x50c41182a91702 0x66001893b01ae)) (q (w 0x2e8c070cd0d1181 0xc49d8367008e 0x2bc4582424b9222 0x143c1698b230412) (w 0x1f4378829f10d2 0x25940a2824b020e 0x244421f86310bee 0xc49d80d70286)))) (q (q (q (w 0x3342dd424b8bba 0x13ec28788690de2 0x5c40b2846d12ca 0x120c3498ac7079e) (w 0x25f438a89b30f8a 0x35c0a180b90e72 0x236c001893b0bfa 0xed412583c70032)) (q (w 0x35c00c88db0496 0x81200cc0031276 0x3844a340cd81ae 0x1a4c2e385c1008e) (w 0x2444066897d0f8a 0x2e400c895914fe 0x32dc001893b0286 0xc0c589648007))) (q (q (w 0x30409d4003824e 0x161449d4019821e 0x3060938965028a 0x11142de8059011d) (w 0x13dc0b486e7001e 0x2cc018802d0332 0xc0e4813116ae 0xf1c04382fd0182)) (q (w 0x17dc636803d08c6 0x148426d402d8bfa 0x672018c5270a7a 0x5b4018844500e2) (w 0xb410f822f0f06 0x4c42fe85f718da 0x21a406080030392 0xb623183c705fa))))) (q (q (q (q (w 0x26c446083c311b5 0xfa066c18b1336 0x8dc176403f860e 0x229406280970216) (w 0x25e04784870a7a 0x3162fb803118d9 0x111404b817f128d 0x17f401f88c1018a)) (q (w 0x88c016864b0c0a 0x268c55a87150f8a 0x334398873912fa 0xcc45280b901ae) (w 0xc0e48131078e 0x12f423180c112ca 0x32cc3b6402d90d2 0x11c1838310812f))) (q (q (w 0x14bc04b80c59182 0x176c452853d0316 0x24445d18033087e 0x259400181c9005a) (w 0x1f04062402d8182 0x14f43b7852f156a 0x2e8c21f85db14e2 0x259400181c91222)) (q (w 0x25ca062c02d0182 0x1db4055898b0c7a 0x172c01f88c1054e 0x62c1a780eb0e22) (w 0x143c0628033114a 0x259425e802d01a2 0xd0c21e8172805b 0x290404787830216)))) (q (q (q (w 0x8dc12482450376 0x251a055c05f04c2 0x28c26280451622 0xc0e484450a4e) (w 0x24ec12d88f50182 0x33e2062c131005a 0x16841fc8947191e 0x17dc63680c50156)) (q (w 0x21c17e8a9900e6 0x268c38a87c50446 0x266c398873912fa 0xc0e4817d019e) (w 0x96c48886690182 0x19e4098802d1276 0x22940c585dd0bfa 0x992055c9650066))) (q (q (w 0x91413040c581d2 0xf1424040cd843e 0x1e0c0fd80e9018a 0x19a402f8071019a) (w 0x17742bf85fd04b6 0xd1c0d181d080e3 0x266c069888f0e46 0x6ec39f897d0e96)) (q (w 0x280c32c8685046e 0x1a7415380a501d2 0x273c32c8684818b 0x3143c1821f048a) (w 0x13dc08988db0312 0x15344a3800d025a 0x14f42fb84c50926 0x20403f84450a4e)))))) (q (q (q (q (q (w 0x208c09880710122 0x30400181c911f6 0x17742bf818b05ca 0x96c055886905fa) (w 0xcc452802d1276 0x14d4247400d92ca 0x13844a381a50772 0x31b43c584cf01de)) (q (w 0x223c05f81370266 0x8444cd82ad0bee 0x268c55a89dd0dee 0x172c3e187cf1826) (w 0x62c17e800d0446 0x208c01988a50bfa 0x3044b2800311f6 0x96c47a89110cd2))) (q (q (w 0x19e4098802d1276 0x220c18b8100801b 0x3446083070776 0x4c4016893b04b6) (w 0x17042178946801b 0x17ac08380e31276 0x72421f85e10c62 0x22940c5800d0006)) (q (w 0x89c46089650066 0x4cc102402d8686 0x1f3c4d189dd05e2 0xb448889b50f86) (w 0x344ac80030686 0x2304153818b0172 0x259401988a5044e 0x32dc00181c906e6)))) (q (q (q (w 0x213c21081f28007 0x7a436988690612 0x26c40fb86d7017e 0xb2c23185410552) (w 0x27743e189a310ce 0x4ea006c98f0f9e 0x12f406b81c902a6 0xd4c3598647109e)) (q (w 0x21a411388270d5a 0x219c36b86d3133a 0x21444c787cf0dee 0x654426400d801a) (w 0x219c43486d7001a 0xb62006c8670da6 0x9d42fd402d835e 0x109c20784108067))) (q (q (w 0xb4246407189c6 0x854106839c805b 0x2192055c5930b22 0x4d402040c18bee) (w 0x17d420040c583fe 0x17f417f85170872 0x21a436b800d10b6 0x30443388650da6)) (q (w 0x9bc64a8ba08183 0x3363448359060e 0x217418582770549 0x183c0a5826d018a) (w 0x216c2d286cf0e3a 0x263c3e189a5001a 0x6a060c0c110c2 0x9dc21f8c0515de))))) (q (q (q (q (w 0x6c18582a28037 0x21740a984b1091e 0x304297843907da 0x3442d81f3104e) (w 0x19e44c787c3156a 0x27a2060c0cd109e 0x54a062c2890626 0xbc408580c502aa)) (q (w 0x1f1c428871d055e 0x3041a1835306b6 0x216c066884f0cf2 0x263c3e189a3001a) (w 0x3062f08d40801b 0x21944d78a8d0019 0x3166078a9a801b 0x211c4a28cff11b1))) (q (q (w 0x3860f1800c819b 0x1de13b836700ed 0x38e25a80db09f9 0x52075c7c50a9d) (w 0x32001c8490006 0x32dc14840ef86c2 0x39422d8bc48203 0x41e33483a712b6)) (q (w 0x252a001c1010005 0x32080c00d03f6 0x162c23540f181e2 0xd4400141278c82) (w 0x642b980aa825b 0x14440de81c906ce 0x28c43ea86b709f6 0x1a4c3e787c50dee)))) (q (q (q (w 0x2dfa00cc4b10cee 0x1b4c00140ab8172 0x300209bc4390267 0x39a0a1c5c70cea) (w 0x13a2073c0d10676 0x25fc563415381a2 0x4720aac0db1336 0x225a0b2c1d9099a)) (q (w 0x22ca0b4c0d1019e 0x18720b9c92f0226 0x1484394417f897a 0x62e29081968313) (w 0x250a0cac27507fd 0x5fc26084b10036 0x145c00dc13111e6 0x250a0bfc17f0982))) (q (q (w 0x128400d843907c2 0x4c425888f30982 0x35243f0401b82fe 0x24da0bfc53906da) (w 0x12540bf822b0736 0x534325865d0d52 0x12f425080c3026a 0x130400d83ed0d0e)) (q (w 0x1aa42e7807a8187 0x1c742e986ce80f7 0x4d62b8853b0f8e 0x4d428b839b047d) (w 0x1d9c0ff804100f6 0x128400d83ed0186 0x6ca00dc4c30982 0x6c099407b860e))))))) (q (q (q (q (q (q (w 0x121c047401b921e 0x89455f828a8187 0x4d628d800c8267 0x7a0a6cc6312c1) (w 0x210a0bfc4cb0a42 0x320cbc25311fa 0x128c50541998342 0x145c23e41a18722)) (q (w 0x2dda0d1c4590512 0x10a43708271056a 0x1b4c4ab41a587e2 0x74632f8afa8367) (w 0x1b4c0f1c21d0005 0x7fe1f6800283ef 0x2e434e82a916f1 0x17dc2fe822a840b))) (q (q (w 0x10b413b843f17da 0x8962dc8014843b 0xdc01c81bb0fe5 0x3440e78186806f) (w 0x61c031815c8073 0x31c29241838306 0x10e400140d981b2 0x40e0818106830f)) (q (w 0x2eca083c97f0b39 0x195c32484d10a06 0x6e261801a8497 0x7d212dc68f0e65) (w 0x3fc63941f5851e 0x9e1fd802681ff 0xe4a132c66d1259 0xc1c0f642718976)))) (q (q (q (w 0x9d6049828a83db 0xd3a08fc45b023d 0x19d4111428f81b6 0xa8e1ac83288447) (w 0x8a20e1c4d70385 0x1a9438442298af2 0x32e06585c0854b 0x5a01cc5070071)) (q (w 0x130c6ac4017894e 0x42633f8108856b 0x2b2169c3330e69 0xfec1dd40ad821e) (w 0xa162588284821f 0xdf2172c4b91305 0x12f407342ed8cd6 0x1361f9804c81cf))) (q (q (w 0x1e8a0acc33502b1 0x131c4f142f1866e 0xc26356800285ff 0xa185c6890005) (w 0x1aa400143118d0e 0xca63558002862f 0xa1a7c5bf0005 0x52c00143518d8e)) (q (w 0xd8630c80028297 0xa1b6c61f0005 0x1b14001437d8d82 0xd661ac80028727) (w 0xa1a9c3530005 0x1514001439d8ba6 0xd961b28002876b 0xa1adc35b0005))))) (q (q (q (q (w 0xd8c001435d86ba 0xeee22a800286c7 0xa1e1c6cf0005 0x1b3400143c58d96) (w 0xe364800287a7 0x1f21ecc6b90a99 0x1ae41b4407d8d72 0x5ae0b5800c86d3)) (q (w 0x320b6c16d0019 0x5bc006416782ce 0x1b6036800c82df 0x32074c0e90019) (w 0x77c00641dd83ba 0x6460c8800c83bf 0x3207dc0fb0019 0x1ac00640ed81da))) (q (q (w 0x19e033800c80d7 0x320e9c1d30019 0xdfc00643db8a32 0x7860f0800c86ff) (w 0x320eac1d50019 0x674006419b8336 0x4160be8104801b 0x1ba0bcc17d02f1)) (q (w 0x5f4039406f82fa 0x5f60be852880e7 0x119a0cec36d0789 0x106c40743df942e) (w 0x16c20d831e87c3 0x178421f808f07c2 0x7841ed853c80b7 0x15c40ea808e83c3)))) (q (q (q (w 0xeec04741d58a76 0xf8630783c2863f 0x11f21f1c4af1621 0xfb614480f101de) (w 0x321f8c50f1821 0xbfc44f43f380ce 0x115c262831103fe 0x100618387f487eb)) (q (w 0xdda201c57d1a81 0x104a202c31303ba 0x101e2848065071e 0xc5c206c22b0779) (w 0x103e1a7865b0652 0x159a208c30d0c49 0x1fe040807f06d2 0x104e185835907a5))) (q (q (w 0xd54222807d0c61 0xc2c00143559106 0xca418b89008833 0x10761b683c28837) (w 0x140958c5f00f5 0x249412e804100be 0x76c2698247146a 0xd2c1ba826f03d6)) (q (w 0x111402f40058802 0x10321a5c63104ce 0x1006207812d069e 0xd3c00184d10c61) (w 0x10fc318440d8b72 0xd6c04744218bc2 0x3841bb435d86ba 0x8b410c80928847)))))) (q (q (q (q (q (w 0x7e402b835c884b 0x97a02bc2a100fa 0xa7c2214425884a 0x17ac315841f084a) (w 0x13ac38b823e884b 0x109e25084b9003e 0x109a041c083121d 0xc3421241d983b2)) (q (w 0x109e4798692884b 0xc3431884ff06ed 0x12e441a4429884a 0x1094210442d8ece) (w 0x1f144cb82e4885f 0x255c487869301a2 0x16e421442e5908e 0x1f1404189568853))) (q (q (w 0x10a433d86930da6 0x10a463a8463085a 0x2f3c4fc834a8107 0x19ac18685dd045a) (w 0xb42041c4250106 0x2fc1a18185050e 0x82427d8043000a 0x1618686251456)) (q (w 0x1464083491719 0x1644351838f02ba 0x1c7c51888d91456 0x1f3c3e286250e92) (w 0x178c186820d0f86 0x15cc0a189b50042 0x2e1c140801b18ea 0x23dc0a68957121e)))) (q (q (q (w 0x19ec20f8847103e 0xf4428b80ef0cda 0x1b4c21482cb0106 0xabc14240058ada) (w 0xf0c26983728087 0x20e212842f000a 0xb8c23f8a93033d 0x3bc33483c309a6)) (q (w 0xe1c1c187e10da6 0x4c0088b87028a 0x17dc20f8b690012 0x36c18040838106) (w 0x13ec28b83db1272 0x134c20e871c830b 0xae41a98320833f 0x7fc18880f6850f))) (q (q (w 0x8f422981148573 0x2ad43da872d0dc2 0x1f0c1498615042a 0xee4084814303e2) (w 0x2514256854b0a9e 0x1042b986750572 0x207c47b890f081a 0xe3c01681b0822b)) (q (w 0xb633b84ad0772 0x301c01682871121 0x84c31e869d0d36 0x27242c8837b0d6e) (w 0x1f1455a8a310faa 0x7c62b985e30f86 0x31d40f88291084d 0xd0420f821909f6))))) (q (q (q (q (w 0x4542068677090a 0x8642f185ef0bd6 0x1bba0f8c0ef083e 0x1a7439e423d8426) (w 0xa1c2b688cf084e 0x31d415c823d1132 0x7c420680410cea 0x3bc27d81150682)) (q (w 0x8642f585ef0bc6 0xd4c1e14115883e 0x6c4603852f03e3 0x1f5435b863d0d3a) (w 0xae449f854f0f8a 0x24241a0840d0082 0x17bc2f5811512ae 0x3bc20f84fb0432))) (q (q (w 0x2da42088b5e822b 0x103211ec33f0672 0x1a6c2c8802d0296 0x1a5431d863d0d32) (w 0x28c43ea823d0d6e 0x1a4c3e187c5156a 0x1e542e68677095a 0x4411f82b906f2)) (q (w 0x240411580090026 0x13ec08a80bb0502 0x260778517083e 0xb60ff83110005) (w 0x45633b844b07bd 0x1a4c31a86371471 0x12e41c8849b0f8a 0x243c4ab89390b9a)))) (q (q (q (w 0xf441c88a38847b 0xa1e31a86370172 0x1adc18a833f07b5 0xf4431d82130527) (w 0x13ec24d85910b32 0xa4a165c7d51462 0x13ec321863b1382 0x200434c80d88527)) (q (w 0x104c19f88b30d6e 0x138427584ef07b6 0x164c109820f062a 0xe3c1e888090526) (w 0x1f541bd82cb0722 0x1f3c3e289dd1462 0x36627d82870d26 0x18b4222835d0785))) (q (q (w 0x24bc0f481ff003e 0x6c25684b91076 0x2411e80d90942 0xc5c11f40d989f6) (w 0xdb40ec42878652 0xb431585eb0c5a 0x240c252842d120a 0x22420ecc41f050e)) (q (w 0x8f42128293828a 0x2406c890309f6 0xa7458388c68597 0x192445688910412) (w 0x10641f885730286 0x13ac1ed812d0006 0x2fc225823d047e 0x1f0c48184fb14ca))))))))) (q (q (q (q (q (q (q (q (w 0xb448286770d26 0x76420f82870596 0xb8214ec00901b2 0xb4600186590c92) (w 0x1adc0d4833702c1 0x1b8c34d87010e36 0x14bc24580a70a4a 0x2374104820d05a2)) (q (w 0xb4482844b0ffe 0x2ad41cb801d017e 0x29c0a18428814f 0x240c08a8a65047a) (w 0x1f543e687c309f6 0x241433b86930f8a 0x76414382cb005a 0x2cb405d85e301b2))) (q (q (w 0x2420f829d0812 0x8f406c89030526 0x1032053c4fb0012 0x31d40a580d9881e) (w 0x29e20f80a70b8a 0x107c2e28c7501b1 0xfac048835c81b3 0x6bc1a188b90246)) (q (w 0x14bc24683c30832 0x26942068c570772 0x743e189a3156a 0x299422581150d26) (w 0x13ec016893f0cee 0x242406c84b911de 0x29c20d80091266 0xa3c3e240d9883e)))) (q (q (q (w 0x240444e8ac707b6 0x3642f584250296 0x29c48489330972 0x107c27d8009047a) (w 0x226418981648013 0x5a431d882b0212 0xd0416e86b7017e 0x118c27d83db051e)) (q (w 0x2b1c3e287d50972 0x29c0a28b68814f 0xa4c2fb82fd083e 0xdb4212860f0012) (w 0xcec0c240a78296 0x243c0a688a307b6 0x20041488c2281b3 0x128434987cf13ba))) (q (q (w 0x104c38e88b3003e 0x13ac277851707b6 0x216407541618cea 0x16cc15c82091956) (w 0x1f8400980110712 0x13ec19e8161157a 0x172c2fb82fd083e 0x58617a83d081d7)) (q (w 0x5964818517047d 0x364053816101d6 0x10941b6814b0082 0xbf420f862b0c5a) (w 0xbc2053c0090bee 0x24bc466854f13d6 0x4b41e1802d06a6 0x13ec27584ef0a2e))))) (q (q (q (q (w 0x17dc0b280a705fa 0x2e92075c41f0012 0x1adc041869d06a6 0x13ec2a787c50faa) (w 0x1002041c0a70012 0x32ac0418161807a 0xe2407782b90682 0x1f8411580130022)) (q (w 0x29c17e80eb157a 0x107c00485f702ca 0x53428b893881d7 0xb62075c00901d6) (w 0x4240d781230576 0x2ad44d283ef1672 0x7406481b1071a 0x112c08a83b90f86))) (q (q (w 0x2b1c25c85cb14ca 0x23dc48788bf128a 0x301a00ec675103e 0x1f5435b869d06a6) (w 0x231a064cac70f8a 0x45635b869d06a6 0x22441c585c5177d 0x27ac66484670d26)) (q (w 0x1f743ec89dd0ee6 0x22b4482844b022a 0x741a080c903b2 0xb433a86550c92) (w 0x4b41e180030832 0x138427584ef07b6 0x29c00482fd09f6 0x2e9200ec0eb08c6)))) (q (q (q (w 0x6c419b852f03e2 0x29c17e844b0106 0x7411f8b8701d6 0x20e00485f7083e) (w 0xf0c0e083590251 0xc4424a849f099a 0x326008822b03fe 0x324655808302c1)) (q (w 0x4c0088389070e 0x17dc053801d157a 0x67a004c41f0012 0x22008c71d06b6) (w 0x2421f86310bc2 0x9dc0a287e08027 0x107c5c3871716d2 0x17ac3158009087e))) (q (q (w 0xbca00ec013084a 0x2ce41a085a91646 0x22744d18ab505fa 0x51c53885c70ede) (w 0x222c415811301a2 0x19d427d81451132 0x112c00b8c9c8107 0x251445f88a3108e)) (q (w 0x20e27d8083103e 0x5cc67c82d3005d 0x20ec19f8c231016 0xf4440489391166) (w 0x7c2508083125e 0x13ec008841302fe 0x13bc212814b087e 0x13ac0e183db0a2e)))))) (q (q (q (q (q (w 0x4c1b68009003a 0x1bdc01f88be8023 0x25146748779002e 0x102403e871d02fe) (w 0x207c1ed80d1087e 0x12f436984251146 0x2362009c01109f6 0x255c37a8c3f04fe)) (q (w 0x29943bc85c713ba 0x344042894519d2 0xcb432c8498803b 0x1bd409d88d90216) (w 0x2c1200fc9dd0dee 0xfa417e80450676 0x19141c585c70366 0x1f3c234846d0d26))) (q (q (w 0x5fc0e4801f0ef2 0x175414d801d0996 0x109445180130542 0x13bc27586730c56) (w 0x34421f84ed09e2 0x13ec25e86d307b6 0x20aa009c4210022 0x4c4238145085e)) (q (w 0x4e28b80110ec6 0xd0c2dd8159180d 0x1c1200ec08f038e 0x7bc4e7852504d2) (w 0x167c1308051070a 0x1fa00fc667017a 0x1944059822f1176 0x183c2db801d003e)))) (q (q (q (w 0x127c24c84e50c62 0x120c09e81cd0216 0xe2c1c683cf00b2 0x251423682710b7a) (w 0x190422587491366 0x1cc439c89dd0c7a 0x32041538cc91612 0x1dac3888171007e)) (q (w 0xcec01e8087089e 0xbf406c80d101ce 0x8f442381051146 0x1440f88f7121e) (w 0x4c3b1842d0da6 0x44339841f09f6 0x13bc27584e10812 0xf6c28b84ed09e2))) (q (q (w 0x1b4c00840138522 0x7e1488846803b 0x228c19d8213056a 0x243c11e80ef000a) (w 0x255c140801109f6 0xbe009801d029a 0x745c385eb0841 0x4e017841f0026)) (q (w 0x3152017c60f04d9 0x33d40cc403d88ee 0xfe07784c501c2 0xa9c46c80b1117d) (w 0x5ac19340518552 0x16ec13987b3058e 0x33b2035c06700d6 0xd7a03fc66d145e))))) (q (q (q (q (w 0x20e15f8247063a 0x98c5f5821f0f65 0x3b44be859c814f 0x9140dd87b30e7e) (w 0x2fc08580a7046e 0x7a40058221015e 0x22fc26b8313000e 0x2362003c05d022e)) (q (w 0x211c37a88130e9e 0xdd2005c3fb060e 0x52c1e240a786b2 0xef401683c0815f) (w 0x2ce2f8828a8163 0x181a05ec1ff07a5 0x1a9c60c40c98026 0x101a06cc52502ba))) (q (q (w 0xaf45b240e7886a 0x183c136814a81d7 0x7fc15c83c3076e 0x198c11980ea81db) (w 0x103c05741058cd6 0x2be1a7814b06ba 0x4561ac830b0789 0x18c441585c50509)) (q (w 0x7fc1a882891132 0x222c29e8527055e 0xd4c1ac8445111a 0x34b208bc34306ba) (w 0x48e445882b0226 0x4541a783b903e6 0x12b46a5852f078a 0x4561e181ff1132)))) (q (q (q (w 0x12b41dc83070245 0x634144836f0b72 0x192c32e831716d2 0x22640c3852f022a) (w 0x4a61e181ff1a96 0x4a609485e11121 0x2da444883170229 0x4a43188c83087e)) (q (w 0xbe208ac3c3030e 0x6cc1ae412986ca 0x23a096c9a90eba 0x1b5c096413d83be) (w 0x51e29783e0825b 0x18c46418445015d 0x26ac17941598296 0x19e425881130d26))) (q (q (w 0xc9c0b3808e82bb 0xf14188807882c3 0x14f203cc3090786 0xc340964165803a) (w 0x59e4c9835c825b 0x149a0b4c3510a79 0x4b44ab416b8026 0x5e00b8b52825b)) (q (w 0x5a0b9c35307a5 0x1b4c1a9401781ae 0x616070895706e6 0x2fc18d89e1059d) (w 0x19c1f9819902ae 0xccc34e82a906ba 0xd0c4ab812d113a 0x514369837302af))))))) (q (q (q (q (q (q (w 0x6364ab812d113a 0x24cc07786d302ad 0x3840c288d3031a 0x55e070837312ae) (w 0x55c0c2c6d712ad 0x6360fb895682af 0x14f448083bb00b5 0x10fc177836d06c2)) (q (w 0x25540ac8c750842 0x1f140a2881d0b8a 0x2e44998b6712fa 0xa9c4ab8157067a) (w 0x4b444e884101c2 0x3841a98372833f 0x171463a81588353 0x6c62dc8158835f))) (q (q (w 0xa141dc829517bd 0xae449f41bb8226 0x1ed402081bb0383 0xab4447804d0362) (w 0x844105874913ba 0x1a4c60987c30f9e 0x6c0d488d3035e 0x3bc4aa81bd1212)) (q (w 0x23bc40a80e1033e 0x255c0ab833d0172 0x4b444e8841054e 0x6cc45c818d030a) (w 0x3841ac8b2082af 0x6cc0c28157031b 0x67e25c828e82af 0xa241ba81e506b9)))) (q (q (q (w 0x2104499831313fe 0x227405f80cf01b6 0x24ca0d7c157025a 0x1040aa854f0382) (w 0x266c4be87c51212 0x255c0ab833f035e 0x25540d8812d113a 0x5fc0de800e825b)) (q (w 0x157c480871d030e 0x7405d81a706da 0x25540968421087e 0xeec29e415592ae) (w 0xdb410c871d00b6 0x108421f801d0bd6 0x55409689550362 0x4aa00ec9571172))) (q (q (w 0x744161841303fe 0x1c741238a3705f2 0xc1c1fd830b03b6 0x16e18380a706b2) (w 0x2ba00ec1b3003a 0x15f420180a79906 0xc241b1819c825b 0x760c2801c82ab)) (q (w 0xb618b83610059 0x2e42e684b912f1 0xf0c5fd8a0482af 0x5740898343046e) (w 0x5fe05c82a715da 0xf4a094c2470251 0xc2c0944185830e 0x6760a5842a8253))))) (q (q (q (q (w 0x19e41fa899901d9 0x35c01a837081db 0xc240b940358172 0x5940c389c282e7) (w 0x59622281a70176 0xd720d7c39b05b5 0xdca0b2c37302ca 0x10fc0b541b381c2)) (q (w 0x1284258801b1286 0x70e26582408383 0x71e2e285c702b1 0xc9419182c702f1) (w 0x10820bcc309032a 0x5ec0b241cd86da 0x20b441580150362 0xc341ac835d03d6))) (q (q (w 0xe840cc41658626 0xb220ccc06707e6 0x28c33782590166 0x664268837f01de) (w 0x32408b40a380ce 0x10840bd816b09b6 0x540af81b1088a 0xd740f583530146)) (q (w 0xdf41a88393030e 0xc4c186835903fe 0x33f45ae40a3803a 0x443e7811713ba) (w 0x1084349816b09b6 0x540e081c7088a 0x59405180c50672 0xd4c00e830d0626)))) (q (q (q (w 0x1e641a8835d03d6 0xd743ae835903fe 0x1114009853c8023 0x441ae81eb002a) (w 0x28e607888c8023 0x76c32c818502f1 0xc240ca8373064a 0x18f400c88908167)) (q (w 0x48c24583d10772 0x7fc44c81131506 0x1f0c55a83410a5e 0x222c3f786750d26) (w 0x23cc0a182131056 0x270c1a287ae8033 0x69c4798cab16d2 0xf0c0ff81870176))) (q (q (w 0x72438e836d039a 0xc4c18681b306e6 0xf0c0ff8018818b 0x38438e836d039a) (w 0xc3418980c506e6 0x540e381b10022 0x16c008836f003a 0x69c0f08b868023)) (q (w 0xa144a281ff005a 0x7400a81c7088a 0x228c1538313108e 0xd741a18011061a) (w 0x3340ff82c48033 0x1cc448789a30882 0x23644238d3d1032 0x7fc0e1890e818b)))))) (q (q (q (q (q (w 0x33e43e28945136a 0x64097833112fa 0xd741b588d9018a 0x7433c834306a6) (w 0xc4c423830d1146 0x71c00a40198022 0x32619588d8818b 0xf0a05ec3110179)) (q (w 0x7fc1db83bf005e 0x24e4017c9450572 0x314349881d0962 0x26943e289b5121e) (w 0x2cc097873112fa 0x640d988a30cf2 0x22fc1868313108e 0x52059c01d0022))) (q (q (w 0x3143b240cd8362 0x25140768014822f 0x45c25e84b11272 0x167439889a3134a) (w 0x640d980cf0166 0xc4c4518847054e 0x4445f801d061a 0x2ce17289388033)) (q (w 0x3b600c875d06b9 0x1a4c48784b1005d 0x24e44d287c5136a 0x4bc0ad873112fa) (w 0x228c46c81e9108e 0x6cc3128375018a 0x4445f86791352 0x16c0768019003a)))) (q (q (q (w 0x6618883c48023 0x7e2017c3fb1159 0x2542a940c594e6 0x1bec3c4804f0a6e) (w 0x25608582fe809f 0xe443ba899f0b21 0xdd2076c5730966 0xdba08bc5e1018a)) (q (w 0xc4c1fd85e1018a 0xba062c01500ba 0x31fa017c90f02f6 0xbc25f84050eca) (w 0x228a017c3fb0b8e 0x74017815b8dae 0xdba017c0c50022 0xbe017830f02ce))) (q (q (w 0x4f2062c0cf0b39 0x5541b983d30372 0x6920aac30906a6 0x60c57b80610452) (w 0xe4068839702a6 0x1d244f581cf0a0e 0x265c3e7871f0f86 0x8c2030c3350f8a)) (q (w 0xc9403c816104fa 0xdcc32c880703be 0x1e61a9830902aa 0x34f446c80fd12c2) (w 0x211c69c87cf13ba 0x54e33a85c70dae 0x56a0b0c0790029 0xbc008801d02a6))))) (q (q (q (q (w 0x5960ef835c82a7 0x59e186849d06de 0x5961b7816506ed 0x3641e582eb027d) (w 0x15cc15285ad0b56 0x26943a482af0d02 0xd1c28a40d98b92 0x2b3c1e1413f855e)) (q (w 0x18c41ae843302d7 0x26a2060c5e10182 0x1b8409f417986a6 0x50c106806082f7) (w 0x34401c846d00c6 0x1f3c38f83350a0e 0x268c5c587c5132e 0x13042e386930f86))) (q (q (w 0x3ac3eb40618cea 0x99c02280550282 0xd740b541838bc2 0x183c09f8091086e) (w 0x73c2b480d90dc2 0x251206cc9a3066a 0x11ec5f080bf0956 0x434025817a82d7)) (q (w 0x120405f813b0282 0x13ec0b584dd08ae 0x60c48780e701b2 0x82410682150716) (w 0x73c2b981430b22 0xc3436b88f7103e 0x1bdc3e189a30f96 0x1f1451887cf0e3e)))) (q (q (q (w 0x171c34987cd0f26 0x27ec05a84c10cea 0x1b5c47b881f00c2 0xff2030c16719a6) (w 0x8243078a89134e 0x19d42e389251806 0x47c09284dc81b3 0x3b405a80ff0f66)) (q (w 0x23c05080d9121e 0xbec0948375036a 0xd6415b8ac3035a 0xc342e386d70616) (w 0x1840bc88d881b3 0x334c36b80d9117e 0xbc008801502ce 0x2512017c01d02a6))) (q (q (w 0x4b44bd4061812e 0x173400a80d98296 0x3b60a5812c81cf 0x29e0a581df014d) (w 0x1e426080c91571 0x39c36b884700a2 0xbc00880150426 0x243a064c405003a)) (q (w 0x2ae2073c14b025a 0x39c02885cd097e 0xcec10980150dae 0x3240178011003a) (w 0x4f2064c01102b6 0x2841bb412583a6 0x16e46418631015e 0x324186802f0296)))))))) (q (q (q (q (q (q (w 0x11441ae402f802a 0x644a240a18686 0x4ec047811306da 0xdcc0e481d303be) (w 0x1bdc14083290142 0x1f0c3e782171346 0x23dc2e38693074a 0x24e442380d70172)) (q (w 0x6645188bf054e 0x5400c846101cd 0x24e425a8165060e 0x7420288a3108e) (w 0x5200cc02f0022 0x28644878209011a 0x1a4c4fe87c50722 0x141c06d80b90b8e))) (q (q (w 0x39c00a408d896a 0xca064c157015f 0xd4c54981d7073a 0x23406483310146) (w 0x228c28380db0626 0x72c071804e8067 0x265c3c980dd0282 0xe4410789dd0dee)) (q (w 0xe943e787c50f9a 0x36c05c869313fa 0xa9c4e98017039e 0x39a046c4b70a0e) (w 0x5404685c70b9a 0x2a046c8f7103e 0x52005c9dd0dee 0x34e448785c7008e)))) (q (q (q (w 0x2c3bc87cf159a 0x7404688bf0616 0x211c00884b70172 0x6445189390066) (w 0x660178011003a 0x9ea019c3c913e9 0x3a40c887b30436 0x1924240408d81f6)) (q (w 0xca422c838b078a 0x30414084fb0b22 0x3061da82808147 0x243c020817f128a) (w 0x13041b683c30146 0x7243e68793156a 0x77c0e9808f011a 0x27743c880a106e6))) (q (q (w 0x1f0c4d188f70f9e 0x59418388bf054e 0x2e469c87c51462 0x228c2b985c7108e) (w 0x664001408d92c2 0x29c20784470e86 0x5541e384170502 0x39c0a5819d0b72)) (q (w 0x740468961069e 0xbc00c84050022 0x2360f188468033 0x34e44da85c7015d) (w 0x7445180b90022 0x3041e940a3811a 0x12ac00a89450622 0x33c1b78307117e))))) (q (q (q (q (w 0x1bdc097830906a6 0x23405187cf13ba 0x64451802f0022 0x2361ac8ac28033) (w 0x27413a85f10265 0xddc1a9835d0132 0x64049830d1352 0x4600886d7005e)) (q (w 0xc4419483b507a5 0x4d427b819a8033 0x24e1a181b2805f 0x9204cc6d50021) (w 0x1f0c1ca83731346 0x20644da823911b2 0x3bc0de890f0036 0x84c15383a51272))) (q (q (w 0x27607088f70b8e 0x211c04e822702bd 0x44339801d0132 0x251204ec405002a) (w 0x49c06586df0896 0x17344d9890f0a26 0x5241d287310e72 0x84c33984bd01ae)) (q (w 0x28e47b8011003a 0x2bb405f803f1289 0x268c4ee8343148e 0x26d43e187cf06e6) (w 0x28c49c8077121e 0x14407082130ce6 0x14600e80130022 0x144051c227117d)))) (q (q (q (w 0x101404e8099108e 0x14600886d3002a 0x228a04ec6d30021 0x492028c09d00a2) (w 0x26414840838106 0x251404b88be814f 0x32c02389390a5e 0x4c544807705ae)) (q (w 0x243c21f801d0bc2 0x1cdc4cf833b0426 0x3f44be87c5136a 0x211c00e80110ce6) (w 0x29c0288099002a 0x4414180110da6 0x25e35183b280a3 0x14e200fc099003d))) (q (q (w 0x4c265860f0ff2 0x1f7c059843f0842 0x207414287c3128a 0x4c433982af0692) (w 0x12f423180110d46 0x2a22053c01d0b8e 0x11410481390e26 0x28cc0e489410216)) (q (w 0x9bc1ba8089146e 0x34425e85e10546 0x31a2022c30d0846 0x1d244d9803b0c8a) (w 0x4400e87970f3e 0x20413783430b22 0xe442e385730122 0xacc2ab403b803a)))))) (q (q (w 0x6845f7828d015a 0x220c4a2826f0772 0x243c010803b00f6 0x29c45f82b7008a) (w 0x19cc00e85730b8e 0x236435188f7103e 0x7c06884bd0c4a 0x44028830d0846)) (w 0x3b8132 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048942596),(1,1126035162746568830),(2,8892326049008963280992),(3,574473396647869621624239816757),(4,1085489019653963872),(5,1072130429711112448420595802141),(6,990879889287643164),(7,596754202436073183732005273696),(8,1867902),(9,16175046752),(10,240),(11,27808503967441504933453830),(12,120410953203838),(13,13422501913),(14,1867876),(15,15301836824),(16,257522057164194992526507319301),(17,8892303539258506084448),(18,6288019926748107240219572781129732),(19,127556772094127),(21,1031442519617773607),(22,1085496717241991264),(23,8228234262301581148188),(24,544759813796547567840174211168),(25,455588534035032658948894433300),(26,215427258723198010165697937433),(27,170436516552711),(28,85837312243827926678839308),(29,8892357532419678183469),(30,995407681258299541),(31,68916704777362239791038492),(32,13423403111),(33,3837314614587988303897),(35,132504641527910),(36,604181237950558181843465830497),(38,427412432494233002523461965661257422913540),(39,35810715217280494569469605721030924131328694755332),(40,15302295597),(41,125908377215139),(43,591806069499008766105846227047),(44,1108018014853652582),(45,12281954400),(47,900803498022609028),(48,529875816982921535976003510297),(51,79724055724060),(52,292184378042892287326764081172),(53,9224214287508985708572),(54,112709404557340),(55,918813498284212253),(56,255944744802643971817753734555442347929794781079158812),(57,918811848412078109),(58,8892186423675881570406),(59,8892321552557503463520),(60,8892172885934064640028),(61,118209782366352),(62,1076488965479981159),(63,959367887847596156),(65,57430876342741400726732828),(66,14362927207),(67,15369789542),(69,12550668432),(70,1107986675685154942),(71,11678236816),(73,6442967068),(74,9076798001594171465751),(75,124826276879683822117412919),(76,1867873),(78,1867901),(79,596759038582010434231263354977),(80,6288019908311988491096477866860548),(81,8322285622),(84,1085478023396663397),(85,12215287927),(87,69277554884680),(88,5071211539351892587326175722651744),(90,14228562004),(91,1031448573777617060),(92,974901),(93,16175161388),(94,1126018117094326368),(97,1004420926081728608),(98,11363442076524667445273),(101,8892357582454034055264),(102,8456552544),(106,1126002722857967760),(108,1085436786274738248),(111,1703885825068828578298268649308164),(112,10805313564),(116,117107988783132),(117,99517815881852),(118,132504641060966),(119,121510329843740),(120,117108257234972),(121,15369609260),(122,5977434212548297588820),(123,9076798001594171441248),(124,217903743264660562530653118484),(125,117107988668444),(127,117110270763141),(128,73752592536779440232890396),(129,125908377215129),(130,8560320685028966555772),(131,13909092758696585568276),(132,495452590436966473),(135,8892362077806586683488),(138,4888650038321062881126361865125940),(139,72845197051661436748628071),(141,75566940483364826897465493),(142,65289927187899670227787924),(143,7969952816526668505235),(144,9076626847213527654544),(145,30243588114204932501018310337507147828),(146,11678261276),(148,828762948696924286),(149,963857191877664914),(151,1387210943368503321),(154,121510733455388),(155,122610244362336),(159,65803073593366065272345363564579569668),(162,121504424173621),(163,104462061264991),(165,132507191197798),(166,15369715836),(168,1825629815405912092242252031639556),(172,1085495062001664096),(173,12080390196),(174,3837314610739093487641),(175,12214255644),(176,842242406060761116),(180,72241435226220261983371360),(182,120406926319644),(183,120409073868828),(184,1085493415083032672),(185,135254829916286),(186,120409073803309),(187,596756015787913621680684597344),(190,995415378107310109),(195,122610244370528),(196,8117553798962057125984),(197,8117553798958835507296),(198,100613770444828),(199,73752887702700121029935200),(201,1499296),(202,855786745013993516),(203,38386530984999625062400029),(207,15385147554161330921501),(209,9002997513396912554080),(211,16174915628),(212,102812793700380),(213,9076829518543279546470),(215,8892303538159262892128),(216,132499607699552),(219,98966247776308),(221,4605602077819237059190709537260050524292923417),(222,8892321552557503938656),(223,11585127268431583174698),(230,1085478022859964512),(234,8191345279403995955228),(235,11678261401),(237,10805829728),(238,10805780508),(240,8191340771404375916572),(241,1253502),(243,8449599694788474732692),(244,10805780576),(245,10805715040),(246,125907571761254),(250,161635054739495),(253,117112149655684),(254,132503299186790),(255,122609975935072),(256,15369281580),(257,9003015531098185310404),(258,1860055370077528117),(259,609140252474319156062939545763),(270,1085493418573504608),(273,206715098832921),(274,1908838),(275,1499232),(277,128657491853511),(282,102815277088812),(287,1053962173263970376),(288,999917878022119520),(290,11208515686),(292,11745419366),(293,611611296406903128170872504416),(294,96218475946086),(295,819750800901554279),(297,1396185707433091110),(298,6288081817707545731848874188267570),(299,12147916844),(301,968378385838825619),(306,8117540287063797440674),(315,119311307448416),(316,12282404960),(320,132505781895212),(321,12080635956),(322,3837314614587719827481),(323,1130515670078832712),(324,119311307055200),(325,93469495361580),(328,1253472),(331,8892389116997207900262),(332,1085488469965480032),(342,1387141674135920659),(344,15237393441090730926099),(348,968391031161602144),(352,70125815077935552977215532),(363,72846340920951686522781792),(370,4624884611592051478138058091175965),(371,842269348592713772),(372,1044945625475588135),(374,4706086072897495897044092261384356),(375,15302615085),(376,1891580569146843181),(379,134702725193772),(382,16175112236),(385,132504641282144),(386,117112149827765),(389,16577388670),(392,16577650814),(395,16846250110),(399,1004398384079945824),(403,1126002723126460560),(404,16846119038),(405,98960140623917),(418,309511609399357786510797807641),(423,16576921702),(426,596757829656150286651995512928),(428,12819292286),(430,12818972798),(432,132507192090750),(435,1085478021920243808),(436,7047494005754975993983),(438,132507191599230),(440,1764780103460438099277397503451142),(448,1085478021853487244),(449,108312768168068),(460,102762089264516544027893765),(461,121510330736736),(463,11953940561512800755716),(465,8117553799512282366048),(466,35667148984234000980934681),(468,100059115315228),(472,8634058127776761315525),(474,122610245099646),(478,9076870068534930620518),(480,14362935495),(481,130856783429758),(490,132505178579040),(491,812120101421584147895967424520),(492,1004422578033639551),(493,121510732496924),(494,604185167217784900915444359316),(497,84628017435285878737109000),(502,9002970490149880463388),(507,3991994021096221501340137090413143547923447812),(508,9003002018100078477408),(509,1499289),(511,12752109664),(514,1253404),(517,1071984267951915110),(519,9261337509270549151846),(522,72846340916446987921498313),(528,132507124703328),(529,12348817436),(530,1085498916668350560),(534,954873082366599253),(535,1085489019721523296),(536,123615100264523036400721926),(542,122610244640864),(543,132505178546272),(545,12349456480),(546,132505178087520),(560,454910296507981849),(584,102262970482746),(610,119311441764448),(613,119311441666144),(615,9003002018100078084192),(619,119310501748832),(620,977398781111894113),(633,234970917024642749074449764047382063738605271225860102),(638,12544222869320035377172),(651,121510733455456),(655,121510598811744),(656,122610245099616),(658,262470491963644302907209203716),(659,990910679237263456),(665,8215217717723365528774725096161300),(668,999920078052524128),(669,999920078052130912),(670,999920077515260000),(679,206715098947657),(689,72846340911942288244785248),(705,16577388646),(718,11363442076524667445268),(729,72846340952480183121256612),(730,15638241382),(732,16175145062),(733,12819325072),(734,16577650790),(744,1031441426146426982),(746,132507191599206),(777,1648378493627318318),(786,12550864992),(833,124824837894019089818902553),(834,1108011415703437414),(843,1044945625609961617),(878,14499438098204019703812),(879,15237560108916392214578),(880,14647012050793696116740),(882,9076829509745978261606),(886,1053963817161752604),(889,3514653),(891,3547417),(895,14227873876),(906,3514649),(910,11678261344),(914,3514697),(928,3449143),(932,3383611),(933,3416379),(937,3219781),(945,14228119636),(950,11363577188362450542617),(955,1071982619825324134),(968,11363649242107861999621),(969,3514721),(976,1031445275377049801),(983,1053962173263822902),(985,89070240825468),(1002,3416445),(1007,3383679),(1008,1053962173800874068),(1024,11363757329598631878676),(1029,11363757329598631878681),(1038,1693418338057363481),(1081,1098995421161300116),(1089,12819292304),(1095,8052879221495280024446808461721604),(1117,120409074065540),(1125,9003002018649834406021),(1139,574473397570472579474476269700),(1142,109961364119641),(1145,117661167190105),(1148,8191345281055680061594),(1172,132506520559782),(1198,1053962173867958469),(1206,117657945514073),(1213,13422567496),(1214,3416373),(1227,3416405),(1229,1387141674270367764),(1233,3383607),(1234,3383655),(1241,3514709),(1242,1693418337855938585),(1244,11437553330685313736729),(1249,1053962173263577112),(1256,9003002018649833939091),(1258,217895582830901704302031716372),(1262,3547445),(1269,3449209),(1277,134702322122836),(1300,125906430894243),(1301,102258675392541),(1304,3416421),(1307,12282355862),(1312,1396149973036736550),(1320,109963512029321),(1324,516129),(1330,468424944620576788),(1339,1396185707433091094),(1356,1044961022799683717),(1358,9003002020299101339717),(1367,99516876472444),(1368,11363757328498919055396),(1370,3383639),(1379,206715098931273),(1388,15369412786),(1395,468429892489732132),(1398,11437373172956055093273),(1399,8892326058906917404873),(1407,103366957998189880329822233),(1410,217895582757101217208311382024),(1412,227807566732857313112256561172),(1424,12752183456),(1449,12544200349122673451028),(1459,11363577188362316300313),(1460,1053962173263806516),(1462,9224362949183414984863),(1465,963857191877664917),(1472,11363577188362718978073),(1475,128657491853436),(1477,11437512782895235981337),(1491,28412966877252667945926681),(1498,103367511405016790553763859),(1504,102266796204086),(1505,9076761955202818662552),(1507,15369412756),(1511,1085493416627183752),(1515,25691961333322227715874838),(1519,1022571721747150195846537592854),(1524,609131789255712101706524459157),(1542,881516070503235678486194061332),(1545,3837319117087835594788),(1548,777463219196379063835288641562),(1550,138002401026172),(1553,954846687443263509),(1558,1044945626817921169),(1565,125907571769477),(1567,1031438677367636101),(1579,12618036868861838139465),(1581,1044961019980587141),(1585,132506520862844),(1600,12214853686),(1601,132507124957389),(1621,1053962173935091798),(1644,6653284013773808845578436851466244),(1660,26296424243129542303260697),(1661,1130529414847176891),(1662,102266795630643),(1665,94905362591999278646140963),(1687,31434764804860238193000473),(1690,562203297226368351743966718439428549238806),(1693,84628386433234242399084569),(1702,11364032118995359801380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438809 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x175429e81c506d1 0x10840238375084a 0xc34312843f06ce 0x4433982e4808b) (w 0x243c2e684bd0262 0x9e445f4047803a 0xec02280468103 0x441868423003e)) (q (w 0xf6201dc09900a2 0x14e44ae81db07f2 0x9dc17785eb037a 0x4421f8421085e) (w 0x542023c09900a2 0x340c60c84e7021a 0x268c3a4809714ee 0xd2434982850f86))) (q (q (w 0x2263518673055e 0x6bc1218207170d 0x14840f58aaf0f66 0x1a3c07b807b023e) (w 0x3fc15b830d098a 0x1429e407b860a 0xd5c22282ef07b2 0xc3400883751106)) (q (w 0xf72002c0510132 0x97408f851f10e6 0x9c02f812b16e6 0x1c740f58247146e) (w 0xc1403d800503b6 0x8404488bf01fe 0x742b985c70082 0x236409888f7103e)))) (q (q (q (w 0xc3431284231456 0x11c487801f0036 0x14401d89fb016a 0x992002c0990022) (w 0xa144a284c508ae 0x7c15783490026 0x1734186862511b2 0x27ec05a8047121e)) (q (w 0x140fe801d0076 0x20402880990022 0x1b4c00a809900a2 0xc3421140058022) (w 0x38407781bc803f 0xe9425e8ae68043 0x11e02a83e48077 0x14612b830d00fd))) (q (q (w 0xf9c03782590515 0x21416084b10066 0x148414f829b128a 0x14e403e81c903d6) (w 0x69c05d80770a4e 0x108406780130502 0x10fc01082770bc2 0x1402888a30022)) (q (w 0x63a010c227117e 0x941ff82f70026 0x743c88005025e 0x92c5f44033854e) (w 0xfc0d7853b0a4e 0x10401980ef01c2 0x123a019c457098a 0xee408482850d7a))))) (q (q (q (q (w 0x15cc01989450226 0x173400d82a711ee 0x27743e18ab51346 0x19cc48789b50f9e) (w 0x228c42388bf0022 0xf542b14033803a 0x5dc140403f8736 0x16e400284c5007e)) (q (w 0xffc0ca8074807f 0x26e41a1823711b2 0xfc4a2828502ba 0x26d43e189a30066) (w 0xa9c010890f0b9a 0x744238227117e 0x14445180110ce6 0x1b4c00a8291000a))) (q (q (w 0x296467c40218022 0x1eca019c33f068a 0x1aa01fc0e901f6 0x17341724051983a) (w 0x44339801d121e 0x17e1488847097a 0xac436f869f0a49 0x30340c084650b1e)) (q (w 0x27744cb8a310eda 0x1f3c3e28217041e 0x7440e803b0f86 0x34425e80110ce6) (w 0xee153850d0a02 0x25142978343174d 0xd9c06582d706e6 0x22fc153803b0b8e)))) (q (q (q (w 0xa44423801d044e 0x178447b881f09f6 0x17c00a88a3087e 0x299405488be8077) (w 0xa040c48945002e 0x228c21f881f0026 0x7402f803b002a 0xa4442380d1000a)) (q (w 0xa84210403b813a 0xc3400a836f0886 0x1a201dc03b00be 0x27401d405f897a) (w 0x8601087628077 0x7c01dc0110076 0xa0421e8368803f 0x10fc210853d0542))) (q (q (w 0x7427d8461121e 0x3840c983730022 0x1401d8291108e 0x243c265802280d3) (w 0x207c00b805f128a 0x19c1c0401781ae 0x1a4230808b121e 0x64c423815f002e)) (q (w 0x7400a88a30522 0x1400f80110ce6 0x44369803b01c2 0x5e0368050800b) (w 0x26400880050041 0xd340418b20800b 0x16240024011860e 0x7e17e8004803b)))))) (q (q (q (q (q (w 0x16d436986d702b1 0x2232010c005002a 0xf413240238352 0xb7c176824508e2) (w 0x3ac2e8825f075a 0x2a64116830d0b46 0x1404386690b6a 0xf62fb80048077)) (q (w 0xee010803b1145 0x146194831716d1 0x47408c82490dc9 0xc4c07881dd029e) (w 0x17e00285bd0992 0x7ec1e082450d09 0x19a41f6805f0cae 0x40c04385b51532))) (q (q (w 0xc1c0d5405f800a 0x19e002858303da 0x12600286690091 0x12034c6690009) (w 0xe9c002406b8bbe 0x1be335800480db 0x1203ac22d0009 0x160400240778bba)) (q (w 0x1fe1d7800480f7 0x12040c0f30009 0x741cf40838bfa 0x2261d58004803b) (w 0x12045c22f0009 0x168c0024097843e 0x27654c80048133 0x12053cad90009)))) (q (q (q (w 0x316c00240a9978e 0x2ce61d8004815b 0x1205acc3f0009 0x318c00240bb9452) (w 0x32649480048183 0x12065c7a10009 0x33ec00240d1979e 0x38e2e8800481bb)) (q (w 0x12043c0870009 0x79c00240e78eee 0x3ae2d9800481d3 0x1205bc0b70009) (w 0xac00240f182e2 0x14e02980048057 0x12079c2010009 0x16400240f7821e))) (q (q (w 0x3ee0a6800480b3 0x1207ec21d0009 0x239c0024007800e 0x16082800481ff) (w 0x32081c01f0029 0x13141d1400d82de 0x148402c81d4820b 0x2bb2084c5bd098a)) (q (w 0xbc47c40938126 0x1afa017c45902de 0x9ac0b186130a62 0xd240df831b009a) (w 0x1c6401788d90d46 0x82c21886e10f76 0xab416680bf01a6 0x25f43a587e31336))))) (q (q (q (q (w 0x2514049873f0e82 0xa9c40f80b90212 0x1bb427088470076 0x1b54070803d08c6) (w 0x22fc04385b901d6 0x26c239856281a7 0x5bc006802f064e 0xcbc46c80dd1176)) (q (w 0x1bb436a80e101a6 0x3ac01e803b08c6 0x1a4043809900fe 0xf34247400d8b72) (w 0x44c67c83e30d76 0x2512017c0cf0172 0x1f14349802f020a 0x25f40788ab50e2a))) (q (q (w 0x4c2ce87310e72 0x3419d86d5019e 0x38c075890f0036 0x211c08180b9010e) (w 0x16e401d86d3117e 0x24c2678944801b 0x1cc404b89a3007e 0x22fc1538069059a)) (q (w 0x1fe42380ef0412 0xa5c3d98175170d 0x1894128809d012e 0x3f403f832f11b2) (w 0x16e404380830daa 0x14ec22280c280ff 0x16400985b90ac6 0x3c44a285bd098a)))) (q (q (q (w 0x34bc55a8715005e 0x243c39887390036 0xcec36a82cd01fa 0x40c006820900fe) (w 0x1b4c45f82a7108e 0x3636989610076 0xf04047824d0815 0x7c4b0407f887a)) (q (w 0x18b403f80f48127 0x27440c5853b088a 0x3ac00981a30ac6 0x21c03484630b72) (w 0x258407181e90512 0x2e1c12a829680ff 0xa2445f808301fa 0x16e403481a303d2))) (q (q (w 0xb3439889a312c2 0xa9c05c805f0676 0x17e03f8209117e 0x17c072809701e9) (w 0x1b4c36a809300fe 0x3601d8463001a 0x5201dc3b50005 0x1dc00a405f81fa)) (q (w 0xf1c06c896080ef 0x3ec1da83c080ff 0x20c2078003077a 0x21c4b0814b0b72) (w 0x84006807f069e 0xc0d889608007 0x8447b800d0042 0x52c00a400380ce))))))) (q (q (q (q (q (q (w 0x8610288c2801b 0x3ea03fc005014d 0x52c641840f0076 0x8941a786d712c2) (w 0xf0400683bc8077 0x21c36b80af078e 0x1b5401d8225069e 0xaf40568382801b)) (q (w 0xc3405380a90176 0x26e00187628077 0x132c4238ba71289 0xb5c2b186d30a5e) (w 0xdcc009843f0686 0xa441538225002a 0x34070809b0506 0x3b400a409b9902))) (q (q (w 0xc407d409b8136 0xdcc2dd84450026 0x38400186d3002a 0x34148800d0136) (w 0x1cbc29986be813b 0xc6440e81f50056 0x1f7c4d987c504a6 0x251408889a30e92)) (q (w 0x2f5c398873912fa 0x7c197876d006a 0x35c1a486a3002a 0x211c45f88d9085a) (w 0xa0c67e86d31272 0x26c00180ab001a 0x2c2015c405013a 0x541a780870296)))) (q (q (q (w 0x52c041840e813b 0x26c015809d002a 0x332015c00d044a 0x276141809b801a) (w 0x14f40c4852f00c1 0x10fc19d80130182 0x211c00a80f1003e 0xc49c8225000e)) (q (w 0x1865b68372800f 0x8dc358819711b1 0x18b404780e700c2 0x304018845d088a) (w 0x25142de80590026 0x3c41488847005e 0x1c543e280150d26 0x1cc439c897d156a))) (q (q (w 0x12e4081833b0b3a 0x22fc06d8007121e 0x2ac00686d31272 0x26c001809d0056) (w 0x3fc01480d0800f 0x89404c8003008a 0x540378075010e 0x334003800d061a)) (q (w 0x7ea001c067001a 0x1a407484810116 0x3ea003c05300da 0x1b5c01f8007026a) (w 0x1eca003c6ff00a6 0x98434b805501aa 0x8d41738c1d049e 0xc03580f30102))))) (q (q (q (q (w 0x3600886d7002e 0x3600686d502c1 0xd0c1ae82e91481 0xe64279401180d6) (w 0x290404884fb0476 0xd0c1ae80a109f2 0xca41da801902da 0x26cc39887491346)) (q (w 0x117c0528b810e72 0x6407d40178006 0x3ea008c0110053 0x25c04587b3002e) (w 0x26cc5c584fd0022 0x1cc439c89451346 0xcac5c080350daa 0x22fc46c80d719fa))) (q (q (w 0x207c47b88471146 0xc25a86750dae 0x1e00680070206 0x1ecc09282c30251) (w 0xc1c04683750166 0x1b5c36a830b06b2 0x198c04c4007800e 0x1ac03a803b014e)) (q (w 0x1b5c035807e801b 0x77408b4007800e 0x2584001805d0626 0x1c1fd80070dae) (w 0x2da41418186800f 0x4c01e80830a7a 0x1c00a80e1087e 0xf41aa83748023)))) (q (q (q (w 0x54001830700d6 0x4dc3f04017831a 0x4c01e80830a7a 0x38400a80fd087e) (w 0x1ebc01a8caa8057 0x6a40c384911386 0x14f429384cb0da6 0x38421f803d0106)) (q (w 0xac00a8145067a 0x38400b402b8206 0x4600380110056 0x61c03e82a106e5) (w 0x4c060803d0a7a 0x5e001843f0842 0x1c00880e112c2 0x44037800c8023))) (q (q (w 0x10fc1ed8aee801b 0x3400a84d70532 0x10540be4007800e 0x4603a80b6801b) (w 0x344ea82030129 0xc444b0801f0676 0x73c260806b0daa 0x1c42388a3019e)) (q (w 0x32c263806d00d2 0x13c3a9801c801b 0xe4236806300ca 0x26cc3c98111089a) (w 0x27545828b090de6 0x24c2ce833b0e72 0x3449c85070daa 0x12141e388bf054e)))))) (q (q (q (q (q (w 0x228c06781cf0982 0x1eca006c007108e 0xd64046825b0166 0x3434783070daa) (w 0x1b541ae8028801b 0x1ac03a830d185a 0x40a006c6d7001a 0x33c0e780f90676)) (q (w 0x1b541ac836e803b 0x1c00e88bf060e 0x211c4a2896d1146 0xb7a00ec00d0dae) (w 0x195432d86630236 0x1d403780530022 0x1ecc04480468023 0x4a418581211786))) (q (q (w 0x1bdc69d88bf0daa 0x13642838b530ef2 0xb7c00880bf1272 0x1d41868005185a) (w 0x74037808500d6 0x1b5c423800d128a 0x78a002c003000e 0x17c002c0050daa)) (q (w 0x8ac0418014801b 0x2f432e8317092a 0xc44120835d0032 0x4600284cb03fe) (w 0x1cc29e8381063d 0x73405a871d0106 0x1421f801f000e 0x108414f807c803b)))) (q (q (q (w 0xa6001803d0192 0x21400280130039 0xc008c0150022 0xc0c00a401d8da6) (w 0x3e4051402b800a 0x4c0608189128a 0x211c06780170392 0x1400f833b087e)) (q (w 0x211c25e88a3000e 0x3449c8961003a 0xa400a4007803a 0xc0088007000a) (w 0x1a408040058056 0xf5c1c58048800f 0xf409f86ed0096 0x84410580bf0dc2))) (q (q (w 0xcbc609899b055a 0x1f0c4d1807911b2 0x1f3439287cf13ba 0x23b433a85cb0d26) (w 0x24e442388f7000a 0x1b5436b88bf0006 0x1a4c3e189a3006e 0x19d4081897b0b96)) (q (w 0xc0ad800511da 0xcac03c88d8801b 0x3436b884716ce 0x1a4c3e789dd002a) (w 0x56c4bd83a90b96 0x1447686750daa 0x22fa006c0030206 0x277436b8847018a))))) (q (q (q (q (w 0x25ec2e586930f9e 0x23b433a800d02b6 0x360018103000a 0x1dc1ba80270249) (w 0x1b541ac8005060e 0x2c3e74011801a 0x25ec36b88470446 0x34185801102b6)) (q (w 0xc36a800511da 0x27c1b080568017 0x14189807706ea 0xdb40eb400d8006) (w 0xc4c03b800d013e 0x1b5400a8003000a 0x2e00583fb0016 0x148403d809701d5))) (q (q (w 0x3bc465853b000e 0x1e03484c508ae 0x2362006c6d31289 0x8441958373004a) (w 0xea40af83a516ce 0x172c47b80e10cea 0x1f3c4ee87c31346 0xc002890f158e)) (q (w 0xc01e83548023 0x24e4008801381ee 0x1dc00386d3108e 0x5414180e1000a) (w 0x4a003c1030016 0x41c1114013800a 0x243c42388bf019e 0x1403b80130da6)))) (q (q (q (w 0xa0c00380030016 0xa440068103002a 0x10b441d40078016 0x2ad469a400d8036) (w 0x153c15387c3050a 0x22fc08985cb0772 0x1b4c4518847121e 0x23cc33a80770026)) (q (w 0xc0058005090a 0x2c1488007002a 0x2da422281e0800f 0x7fc05e802d06ba) (w 0x183c08a401380a2 0x10c44b8bdf0686 0x226457f83b90226 0x22442e580230026))) (q (q (w 0x2ad402d888b000a 0xbc444640138006 0xc4444b81730a1e 0x1402082b903fe) (w 0xd0c0a340178006 0x44c341812317be 0x4c00b88990772 0x88c3e189eb0206)) (q (w 0x172c041805b1116 0x1444881b71056 0x5400580070cea 0x18b429e40138006) (w 0x8fc00bc1870786 0xdc448180ef007a 0x1ffc19e80bd120a 0x240b4401d850e)))))))) (q (q (q (q (q (w 0x261ae84450c62 0x3840d488c7003a 0xc200ec0050106 0x8fc0a281eb088a) (w 0x2f4016890306ba 0x7401989050572 0x20d445682870036 0x1c04180050082)) (q (w 0x124200dc0030016 0xec404c401d867a 0xb400c865b0c96 0xc02082b9017a) (w 0xf400b8caa803f 0x20f45c0892f01de 0x5e00f833d003a 0x51462b852f001d))) (q (q (w 0x1340dd80df08c6 0x2ed444787b50922 0x172c33a80170772 0x8455a874901c2) (w 0xcf416781a90f86 0x7c479820b0422 0x1f3c4ee8ab10412 0xc00280770106)) (q (w 0x13403886b6801f 0x2f041dc82ad1702 0x3c45a882d114e 0x19d4002801f11e6) (w 0x172c03b8083067a 0x6a40108ab50e92 0x1c943e287d5002a 0x1f0c4d180370f9a)))) (q (q (q (w 0x2ac410582110412 0xc1d487cf13ba 0x260028008801f 0x10447982b90019) (w 0x24007400d8006 0x1a4c03b801501c2 0x1400686750b96 0x643f0400f8006)) (q (w 0x2a7200bc2b9005a 0x1bec4e18cd90a2e 0x1a41dc86dd007a 0x20ec41e80bf018e) (w 0x266c108820b1062 0x277419e8c131016 0x67c3e687250f9e 0x19d42e586930f8a))) (q (q (w 0x8441fb40198006 0xb3c16a86430556 0x22d415680cf0772 0xcf400c882d1152) (w 0xdc3e789dd134a 0x172c34987c31346 0x22ca00cc0030cea 0x6415c8c231002)) (q (w 0x1f144ee800f033e 0x6c2e586930f9e 0x1400686750082 0x1dc04181030026) (w 0xc00a800b000e 0x141ac80f6801f 0x54003800b001e 0x4e00581a8801f))))) (q (q (q (w 0x13400087b90375 0x5c108820b128a 0x240418d4d055a 0x40c03b8011065e) (w 0x384006804112c2 0x236445f88f7103e 0x228c003801319fa 0x27743e187490b96)) (q (w 0x1448782230f9e 0xc005800f108e 0x22fc4ee859c8003 0x33c08186930f9e) (w 0x19d448788a30b96 0x211c0028007001a 0xc000800b001e 0x1c005805a8003))) (q (w 0x241ba40018002 0x7a403b8313002a 0x60058001000e 0xc340028a510151) (w 0x418680d10002 0x2a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h56 h58 h60 h64 h84 h88 h94 h96 h118 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438809 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z851 65),(R u101 Z1895 101),(R u118 Z2795 118)⟩,⟨⟨(R u71 Z321 71),Z4011,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),Z2168,(R u57 Z3014 57)⟩,⟨⟨Z487,Z4104,Z487,Z487⟩,Z1393,Z2336,Z3385⟩,⟨Z662,(R u37 (R u1 Z1678 1) 37),(R u121 Z2523 121),Z3724⟩⟩,⟨⟨⟨Z61,(R Z3936 u126 126),Z61,Z61⟩,Z895,(R u118 (R u101 Z1941 101) 118),Z2843⟩,⟨⟨(R u71 Z369 71),(R Z4030 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),Z2223,(R u57 Z3117 57)⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,Z1487,Z2370,Z3469⟩,⟨(R Z704 u94 94),Z1737,(R u118 Z2586 118),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3954,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z944 84),Z2055,(R u57 Z2926 57)⟩,⟨⟨Z441,Z4049,Z441,Z441⟩,(R u121 Z1276 121),(R u60 Z2242 60),Z3253⟩,⟨⟨(R Z572 u28 28),Z4142,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1520,Z2415,Z3575⟩,⟨(R u71 Z748 71),Z1813,Z2645,Z3854⟩⟩,⟨⟨⟨Z261,Z3974,Z261,Z261⟩,(R (R u84 Z1019 84) u88 88),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z467,Z4081,Z467,Z467⟩,(R Z1339 u94 94),Z2276,Z3322⟩,⟨⟨(R Z620 u5 5),(R (R Z4163 u56 56) u126 126),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1592,Z2472,Z3658⟩,⟨Z799,Z1866,(R u84 Z2692 84),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R u101 Z1901 101),(R (R u118 Z2803 118) u126 126)⟩,⟨⟨(R u71 Z330 71),Z4016,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u118 Z1109 118),Z2191,(R u121 Z3038 121)⟩,⟨⟨Z492,Z4108,Z492,Z492⟩,(R u96 Z1426 96),Z2344,Z3401⟩,⟨Z679,(R u101 (R u65 Z1704 65) 101),Z2541,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z903 84),(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨(R u1 Z392 1),Z4036,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1242 57),(R u60 Z2229 60),(R u121 Z3142 121)⟩,⟨⟨Z540,(R Z4129 u126 126),Z540,Z540⟩,(R Z1497 u94 94),(R Z2379 u126 126),Z3495⟩,⟨(R u7 Z716 7),Z1753,Z2604,Z3789⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,(R u84 Z950 84),Z2064,(R u121 Z2930 121)⟩,⟨⟨Z447,Z4054,Z447,Z447⟩,Z1282,Z2253,(R Z3258 u128 128)⟩,⟨⟨Z588,Z4147,Z588,Z588⟩,Z1566,Z2427,Z3589⟩,⟨Z758,Z1820,Z2650,Z3861⟩⟩,⟨⟨⟨Z288,Z3979,Z288,Z288⟩,Z1023,(R Z2140 u58 58),(R u121 Z2980 121)⟩,⟨⟨Z473,Z4088,Z473,Z473⟩,Z1355,Z2299,Z3327⟩,⟨Z629,Z1605,(R Z2484 u128 128),Z3670⟩,⟨(R u96 Z803 96),Z1870,(R Z2722 u54 54),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3925,(R u65 Z32 65),(R u65 Z32 65)⟩,Z881,(R u37 Z1910 37),Z2819⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,(R u7 Z1146 7),Z2196,(R Z3050 u124 124)⟩,⟨⟨Z499,Z4113,Z499,Z499⟩,(R u84 Z1434 84),Z2349,Z3433⟩,⟨Z689,Z1726,(R (R Z2562 u54 54) u58 58),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,Z908,(R u101 (R u71 Z2000 71) 101),(R (R Z2910 u88 88) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4040,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),(R u60 Z2233 60),(R u121 Z3150 121)⟩,⟨⟨Z546,Z4133,Z546,Z546⟩,Z1506,Z2401,Z3563⟩,⟨(R u7 Z725 7),Z1760,Z2619,Z3805⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3964,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z998 84),(R u57 Z2076 57),(R u121 Z2934 121)⟩,⟨⟨Z453,Z4058,Z453,Z453⟩,(R (R Z1312 u28 28) u58 58),Z2260,(R Z3262 u128 128)⟩,⟨⟨Z596,Z4152,Z596,Z596⟩,(R u96 Z1582 96),Z2439,Z3610⟩,⟨(R Z782 u32 32),Z1839,Z2676,Z3866⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4003,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1032,Z2152,Z2999⟩,⟨⟨Z479,Z4092,Z479,Z479⟩,(R Z1364 u28 28),(R u101 Z2311 101),Z3335⟩,⟨Z637,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2488,Z3708⟩,⟨(R u1 Z814 1),(R u37 Z1880 37),(R u118 (R u101 Z2736 101) 118),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z887 u20 20),(R u101 Z1936 101),Z2834⟩,⟨⟨(R u71 Z362 71),Z4026,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),Z2219,(R u57 Z3110 57)⟩,⟨⟨Z523,Z4118,Z523,Z523⟩,Z1469,Z2359,Z3445⟩,⟨Z700,Z1730,(R (R Z2567 u54 54) u58 58),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z2048,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z427 65),Z4044,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1268 121),(R u60 Z2237 60),Z3211⟩,⟨⟨Z568,(R Z4138 u126 126),Z568,Z568⟩,Z1510,Z2409,Z3569⟩,⟨(R u71 Z740 71),Z1773,Z2641,Z3824⟩⟩,⟨⟨⟨Z185,Z3970,Z185,Z185⟩,(R u84 Z1010 84),(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨Z457,(R Z4063 u126 126),Z457,Z457⟩,(R Z1335 u94 94),(R Z2272 u124 124),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨Z602,Z4157,Z602,Z602⟩,(R u96 Z1586 96),Z2465,Z3644⟩,⟨Z791,Z1848,(R u84 Z2683 84),Z3876⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4007,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1054,Z2164,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z483,(R Z4100 u126 126),Z483,Z483⟩,Z1389,Z2325,Z3351⟩,⟨(R Z647 u69 69),Z1659,(R u57 Z2499 57),Z3715⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),(R u118 Z2783 118),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3917,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z853 65),(R u101 Z1896 101),(R u118 Z2798 118)⟩,⟨⟨(R u71 Z322 71),Z4012,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),Z2169,(R u57 Z3015 57)⟩,⟨⟨Z488,Z4105,Z488,Z488⟩,(R u96 Z1421 96),Z2339,Z3386⟩,⟨Z675,(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3937,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,(R u37 (R u7 Z1962 7) 37),Z2847⟩,⟨⟨(R Z386 u88 88),(R Z4032 u126 126),(R Z386 u88 88),(R Z386 u88 88)⟩,(R Z1177 u88 88),Z2225,(R u57 Z3118 57)⟩,⟨⟨Z532,(R Z4124 u56 56),Z532,Z532⟩,(R Z1494 u94 94),Z2373,Z3471⟩,⟨(R u7 Z707 7),Z1749,Z2591,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z945 84),Z2056,(R u57 Z2927 57)⟩,⟨⟨Z443,Z4051,Z443,Z443⟩,(R u121 Z1277 121),(R u60 Z2243 60),Z3255⟩,⟨⟨Z573,(R Z4143 u56 56),Z573,Z573⟩,Z1553,Z2418,Z3577⟩,⟨(R u71 Z749 71),Z1814,Z2646,Z3858⟩⟩,⟨⟨⟨Z264,Z3975,Z264,Z264⟩,(R u84 Z1020 84),Z2117,(R u121 Z2943 121)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R Z1340 u94 94),(R u37 Z2278 37),Z3323⟩,⟨⟨(R Z621 u5 5),(R Z4164 u56 56),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1594,Z2474,Z3663⟩,⟨(R u96 Z800 96),Z1867,Z2700,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z869,(R u101 (R Z1904 u69 69) 101),(R (R u118 Z2804 118) u126 126)⟩,⟨⟨(R u71 Z331 71),Z4017,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1123 u88 88) u94 94),Z2193,(R u121 Z3039 121)⟩,⟨⟨Z493,Z4109,Z493,Z493⟩,(R u84 Z1428 84),Z2346,Z3410⟩,⟨Z680,Z1712,Z2544,Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3942,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z904 84),(R u101 (R u71 Z1988 71) 101),(R u118 Z2886 118)⟩,⟨⟨(R u1 Z398 1),Z4037,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2230,(R u121 Z3143 121)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,(R Z1498 u94 94),(R Z2380 u126 126),Z3500⟩,⟨(R u7 Z719 7),Z1754,Z2615,Z3791⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R u84 Z952 84),(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨⟨Z450,Z4055,Z450,Z450⟩,Z1288,Z2254,(R Z3259 u128 128)⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,(R Z1577 u32 32),Z2430,Z3591⟩,⟨Z759,Z1822,(R u60 Z2655 60),Z3862⟩⟩,⟨⟨⟨Z290,Z3999,Z290,Z290⟩,Z1025,(R Z2141 u58 58),(R u121 Z2981 121)⟩,⟨⟨Z476,Z4089,Z476,Z476⟩,Z1358,(R u101 Z2304 101),Z3328⟩,⟨Z631,(R u96 Z1638 96),(R Z2485 u128 128),Z3675⟩,⟨(R u96 Z804 96),(R u37 Z1873 37),(R u118 (R u101 Z2729 101) 118),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3926,(R u65 Z33 65),(R u65 Z33 65)⟩,Z882,(R Z1931 u54 54),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z339 7),Z4023,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),Z2201,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R u96 (R u84 Z1437 84) 96),Z2351,Z3436⟩,⟨Z691,Z1727,(R (R Z2563 u54 54) u58 58),Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,Z2011,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z421 65),Z4041,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1253 57),Z2234,(R u64 Z3161 64)⟩,⟨⟨Z547,Z4134,Z547,Z547⟩,Z1507,Z2404,Z3564⟩,⟨(R u71 Z733 71),Z1761,Z2632,Z3809⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3967,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1000 84),(R u57 Z2080 57),(R u121 Z2935 121)⟩,⟨⟨Z454,Z4059,Z454,Z454⟩,(R Z1313 u58 58),Z2262,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z597,Z4153,Z597,Z597⟩,(R u96 Z1583 96),Z2457,Z3620⟩,⟨(R u96 Z787 96),Z1842,(R u84 Z2677 84),Z3868⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4004,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1050,Z2158,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z480,Z4094,Z480,Z480⟩,(R Z1365 u28 28),(R u101 Z2313 101),Z3337⟩,⟨Z638,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R u57 Z2490 57),Z3710⟩,⟨(R u1 Z821 1),(R u37 Z1883 37),(R u101 Z2742 101),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3931 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z891 84),(R u118 (R u101 Z1937 101) 118),Z2837⟩,⟨⟨(R u71 Z364 71),Z4027,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1171 71),Z2220,(R u57 Z3111 57)⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,Z1470,Z2362,Z3446⟩,⟨(R Z701 u94 94),Z1732,(R u118 Z2580 118),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,Z2049,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z430 65),Z4045,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1270 121),Z2238,(R u64 Z3221 64)⟩,⟨⟨(R Z569 u28 28),Z4139,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1517,Z2411,Z3570⟩,⟨(R u71 Z742 71),Z1787,Z2642,Z3825⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3971,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1016 84),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,(R Z1336 u94 94),(R Z2273 u124 124),Z3317⟩,⟨⟨Z605,(R Z4158 u56 56),Z605,Z605⟩,(R u96 Z1588 96),Z2466,Z3651⟩,⟨(R u96 Z794 96),Z1853,Z2685,Z3877⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4008,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1058,Z2165,(R u57 Z3010 57)⟩,⟨⟨Z484,Z4101,Z484,Z484⟩,Z1390,Z2329,Z3352⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3716⟩,⟨(R u65 Z843 65),(R u101 Z1890 101),(R u118 Z2786 118),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z856 65),(R u101 Z1898 101),(R (R u118 Z2800 118) u126 126)⟩,⟨⟨(R u71 Z327 71),(R Z4013 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,Z2170,(R u121 Z3036 121)⟩,⟨⟨Z489,Z4106,Z489,Z489⟩,(R u84 Z1422 84),Z2341,Z3388⟩,⟨Z677,(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z901 84),(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨Z387,Z4033,Z387,Z387⟩,Z1235,(R u60 Z2226 60),(R u57 Z3123 57)⟩,⟨⟨Z535,(R Z4125 u56 56),Z535,Z535⟩,(R Z1495 u94 94),(R Z2376 u126 126),Z3486⟩,⟨(R u7 Z713 7),Z1750,Z2594,Z3786⟩⟩,⟨⟨⟨Z141,(R Z3956 u56 56),Z141,Z141⟩,(R u84 Z947 84),Z2057,(R u57 Z2928 57)⟩,⟨⟨Z444,Z4052,Z444,Z444⟩,(R u121 Z1279 121),Z2250,Z3256⟩,⟨⟨Z580,(R Z4145 u126 126),Z580,Z580⟩,Z1564,Z2420,Z3578⟩,⟨(R u71 Z751 71),Z1817,Z2647,Z3859⟩⟩,⟨⟨⟨Z267,(R Z3976 u56 56),Z267,Z267⟩,(R (R u84 Z1021 84) u88 88),Z2122,(R u121 Z2944 121)⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,Z1341,(R u37 Z2285 37),Z3324⟩,⟨⟨Z626,(R Z4167 u126 126),Z626,Z626⟩,Z1597,Z2476,Z3665⟩,⟨(R u96 Z801 96),Z1868,(R u37 Z2712 37),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z871,Z1905,(R (R u118 Z2805 118) u126 126)⟩,⟨⟨(R u71 Z332 71),Z4018,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,Z2194,(R u121 Z3040 121)⟩,⟨⟨Z496,(R Z4110 u56 56),Z496,Z496⟩,(R u96 (R u84 Z1431 84) 96),Z2347,Z3412⟩,⟨Z682,Z1723,Z2545,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3943,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z905 84),(R u101 (R u71 Z1997 71) 101),(R u118 Z2888 118)⟩,⟨⟨Z410,Z4038,Z410,Z410⟩,(R u57 Z1245 57),(R u60 Z2231 60),(R u121 Z3144 121)⟩,⟨⟨Z544,Z4131,Z544,Z544⟩,Z1499,(R Z2381 u126 126),Z3501⟩,⟨(R u7 Z722 7),Z1755,Z2616,Z3792⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3962,(R Z162 u20 20),(R Z162 u20 20)⟩,Z956,(R u57 Z2070 57),(R u121 Z2932 121)⟩,⟨⟨Z451,Z4056,Z451,Z451⟩,(R (R Z1310 u28 28) u58 58),Z2256,(R Z3260 u128 128)⟩,⟨⟨Z594,(R Z4149 u56 56),Z594,Z594⟩,(R u96 Z1580 96),Z2434,Z3593⟩,⟨Z769,Z1828,(R u60 Z2661 60),Z3863⟩⟩,⟨⟨⟨Z293,Z4000,Z293,Z293⟩,Z1027,(R Z2143 u58 58),(R u121 Z2982 121)⟩,⟨⟨Z477,Z4090,Z477,Z477⟩,(R Z1362 u28 28),(R u101 Z2307 101),Z3331⟩,⟨Z632,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z2486 u128 128),Z3706⟩,⟨Z806,(R u37 Z1876 37),(R u118 (R u101 Z2732 101) 118),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,(R u101 Z1933 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z341 7),Z4024,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),Z2217,Z3105⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,Z1447,Z2353,Z3437⟩,⟨Z696,Z1728,(R Z2565 u58 58),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z915,Z2022,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z422 65),Z4042,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1254 57),(R u60 Z2235 60),(R u64 Z3162 64)⟩,⟨⟨Z550,Z4135,Z550,Z550⟩,Z1508,Z2406,Z3566⟩,⟨(R u71 Z736 71),Z1763,Z2637,Z3821⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3968,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1004 84),Z2086,(R u121 Z2936 121)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,(R (R Z1314 u28 28) u58 58),Z2264,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z598,(R Z4154 u56 56),Z598,Z598⟩,(R u96 Z1584 96),Z2462,Z3632⟩,⟨Z788,Z1843,Z2679,Z3874⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4005,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1051,Z2159,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z481,(R Z4096 u56 56),Z481,Z481⟩,(R Z1366 u28 28),(R u101 Z2316 101),Z3338⟩,⟨Z644,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R u57 Z2493 57),Z3712⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),(R u101 Z2746 101),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3932 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z892 84),(R u101 Z1938 101),Z2839⟩,⟨⟨(R u71 Z365 71),Z4028,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),Z2221,(R u57 Z3112 57)⟩,⟨⟨Z526,Z4120,Z526,Z526⟩,Z1471,Z2366,Z3456⟩,⟨(R Z702 u94 94),Z1734,Z2583,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z938 u20 20),Z2051,(R u57 Z2924 57)⟩,⟨⟨Z436,(R Z4046 u56 56),Z436,Z436⟩,(R u121 Z1271 121),(R u60 Z2239 60),Z3231⟩,⟨⟨(R Z570 u28 28),Z4140,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1518,Z2412,Z3572⟩,⟨(R u71 Z745 71),Z1788,Z2643,Z3830⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3972,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u84 Z1017 84) u88 88),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨Z460,Z4079,Z460,Z460⟩,(R Z1337 u94 94),(R Z2274 u124 124),Z3319⟩,⟨⟨Z609,(R Z4160 u126 126),Z609,Z609⟩,(R u96 Z1589 96),Z2468,Z3652⟩,⟨(R u96 Z796 96),Z1858,(R u84 Z2686 84),Z3879⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4009,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,Z2166,(R u57 Z3012 57)⟩,⟨⟨Z485,Z4102,Z485,Z485⟩,Z1391,Z2330,Z3382⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3721⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),(R u118 Z2791 118),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,(R u101 Z1899 101),(R (R u118 Z2801 118) u126 126)⟩,⟨⟨(R u71 Z328 71),(R Z4015 u126 126),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1082,Z2185,(R u121 Z3037 121)⟩,⟨⟨Z490,Z4107,Z490,Z490⟩,(R u96 (R u84 Z1425 84) 96),Z2342,Z3390⟩,⟨Z678,(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121),Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z902 84),(R u37 (R u7 Z1973 7) 37),Z2855⟩,⟨⟨(R u1 Z389 1),Z4034,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1239 57),Z2227,(R u57 Z3124 57)⟩,⟨⟨Z538,(R Z4128 u126 126),Z538,Z538⟩,(R Z1496 u94 94),(R Z2378 u126 126),Z3488⟩,⟨(R u7 Z714 7),Z1752,Z2601,Z3787⟩⟩,⟨⟨⟨Z152,(R Z3958 u126 126),Z152,Z152⟩,(R u84 Z948 84),Z2059,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z446,Z4053,Z446,Z446⟩,(R u121 Z1280 121),Z2251,Z3257⟩,⟨⟨Z583,Z4146,Z583,Z583⟩,Z1565,Z2424,Z3579⟩,⟨Z754,Z1818,(R u60 Z2649 60),Z3860⟩⟩,⟨⟨⟨Z287,(R Z3978 u126 126),Z287,Z287⟩,(R (R u84 Z1022 84) u88 88),(R Z2138 u58 58),(R u121 Z2945 121)⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,Z1353,(R u37 Z2294 37),Z3325⟩,⟨Z628,Z1598,(R Z2482 u128 128),Z3666⟩,⟨Z802,Z1869,(R u37 Z2714 37),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,(R u37 Z1907 37),Z2806⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4021,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1141 7),Z2195,(R u121 Z3041 121)⟩,⟨⟨Z497,(R Z4112 u126 126),Z497,Z497⟩,(R u96 Z1432 96),Z2348,Z3432⟩,⟨Z683,Z1724,Z2551,Z3755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z906 84),(R u101 (R u71 Z1999 71) 101),(R u118 Z2897 118)⟩,⟨⟨(R u65 Z415 65),Z4039,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),Z2232,(R u121 Z3149 121)⟩,⟨⟨Z545,Z4132,Z545,Z545⟩,Z1505,Z2382,Z3505⟩,⟨(R u7 Z723 7),Z1758,Z2618,Z3801⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3963,(R Z164 u20 20),(R Z164 u20 20)⟩,Z969,(R u57 Z2074 57),(R u121 Z2933 121)⟩,⟨⟨Z452,Z4057,Z452,Z452⟩,(R (R Z1311 u28 28) u58 58),Z2258,(R Z3261 u128 128)⟩,⟨⟨Z595,(R Z4151 u126 126),Z595,Z595⟩,(R u96 Z1581 96),Z2435,Z3596⟩,⟨Z771,Z1834,Z2674,Z3864⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4001,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1028,Z2145,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z478,Z4091,Z478,Z478⟩,(R Z1363 u28 28),(R u101 Z2310 101),Z3333⟩,⟨Z635,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R Z2487 u128 128),Z3707⟩,⟨Z811,(R u37 Z1879 37),(R u118 (R u101 Z2734 101) 118),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,(R u118 (R u101 Z1934 101) 118),Z2833⟩,⟨⟨(R u71 Z361 71),Z4025,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),Z2218,(R u57 Z3106 57)⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,Z1468,Z2356,Z3439⟩,⟨(R Z699 u94 94),Z1729,(R (R Z2566 u54 54) u58 58),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z2029,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z424 65),Z4043,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1265 121),Z2236,(R (R Z3183 u54 54) u58 58)⟩,⟨⟨Z557,(R Z4136 u56 56),Z557,Z557⟩,Z1509,Z2408,Z3568⟩,⟨(R u71 Z739 71),Z1765,Z2639,Z3823⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3969,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1005 84),(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨Z456,(R Z4061 u56 56),Z456,Z456⟩,Z1317,Z2267,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z599,(R Z4156 u126 126),Z599,Z599⟩,(R u96 Z1585 96),Z2463,Z3633⟩,⟨(R u96 Z790 96),Z1844,(R u84 Z2680 84),Z3875⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4006,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1053,Z2161,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z482,(R Z4099 u126 126),Z482,Z482⟩,Z1388,(R u101 Z2317 101),Z3339⟩,⟨(R Z646 u69 69),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R u57 Z2497 57),Z3713⟩,⟨Z833,(R u37 (R Z1888 u5 5) 37),(R u118 Z2780 118),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3935 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z894 84),(R u118 (R u101 Z1939 101) 118),Z2841⟩,⟨⟨(R u71 Z367 71),Z4029,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),Z2222,(R u57 Z3116 57)⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,Z1472,Z2368,Z3458⟩,⟨(R Z703 u94 94),Z1735,(R u118 Z2585 118),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z940 u20 20),Z2054,(R u57 Z2925 57)⟩,⟨⟨Z440,(R Z4048 u126 126),Z440,Z440⟩,(R u121 Z1274 121),(R u60 Z2240 60),Z3237⟩,⟨⟨(R Z571 u28 28),Z4141,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1519,Z2414,Z3574⟩,⟨(R u71 Z746 71),Z1799,Z2644,Z3833⟩⟩,⟨⟨⟨Z189,Z3973,Z189,Z189⟩,(R (R u84 Z1018 84) u88 88),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z462,Z4080,Z462,Z462⟩,Z1338,(R Z2275 u124 124),Z3321⟩,⟨⟨Z611,Z4161,Z611,Z611⟩,Z1590,Z2470,Z3653⟩,⟨(R u96 Z798 96),Z1865,(R u84 Z2689 84),Z3880⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4010,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),Z2167,(R u57 Z3013 57)⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,Z1392,Z2335,Z3384⟩,⟨Z659,(R u37 (R u1 Z1677 1) 37),(R u121 Z2519 121),Z3722⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u118 Z2792 118),Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
