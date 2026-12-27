import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266795671606) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 5436416017) (lf 1941613)) (node (lf 2214731785) (lf 7449468971) (lf 48934106505241) (lf 2023651)) (node (lf 963870386419851410) (lf 101717107875993) (lf 139103053717709) (lf 572024230805094462)) (node (lf 53328528793629) (lf 125907571875973) (lf 130307766132963) (lf 3244363))) (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 14698586323) (lf 110016824868412175078228012)) (node (lf 3025491222364862709779) (lf 3288719405) (lf 123709622509721) (lf 974903)) (node (lf 101715631349909) (lf 2072733) (lf 12913288357932669026334) (lf 3162371)) (node (lf 15100813465) (lf 1646665) (lf 4353900032388126785574) (lf 3342691))) (node (node (lf 40134926082057) (lf 8560118009301034123400) (lf 121510330785941) (lf 140203773485287)) (node (lf 46731190509573) (lf 3691405331) (lf 14832853203) (lf 8389615707)) (node (lf 120407194820755) (lf 12819292319) (lf 436900846807679008) (lf 3244303)) (node (lf 1351717) (lf 8560262142083443769480) (lf 7047274537) (lf 123155503644696))) (node (node (lf 24740957888517) (lf 1053944579064422562) (lf 4353854988144777674774) (lf 974947)) (node (lf 47832446984211) (lf 531454995955236886) (lf 68725987057741) (lf 2072701)) (node (lf 6375612447) (lf 1153025970560958624) (lf 7181492323) (lf 3309867)) (node (lf 774711505958748292) (lf 3984911095072614285324) (lf 128108608430249) (lf 102266124582956)))) (node (node (node (node (lf 1204357) (lf 109963645616186) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 123709085556881) (lf 59930565189677)) (node (lf 5436088337) (lf 11879702695) (lf 53332287332377) (lf 2056403)) (node (lf 18143619768329) (lf 549473243359494186) (lf 8265136760400524181660) (lf 141304358756543)) (node (lf 53328528777233) (lf 954875284611965060) (lf 130307766132901) (lf 3178833))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 14698569875) (lf 139104127590573)) (node (lf 10403111059) (lf 3288702993) (lf 119311307448473) (lf 7986798679)) (node (lf 7969822190145161576596) (lf 34638576148527) (lf 140202833862871) (lf 3252619)) (node (lf 6644080675) (lf 44535120437257) (lf 9076870068535266394278) (lf 3285391))) (node (node (lf 84122371432581) (lf 32438613270563) (lf 9003002018649834406084) (lf 139654017663150)) (node (lf 86321931657349) (lf 12282388643) (lf 16846119067) (lf 8523833403)) (node (lf 1286173) (lf 140200551866551) (lf 141302345474257) (lf 3211543)) (node (lf 24741763391493) (lf 1794253) (lf 860261) (lf 109961632350236))) (node (node (lf 918820095555379332) (lf 486415151055323172) (lf 9076770979996205891734) (lf 1007699)) (node (lf 87421443301523) (lf 105015642841239) (lf 51132995575837) (lf 8389492828)) (node (lf 6375596055) (lf 55531042054213) (lf 15772459235) (lf 3350935)) (node (lf 1368103) (lf 14832738501) (lf 1925227) (lf 125355869110316)))) (node (node (node (node (lf 1089541) (lf 139650460008506) (lf 1089541) (lf 1089541)) (lf 819750800968704162) (lf 123159329734800) (lf 7315693613)) (node (lf 10805715081) (lf 12819226795) (lf 6510288969) (lf 1728691)) (node (lf 396334361072549896) (lf 12819325107) (lf 69825498701915) (lf 9445881521099733975230)) (node (lf 10805829785) (lf 56630687899719) (lf 9003056068993060733092) (lf 3277149))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 97318121808009) (lf 51132995510293) (lf 1957999)) (node (lf 7748434236364146507923) (lf 11879702697) (lf 1794139) (lf 17114783959)) (node (lf 1269787) (lf 69823216705567) (lf 140202699579551) (lf 3350935)) (node (lf 11208532131) (lf 3837319128084159971336) (lf 9076870067985174806694) (lf 3187075))) (node (node (lf 110512261111941) (lf 96218878664867) (lf 9003002017000365523092) (lf 7449747505)) (node (lf 702645114753925252) (lf 837769598262853778) (lf 68725987057755) (lf 16980599019)) (node (lf 18143888187405) (lf 1564857) (lf 9445746397716005191840) (lf 3178785)) (node (lf 10773348923200854310916) (lf 1679437) (lf 7047258153) (lf 138548935098396))) (node (node (lf 385055) (lf 11611185293) (lf 53332287348821) (lf 679987)) (node (lf 118208171548823) (lf 7010591510958326464662) (lf 123709890978005) (lf 17249050869)) (node (lf 12819112095) (lf 55531042021381) (lf 15772442787) (lf 3293509)) (node (lf 56628003282983) (lf 14832738445) (lf 7449960491) (lf 1638472)))) (node (node (node (node (lf 2483200005) (lf 138551887888456) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 5704933395) (lf 68726792429645)) (node (lf 14027071633) (lf 16040583343) (lf 123709622509781) (lf 16443547861)) (node (lf 119307280507029) (lf 1532061) (lf 69825498701855) (lf 17249067261)) (node (lf 10805813401) (lf 127008023060679) (lf 61029808365639) (lf 3277151))) (node (node (lf 40134925950981) (lf 128104984289417) (lf 414377900465750036) (lf 7449927727)) (node (lf 46731190509587) (lf 797232803100295312) (lf 6376087635) (lf 16577650871)) (node (lf 10404224882845128286226) (lf 11732696719070832476190) (lf 1843297) (lf 3326217)) (node (lf 12013854883) (lf 128107668971721) (lf 57731273498697) (lf 100065759117336))) (node (node (lf 110512261243017) (lf 837765199746654370) (lf 52232641372183) (lf 495455339618631728)) (node (lf 47830433718291) (lf 34638307581975) (lf 68725718605853) (lf 17114816731)) (node (lf 14832345237) (lf 17248542897) (lf 1859683) (lf 3211559)) (node (lf 95119098552453) (lf 6241755205) (lf 7047028777) (lf 109962437656616))) (node (node (lf 1433759) (lf 3288719399) (lf 53332287348809) (lf 2007267)) (node (lf 118209782210711) (lf 9076653869361651826838) (lf 123709890928845) (lf 2089087)) (node (lf 14966579351) (lf 117111747322053) (lf 486445941139456068) (lf 3293511)) (node (lf 10846928735012546469922) (lf 5436448841) (lf 15906726115) (lf 1867876))))) (node (node (node (node (node (lf 286725) (lf 109963377180726) (lf 286725) (lf 286725)) (lf 127004935774371) (lf 6510223377) (lf 7315742821)) (node (lf 3288473609) (lf 4228243495) (lf 5973401625) (lf 2023635)) (node (lf 1253401) (lf 12416524441) (lf 121510330736797) (lf 572024230804963390)) (node (lf 53328528793625) (lf 125908377247941) (lf 130307497681093) (lf 3260747))) (node (node (node (lf 11074084997) (lf 139652204838996) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 14295916691) (lf 139104127639781)) (node (lf 10134659219) (lf 3288719401) (lf 119311441666201) (lf 8523800679)) (node (lf 119309428007061) (lf 16979959965) (lf 12913288357382577635358) (lf 3187075)) (node (lf 15100813457) (lf 44535120453701) (lf 4353927054535982366758) (lf 3178861))) (node (node (lf 9740061028098951421956) (lf 8560118009301034107016) (lf 121510599237829) (lf 140203773452463)) (node (lf 86321931657363) (lf 3959840803) (lf 14967070931) (lf 8389615675)) (node (lf 837756402579759250) (lf 17114325175) (lf 436899747296051232) (lf 3260687)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 7047274569) (lf 138548666662936))) (node (node (lf 42334217805837) (lf 1417261) (lf 9076798002144061571270) (lf 974931)) (node (lf 47832447049751) (lf 531458844581478422) (lf 53332555702301) (lf 68727664902236)) (node (lf 2080595991) (lf 1613893) (lf 6913024035) (lf 3211569)) (node (lf 1026915284316102818) (lf 14027432133) (lf 128108474212521) (lf 109962706092076)))) (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 123709085524113) (lf 68726792478765)) (node (lf 5436219409) (lf 12819243183) (lf 5973385289) (lf 2056371)) (node (lf 18143619751945) (lf 549473243359494170) (lf 9298167940976811278492) (lf 140203773386943)) (node (lf 53328528744465) (lf 1026932878649892996) (lf 9003074085041039229124) (lf 3211601))) (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 981902380739747986) (lf 130307497500845)) (node (lf 12013723795) (lf 3288670225) (lf 123709622395033) (lf 7986798647)) (node (lf 7969822186296669536392) (lf 34638576148511) (lf 140202833862815) (lf 3285391)) (node (lf 2886000675) (lf 3837319128084159971396) (lf 8781695141208057757862) (lf 3309935))) (node (node (lf 92918464454789) (lf 58827831877675) (lf 8117540287063797563540) (lf 139654017630382)) (node (lf 117108525703317) (lf 12282388627) (lf 9224371956933029675162) (lf 8255266875)) (node (lf 18143888236565) (lf 140200551866527) (lf 141302345441489) (lf 3277079)) (node (lf 55528357437477) (lf 1925325) (lf 7047258185) (lf 116558702215196))) (node (node (lf 918828892453707908) (lf 3984712917445207425036) (lf 9076798002144061472918) (lf 1007667)) (node (lf 100615582834835) (lf 100617327796375) (lf 68725718556701) (lf 17249050875)) (node (lf 6375858207) (lf 46734143692805) (lf 15369789603) (lf 3178821)) (node (lf 30239321546787) (lf 15906480325) (lf 7449976939) (lf 139649520484396)))) (node (node (node (node (lf 1409359877) (lf 116561655005256) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487970) (lf 1728595) (lf 8389501005)) (node (lf 11879456905) (lf 16040452267) (lf 53332287234073) (lf 9224480056518695862450)) (node (lf 396334361072533512) (lf 12819325099) (lf 53332690034719) (lf 9445881521099197104318)) (node (lf 123705863954585) (lf 179226167279687) (lf 9003074083391570215076) (lf 3162463))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 414379549934633028) (lf 7449960551)) (node (lf 1220629) (lf 11879686313) (lf 6376104027) (lf 17114783927)) (node (lf 32437673631771) (lf 69823216672815) (lf 1008928926708973726) (lf 3178761)) (node (lf 11476967587) (lf 3837319128084159954952) (lf 1908841) (lf 3219847))) (node (node (lf 92919001391241) (lf 129204227498147) (lf 9003002018649834291348) (lf 7315529777)) (node (lf 954848892909928580) (lf 1499191) (lf 53332555816989) (lf 16980599003)) (node (lf 51129505521685) (lf 1564849) (lf 9445746397716005126304) (lf 3178789)) (node (lf 95119098552483) (lf 5436448837) (lf 57731139051561) (lf 139648446742556))) (node (node (lf 148437157003280) (lf 8707655931444491223180) (lf 48934106603593) (lf 549504032302579762)) (node (lf 118209782161559) (lf 9076653869361651925158) (lf 139103322218715) (lf 17249050861)) (node (lf 10671579287) (lf 11953868503918762827780) (lf 1876069) (lf 3342661)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 7181459499) (lf 1736788)))) (node (node (node (node (lf 4630683653) (lf 139651399532616) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 6107619411) (lf 68726792429613)) (node (lf 14027202705) (lf 8781505959783715651750) (lf 119311441764553) (lf 1040503)) (node (lf 88520954929289) (lf 2072763) (lf 69825364451415) (lf 17249067233)) (node (lf 15100813469) (lf 14362935495) (lf 61029808136231) (lf 3318163))) (node (node (lf 22541666230281) (lf 6789194545579406164104) (lf 414379549934518292) (lf 8523735087)) (node (lf 15944596496389) (lf 1466419) (lf 6376087579) (lf 2056315)) (node (lf 10404368998033204142098) (lf 12819325111) (lf 53332690051105) (lf 3178765)) (node (lf 15235080355) (lf 7969930299079227113608) (lf 57731273498665) (lf 109961363914776))) (node (node (lf 900803498022609028) (lf 1053937981860438178) (lf 4353854988144777773126) (lf 60480119504944)) (node (lf 30238650343447) (lf 279253416822489110) (lf 53332555767885) (lf 17114816699)) (node (lf 1302559) (lf 1515681) (lf 6913040483) (lf 3227943)) (node (lf 125905692598437) (lf 7315497029) (lf 7047028777) (lf 116559507521576))) (node (node (lf 11678236816) (lf 4228259887) (lf 6510288983) (lf 2007251)) (node (lf 819742003801809042) (lf 9076653868811560468630) (lf 139103322218709) (lf 69827243663423)) (node (lf 8191210140627843104918) (lf 125907840344261) (lf 486445941139456036) (lf 3342663)) (node (lf 10847144907794660253730) (lf 6510223437) (lf 16846282987) (lf 1884262))))) (node (node (node (node (node (lf 286739) (lf 116560447045686) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 12396644407632368042000) (lf 8389501035)) (node (lf 5435957257) (lf 7449468967) (lf 53332287332425) (lf 2023603)) (node (lf 18143619768341) (lf 101717040758936) (lf 139103053717661) (lf 572024230268092478)) (node (lf 18143888220177) (lf 125907840311429) (lf 134706081112293) (lf 3293515))) (node (node (node (lf 13221568645) (lf 125358687682646) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 14698602707) (lf 130307900350637)) (node (lf 10403094675) (lf 26941055115281) (lf 123709622493385) (lf 8523800663)) (node (lf 6789122479188201341064) (lf 138550948757660) (lf 123710025195735) (lf 3195139)) (node (lf 1335331) (lf 40136939708425) (lf 128108608413863) (lf 3195245))) (node (node (lf 9740205143287027277828) (lf 1400875) (lf 119311307415701) (lf 139654017663206)) (node (lf 117108257235091) (lf 3959840787) (lf 16846151899) (lf 8523833451)) (node (lf 981871590655615122) (lf 17114325167) (lf 123710025212121) (lf 3293455)) (node (lf 55528088969251) (lf 745549) (lf 7047274537) (lf 139648178307096))) (node (node (lf 9887797112474236461060) (lf 59926672416805) (lf 8191327264458147414166) (lf 974899)) (node (lf 10256777031044749778962) (lf 4353710854812276670486) (lf 68725987057693) (lf 8389607532)) (node (lf 6375596059) (lf 46734412161093) (lf 13060772241828668530722) (lf 3326257)) (node (lf 1026915284114751620) (lf 14832771277) (lf 128108541542600) (lf 116559775957036)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 123159329734856) (lf 8389501029)) (node (lf 2951695242168969035784) (lf 16040468655) (lf 48933972287513) (lf 1859795)) (node (lf 396334361072549908) (lf 549471593488007194) (lf 1826911) (lf 9445881521099734106334)) (node (lf 10625473221738958618640) (lf 1026937276964839556) (lf 9003074085041039229092) (lf 3244369))) (node (node (node (lf 11074183301) (lf 139653010145376) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 1744981) (lf 1067481769849749676)) (node (lf 14161207443) (lf 11215841098488869093392) (lf 1008925627905638600) (lf 7986667575)) (node (lf 7969822190145161576584) (lf 69823216705591) (lf 140202699612375) (lf 3293443)) (node (lf 6644129827) (lf 3246987285079943315464) (lf 9076843046387410583718) (lf 3342703))) (node (node (lf 92919001325701) (lf 10994736874783114616866) (lf 9003002018649834406036) (lf 7449976913)) (node (lf 117108257235077) (lf 12550824099) (lf 1810525) (lf 8255135803)) (node (lf 51129505521691) (lf 140200551833775) (lf 9445746397716005191888) (lf 3195163)) (node (lf 55528088969221) (lf 1925339) (lf 7047258153) (lf 117658213859356))) (node (node (lf 253969) (lf 486413501586505740) (lf 9076798001593970114710) (lf 811091)) (node (lf 118207768879251) (lf 105015642742935) (lf 68725718491165) (lf 16980599021)) (node (lf 3468267126628559306774) (lf 55530236715013) (lf 15772475619) (lf 3195205)) (node (lf 56627600613411) (lf 13758931085) (lf 7449960547) (lf 1490998)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 1035927981531652258) (lf 5839167571) (lf 8389500973)) (node (lf 14026940553) (lf 12819226791) (lf 6510288921) (lf 16980549861)) (node (lf 88520954929301) (lf 9224227823600260169882) (lf 69825498701911) (lf 9445881518900173848766)) (node (lf 15100813471) (lf 179227241021511) (lf 9003074085041038983332) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 139653412798566) (lf 22541666164741) (lf 22541666164741)) (lf 128105521160357) (lf 414379549934632980) (lf 8523735147)) (node (lf 15944596496403) (lf 11879686289) (lf 6241869907) (lf 16577781975)) (node (lf 32437539397651) (lf 69823216672799) (lf 1144037465621479582) (lf 3211529)) (node (lf 12013838499) (lf 128107668906183) (lf 7047274597) (lf 85772107743256))) (node (node (lf 110511187435657) (lf 129205167038635) (lf 1761367) (lf 60480388137040)) (node (lf 1237015) (lf 34638307680279) (lf 68725718605909) (lf 16980598971)) (node (lf 51129505521677) (lf 1564833) (lf 9445746397715736690848) (lf 3227941)) (node (lf 125905424130211) (lf 6241787981) (lf 860233) (lf 1376296))) (node (node (lf 1302673) (lf 1433647) (lf 5973401685) (lf 2023669)) (node (lf 100615985488019) (lf 9076653869361651925142) (lf 139103053766869) (lf 17249050845)) (node (lf 12819095707) (lf 11953940561512800755716) (lf 55531981545509) (lf 3211591)) (node (lf 56628540137507) (lf 1712209) (lf 4501501009324950700074) (lf 1753174)))) (node (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 5839151123) (lf 59930162339885)) (node (lf 7674638256168252833928) (lf 1450033) (lf 119311441764505) (lf 974951)) (node (lf 119307817394327) (lf 1417373) (lf 69825364418591) (lf 17249050849)) (node (lf 10805780625) (lf 15436677319) (lf 4353927054535982596166) (lf 3342687))) (node (node (lf 40133852274697) (lf 8560118009301034123428) (lf 121510599237843) (lf 69826438324271)) (node (lf 46731190542357) (lf 3959873587) (lf 4501428942933745877018) (lf 8523849851)) (node (lf 87421711769747) (lf 17114325179) (lf 436900847076180048) (lf 3162383)) (node (lf 12013887651) (lf 8560226109437932765320) (lf 860263) (lf 116558433779736))) (node (node (lf 900812294115631236) (lf 1053944579064430763) (lf 4353854988144777773078) (lf 59380607877168)) (node (lf 47830836387863) (lf 531458844581576742) (lf 68725987057749) (lf 16846250171)) (node (lf 2214846487) (lf 1450145) (lf 7181475939) (lf 3309863)) (node (lf 125905424130181) (lf 5167947789) (lf 128108608659657) (lf 138549740404776))) (node (node (lf 1187857) (lf 7449485359) (lf 53332287348761) (lf 2007219)) (node (lf 963857191877664914) (lf 12416639145) (lf 123709890928797) (lf 69826438225983)) (node (lf 1318945) (lf 125908377215173) (lf 468429893160960036) (lf 3162443)) (node (lf 10847144912193109418018) (lf 6510223433) (lf 16040943787) (lf 2064508))))) (node (node (node (node (node (lf 141839281831940) (lf 138550679928886) (lf 141839281831940) (lf 141839281831940)) (lf 127005338443943) (lf 123709085556937) (lf 7315742765)) (node (lf 3288604689) (lf 7449600047) (lf 6510288981) (lf 2056419)) (node (lf 13745439023113) (lf 1531963) (lf 9298167940976811344076) (lf 572022031244836926)) (node (lf 53328528777241) (lf 125908377182341) (lf 130307766132933) (lf 3342667))) (node (node (node (lf 10000375941) (lf 126458199326806) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 14430134419) (lf 139104127590605)) (node (lf 12013707411) (lf 3288703017) (lf 123709622493337) (lf 8523800631)) (node (lf 7969714099905612644488) (lf 1564735) (lf 140202833862875) (lf 3227907)) (node (lf 2617548835) (lf 44535120453641) (lf 9076870068535266394310) (lf 3211631))) (node (node (lf 9740205152083120300036) (lf 32438747504683) (lf 121510330671253) (lf 131407344877742)) (node (lf 117108525670547) (lf 12550856883) (lf 14698569883) (lf 8523833435)) (node (lf 981886983818403986) (lf 17114325151) (lf 123709890961617) (lf 3326223)) (node (lf 55528357404707) (lf 181426532859980) (lf 57731273269289) (lf 1277980))) (node (node (lf 86321394720901) (lf 216197523944275980) (lf 9076798002144061571222) (lf 1007715)) (node (lf 10256777044239291965458) (lf 105015642841255) (lf 68725718556749) (lf 8389607516)) (node (lf 4228112407) (lf 55530505183301) (lf 15504023779) (lf 3277119)) (node (lf 1026915284316102788) (lf 15906513101) (lf 128108541313192) (lf 117659287601196)))) (node (node (node (node (lf 10872832132) (lf 125356808634426) (lf 10872832132) (lf 10872832132)) (lf 127005875364007) (lf 114912656949392) (lf 7315693645)) (node (lf 9731940489) (lf 11745452199) (lf 5973385241) (lf 1859763)) (node (lf 396330512580509704) (lf 4501284809600976371738) (lf 53332690034775) (lf 9445881521099734106302)) (node (lf 10625756950164884652048) (lf 1630279) (lf 8707908163813707907236) (lf 3342673))) (node (node (node (lf 13221666949) (lf 126459138850916) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 46734814781461) (lf 1135037413930401964)) (node (lf 12013756563) (lf 11879702701) (lf 1008925627905540248) (lf 17114783975)) (node (lf 7969822190145161560200) (lf 69823216705583) (lf 140202699612319) (lf 3326211)) (node (lf 3615787041520735256611) (lf 3837319124235667931144) (lf 9076870068535266164902) (lf 3252619))) (node (node (lf 110511187370117) (lf 10994736881380318601250) (lf 9002984002601856041108) (lf 7449976881)) (node (lf 117108525670533) (lf 12550824083) (lf 53332555817045) (lf 17114833147)) (node (lf 15944730714125) (lf 140200551833759) (lf 8302034753247350751392) (lf 3277083)) (node (lf 55528357404677) (lf 15705260236) (lf 7047258185) (lf 125354795368476))) (node (node (lf 385041) (lf 486415151055273996) (lf 1777753) (lf 811059)) (node (lf 100615985504407) (lf 135801968320663) (lf 105181121517887267174711324) (lf 16980599005)) (node (lf 10805829783) (lf 55531042086981) (lf 15504007331) (lf 3227973)) (node (lf 30239724216359) (lf 15906611405) (lf 8255299691) (lf 1523770)))) (node (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 6107603027) (lf 7315497005)) (node (lf 11879587985) (lf 16040452263) (lf 5973286937) (lf 16980549845)) (node (lf 84122774184073) (lf 1532077) (lf 53332690001951) (lf 9408965512754617893054)) (node (lf 88521223381137) (lf 179227241136199) (lf 1892455) (lf 3244383))) (node (node (node (lf 40133852209157) (lf 139654889193596) (lf 40133852209157) (lf 40133852209157)) (lf 128104447385737) (lf 396363501956268052) (lf 8523735143)) (node (lf 46730922074131) (lf 11879653521) (lf 6241869851) (lf 16577781943)) (node (lf 50031738724379) (lf 11732412989545260630046) (lf 1144036915530088606) (lf 3227913)) (node (lf 11476983971) (lf 114912455598217) (lf 7047274597) (lf 1245208))) (node (node (lf 110512261177481) (lf 102816082649251) (lf 47834326425623) (lf 60480388137008)) (node (lf 30238247673875) (lf 30239992635415) (lf 51133398294557) (lf 17114816747)) (node (lf 414348759850500116) (lf 2105535) (lf 9445746396616225063072) (lf 3326245)) (node (lf 125905692565667) (lf 7315529805) (lf 860201) (lf 100066832859176))) (node (node (lf 1433745) (lf 3288719403) (lf 48934106603545) (lf 2056437)) (node (lf 118209782145171) (lf 9076626847213796245654) (lf 121510733455517) (lf 9445872513900345131228)) (node (lf 12819095703) (lf 11953940565911115702276) (lf 59930162274341) (lf 3227975)) (node (lf 56628540203047) (lf 53331750395977) (lf 16040960235) (lf 1835104)))) (node (node (node (node (lf 2508919334607006007301) (lf 125358553464916) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 468396903785332744) (lf 14430150867) (lf 68726792233005)) (node (lf 1812111379) (lf 26941189365801) (lf 123709622509769) (lf 974935)) (node (lf 119307280507017) (lf 2072749) (lf 12913153249393756520478) (lf 141304291885280)) (node (lf 123705863905425) (lf 15436792007) (lf 4353927054535982596134) (lf 3195235))) (node (node (lf 40134926016521) (lf 8560118005452542083208) (lf 119311307530437) (lf 13503584176538450182190)) (node (lf 46730922074117) (lf 3691405347) (lf 14967087323) (lf 8389615723)) (node (lf 102815008776339) (lf 12819292335) (lf 436900847076180000) (lf 3211535)) (node (lf 8338730055520019054755) (lf 8560262138234951729288) (lf 7047274569) (lf 117657945423896))) (node (node (lf 24740957921293) (lf 1053944578930204834) (lf 4353827965996922093590) (lf 1007735)) (node (lf 47832447000599) (lf 531458844581576726) (lf 53332555767837) (lf 16846119099)) (node (lf 4228128799) (lf 2105521) (lf 6778806307) (lf 3326247)) (node (lf 125905692565637) (lf 7315628109) (lf 128108608659625) (lf 1409068))) (node (node (lf 2214731789) (lf 3154468903) (lf 5973401673) (lf 2056439)) (node (lf 963870386419859607) (lf 12416639129) (lf 139103322218701) (lf 572024230805094494)) (node (lf 18144022470681) (lf 117111478853765) (lf 486445941139210276) (lf 3195211)) (node (lf 96218610196643) (lf 53331750363153) (lf 9224444023324234498218) (lf 2080894))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc23bcc79b0ef11d6e3d7875a8eab1ebc3aa47778f5e1dda2b2c7b30ac91dfe3d9877e8e4b1ecc392476d8f661e923a2c7b30ed91cf63d8873c8e831ec43c945658f3e15921e3c785078d01ce3a280728e7b1cf4039472d8e8201ca003c72d000d1cbe397800692670d94499489f8602227a481c4851205264623a891492a711dc4c848438d56210a49cc4211271013e254804e918716dc46148b7857a22da441c2fd1105234e34c88d283cf1a5c0f342938526254a4cec3f50cb5266e31b89998ab6167a4cbc92f0dcd2656275895693271ad41cc85a69323105449ac0df08b91d9e1cc89348e871d0c03943378ece0cda4c7c0df05c1263634086750b251c963928006931718dc380498983e6087a4c3c50d0e2d1c7e26e86e2851714e438f4097812e0a2a4c2c4dd0dcd260e2b581be930319bc2bd497f81ee0bd24bec4eb112525ee06a81e905c11e8600385650e5e1da43d0425384a606fa4bcc4dd112525de326854281f31ae407c82f492cb259438882050d160bca4bac0f308c925ce02c812e8f53133444941bb8d7a1b8a0dcc1bb03721a4a3a8c51d0a362182217c42f086511ae2358072831b01cc0c6846b8e7a1ec43a8446588ca1a0c235433986721d9e3b380728e871ea43a147c1890e123c3e04971882a11d4219496f8c1a1ba2217c66d085e15f24b6c0ed08cd227e17a82f301de227a4b5c20505e525a601680d28983130425f846290bb18c442e496786820cfc03d487f856e21fa4b2c6b30e261c4434585fb05e60824323434f869a0d3c03d496381e604b24b0c4cd12b11c56029809c8e271c5433f87128b2b1b9c33484328b1f165433c858e92bf198c21a495d882a117a4adc3fd0cb9236602888d892b3185437449578d7a1b9a4aac0d50a1a119a4a9c5fd04b5254634a81dd0b19253e02b8240929b106c287845a8e431ec439080068edf1ebc3b749438c1a250a4a5c17d0a85252606f810e928f0164120494586c610ca39bc7af0e6d250e26e86e8910b0bf4442406987e201a24a0c6c3127f139437347878f0e0f1a49ec683089124ee20f849b089924e627a84ca852b0ffc1d8417185ee0bd414a817088a71a44227444b889619ec22949378cfe0bca49ac059077d24ce2df836b126616842ce81f50c66211a499c5610ac6211a498c4dd086924be3348434925b036c06b872892570da4487492987fa0eca493c0df0d5a0b7a492c3910b41248e15a82af00f524860c385428e7f1cfc039491f872224762ad859c82471a2433b84490246114248dc20905e5242e2db890a9233137c21a49178cda15ea48ac4150869240e05e890292270ff42a1491181ee0bda3c0c781078d243e2ad8578921b03cc23445cb86d2172c2bf490b8ab618442bd49098afa19b421b4907890a0da421d490581e60bd2481c18711fd24061b1843a891b123447fc041022523f62ef858c91f71b3c3ff48f9823608ea47bc20105e523d61c185928f070724111472b878e1cac3c148f383de0ca416e48f18d1219dc1bc849b089123be14781b704c123b60208497021d23ae1c0859091d3199c2bd48cb8ace177c46548e791a2077411f858d0b220fac012838891cb03cc17b48e38d5607cc16e48e18bbe08f246fc6a50d7a22aa46ac57b0cce1b923bec5bb03e6087239dc1f30b8e087a032c3fb08060f1c032877d0f621cea0f3c4f511a9078e0f1800b03cd23760ce82b706060d823b3c7430f521d9a46dc60d0dc923660ee823e91af0e0c22448d588421142469c56706fa17742c848d18d3207741c38590919f03bc03d48cd88421122465c1d50b1923262b4858a918f0334227404f809e0dfc1df47238e461df41e348c58c6e145432f48c38ab615ea460c4030cb922fe1cf85e1073522f635e86e48e0f105422e4705875e02141d5465f8e0e197c38248bb8d920c2245cc6650cd61c0a45bc6a7065a0b7a45ac295048122ce1be858a916318dc32a48af873211b23bfc77f078d22b635982f49157145438148a98952032c09348a7868a0d1c03d48a5848206c412148a389ba150a450c33b05e9227e102807a913b075411f489b87d60fa437b4899841208fa44bc3990d6a11a244ac6bd0c361b92449c6c30dcd224634c837d0b21223e10082c905ed2236100823a91170d0c359870e910b0814442833f11131a1417c488784020b24178428b851605c60b8807a910b0cfc178488385620814120488189ca186c374487f856201ea43ec6110cb921ee12182410362079243cc55b0b6e15f243bc421089921d634c868d0ad621ac22748738d62119a438c3990b591d363d9874c90df12a4062812a90db137c243843a90d703140074869882a11d421b48678ae21a4a432c32d0e05218e31c863310c301cc1e3873f0f661dfa0bbc2f305ee05dc07e443f8d1a10fc2c8485f883e11a20b9c5670bbe16a2054c173015203ea42ec50d0dfd216e20f846690b307cc2cf48578906205242ac41f08c5214e30086e490a30314211844c909f01cc023873d0f621cca426c6ab0b3e19bc17047478ef61cc603987310e8d212e272853e909310a43494729800e01cc39287b30e7d1c9e00387290e4d211e00383c70e4e1ebc3c048458d861b92421c1f70c72167a420c45d0ce20b7a41fc3fb09c6150a41ec4d30a1e14fa41dc47b092a1efa41cc37d089120be2e485bd105d) (ReplayFast.packedGroup 6 0x1bfa4f1c6a508b6278c37f473b8082171c35581f30e76269c170822103922976152892c94b70a5c1084a598af219b42194a578c2a1b9252ac0f7084e225a48ac477122917b62f6867290c7197432b840307f6218a529c2bd065a238a194c32b06521cb233dc67b0b1528e651c87ee94a313ac4cb4a4f8aba277a526c15d02d214fa525c28504fa0872524c55d0af123ce15e88f2948f0af406d89f8891b23b40ae848c948b19b42d04a43843a07a41794a418f0228fe2af872685b30b641104a018efe284c5008860947b13740dd4a3b86e207344844a3981ce1fcc51bc6c30dca1b9c30a84eb146b1f7c18e87c694670cb4380463d8c7a1c02518c18301b60442517c041075d28b624b8812915b0d0c4564a2b80820ec2514c4e7144f184c37149ff8abe27fa512c5670bba1632073c0e70fa922be35a88ae944718cc2ce4a21943e1c9c3c1c0350f05287e0e181eb0439287616e89b105bd286e2b5859281cf039c3fe4a198446069c1104a17830e04324fec1fd044127e619582de935b27bc4fe860f0efd039e07387f2922f1434381413b863e1f92073c7b70276039c3f7488b854a088a2f9c03b030a044a0abc69f0e0d039e0ab89f901cd0b1636886d3079d039e34d848f0bae1b2450182c512be1cfc073831f06421f7c3e382a70be5039e247869b1406257c16280e7030e28222f9c4bd140a1cc43c7873f0d92197432b843b080a18d4246877f097a063a0abc9f911f6123c2eb81570ffe222c37b86950ff20c7c19087df0f8e26b415381cb0cba088c4e3821d04d215ec4e1843b006a10140d5866f0cc2199c3c585f30e49222e3fb8601063e1f7c153865d0cae0fd431885531116285a0abc5d702ae1a5418f83210fbe26b448b41578dee180418f83210f8e245c0c3815713c1245e3fc87df0f8e072c48b8918942f14343fb87ed0a521e143fa4a158d421fb209dc13b0fdd284e19a83330e7d27fe0e2857a93f7059c086413b82761eda4fbc1890a85274e0e0821c905b19744e984030e7d005610e801504411ec6020821e8edb158c2d0471d8e321c74416443b87aa0f4c21d457785861ec41ba4565886a0f6421b42c5891e1a6c01d81130112021c08789cb00de257c2eb865d0442196c11185eb0c6e069c2b28671057a0b1421b81fd003a1c943ac4565834e1b242b285770eda27fc392801d039210ec1ef86208aef1d643ca89f703f915960d3841901ae10dc33981fd0aee15943ac44bd882e04dc26b8a11097917ce20c8135086a19cc18684d709d217cc3bf49f78d920cb449387031373284428f40e7891e044c01a848d0e7a1dac39f85d70d921a6c4fd89b901ce26444fb8868827704ec506c7190ffd04ee50689f9091e04ec4e58a078e3a1fda09dc48f0d3604ec4afc6c902c227ac086413b891e1a6c36486f90fda0af419688b713721c74381870105ba035c00187f7142218d40f7895f0bae04ec503873e9423105c259843493f727b44fd4a0d85a61c744fc8a0c941f105c26785110979283634d848f1406175c3fb8a0b0d920c843e38903030e137c4c880e693d71b240b489ea88d71cf439f876b0e4a106421a843707b20dd20b0c15f02c21c0a0c7c46b031d27e605e8a0881cf043408989ed139600d439f87430e8a27ec3a589f901cd282e364851913d5282619087c6940f0a9c4e98a058c0e185c3bf49d38cba195c1fd89d294071b241978a018c761c024fdc9fb0ce20b0c162843706e21c924fdc9ff13de27ec48449ff838a073439284190ce615d421b49fd93de15fc4fdc36f0efd27e620c8435086e27de26d837493eb18c42d449f38c1e1e024f8c6370d461bfa4f7c6030aba15ea4f6c417099e10d24f5c3310e0527a61bd85dd0b15055e05e848909be24640ab853f082604c6098850d0995279e0c1810c93cb105448c49e3871e18c42d349e18c4e188c1e749df839615ea4eec5f70c8d276e05180fc9233122405e8918815b02b434949d98d92262a4ebc28d0c8d27561b4857c93a718d43bf49d18ace197432d86010c62162c2d38363139f0e3c1d548ab8d4a22aa4c5c6a313151d3e396877707290c3e35581f30b76156c2d0413b80e61d0c3b0874f049a04ec18749cd8a22146443049cb807627260c58112938f01042ec8222835f09242b181ae938b137c29f49c3854a017c137495f891214e40c3895e938318442e549bf87f621824dec50d071e11924ddc6010cb926e619686a7057a22dc4d882dc92bf02f4089810d006a00ec4dc84df1362257c16e49b9905a26c442b49b7818201841b580390392007a4d8c1ef136126d63cc851e9367091c39449b183d624b24d7c1cb0ef926b630887f893570a9c32e49a9925a07bc14f8220934f07ac0e1821e934b1d1c1cb49a38b2216341f58388934301d415c499f8396088a42bc6a705b91efe3df88570f751efe23f84970f7d254e24a84910f7524e623284670d6a0e7241cc699107124ce1f783eb08a1244e025809c8f67157433947b18abe19ca3d7c6990b2504fe167842301d204fc05847a58dd21b9426c84ed0d7e1e023cfc12f024a127408045af8cfa1a4422845ab8b561a042d7479b8d5624ca3c9c49112251e1635689528ed31b4c49c472f8ed21cba3b2c7690ec91d7e3b4875e8eaf1da43ab47398ed21ce21e3c79b078d01ce3cd8072800f1e6c00347718f36)) (q (ReplayFast.packedGroup 6 0x17d25d3c0850cb527de20189f6974b1cbc3bd4ba38c2a06ea5d0c4cd12ad2e7e1c8845a973b184c3744a578d86295a5cdc61309da1ba25ccc03304412e5e0c48540972b061c29f4b9395f207f25c8c66913e106de0db8210971f03542304b8d81d60bda482c6b912090b6e0f982da9717115c2d04b8986d215fa5c3c6b910a90b0616080d705c1215e15e885685c7042411042db85c6199416d48f58d4a1fd2330c66f0cc20b72315c1d70c5623d25c2c6250c560f3a51dc60d0afd0a5601f829490af0cb442b40bf817e28ea5c1c6c70a221bfc326853c84d7105428a86a508b50196032826a97030e1c2d74b7f8b9e2df61b4848b16212dee38182870dfd2de601d811092db109c4b64b778e721dea5bac2ff05e9267e2e9899e93eb07a44fa467b8d1a19ea5b9c8fb0d2e13d437b4b718606014c0924a018d4e28025b7c03b15c52af601e8abc91cf1a544734aeb89ba255a42ec6b510b92af6249829490831ab44204a998d5a2a6255bc6ab15d529963568a64897b1b3425e4aa58d522a92438c2fd10e1239e0058ab691b32364473492b85462af248fc5b5123d06be16181ae91931a6446445b98b7224aa593c6a7164d0d36359834c921b1ae44864a0f8d8e283a4f4c56713d1055e23a815692231ae4488413f818a04fa511c41708321cbc3bd87870726288a4eac55b0b7227525b6c6750d02268a5b5c6cd0ce50246048805c96d30df42274a1781be11f450b4b6787fa16fc1d54b6580ea014c5b1c101025926163f889850fe92d861f1840e96bf16fc1c88aa5954a117a59ac6810cea1632545c2090d6e2a2a58cc33b058e0bca438c5e10d6e08241cc88710b5a0adc1588b18876b11b41da846690e308242f08b3510e129f628a851114f923662f188d8966b1a3c34082090bc22cd25aec501079d2d6e1ab86f696b3178c2c54b578c220a8432b48c986fa178c4644b55819e031e063800e96a718343088b51969e1ff2545c5df15152c6634780f992ce03e403d405b9632016c11f4b4f863e1f7a5a6c2f30d22118a025c2b70096090a4c2c5bf0c6e26121ffc3ff0a8124962dc855b12492d2e0178388969303544ae4b478c66092c2fa4b458f9a0c743f34b43889e11341f4838a9683061c2728542869b08141a682f2967f1aa433385a0967b08f4011824091ef0b2447b4b3b8d1a114259cc42301461142522ca4508bd2cde30a88bc966b0bcc120805712cd21761cc899310ba118a599c1dd04852cc635e898a965f0cb44ec4b2d8c1a230a595c6a714261cfc28c8702965318340dd499b8d46266a592c2cb12ce2c9403d4b27857a0cb41724b2581ea0bd2591c0cb0952112a590c2c9041a0bda58fc05d02592c760948021025916962d2839c963713ac48a4b19847a024c11f4b178d7a24fa488c2cb12212c560ee888983aa003a178c88905e126161c886a50a2a167433386fe926324c43348984814b10a405284ca962724bc3714b11886e19b42bc4b0f87fa14f2520c55d14812c36344845085f30c0c15b82b112ce01ec07782f8961703ac4374b0981e61ae424e885e960f13944b74ad189b22b42269c4d30a2214f2527c6b7149d2c16390876b06e52c0e30688bc960318443f048998602226257fc0cd001d2bf618080ef02592bee097816f02552be63ad872c84f309f413c859e95ef0da44344af58ace2bce34a858a95e3020c042865c829b05340864a6f873229ba459c69911652bbe04280810a812bb6522845a95d7238c0f9866f0b3d2ba635f860b0dc92b9e0be836095cb1e542904ae383160442570c1ef03d61ca256fc36308912b7617085a101aa0e3c2344adb8d56037c240839105c22b66338845e95af043c56ac0b7017e1c9216cc2d902212b4e065844a95a31b043734acf8a2e143c4304acd8cce15e255ec5c115792b2e30286bf0dc92b2631d863510c12b1e010802d047d2b161fe870895870ff42df88b09097061c4254ac183d2168a4aac4cd0166255255fc03f08021c2255ec6390cb51c262df839107611196079890d08ca1a4438482f4923b16d435186371239266e2da899a923f1a9431b891e957713343734ab98cce1b8a17dc2c90d6e083417d4ab78ad616442c6862707112ad61fe854081f711a42318179014603ea559c98b0cce1672558c3910b452a5e54b858a955f04bc051810095531b1455449f3882a116a301c60313e52ab620f8448955718dc4c5865f0d8a2732554c6c710c12a9e06a8464954b19b42ce4aa38ada1a4a550c0cd089e00940954a9f89ea113254ec6c70dfd2a6e1bf88c6937f100c4df4a9981be11f4493867108b92a5e01883888bb30ff42ec865a952b184432b4a93854e271a548c84312592a3e1f4858e951b075c0ef800e9517159c2d64a8981aa143449c4a878d221132542c4a9089d2a0e3928a818eea0e4a12dc28f036e096a53fc64d0755228616388a094fb0e4c3bb878094f7167c2ce81f114f5255608689550a7d29ee3a3839294f305bc07d4a7788921134017838a815702ac0804a75806a02ec0894a738cd61c02527c2ff12ce0bcc17a820f119d18263048a4e94e3106c20e884694df1ae4079885e94db0b24535c2cb001d29a606e80d90e511df60e582a70ef90afe15f82c10e49299e1b987450e69299606f82e294c71a641be85910cf21a342274a618a2a14f252fc6a50a2a) (q (ReplayFast.packedGroup 6 0x2ff20b2c331061605943814c49933a0ef259dc63318910cbe59d87ae862702f450b429186260a4412c4281865e0c24140870098cf0f241e6862c98cb11d420a815708b603845d24c6388ba116c071874e83db0a9c0f64b4d933624744c589f103d20e3c193850d1699318637f865f04f62aa2013c009004e04045b848d58c3623525e9c20717a5317e36188da98bb06c40da82f298b31a7c1c885c30b4130161fc8401180930763128c1c92ff0b2c4bf443189b6133c2188c5898b7199c5d644c5898a14da5eecbdd0ff92c6e05e8b1a876b11b41da839c95b31ab456c452182d214825d4c03317512bd644d862715e927ee2de859e93e7105c21a41ed8b9a072c10e41af838607b40d7461f82be27ea2fec69f13e5139e273861e84b717f412d461f8c3e1ba25cec4e71739309e3608c2698b329042be42c38586092445d41ff83fe06fa54bca970b19315e3fd83990fe9315616e82df03ee07d44964a998a2a2a621bcc44906f20f3a629c6c90266146445c830a987f1a2436886d3187d314615e8926989f12c45e5460b8c3e182c3c34c4d8dbe1a4a625c6df179531262b0859c988f16fc2e087d895b3037c56c45d38d4e174a063c0c708992a263648a89116d2b6656c8926818f2ecc0634c458966106c22d402b80560e2c1f5827298370df42f188911836298a5ddc0cd1775310e018800e98831a2436e86df187f2f2c2244c1980723062024c0cd00912d0e02c804d168530f62e185b7102d30a63af87ac980320a407987c297bb1a543fc415d82ba058433582de94e718ec0f78a7282c705940b188b905bd239610486b706021a1c34588e5117d198e20a8662954f1aac553401f8176007a5e2c6b717b92d7e34c8b5e812f1adc04b4a398c0e28e22ddc6ab0b7509ae238826a869f1acc1a74a238d6e2f123b3c5e10ecd18ae34c862a8cc7198c5114931890e24c200fc36d003d2f7e3588bde95db1aa45764bdd85fa2f725e6c6a318012ace3518ab296bf1adc5e64aa1883e2a8204bc5df012d2d1e3548b5e94731b2c5a344658d7211924ccc217147116ee2dd899897c31adc5f04bc585922f123b3c4a30ecd03d616580f4982b159c60a4bdb8d5230a254dc4a915352496354892494df126c537443f8d3210fa5e1c5df17852dc60ce8b708c5715ac31544678d72119a3e0c5390f812f3e34a8bce87db1ac45ed402b87da00aa0dbc28f036d10e633684389877175c1104c398cae196c1eb8404986f0afc16f4c3589ce18643714c338d7223924feca1913f930c60d581fa8f3b0104110451f8f3a147a09ec6150fc5007e03081cf006e007a07ac0f5027a02c2617c3f90ea130b6029812e985713a41b78432985310542398b9e984f135437346fd913a170c1c886fd0b4530960e5890a93eb156c2dd89de92371adc48d45d390ae27d43804467884e03dc23343ad875a0ecc2e18396885f174c2174c238506167a39cc7390f1d30865778110983f1dbc1b94c1d8ad216323e0c4950f821ef260dc0cd10e9305e60b895c983300fc5704c178eea0e52559c63715652f3e2b48bce953f1a5c2108a9e982b177c5f94c13834e07ea576c4790b8e0e445764c118a2a11e45874a8995121c0a607cba108992fde2b782cd17ed163e1c0858e980318dc6004c0595922aa43804849859e2122553c1f30b8a168c426838f154d26660f9899894e729cc16e41cd839a3012606c0150089302e27a8b5c9813185c5644c0782fa2ad2015c02b07152e965d2839494b716b42d381b114b52fd60438bf4980b0dc42be46fb8ce61bec2cf4c03968600c42274c018b3e199c4f84b9190de2bfa5c7cb9108b922762e18391171d22662ef8b1511310f0602c837d0bc60efa0b8c0590602178c44e83c1077e0e040078a6d01d604b404c8170977f15a42ff4b8f971e2efa5ffc4df0a792ff612281be97f7059c22e4bf98a2a11725fbc6d50d2e1a4a5fac08b0a812da634c8b6897e71a542c84bf18d921c025dfc45b0cd219b43818bbf0b41065e029819702492fbe52f85990ce52fb61c887c897d714540ab43ff83120ffa5f4c6310bb11de63bc875c964314d423649078d6e2c82217c369085e241a5f3c0c30192003a551c6d115452f160068bc491eb23d43ff4bdf91ba2f7c3884aa181e61274550800e906b19f43478209106a29b25f2c02f0b21231e34c88c6812f0c04104809714da0bda5f1c30104120bc2463c387118d2f8610482f897bf14c403d4bdd84120be41204bdb8db214b438b4bd9870e077c3d74bd7833a064403d4bd581da04aa078c129025e03c4029807a97a7190c45f434f869e227a44ec20111392f465e88471090a20525e8c81d08f2204a024c049025d236602a807a812f0134180820905e20bdc59e8ac7012e049241ac5df11b1209e41a86a30d4a209a516c48f145922fe2d888bf0b5126f606a89bc979f188c2c94b3d84122cf45364bcd8bbe159c4688a6d0d252f2e1c183ce979315ac3494bc7814603425e2c20d02ed2eee1bf844a906b2eec41a4bc38ace076c2c84bc181aa2efe0f48bbd864e0bc25ddc6a910552ee605784ca842306c41084bb78a8612cc2914baf883e2eba5dac60d0af5016e2ef805a97671124017844c80b7159c58a88d900b52ec62628692975f126c41c4bad8b9a15ea5d5c37d08952d9e1c88b6697530d8c1de45f58c6a) (ReplayFast.packedGroup 6 0x14e425744118a721042206c539081914d629c85348a6714e429945558aaa1fda2a7c54f0fed154e2a987f68aa315443fb454d8a9a1fda2abc5570fed067e0cf87f68347068c3fb419383261fda0cac1950fed149629287f689e713cc3fb44f189e21fda0d0c1a10fed126624c87f6894312843fb449f893e1fda255c4ab0fed15262a487f68a8f151c3fb440988121fda2a5c54b0fed102e20587f68a5714ac3fb45278a4e1fda294c5290fed13e627c87f689ff13fc3fb4407880e1fda27ec4fd0fed15162a287f6894f129c3fb44fb89f61fda38dc71b0fed066e0cd87f6894b12943fb4a8f87de2a3a662c623116527a634a862713d1330e34486d10da60de2660c6b5073216b265fc69903b623f2515c5db092e28aa65ec0df08c132ee23f8b9e8ba70cb42e94703865a1c0a43ac37d095221d265cc00d0016034262dc60d18b61b8a47ccbd7040a23e444248ef8d6a0e6407d427391de09ca5c6c2cb17192c6635b8b189627186c2758b12996f084c179478d87a60dcc3c68404996b18c42d84c1f8b921b9433385790af61ba45cd87a5003a13ac60f48eb8bc623aa616c19d185921762f0885c967f178402c8bc48b7f16fc1c88b3e99670c0c0cc836098370df434c8c1b078207540ee839f001e107c531c0c5089d251e1818946887f1a641be8a63087e1142658c5670d2532be27586e8963f03bc58f4cad83962702655c39918e9225e24d889686f31a5c605837899530a741b048c98c462322653c1d5179d26ce16189b2994b014c09644418dea0d8221ec3030d221a0c21e8441194a04bc0298967113d3296341869117ae067419f889e911312a4444408f8606080447b82f9067e259c4528bd7011e025438a4ca397ae04b2650c113021e06144964c9f8ade1adc164869297232e441ce8b08993b08241784c9b92ce0d821acc30306b221fc560c0ef05e1275e31b85bd07222b044eb49ab8602246a12bc3f5135507fe166825703fd326615b87149843145429c8a9901be0ccc19a846108ba30843a78413074212bc2244c97883e1ad43494c958396172a5e9ca6d01e60bfc58e476d87261db24d4c5f3008226a408741618a32058429f4bbd8936118a590c2a70cad243635c890d01e6128459049d78722170c31b8b4701aa2ef455945978b2e275a3fdcbd30ff5078e0f187fa91fb23f43fd49dd8b2e27721dac59707692bd657a87fa8ba7174c3fd48e591ca1fea48dc91b0ff52a2e54587fa982b30543fd4bf797ee1fea44cc8990ff5296e52d87fa94df29bc3fd4907920e1fea551caa30ff52f865f087fa9447288c3fd417382e61fea41ac8350ff52cf659e87fa904f165c4134be397c61fea5afcb5f0ff52f0e5e187fa8ecf1d9c3fd4bc5978a1fea04bc0970ff522fe45f87fa80b7016c3fd487190e21fea457c8af0ff5217642e87fa9327264c3fd42fb85f61fea4f1c9e30ff5293e52787fa94ab29543fd49e993d21fea512ca250ff527464e887fa9197232c3fd48d391a61fea470c8e10ff5225e44b87fa841f083c3fd4207840e1fea101c2030ff5083610687fa87330e643fd46438c861fea320c6410ff515be2b787fa841308243fd46af8d5e1fea35ac6b50ff5177e2ef87fa8bc317843fd46b78d6e1fea2eec5dd0ff5084e2cb82128c8f165c32342158b2e08522d8c5b10ff516ae2d587fa8b5316a43fd45ad8b5a1fea2d3c5a70ff519162cb8644905f165c417464b8b2e192a2b6c56d0ff5159e2b387fa873f165c1cf45e58b2e17921cec5970739179e2cb85e6992713544f94c9182a60442647c1f313f5262602089888ef30e543bc81fa9843062c6104c8d918600742bc4c8b8b360b824f3c0db13cd32262668990985330a431f4c87806608ea642c05901e6258c4428bd697f311ec5fc44438886111c0974c6188060aac32e43ff87fa134c608851509c615041ff81811592318432d488d83aa223208ecbd7023a22121e0c4a90781320e02c8303048531ee26f8c7a99032b24630865692c7128c4b14c7f84e200a40f24b33809a2cca5bcc41f093a1132360c6c109a21b8a4d5c61513551e0e153878294e70ccc53948658d9221925b1c60103752d5e153821c925f06145bc476b81b605fc086474195922d5a31ec07501262d8a291c4df091e1a8405e8113021a21b44f6892f0a7e24841d4808501b6005c1e983750ed61d0439e87230a460ccc31e4c7d8d621c3a63dc1810a7d248626f892098a713ac4c84ba58662314a576c601117926a64d389a894372e1450d466188ba116c06c8ba48073176c34f81f307222bb462c894d0b46145c33785630ac21984170828701c200e247ec56711f92e4602c849d06021ae4079888f172204aa574cae909ce309c3c0458f8bc6163a63cc1c30392211a2fac6c9049617d2025c1dd009531de15182ab0e8531d621380ed08d131ce272895880730a54430873f07ee1c9401c83b093671b2418588bb026604d44d94b1f963a2c7a072c2e105ba059c072493d8cea24f253cc115014629e2444cc1b0bc6234444441e383c606c445f4c138bee0f3a1eec61d04de0f742bf421b8436304a5c7c6a5171d31c631c81f10b4531be155822098db0cb45444a338d9228ca571c03d15c51e762e3879c98971b746254c6b85560a8c430478d8ede1e32634c6dd0d252ff628a84608e070af416e830903d2)))) (q (q (ReplayFast.packedGroup 6 0x1ccc3ae83d907663064021800303f501b628a86a108f622ac363865f0d8a210407188b905ba0a14334845b0b3626fc29e854103d218c41c785ab0b66038446f806d14ce2bbc0c4807f07660f6439587230f0219743c887a309de0da41b586210e4e069c0d5826687bf022429e406d80da145423d88ab14ce19a436386c508b626fc1ca853d0eea1dfc1ef865c94cf14545fa4213821a084c08749b58e5626d2530c72b0f3129761b183691046129c27e8ad28edb0bf41048b188cb318fc32c443981be036c396892d0eee1db20e6c1eb194226c405a811102fe2b82060c0c106e210e40e64a4986de211a521c92d15ae1cfa4e8c03b18dd25ae02c881a9123178c44840f98d72259c4b580f885130a2410a45b98722156c1b4859d14fe16e22e7c48b0b9e0da42bc8b7d0afe2924336855f003202e4219872f09ae13a43c341978af2030405c8a4081eb03ac061819701ea01ea4d3c69709f61bda48bc637154a2acc5e085a2913308740f485a8812f025c0758898921b185432b49018c2a175c153895a913b01f462a47d98aa20f942aa47ab89fe1bda3b8c47f0a2a22721b9c77d054e072c2e486110752197432b8223149618242bf83fd07f6005c31f83730ee21eaa394c2a70396172430883a914e6197411189df0afe0ff41fd8403002e199c1b98745165504d609a8137108d0ea62e4861103960a9c111857f0cba2bc400b83a90f191bbe35c8b4c89831ad41cc84c08ddb06540d1807a853f07cc02085c70f3a269c0e4829f14b91bae35885290e211b56241881c80eb01d458f454d81e60bfc0d0812d17a601544b38904898b1084278883889771b0c40843f38d6a107c2a6437b8ede1e02190ca67008d0b161c883fd0e12117c2308037083a145c39442358c62169a109c081031d048e20a84730869039e4808af2807f1b443698235058a085c18f83cf06421bbc37581230dda070447d86d50d7619fc34586e10fde1fcc3ef87c7007e27a41bd85c5054e294c3f6821301ce0d541ad8a4284270bfc25d81b10426078419f8289005224141b083f30fea06841fa847509be298201fc03f058912ee25d898a842706c4109403f846a0c7c3f881230fe60c843e387df0daa1fbc47d81c10d7619fc3458687136e1fc434d85db15260a9c3db8223043a00fc0f484bb13161c044d98631057a16c43f6839b05fe30ca25dc327065a1fb417f82f2858b0b143ea4469801200340f042c5858a1bb4343869508d20dec5ac446991f61a6c11a81dd03aa003c18f83d102461b5435d867f0d2a1fbc3f987df0fe2122c2ea84bb0fda0cb4234898b0bbd12ee3f882fd07c6262c4eb832712fe1fd2234ca03057a0cb44328a3302be262c18584bb1592301415489d087c72a2c104891107350ebe2ea87d8870b259c5ba425d83822a4a11ac1230fe61b4c36883cf0d2a1a1c4f0859306f61fc4245858d0b660e141b186d50fde23ec34d867f0d1209742ef87d5046a1fb442b8a3303d218c42d8838f07360eac1d78c6d07fa010448642358daa1fbc34d87f10fe616cc50187d509160d8c35d867f0d1208d43fa83e306421f1c26284690802245c1d7803300821edc17f84a11955245e1c789a508da0cc448b44698cfe1a241d583b3071e0104234890d89421eda1f1ca0314160ff41d583b3007e269211ac7f10fe61a6c245836310d2282405987f10b661b4c36883cf07d20f8c3f986cf0daa0ffc05e8a070f6e068418f823484bb1b4c36883cf0d2a1a1c4f0859306f61fc409187f311f6163424583850daa1fbc35d867f0d160972262c0d501e61edc05e88ec84bb1fc44c585e7064e0cb43f682fd11ee0bd44eb800f01ee1fd211ac68b0d0e0bfc48680ef01e603ac262800f0aa612b4097823500ba06fc03b825c921b0bfc33f86890d160bd417b81290682169448684c5095a154a4d0c079134108d62f3820c82471b4c36886870d2a2f2c66586950da21b4c5e58689058a14042288c3f199a08d447d86d50cfe1a2c190831f17621fbc0f081b11972048c24e81190fea0bdc28a88650fd9333636986d10d1200b41e7850108a108d636886d317961a1c11a86ed15e503460a480d0846b1b443698bcb0d0e1a5411a8ccb8dda164a11ac5df03ba07541148235199614041624ccb8da21b4c5e588fb0daa19fc344868b0d2a11443f7800f0c6e028c17b8a330fd92ec634a84fb1762129c61f4bb18da21b4c5e586890d0e1a5427d8451079e32e431387af005a0c7c0f042d78cde0b5c2d044c988160eea261c4c31761131e26384c90d25332631c82a10cb51e5e3cb87950eee1dfc1c98b3a92eb12844ba4cc78816068c2aa4cc3834204a265dc4bf09861122655c1a102592ef62ee8567116515361cc8bbc8133154404c854c98e31a6c37f4c65895606842ab4523830e148a631c6ad18c91bf635186fc983f183460f4c558d563152544c6a715112276351889c93af1a8c4eb42818d5a318a0b2c6c90501057e364816482bb057c0ae49898d5232ea2e3c5c7131129ce3538a7282c71a9c0b148f9860623e260dc4a918350de62528378973f1aa45cf4bfd8b8231c2571c6a517f9124e2498ae2985b0c0c6164c99894632aa642c19d193128ce3538a3290cb1a9c4324bbb85fe32123fbc4a5198514e62548bba895b14e4256450b8a72142a284c5390a11141e29c8506895f) (ReplayFast.packedGroup 6 0x25bc3fe41418516283409e813f9336209209ec515179900ae0f1830106ae241404b869d08de00ac21684ad0e36281c08c881b103220542de86bd0dce245c2758bed117a0c7409e41198602241404b869d0bf6046445e895709d604fc30a8b44827f025c18089d68233309c4158bdb07222e74565877f12ba1e54290402b86020d7c04b81190056047c2f28242805704640f1830106ae241404b8141005612b407aca0705d100ae1808357110e00ac058c0cd10d500ae253835706020bc40f481e305ea1a0c33a88ad110e22141af8097023a11bc0928b7100660134007802b088211444178363125201a640b899b103500ae03d813f060203d4192806908a20e2c01583cb04c101a618080f500f602c403483cb04e505061ab81e306020b9c04b40b1860203d405881410a1504661ab835f03c6025c18081190486014c08f889f166a0b9e37982e88233078c1808357120a047404b82eb02320bd417882e9131a08bc5038125088a12b208cc2eb03c60c041ab890506be0474237809701d603bc08f8119047622340f4820505de0cbc40984ad103a1c6c2df82e710450cbe2538699065e110c2c9843d08821a1c2b4828b0c8e1c5a21ec4bf0a650cbe197800e85f3035434e8c0110320e4462c866d08bd0bae0f1830106ae24141af80970c021bcc2c2858105d203bc08f8119047607a410282ef13ba0bac253828b05f21a2436b86d912660f3a17cc6930e2e108429942eb9042204c40e85bf0dc90ba6482846f115a0bc414581e9094e208c4108813103a1af4173c6fd1315078e04b83010d1e19f4342868b05960b1c16481e305f208ec12188f903d2081417582e706c204b409284bb05d2178c2c9860113ba1bcc21e856f0dca1b0c57f880a887b1bcc300846f087a128438d80b30bf622f45288be70fa517ee41b881913ae20a221ec6f3016611bc14587170a1a24c440c8be707fa2ffc3e842e9858e0b2421e809705d21ffa2b7caff104110f604b871b0e32179425483ff10162f9c3e5894110410ffe05989310ff90be60f182c905961a2c342867d0d1e025c180887f05f206441a080ef045a2bf409283ff0976164421e44bb805e29b221ecbe715fe02cc23782b110fe0acc14e80d3005e1fe43ef87f30f8e10f458987190ff910f62de8bdf0e221c3c1cf852b0c62312425643ff90fe06440f1830101de049434282f9045a19f43478a6d005e16443ff868505f207a404b82e993361fe20f1c04d14d904561c8847f122d025e180820917c2025c11d804d00a629b4527409797c20c0404b8053046e2cf45274097822a01dc5e285b3012e070410486b706020ba44d58c33064e0d0c1ff81d30ade078c31886490bee17ec33c843d11ea2f142d980970eda1e8c3f08b030976236a3f0c72b106d10f64d586b70d2e2a8c21e8b5a8cf31db459f88f50fc219e4395c70111d21b2458043ff84120c041748c3313560d0c47a86b705ee03ac1938115033a01dc5e285b3012e07045f0876d167e310c007802d00520764489812f07ea0ffc31886490796103425386550e561f864198bf1101d1cae47a86790c221c0436487e08cf3206c41189c10fd50ffe0ce8301025e025c10486b7167e239445f85590cf215b41ff862d081a152c2a386f7178a16cc04b876d0f4610265da87fc87ff1a3433c83e50812114425642e9822a067418082cb05920ba4079872a85d30b241658115033a0c041ff82e90e5710fc09243ff85960b246218115033a025c5f08b3f06022f8c46e8c7f0e2a0ffc21f812e87ff04642a584ad081a0f942d74115978a16cc04b8be10eda1adc59f8301149e259c347867d0d220b2c1648be3188603bc079807b0ff60ffc08a8c43038210fc097800f03b21cac14583250f461fa43f1880914ae20623f4c79114ba28ec41b47a39062203c52b87e88f232c0c3fe472b940e11042d784ac887f00b4007411581e603545e285b3167e06840cc811487ff2f8c07980d5178a16cc5f08b3f06020d8465981a1022b045408e844f11ea1ffc5e8843f0f96204c1ff881c887f2fac3fa43db860208ec47c805319350e1e2f1843e865f1a640ee8387065d0f5e1ed83d70755064e0cf819300f51c8e211800e8df7067c20585548ce3102c2ab46218ade080c660459b894e13ec42844ef895625ca135c6151469000e2778003065a1ff43f7826b0fe23044272836b86321f1a140c2b117ad09ae27787fd074209ac3f982810ff21af40018333066a11ec52f8b2909a213845648a670c1a1724416426b8d7a000c19983350a2a11ec350841509ba0b541358bef08f617f41ec874e850315cc1d084ef0ffa10b414085670bba166c45984cd16c50a0627787fd0d7a000c28a847b08aa1a841cf82810356037c16a84611916297a140c0030a2a11ec35081f30b8a0a0416a836a8b370df434c84ef0ffa11ec22a86a10ace17744598601037613943e38b2318421eda277c003065a069a1efc1dd11d50f661ef853e8783159c2c642d58ce20b5422e436b86d60b82140c5150cda0a0422d436b97161bea140c6670b32297a0d5c7f30f6e1f543f883c10ff1069e18d87ee80ff02cc4c8407380b212a4097406d8496091c43040039532145423d86a1108222ac32f88b901c6038433486c70d8a18c416e845b03d20a141c7859b0b5626fc2d9853d00da1cf403982811552)) (q (ReplayFast.packedGroup 6 0x220c5eb81a5028200a400782cb01d604b445680f500620bc207ac823012e0c9c19d822e806300ac11281e9060222b404b890506c2207409e827301e900a609d814111062f5c0158097060200b401480c9037e03bc079887f00f6090448982ed11ba152c01884ac828306944418bd70056025c1808b91028205c462181e303ba00b401481d9019205a406a80ef10fe01ec120891303d20bb417788dd05d610341e483cb07ca14cc32387170cee2c32175c7f505d60ba63f18817103606c644a82e8834b00ac18081b1034a2292140c3411581078e0a0800e82e3025c5c8839f0282220c5eb83010952013c57e800f10fe229209dc09700560c042d981711776178c1cf8031027612a458581e307760fd414082f505f2003c01581c1012e074c197832706760d3c1ac86110fd60d7e34e86370e550d6641989d9101d0d3e46188b110650cbe18088dd11ee0a2c37a893c85f3259c208800f07ca24f447b4281812e2eec1cf84a907760c0458581a10816259c0338549127a0a0207cc30101f10bd618083430d660a0647b800e83c7178c1b181e284571b2452f41e3812e00ac0e088790ff104ee0b885e3103e00ac0e0809711862cb4308813b104100c61cf8031005a1fcc254853902d230b41dd83e5082105c60158229012e078c140817104550a0604b8301059603ac17888ad064e0cec411822f93b2202a116c6b306860c044b283610a6606820f1c1e3028208ae04b802b001e07542f241e3812e00ac0b8c1dd0bc905a60d084a7025d050607580c5019104fe2f2809681f3221465140c9860222145eb812480d300ac180822700a6259c178402b860208bc0f481e3012e1a74034802b120a0c9c2de813e805700ac3fa406981921ffa015c22b060200ac07c809703c603241178171024a04b4237814104e6129c0348353048616cc19386a903d205a409f882282d30c0407c8171028209cc115802b012e078c064822f024a04b423784a700d20d4c12185b312ce01f419d83270d5202cc10081e9027e206c5f388110fa60e4420a86a905d62e7c59d85a3097a15940b4863910c104fe31b898b0cce167a034c1e906c20bd4116813f00d2205c4eb883280d32494034413f8cea1a0409f422b845e03e4015830100a608ac64d427380b212ac0964171845e08140158170845f00ac18083db034b21fc1a98ac082e303bc17688dd00f50506064802b012e05c40a083da82e3032404b830110fe0d4c07782f1028307a409ec5bd027a1ffa07cc28111f1019e180806706c1032601581e3069e0d0c46e406795fa21fa015c09703c600ac0d2820517ae03e41cf81bf0402019c0648141105503e618080f3194a03e20a0c0b3060222b438d871908ca03ac414800f1262033440e40c980ce00ac0d28205037e02cc5eb820103c608bc17c80eb0192003c40d80cd0e361c6440989311031032601581a5040a06fc0f18bd700ce08bc17c8117060203bc43f82430b6601ec17780eb012e11541cf820103d205c40a0871b0e320324024800e8193003c06483ff04e5050622a839f0282003a17cc301115a25ac096422f80ce025c34e802b034a08140df8bd7040207a40f183010742170c23f82eb01aa22b40968b1d00a608bc0078967113e03144118b6d0b7220ca175c47f0722170c130c69d1489019e04b869d0056069410281bf03d20c0403382eb01aa03bc08b887f048616cc130839108fe2912130c1a5040a0bac01581bf01d6080400780cd0056069410281bf05d6045c18080ef10fe090c2d98bd700f60bbc075809700ce11541cf86f9040207a41308813001e05c40a0c02f0281098607580d50d3a02cc0818475148a1c1c5f589910a1a281c266854f0816003c17c80c904c10bae37c80970056069410281bf17ae08040f481e3060204b458e805900a608bc4b3889f05d6003c0628b6d00d10bae1808067012e045634e85c30229019e37c80670056069410281bf17ae08040f481e3012e0c040ff812d15fa03ac07982ef10fe01ec1cf8815001e320c0b8802f0b6605061dd8141081507fe180805900a603e440a40678df2025c01581a5040a06fc5eb820103d2078c18083a103fe04b458e8053045e259c07c889f001e1a0433a80c51346019a0ffc0970b860e8434e802b034a08140df80b3040207a4180810301d603bc079811710fe003c5f38243019a00bc3e6881d09161794528863705f2167c37886f30ab2164a0dfcbd7060230b44678128834b078c04b830106b230cc11d803300b20134029834f12ce227c178868101d603bc03d82eb034a003c0ff81bf101a094452b87e6834b0b4c04b81e3060230cc1ac823d0b6608ec02c804d00a60d3c4b3889f0d020bc406a80eb01de01ec01982eb034a209c197800f03fe06fc404825114ae1f8a197c097060204520d2c275104e085c415881b001e0e4423f81a503fe06fc40882510d861fac52286e708c207e442284b30ebe182a175c2eb1056206c41b847f158a281a175c0d50fea0ba61748819140e11ec28a8b8e85d311fc2fd8771140d0b9e41589d9101909866298bec827f2f945b64067827e20aa015c097023a078c180835f06ae24140158059095212ac64183b90bc608ec2d981e9040205041a788ad0e321c54075826100ce003a130c26104e7207c3e58b071041098613087d112861f3a130c4df0ff2) (q (ReplayFast.packedGroup 6 0x2eac21083ef079d10263558adc83b7076c3ef43ff914a08521f1c9bf0ca90f6e2b08a38879320d448d43b98baa256a18bc7df062e1fba1c6c51717f5084e05f8c3509d6135442380b70c3e084a1c5c4d117061b021bdc4e1144d020e1fe877f10c21dd41cb87050762020c00b808106f6228c0444379992629844dc40fb857a0cb445d40c7892a0e2c503846f092a120c3fa848f0fe6125c3f8838b09f62ebc3fc85c90d2e2ab41b187f702061bdc30080c70186243c35a40c78d2e1fdc27d86f70c021fd45d787f90b922ab41b1890f18ad030e34b84fb155a24ec3fb841f08c6217c07d8525018612ec1bc8867018d0e2e24b87f1091e1fcc24187f5092a0e2c0ecc7ff0e36076436b86d9079e13e4478438b8ffa123c3f984830fea107c24b87f108de1e443fc8ba110710b165bd83d90e7d016e1f1820900b507de0f986ab10b221342b1892c83eb0e4455e86a915b6037c0fa81f7058909e63548391167609e456780dc86f718344ad437793c2269a1afc2a706b30c5c3ef429396aa1f1a147c471086509661498259051e16a21a7c55b06d20dbc33142f7883e0bda044c37b06ed00f601e83b101120442071c72701c61cb206ec391173e118420d80dd10c10d3624c8854865f0cbc2a1433f897212d429e433b8a222a72197c4b30a810c662678432860310cc20c8417108d0be61438c2285070a0c0fc42f7893231b209ac6c906160b0c09a412b882e135c21940918252024409542f58d921c0a177c72906e50bb615488c085d7075408e422b8c6e08aa045c63707261dec3bb82eb1162195c04583fb0e620cd455542eb8c0e185c53e8a9d0f010ba630b865485cf2074001880485ab0a9c43e429b8fda0a2e00187f4847f114411f844a8503081c11d413d8d7204f2138c6c90ba5097e200865c847f107c25742378a1e318a0e9c5d70c6e074a11ac5bd0c6e1a844c5866b15660b7c4de865e83a707cc0e9422f90fe251a116c207128d076624f85290dd6331c453418383060cd40ec4131857a0cb4364830b02622192114c1870f25089653282d505c1086630685c9159a1b92100c41f093211320ffc4a5098907962f785ec83c7303461d41d981b6058c28c816c83a72f342868aa6839b044408782bd148e23cc170818f017607320dfc56b059a1a4a054c0a9127106ce33e8a86836318042c38583046a195200cc50d1311004e0098019043d06962f1805904e625ec11f41778e920aac10c873f01ca038c17041718d42323a0acc5db0f61046e01f811a82832f5c46c8962827f1b24193898b011f08242f0808e827b0b245e4413b89322ab208fc5e10c4104762b58890818f1414063411b8d2a32c208bc56d18d103e62408391188a117c5cf877f01ba2b9207ac4f5119903262538cc280c3018402f82bd1365030e5d98bc70899025e17b8b3902ed023e17e834112ce21fc4a740698ada17fa033c4c7099500c6279855280570e6c2d840298aca28443bf8ae48047025c015802900b2008c0ea8c3d0602025c014805900d203540798117005608c408d805312ce0d8401181b503a60754113828100f60d3411b808f0d06047c33a8c03006206cc14d86310382019c0ff89d51049019e23a8aa507220ba2018c81d103e208c0d887e4804700ac014806901d6008c007402980560c04018802901e61ae448880c9111e10fa014c02b018603e4075811d087e047406180f901d600ac01481dd001d00a60618c2d060204bc0cc817d037e00ac07c80eb023a310c0148067090e025c1cf8031050221fc12085e507760fd420883c90796003c0ec80f5045a1c642a184df09ba1f4207ac33f090e191414d825f0a860c6c26f80f4823b019c0618097073e00c4180828110fe00a4216802b001606cc0da81d5023a04ec0df8c2d067e0d3414d864507960e3420883ba827700c4180828110fe090401581d503a600a403380c301f203ac2d9842d012e07044b4814106320c9c1a1835906be1ffa08ec02b03aa00c4180828110fe04fc120406780620c04140887f048200ac04b811d03aa1794180802b0186068409780f901d600a4216811d12d204ec18081a1025e019c4b381590ce104ee0188301050221fc120802b03aa16cc04b81c1140e1fe42ad8408823b00ac0618301034204bc01680f901d6003a061c03106020a0443f8241012e00ac0b8813d059603ac5c6888501920bc445686810cea19fc061833b0c96047425585e503b6162412c85ff064a281c09d411d80620c040b8813d01d60a04442807b0012047443f8241005210b401584ad0bc60ee40f282710e2905c601581d500620c04140887f048200a404b85e509560504193834306760b9c46287fe82830bc447b80d50d661fd45f587fe827b003c04b802b038204f2018c02b0382025c100803101d6003c09ec1dd03b21fe448587de806300c419d8343064e025c3ff89d90fdd04ee37b811989fe039e27983ce8063032418080e7115a00c2073c02b005a08045354031819208145eb8301025a11bc01480310602241410081e9012e039c5f3813d0f9903d63e98aeb0fa1039e0158225060208145eb8361005a08041398a070232003c06187c880632dd43408301005603241028bd7044a0d84096846f005a02cc1148029006209cc50381191032265440d403189be0a2c18f86f301ce21ea014c3010276) (ReplayFast.packedGroup 6 0x1a842e281f3000a0af4471832705c223cc00086310e321c4c63e850d0fea11ec0708b57065607240e1872705b20a9419440e592821ff206dc1f302e100d60f988570ffe00d43db40a389ba25dc38f40818e861e64319865106f60b04567854080bb06340408087044100d602e86a10b8a07cc00282bd11c60cac19382e111e600043188495006a1c4c28680db0212088415380e50fbe1b3c63e8323014500d600284950d4207cc15e82e101be171406a88e306560c9c42b88f3060e000431881770a1a062c35883ed0e2e1a24367887308da0ed41c7839d0b420c3c1d0849b0cda158c0828107007600d421c4107822627440834105892a05f408281090a76266421a821f0a0e207c0e08a8e831712542e28719105218cc4e886c30e7e1d0c1bd877f0f321b04326864f05c60b020bbc005092a1a840f9805d0b8a0af4471832b05c223cc000871901b6039624a800103e617140c58109044218cc15386510c9e1f7c29e831d0fa21b04270886081b707cc4e88541156a194400a843880bb1a842e2800512820af4471832b03e60b84479800100ba036c3e1405d81ca0af447183270d4207cc17080010c621b3c38c8c7d00b9039635085c5000a0af4471832b03e60b8442b88f300021f1406dc495030e29d40c381f30c66274441f843910c20ff41974005857a238c19381f310ae000431880050ffe1c6c3898529057a1a84170805d8f6e037c3fa400583e6215c3ff80050ffa06840f988570d420af417080d5000a238c19380010c621c6c389852700ba14a428685c50d9e1c3c3fa867501c2105423a8bdb03ca17f43f88599095619cc36680db0c0227843fc88c3191a0714524857881b71bdc266831f13221f7c05982a71732049a02ec71b0fe61ff436783770ff20c7c1b987de800b0af435081f305c200042e286c3146e036c081817100ba2b4446d86e51596295c5cd864f0efe1e1c10e80150e921d5c0e88005035203942d084570ce5017615e82e101aa085c38d87f303421f1c25384fd0196155c2258127076e0254012805c82e3215c3ff40db8d4207cc42b80010b8a1ffc0f982bd05c2238c195832711e618c40f986330f6e295c3ef89d101b62b445cd886081b71c6c3898529063a028e3da80df0f99000605180db053e068400084a1075a0c9c0b887ff0a521bac2a885550dae1b641f283ce82e3036c14f80010942074a051c0db053e0004250871b03a61ffa009c12d014604ba000c29f000216ec2e281f303c6088415384b907aa1f7c151821f0382036c08186a102e221342ac866f0ac603840bb87250026007443487f9063e12d440c41e3853e036c08181f30b8a1a8426285a30806196c1d381e30e7230e2262c2a70fbe000418f87fc89731f7c18f882887ab07cc2e286a1156100060f985c50d42168c00083d507221fd21eac3ad03e61714350884d02ce100c2d180db02060a7c25c82a30e621e3c15381710ac20f5432a861318d62b4451a43d58ca610141ea8ab88973100c32b865b0c260e9c202873903c5100e1558ba68003036c2e281f302060eb4350884d02ce05c42b1866f0b76087c11082a7055631dc151872d0e961d5420180e500020742201c6a10b8a07cc11082a3075a21340b382ab0e5a0a9c3ef821f038205c42b185590b760a7c07087270026007443487f9080612d63f9837d03fe2e143d744778d321a3454d887488071fd455887f0853f05c433386a1053e11bc2018aa70a1a1bfc0f985c5109a168c06a838f090e1fcc42f84718d621ffa232ca1b0fbd100e14f847b0fe90eb62e28ab685b30054110872715de1cb2160cbb70a810a7e0b88667053e24fc13586e4853f16ec5ee87fd08ca05c433685590b8a07cc42680d501b60c6c18f87ef0fbe294c50681f714a61ffc01f86f7099a0a7c0e0859306c610cc3f9837d088e1fc40c780390fe90a7e0f985c516ad07de30086290806195a0c7c49d083e1ac442f8b690739036e0f985c5109a1edc35083ad031e12542d182c101b605c42b18ab705b209ec2388393053e171c02084650ae611dc494801d03ed0eb60f985c501be21320c7c7b7031e0eb223bc08711fe004c390875303a1063e0f985c5109a05c455b89d108ee036c33385630ac2125c020879d0b8e041c08982a3031e07dc00e83b307f2194c43084d90dc50eb63db83ad092e11da1d6c5c50f6e07cc4e884650ae6085c23b8171109a0e84020879d0b8e15642b080db053e179c15181c10e5a1f7c0fb8777002200741d68bdd07f2268c2c88c1d189e218223bc5c503e6274435082c102e2168c426856305b20e4c06d82a30e8d11c63ba877b0e4a1cc400989ca88cb16ec3fc42d98f3a00545414107820e041400982d904f624b2201c2a70fbd022e2ad86370d4e2474421833b0726022c3bd87770eca180c32a865708060ab2231c8570e0207a465a4445854e2a521e4c72305961a4a047c08f0791110e154825e81eb1a5c07a43fb894a20e208ec41f08461c8c1cd8b15023909f632e827d0ca907c627883ce82db170431b83fd08060fec19d816d179a197c37f81f10cce19a43628aa90b3a1dfc1c68a8082db170431b83fd08060fec28a851914f615844e68a7d17f9058e28c8335149a058c0ae816c8883146424882950e6110fe06f8ad5182d0b4605382d08837037c23b810e83af075c3ef43ef96d2))))) (q (q (q (ReplayFast.packedGroup 6 0x131c2aa41f183e21fca319c4c708e216821a6c4c708e20d322f6c5710bd918be516848b0f7518b62c0859c8c57014c314c347068a01ea026c009009a08ec016812f024a128408046258ae20d0c2cf462189361732307c48708f620722e0c7b70496061c08944e3865e17041f940638c3a138c031836707c115ae20f849908e2131c2b589388c17128c1cf46038d36282c2e88611054e280c02e882c8bfb143406a88ae8bf7032c5bc45f58c0218540ed858c8bdf13c443b45ed86921672105c0cb0416112a2e9c481129100de0448861006e006c4e445cd883e0cbc1f988ef02f22a7c29a45c78c6214342d045c182f214d22dfc6310b350a3e20a828e8b7715b42c785a10b62131c1cd409d881602722dcc4150e9e117a284c1490ded04162d081050b3d03e61c88b3b01f105260a48508831f05240c740d38292034a035c14900d505160a48144828705240a141478292051a067c0cf0f8d06660cc87c68a0b14143e345038a061f1a29ac6f90a69168e37c86488a6f1be429b45a18e1a1ffa2cfc7110ffd167638787fe8b371c4c3ff452b8a561ffa2ccc71b0ffd163e32087fe8a5f14bc3ff434b86961ffa1a3c3470ffd0d161a287fe8a5b14b43ff45318a621ffa2c2c6430ffd0cf619e87fe86870d0c3ff45838e161ffa1a4c3490ffd160635787fe8afb1b643ff45778dae1ffa2b8c6b30ffd15be36d87fe8ad7126c42d443f8d5a10fa07cc6a901f1058e35381628ac71a9448b416d8d4605b217ac6a705e9158635485b88a9f156c64642258d5a0892061c4a50185024600480908a9b175c590405b8046016a242c49513cd009e011802682bb1a9c0ae442f890a10ba2a5c69d13f50dde01f837686ff17541bf42d58b9a0b52222c5cd0889050617f81408a931a7c5fc4321802e0c8229dc6bd0e010b5e33282d6892f125c47f45398d2a2bd2244c489124114a630385f48a4f1b7c42440698dba01a2171c69705c5100e34c840283cb075c0f2408f85fa023a292c4ab0a99148625586fa8a1f15a4662450b8d323102056c6d1015912d62b484b48a0f1a5c2cd44fd83ba163a13fc27f186113de35c897e844b120c06f8224815b188c5df40ab820202ac05643c588ee0f12048c0c5012113863918a6289ab18c44c387fe89a3149c3ff44cf98ae0ef20fdcaf903f507860bc812c80d3078403444c78a521ffa262c68b126d0176267805c8973108425384f10899067e2558055033e04ba23ec51508fa278a25ac1d3055d06de0db85fe80db09bc134806300d911e64148003100d118e1638c4c88a713dc3e340498d061a343648462804b033417f8049025e293c012867d08a502a629280a909950bde35082f6814b149405244698d3213e446b44658d76236a20ec32d15110fb63fe824d98be1fba09bc3090616093409b83ec820f14940834417891e1b52125c0bd0fe509261968c50803f19cc2bd801f083a105a0b7c2490496211a07fc16f14f2080407f44578fee269a0c9c193094203c2224c29d15cd10e633e868b0ded10c635e8430886b24043f844318c2a1c7a20cc3e703a1105e0e38726812303ac0484409883e126c5b4440386fa07fc18743ff802618f21f6c3c70ec10f66029801316c90f5626684e50896032e06587c6821f213c08743c58d320df444480c508462a12192c6b50649047654585df0ace2d7c468811c841713f43e341e5841607944c143b588f22d9a0cdc19b0f8d07b630881cb03da292c30489ff185207f212dc3030fa906c61b189cf036106f60de825a875b281c4d343a78af615e40e781c716090dfe1fe849107650d3e34d8a02865f107c44b4325823e326400743238d7e181438f4237846e211a18fc6cb0f650c76286815686330af450e430f83ae119206cc0d9016a0432183c72308a10486090855684830ffc1204301801a0b2c65b42e386fe129427d844885b30af452689f8858b106405c843485830dc41a742b993de15fc484857d0c1e10c42af830084c712d43ef425984c6096215acb850fbd0ace1318c66855f2f643ef42a584c6268214fc26308d10a4665f87de84cb2f0c3ef425b84c60a4206dc0db0fbd0956131825a84a718ac3ef4251951a1f7a110c9230fbd079612887de83c70abc3ef406b84c601aa0f0c2550fbd077e131862e83a718943ef41d184c618b20e4c2b30fbd071613181e08353098c15c418f84c60c920c6c6290fbd062e0ef87de82ef0ad43ef4171886a19b44ef41598076222a0a5c04102b2088413286e482730df44ab88bd099a180433d83fa820f12842a841058532191a06dc57104a5028e2aa855107ca103a04fc30300f206440784081847608f402c85e4809f1ad464c83990bc2047c027800e80bb105c28886c7078a1a6c37f863b141e058416289ed063201741ec853f0e5a1d143a6801b0296027c3938577027101762488b0e807318dc0004035818e1eda002c2bd000207cc2e286a111e6238c1958005006a040c06d810500ba05c450480390ffa1b0c0514039800a00d406d810502e21a842e280010f8e1fcc04087f10072041c24e87f4810307cc15e82e111c60664479832b0206017406a8857115200cc11087fd0d860aac04041718d421714237848708f61f1c083c7f50fe61ac40f982bd05c20354065841f031e10242ad87f8820b0014072831f000a03943ef80db0d9e) (ReplayFast.packedGroup 6 0x131c250896d032618cc3ec80d3079e002c02682150b1d01be00e801f005205341a387b7004628240d08b4f00be1fd43fc87f30c2204ac3f84027804606841a485470a8a009a014c01d11f616645a7806f017e00a4312850d012604843db40938b32007447d80290c4a14ac1e4801f03421484146807b0136040400f8029034214842cc801d11f6189429583c9051a01ec049864d00de1fe45a787d50fe604641948cad0fe1046647d80bf0fea13fc2a283cf025a0e8c06a821d063a1fc2080c4a709f6155a04ac5850c5900a6014801d0b3223ec03780bf06361fbc5a787ed02420af428687f50b3e19243ea81f30b0100a62cc801d11f601bc05f8b4f003e1edc0d08361054a00a425383ad09f6141c0c28557020201ec1f3840f025a0a341db893d0b3900a62cc801f00de00743db81a106c20a743fc88fb14122d3c01487ed062a26bc3ea406f8ff2007418d87ef169e007c1938343068e18a41aa807d029a285403787d50fda1e0c18c406f91f616643db806f0c9e131c25086330fb218c43f683cf0b1e00043ea406f8f6e166403784a709f6141c2ab8101012a04b2037c7d514122d3c3f987f5054e01ba014c09b034616643db863902ee1fe414e87f50fe601bc3ea401f803a23ec2cc87f902320c0c17e87b70432282418d835106b61fbc05f8029075a13ec34b814d142a1fb401a87f518a2007c286859b0aa617dc20c401f81be184422e801f082619b43f88579094a2b7a014c599003a23ec1a880bf06361fe408c8a090fde0c0c3db82fd0496065450a84170fda1fd43f982bd0656037c20a8157063e00a20cac7ef02b31fb462887f48233007447d859902320d0c17f8625017e1edc286821902431fe43ea81590fe9046600e859911f60d4405f8305003a0d4410c88fb0b321fe409081190b3d04862c081950fd904661a8801d043223ec2cc859d024204643f64121894e0eb427d81210bee074208cc7f9003a0d4447d85990b3a2824295814d043206541d18585023201ec19487f30fea1fc45a9812a84332d3c00e41958efa096a0a6c5c90ff1035e6438110804f068c6428553004e0fc4035401d803a1ff205fc4710c85007605f801d05fa03f429080d7039100761a580bf0ff2007412640d78ff217241a580bf0173166406b8360803b09fc30685c90b32285400e8359029a0d840d086ed03461edc13a819512de307c46d80b90fda1fd426c866b0cd21afc3bf80f911d209543248759043505362cc85c901af0a741f6401d84fe18342e4830306b21edc4ac88db043223543d280350fda19ac334801d038e1c9c05a80d7029a02821f6c87f0a56166c318890c84ff0dac13f418f867a063a1a5c33d07da1fe213fc27f14690c2e52b87ee84ff186c1f540ff893213e407f413386120c2c123827f02662be21a4c30307b105662e8848303960a9c30887830c822eb4336834a817f1ff43ea87f9069205640e5861b0b32230c2c084450c6202fc232859c817f186c42282a7067a0d0c40080bf05dd0ffe24f8cc682b305643fe43a589a20f3a0acc7d502b20e943fc83ff085a0ea21ffc1cb0fe613ac62d4159874a1edc3fc81590ff2186c2cc87f3192a1fc40e585d118b6095e266825718c90fae42287ee874b0d243fe43a38b0215dc2c7859c86931fe43068845062d0ca62058c64828b25f43f740858b32068417f834306c215c40c782a50ade0b1c45080850c9a03ac0a243158b0218a431e417b8a5605ea139c49901fd095606f85d30902324207fc4c70ad603fc2a8419780521e120c2c09307fd04ae2398369082a2bdc0958c2b032d0236268855280bf01642558aaf04e5007e15e80df08ba1184334866d003e15e419483a50746017c15481850119087624585c90ac1065626384710ade18cc0ca859e82b3129c0ac820a842718c410240b989da186437440858ae215bc102834904aa0c52037c6110396174423a85cb13ea088c304857f13fe005c03789ad0e4a135c05c89f280df1cd43d3804500de021432c415986c6086205fc5d10396243430d88c318b6123c474898103da02fc3508159143e08745258609143a26c4109434b8d3e174446189ff0cc10bce2c785fe853316042bb85ba840b15bc2f6419585320d2c03d40fd8686166417e80230ae206543768205110a0bcc26282cb0c4a131c07e419b8ae216640cd834305fa0d8443f852b0b3e166c34585770b2e246a090c3eb07ce048422540cf8a0a1a5c20f893b09c6033c3698c9f001d17e62fc85f71325194619e859c8c9f13cc0d081068c9b1344312464b8b7a18dc48646498d42263a2dfc50d0b7d191e0f586050c2604da12ac25505e518e6250863889c310841e742638fda32f43db42398fe60df423b869903fe098c0eb82b5055e138400741ab88fe11d40d542318b320684029862906c221fc1588239046214ac2cd89dd0c8e2cd42bb859e87930d0c2b8859c84a315a40eb82af079209421fbcba5069e27dc4168a050e7d018e1fb80628c8b14ac43f4643898e167a166c2cf059a003a1bfc04106fd06de2c0858f0aee06dc2d841df8ace16041e081df0b1e15dc2d3863307351906020899e8c7b16741b08585035114861a1859906c10c7618e85208513002c563828916650c4e1898522845b08b45eb42fb81aa0bea2e6c49b009e1732260c4c109c5111e2238b4a8c73)) (q (ReplayFast.packedGroup 6 0x281c27d84570652154415989670a6e01c6152836080cb001c3fc808b184a1ff43f880710fda01943f9869701821fd40678a6f083e0cbc271849b01ee13d454f8bb301a103063fc8007184a072c0a6869b0c22145423d88e918e218ec45580c11759019615387f90396001c0a68611090e0174026860313fe18242bf83c70a9a0bb416a83710ec218ec56489cd049e31ec03240718ff2072c03882ee81171fc40458007029a1a6c3fc86110faa1ff43f6831b00461fbc3db80350d92282c50182ed0e5a1d6c0fe81c7039e07e44cd88710e9e1fd45348ae283fb001c01187b7029a1fe430888c30af6178443886b70ab219b423e87f483db001c3fc855d0a510306176866d08b60e343a7408b8fe2001c00182d3029a1fe406087f30faa1ff43fa808b0b9903060038003029a1fe43088487009a0bb43ea87f50116017403881c7039e013c3db81830e820302027c3030ece128c192802f009d01c63fc8611029a001c243805d05da013447489ef135a28040388b2a83c313a41fc83e0832b001c196819483a315e40e782a90f1906e600386bd11b61fe207dc6a7164e03ec161845f048e1de20cac9d9000d064e4c985f919820a5c2d140cf893629540674135857a0cb407d8135146506161cc8171865a219445b80490bf904d62f88134809b136c30e804c82671dfc509412f88e215f4296859e813f28d44a08316801716040c2863106be195a003c00700161fe4583809e81db0d84193862900a608ec076812c800f001c3fe41138b0215b42c785a8816b12fc0824007800e2d3a04fc00714690256193889d0c5101ce24e8c031686027c097887f05022f5a027c0590bc20254097400783261fe4039800b009e001c0ca87fc800f17440e58a0d11f618442a6863107921fb41b9842d09be121c003824b02e1013e0c9800b0ff2013c44087fc809f1f540c980730b02002c3fc8a0d11f60534308804f006a1edc0c3883f05da01143f885e102261fcc05a80d502561fb41a182fd193902d60868111017602d402383a70e6a157c392412b81aa037c19787f48227061c26f80bd0912279452c811307ea315c5d4404f8c2223ec50687d50b02096c011831b0fda28543f782bd05da06e402783fd008a195413e81810c621cc42ce87ad064e18fc16e86cb0265013e0dc831b0fde008c50a87ed0c221fc409587f30952013a095c7f100b20af426f82c514b20d8c1b8836f0ece1fd420a8991063e04ac0e38236837311bc24384910fe6013c3f841958ba2072c30d8c5b09ba15341b981ec832728240c4c7fd0103295c04040c1890e03020c2c56f0ca105663ed80231009055e3c18a1c812b2bec43f822c80130024066879e809f23ec506858100b2013c0c28629012a167c5eb81e100f501ce00587f900e6055a0a8c339186e1cfa039c7f9184a23ec50687f90b6e01cc2ad800b141200d43db81870c2205441fe8063008a0bb432e847104f21fd2039c00b0ff201cc0abc7fd14ae2204040c36b0fdd01ce3fc85b700e6002c50688fb0c2217943f883fd184a230c3ea825b0382197414e823d048607a402989250c5202043fa407380e61fe461287d481db035404d40738ff2002c03980ed18e61ff2040c47106061fe42ad859d0b3e18c4298854b10fe07a404040ed80461fe400587ed0b6a184403980590ab6283447d831b0fde0af40ab87f3095205640e080ed073e15e41b183bb07ea195431881850c5210442ce850112790616011819d069103b634b88fb00b20c0c238841f1536046404081b9001e03b4437411988e223ec50682b710fe18a408c415992161fe20abc69d0b6a18442ad84df090e230c0e381cf14b20f6c16082c506de2dac42340738606066450480730ffa250c3f94073819601ca0a7c14f061904ae05984df00d215ec095883d148105462ad85c90c2212540c388c3038e15e441f82ed02a20e9c19080b5022505461608918825705f40c48151024a09bc13680d504ee16e2090c363051d0466298859e821f0f0c30583bc820322d412040c1925a030206bc84f148503060608ad50e6a1cfc0238a3081831254242810e813707a4172409383ce0f3a03fc4af14ed01a652685170e0d01361b78a58808b0ff455a80298b8e1952003c4870ba2137c06082c505720dbc4f7842f13ee230c4ff80070e4a211c3ae8735008a088c10f82a303fa2b842898c7a803f163c034401d8d1a107c015400b8ff2166400e88fb003e00a40058b4f06361fbc0818611009a05f437680fd06aa0d7405f80950fda00d43fa82bd1186037c32481c103d2035a026c029003e007447d8599009a0eb403f836110fe0ac4295859b0b3e27742c0407f8b32007402686970016040c27d88fb003e00a4037827306361fbc1938158809b007447d801f005201bc005804d0ff101be2cc86250c8a1482026ca09049623ec2cc804d017e0d8443f82b10a56166c2cf86750b02277437b87f519121fca026cb4f0c220c6c5048599064e18a40ca84c70fe6173c1ff87f0801700a400f801d11f616643db80230342002c25383ad09f6155c1f385510a56131c02f8349081d002e014801d0f6e007c3fc8599034223ec00580bf06c221fc158852b0b36167c33a858113ba1bdc26687f30fea08743f8807f09dd002e00e801f00521edc0d08023141223ec2cc8347068a0d4c037864f08e2) (q (ReplayFast.packedGroup 6 0x177c4688303078a022c0ea80b10e4617bc0b48469079e089c089408198e6020204fcb3700e7001c03980bb013e129c0d0859901ae032c34888c7059a1fbc42288930c0213340d98551016213440eb80d88197001c2c085670d32019c15a82af01b2075c391869308d2032a06cc0070ace1a642c983c1179606dc2d2829881af001c2ef81db03920c0c121862b06c1033e2be80cb8aee0f3a05dc007177a234c25481d303ae02c41f74073800e1fb435e80bb0faa032c2538a73146a033c03982bb0d22231c16687ef117a0cb43238856819f001c253869903ae062c0588723181d01ce00387ed017628d425385670d3201cc2f780b105ea0c5a039c0070fda1f5453986bd0ace1a6415a8593179617a41ac87ef117a0af419688570c2601ca065c0070ace1a6400187f5083e127446380c9083a1fbc1668c970dbe312c18780b1089d03260038567177a17740c940bb800e159c34c85df11a2076c14881c906060ad44708243040e080c0298bd700f602c400780e9025212e424e828a803f007c3fe4067800e1a642be84d109e21084033408b800e159c34c80d6803f007c064403d800e159c46985dd0382226200fc00702061a643f680c7142a03142eb808b0196166406c87f10082033c01e87f504e6258400f403d8082037c2e9892f039a044405d817f02a1007e0038041018e1fb40818699085a0d342b5827301fe0e3c06a84f103e200f40e682b5003e1fba06cc0070fda032c2c085d7018e085c2b38bbd11a6177405b86010382296c15389590f4a315c1378a2102aa0362065c0cb0fe2010407d87f501c6258407b40fb84aa255a07bc0070d32126420f82f70d6a038c23487ef09e20f3c08b84b50599032e00385dd0271022e3f680c709ca212c114850d0fe2022c00180ca81d71fbc52b8a3481c7001c34c8499083e0bdc5d987ef059a0302067c1ef054630ea065c0070b0228543f680c7042e159c5de88d30bba04ac3008a5b071e315c22f86690dc9032606280c90196033a06bc5910706077a067c0070b3216042b386990fda1f540638a150bbe23442fa88450fde15bc19e82cd017e167c34987f50a1a104c49a40cb800e139434c87d504521fc41be8c7304c9032600385670d321f542ef85f5117903160408a3481872cdc51a40c1800e159c34c84990a16325a05bc00703fe0ad45de40a18ae6001a048c02305fe127453780f30122241c5504097893a02c45ea800e81171fd41f987f080771d6439f803b055627f203fc7d50fea013c3f8407383d604da032c5f312be2182031c2ab04bd014607080e2803b031407580c8800f1fe4003801d16a1013633e81b309762ab200ec1b90039001e5818006808f215c50181fa803b1fe402387fd003a01343ea81cb13820ea2026c007008e1ff400e814d0d361fe4308804d0fe613ec34b831b0fde1b2402887ed00460bf450481ed1406018c3fa891f04121adc03281c7039e01cc2bc8559117e18c432b865518e20aa4617407386c60d9c2ba8a710ce60aec04b4065800e1fe448f814d0c2215fc2bd83670ab222fc318865718e20aa43a84063800e1fe424c86ef083e08041048bb312220342028c0470ffa001c00e804d0fe60c6c3f783a100a21edc17b82490fe9014600e804d0fe613ec50380070342129c18d85510fde1434432404d8ff218442e78a08803b0e84003814d0d361fe4308849107fa2b0c17682d504fa19543ea86310c6a01343f9869700a21fb401182090d6e1db400e87ef1416017c1e8806306ce14141d5807f08aa269202fc86109a62822028c007029a0ff43fc86110d36195431a827d05da2b0c24880030fea01443db8183134a1cfc39683ab07620d9c1b689cd1552218415f85410a7a0cfc25b810b021219cc0508a3e80a301343f9841f0ff218440038ac30d6a1a5c1fe82d50faa053432a82ed09220e8412d8073019602c4269806317ee2b245d287ee809b001c0a683fd0ff2184432a863505aa0bb42488b8900ba01341b48b7f038e073c3c0884707661cdc05b8042808f01943fe8047054e1fe40e58007029a1a6c3088a0906361fbc50183dd13862eb416a84050cde1e240af873c808f001c3f887fd00ca1f5402387f306361fbc02887ed01160bf409f805f10e2246c511869105960b8c007405f800e1fe40a686110c6e156c461865703a21952028c7fd06361fbc36484fb094a1f5450382bd065a01443db892713161fd462b86b50185014619682d304b601640d0812d0aa205e44ec804f00bd011e3ea80070fe21ff40a6869b0ff2184402387ed05fa0c6c01187ef0f6e00d450480bd03da04fc25e8b1106de1e043bb875b00a221c410483950fea2d241784051800e1fe430888c313b2266c0e38282808f001c3f887fd00ca053434d87f90c2203043db8035019e01440e381cf01ae1fd406f843f12ba106c1ca8af116ee011a06bc0070d360e640b881a680a3033c00387f90faa1fc40a6869b0c2223a44c0857f0af60d8c2ac855f00a21fd4493864901be0ccc3bc895c80a3178424f8399023e21741df842700a2003a067c0070ff2053434d86110c6e156c461854f1086195c32a8579038e0aa41e984051522035c3c58335186d03063ea87f1000e096c02c84ab03420c6c09687ef01aa0cb40ca804f0fea105423a80fa8117001c0ac84a700460bfc0d085250fba) (ReplayFast.packedGroup 6 0x32c1e784f50a5a04bc42885fb0ed20d1c0a140c1815e002c01f801d02f21bdc5b98501079e163c1d181bd0bfd01de005803f00c6044c27d84a70276281c1d681a103fa155c08380cb01ea2d841cd80c100ee168c2d581e9034e215c3f641138536018c24e817f01b6018c24e841f02171fb420e87ee81b70c6c00540af969e002a053c20702e501d614c81530225019e26884f10aa1018e03a80630016029c35b8066814f01d403180738016029c01f811d141a1f541e482a70bae18c42ec81e503a21fc2031c07500161edc0538073015e036c300803f023a04ec102869b0d6e0b4c0d380f70fe20a9c21080411526046c0e182bb02ca057c61d8063172502be01f83ac80e701d400586b7014e05e405780db0c021a6c07b82a70bae12c403987ef1406282c41640db807e04743ea40af80ea029c01f811d003a07443db81790faa1fc410c83631526070403240a7807e0074053810b059208340eb80db09c2327a053c179031a077c35b8723001e0b2c08d407580ea002c053858100cf05e401f871d134e03dc26880670b3e1da41888175015e050c50440a78f6e16040648b4f041200740bc87f107fa175405381518faa097410e40a7807e160400e81790306033c05480b70e46003c08d8a0d059a029c0b4825902a206c40f380f682a300fc0bc8b7305e60f3a064c15103a200ac07b842103ce046c01681b5059a0b42054c18302f2032203ac00b00ea04ec054821f0f6d04ee0e881cf032a045e06583ce815313ec01f801d027602a408b80cb0759087e3f687f50492069a054c421093202a203ac00b00ea088c11381c1169e08b410f87b8845b1edc001803f003a05e41168c970fe908b614f81b5038a310c01685af099a141411487f0844f188414d422380ea05440058b4f003a05e410e421f8fae2a4c401421d840a08643f887d506c60a9c1fe89bb00c901d600580750fda000c05b81790306033c01f801d001e1fd435a8c97059e09c43f740758016052c00e818302f201d40a8820904371fb43f880030baa0ff43fa86b5036108663ea87b706fe1fc2105c5db145d0826237883b12a6107c47781f082ff130408840c982fe06c406441bf8dbe06fa102c5d7075d080e57680d8800f0a2400341ab8462001a050c0a10355080611c8006806f028401b41ff81420c4a0fec377000d04f609e8006815b02b400341fb9702001a0d8c1b1000d047608e800683f30f1400341f781421e820f8c409000d07be20180068317062c00341db83b6001a0f6c8c9000d07ae23b800683cb07dc003418d831a001a0efc2af000d075e0eb800683bb0fec00341d5856a001a0dfc1bf000d074e1758006834b0694003411b8236001a0e8cbbd000d02260508088807f00fc00341cf83fe001a0e6c387000d072e2878006838f0f7c00341b9994e001a0d9cc1b000d06564f480068307177c003417382e6001a0bfc8fd000d05e62b3800682e3232c00341698a72001a0acca25000d0556050852282a71774003415191a6001a0a6cbab000d052e60a800682732bcc003413789fa001a025c04b000d04b60508bdc82572a5c0034129979e001a08fcbf3000d045e5e5800682232ebc003410b84a6001a084cb59000d03fe473800681f7028423540f793c2001a071c98d000d03663d7800681af254400340cf91a2001a065c623000d03262c880068183161c00340bb8b12001a05bc1d5000d02c60ee8006813f0e04003408f81420dd2045c627000d02062c5800680eb163400340658b26001a02dc569000d00ee34a800680570df400340258bc6001a00ec699000d002e00387fd00161a6400f802b007600741a18025094e166401e808507462f2c1054025800e185434c801f0faa0a9c17f86b707721fc446984a918e60a7c62e8199004a003a00ec2ff00b6129c0d0801d004a003c1068b190615016e0038699003e1f5421a837d177a12a41ea8b628077001c34c82ff003e1ff41ac87ef00b602ec01d84a70342148403a822080b7001c34c809106b21fbc17f87fd0d6e159c01d84a7034202dc00e80250736003c0eb82c9041a079406d85a30b6100ee361893f146900ae0038699003e1f542eb802b00760a9c52b890d0fde18c4102859918e60daa01dc00700560d0c3db8699003e1f542b383590fde00ec2cc80b707461fc401e83cf1796094c02d82b507a21ebc05982930382125c4228ad1138e05fc3028c6a80b7001c3d485670d32211430082af060d00f62cc857d0c9900ee00387b70d6e159c4a0803b0fe20dfc1b1803d00b602cc14982fb11d9016e0038699047d00f6003869908a6140c15a83cf019e09443d7403b800e1a641be8bbd11a60ad40eb842108a60a4c228402b800e1edc34c801f0faa175c35b85670d7a00ec1538a57174624343f784cd0c620b1c01e87f1029624040f480c1005500ee003869b0f6e1a6400f80350faa175c169805b016e1fc402083590fde28d45018893108a2b44276860500ca1dfc0a9803b13d60442039c0070d321084231405b800e1a6c35e87b70d32007c01a87d507160dec02d87f107fa2d0451a405b800e1a6c2eb86b70ace1a645de80c90c020ad43fa8c610842118c28a88df0fde0cc4640401f800e023c17e805a80171ff400f87b700e6027c040859901161f5430a85d7108a002c3f7408b800e166425385670d32)))) (q (q (ReplayFast.packedGroup 6 0x53c1334047854e180407b81e50cba12c431a83f902de31e4134401b8046002c07984a1120e2c7400d4041940600fc01d84cd09d2135c37b860101ee079422181070c6a2b243fa875113d61c1a017c205007e1fcc3ea87f10fde0a9c0208a0d17d20f22014c2ff0046002c0a98b4f0052011c0d084ab140e012c02a840b033e0f0c01780d280971adc0bc896706c206a4107828d0b51011e5a781950636008c01f803b0d6e002c0bc87f30faa1fbc15385d7008228341e4858f0c4a18c41e784bf0986079421c404189be121c02e83f6803f000c03387b7001600fc01d82d3003e00c4023804b00820d0c50683a30c4a1434034803d00ae0f3a034ca2d172a018626f87f2808308140058a2d04961fcc18d87d50be61fc43f782a7008212341a78c3b14322e4a025cb4f00cd011e0338003032a012c1a18a0d0746011c028c03d079d012e001806700622d3c1d0800b0f6e00ec00f80470fe60c6c3ea8049891e1a6c12585f30fde0a9c2eb8783069e12f44af80fb0e7a070c3c4806d181230e2023c03102a6002c3db824b0f82170401987f310da122426f891506c60fd426740319412019a014c03b0d6e0b2c14f811b02b210a407b40038006019c014803106361fb438e8057009218a403e8327008e08145048b4f142a002c3f987d50fe21fbc15382bd009626dc3db8a1f00a1015e01f803b01161eaa028c7ef008e1f5447982bd0e3a0124193862905be0b7403e805103d21fd403a864f079d00c600180670052011c38e803b02a606540248629068a068c20580310422056407b84f3011900c6024871d0b0205e403a85a9079e160c018404b8bae055a023ca09169e1c742c0803f0076002c0bc818300e605a43768049068e18a443f8057008e04ac06583cf09e613441a8804b001e10a45dc811a80af071c03580570139012638e8581007e167c1d183a4808f02dc07f40298006019c5a7800b008e00a43f68a090fe60c6c3f787d50fe226dc030402980521edc0d0819509561fb4503831b0fde0af419686c91466219418486310a1a09142a880ad01cd00a65048b4f001600a43f68a2d040a092c3ea87f10f0626a2023c00300ce2824503800b142a00fc01d8179030605a402381a106360c0c034812b0fda1fbc03b832d140e00fc07b864f009101de27980f680930e6c024813080d3002c0bc81c70956016427780138026034a023c00300ce2d3c50a87b700d21fb40058a09049628b40c18a07007e05a40bc803b0256180410b876b06361fc43f785d508860cb4161804680d31edc014ca150fda0c6c3f7824900510186196813500c20d9430b81e080cf01343fe800b0fe613ac4be804f8fde25641ac404d86d603ac3fe4029830a1fd200dc389038a04a2001c7ed0006019c00587f3141a282426f8487169e00fc2c080290faa0a9c16289f700361fc41fe85d90b8e14f200dc7d50bae002c3f98a15090e05e40a9804d0fea25c44c8806906c6006c57089d3023d01360a9803b02f2264c026863103c900a600587f3090e283401f803b0b0205e40c1807302d2282426f81ff0f6e2f5c02787f1025617541fe8601005214f2027c303042e002c3f9803f007605e41d081c7009e01fc02c897113220d8c059814b024a02dc05580e9001d019e0018067012101ce2c08585014d019e03984870ffa019c26e8ae909ce16544cb83a10ede006c0474073946a0d6407287ee80cf121c2c087fd0fe213744bc87ef0ade0cf430a85d507fa195426a853c800701dc00180670fda024403d818d0c020a6c3ea8073040a0a9c4ad87f080f7121c0c1803b02f20a6c07b804f0fe21ad421285d507fa09c408d80a90fde02c416640678fda0a6c03b800302f201cc033818d00761edc0a887f080cf000c03986b50122121c0bc818304e21ad403b803b02f203dc10d87ef084a052c29381bf0162003a001c07700ce1fb414d80af012200ec03d82050006121c3f887d500ba0ff45398b4f054e020a033c29b00ee002c057803b009a019c50440af8fda060c01d817102f2035c007829b02f21ad4213827102360b3c3f7409180161fca041c65b0cba18d430b87810f0e1dfc3bb8397052a110439f815d156901ee027804c80ef002c03d807701061ff203bc7ed0fde01dc288886481072c5c1b5407b85ce2bac23c40778fde1ff435e800b0fe6137424387ed0d6a115434d817910ae01dc138818505b228cc2d987f1050a17ac1bd808280ef1fcc51e87fc80e705e40a9819280cf1fcc3db87f112061f52031c3590215013635a817902a60e6452d81588017002c033807b009a281c0fe404d80ce01cc0578067009a1334031801d01221fd460887f0809b019c031804d059201da026c00b00ce1adc03d801d007e013408d80f70dee0d5c20980630d6e2dd406a85490fe90136031801d02f212740268c9680f71adc01f8063003a108427a8c9f023601de165800f019a07ea033c00b00c601dc506807b094e068403381fc815f002c031802b0952054c0ca81cb01ea0f3a03dc077018201ec0058a0d0b0202bc01f801d02f203243f887d5040a0e6c1fe82a70cba180437b8b73036e2d7203dc00b141a1604057803f00c605e40fc8183019e28241cd81690b5a01ac2d3840d052e32142c7862900f60f3c297859e8183002c03b8a0d007e018c00e8179093a325c06d80c10116) (q (ReplayFast.packedGroup 6 0x1c00a802312a6000c00387fd0fe21edc1fe8ac3168209aa00dc0030d4618dc19d83fd1586196c66486170c0e0aa40998aaa802b01a400180070ffa1fb43f8805100ca2b0a009c02d01a5001e012801b034212ac0038a07169e004c011831b00561f543f782a7002900ae001801b004a14941cf82ff00460684255802f000e281c5048b4f007e0d0c2b883c90a4201241468301035223640cf84c9013e034a00ac0030b7a1b2431b89f10a1a26742aa40138006001c0128b4f005e00ac03785bd0036068434e84ab07420c6c3f987ed0fea1fbc23a8415057a004c0f982a7035e30ec00a82e10066035407081270e5e02cc3b984370aca023a009c025000e0c6c3f782bd00360684255802f1412096c3ea81a500b213bc0588012805701a400340258006006c003803f0076009401182ff008228345a7834307921894318850d009200ac023860f0a6610f41e686f70b2e282430083610a9a05f44e287da808f0bfc0798141052e0bc2015c007007600ac2548cbb008e14ca024c19100e1011e17f803f0076107c02d813d1541010600d80250006012401180070fe61f540208487008e05f40cc84df02da150a024c00700da010600187f508f6008c3ea85bd00ce2d3a012c01b000e012400f8003000e01ac506831b00b20c0c0128a090b7a2d3c34e803f00761fcc3f687ef090e137c1ed804100e61bdc03d80770292226c1f2810e80f71a04238810902421fd2020c2bd02b60cac526809b008101de00183cd016901ce001860101ee12c4431829d054204044df894b06c101ae039806b00061a7431b833b0b7a0e8414d87f30fda1154251848709be08d44fb816306661cb43bb839316760f8c30b886080cf000c31b80768093006c00180070366007e18d80048037001c00d87b7141200bc1258067003e01bc3f9803f140e193401d80f70fea322437b401f80361edc0338003000e2d3c504802f049616f431b87f3091e01e4503803f00760e8418d80490faa0bf403d898b13e2007c19389910ac6133422c86f7021a18040be8ca90cad01ee36487ee80f310ec1744067800e006c3db8a09005e092c03480790fe601bc3f6800314122d3c3b5831b0fde1fd41ed806680df001c503803f093e01ba03cc02f000e281c01f846f082e01be26380bf198e18a2034c31b0fda000c030c63714661fba017c007140e015c01f81cf022e0eb200dc7b70036001c0348a09141a00fc0c3802f0c4a14343e080610a7d00be0038a0900361fcc0ff87ec80371edc0038069141200ac506803f00de115400d83c90c4a14340018631092a16f401f803b172a133437b808b019607944ee809300f2276c44287d4803701bc0038a0908aa00ac3f6802f142e07b405981e716ba006a037c00700d2282424a81870fea107c08881f108e2126c4aa4069800601cc03780690d461f0403d82d30fea14542de822b13e2199c36286c7171e23140b382f9066e26fc5cb407b853601be22a806f00d21f0403580030c6e16f403d80770fa901ee00186a30c6e0cec2de86b9000e0bf418d87ef027e282c1a783db09ee23dc1f1800f0c0204da03bc16d00eb0a9c32d406f80d201ba039ca09000d01be00387b70fe61fb40aa8a0880d72d3c0034069800e01a4035806d805600fc01d841f022207c435c84f50a0200a41e78693025200b4536406980d200e601c800280d3001c034806b8636000c3fa822b0fdd01a60f68c0b0221019e20a8196800f001c3fe404d81fa0bf4037401f800616f4247869d131627c430f8a110f2e26e2003c01f00ce001a005c1a100460bfc1a180850ae200f4290835903c605dc1108b250015001e035805d009a001c011808500d1001e02680070fe613ac4ac83590009001e001805d034212ac02680250606001a035c00300ba12ac2de842d0b3201ac100805d04ae2562035c00303661f52033c01f009a019c035400780b213bc003801280d72cdc034c359028a1fca033c1eb0056017459b81ef0406255c0c584cd0e460772010c00309d61af44c589f1037605ac3028613017a123c58d8378803f0174010801f009a1fcc027c4eb0b32224c3db87ef16360cf42b780bf0fe900864ab801f009a13ac3f9401f8006007c1cf806700421334449804e804301742cc84a5039e00ac02681dd127a0534346868908460344010802d09920eec06c8629080e304c2ce406780ba013435e8abb0d7a129401581dd029a1a3421180d1005a214c06c401f80ba007c0ec40658c2a0c5a02ec7fd009a25043f78c7306b100be41d829b005d016e00e84f708ce0d041a18cbb0a6900e63ea80390fd90156153864a80a32cbc001404b946a000c2e282a70c2a012c325890d07d61664109404b842e0dac002404785fe1ae40798963094601545e98384808300941174031800605b4458400580061fb43ea80050fdd00be00187ed0f6e1f543fa800503e6000406f822516de0b6c28b8287067100a602d83ce8037074c015801d0035007e5d081108037073422880b10e45002e0a380ef02f5000e001801f00ce00c40058023063600a45a7802f140e015c0d0820505fe00fc3f7801b0792163c028401b80161fcc3f8848b00461f541538057007e00ec35b81790d361b244db8041058a011c37b84f3079e17a400d87f5082a048c219836300ca070414f842b02360aec33981f7035a) (ReplayFast.packedGroup 5 0x8400a800900aa085c00387f100720bfc51a8003022a005a010c003002a171410b8009000e008431b85e716a20a9c32b86010ffa00ec01f8a07075a1bdc00d805709e600a2010c003002a001c35e802113e2146c28e800308aa1efc2e2869d0fe21edc1c88abf14562cec5fe873f07f21dfa010c009002e030a00ac01500421f5401180030ffa1fb418d80608043005459b8b4f00061f543fe80211661005600a80030c6e001c22a87bf0fe21f543db8b4701be1fb417e8114802f000c35e86370d3a14ec4f88ad115962e6c00b401f818e18bc3de401782d626d200ac0090faa005c00f8025004601a400a4025800618dc00387f10b861fd400480350f6e005418d87ef0d9200943f9824b131631c40b583db1372284403c8a60804b00fc01d849909f60eb420f8bb3089a03dc05280d0802b00543fe401f8006002400b87f50faa2d3c3fe86bd003e262c010c0230fda0cb418b401f800600245a787fd0d7a001c1ce87b713e2008428687f30932107c5c38062802f28243fe8a35002b000c30a86bd0c96262c4f881bb05420aa40b584b30e62147a004c015000e002402e803f141a2d3c1e48631002e008c00185bd0fe21f541fe8074802f002400a805d000e254c50487b7030e00fc50685710686167c2868007156a1fc2004c05d003e000c00a805d141a001c3f88a09004a0c6c3f7830302060ff424887ed042e2d3c2de869d07b6332401583470c520d1403e8053033a00243fa83d9095a0ed43848391085a005c4a6804301121ccc41f81810e79002600187ed141a0c6c3f782bd141200fc01d847100121fcc26f853d0a1a168408289dd07960f34284400990fe0c0c3f68009093a025c05b80ec8057000c00387f107fa12445068a090d3a00ac3fa83b50e120e4400b894d005a022426f82c50f3500b600183fd092216f41eb883f08921972015ca0d007e11c408c859f06c214346034025800612443f6803f007616f43db8229030e13340fa86f70fea18042388044803700ec09583e90271005601280150006121c2de80070fe200ac3db8b4f00ce006c3ea80230fd900ae00387f107fa12245044025802a009421887fc804b005400186a30c6e0cec2de8487000e1ff43f886bd09ba28a429d832307fa05843bf865b11461d8c13d8c6b010e0ab200ac7f3002a00ac0038953002a0094001831b0d46001c1ce87f10f6e1fbc36483fd130a107c35c8a03141627c4286846d141203540c38493107e2d3c1ed805e804b1fcc00a80250057000c003839d16122612012c025000e000c62386a30ffa1fc43db80350faa086435e83fd071627c428c837b006224ac3028036804b))) (q (ReplayFast.packedGroup 4 0x6637080190312063c0018303000e1fc42e181a10171006600187ed0d3a28d40e481db06b21fbc15e830303421664076897d094e1fca00bc0030b861a741c8847f04c20b5c16e8c59064e19b400c859a801f005400b800f0023000c004803d0b32001c3fe812d007e015c07b804d00520eb42f3812a801f000c00e8009002e1edc00a869d000e1fc43fe831b0fda1fbc15e800f0faa23cc39d400f80061fb418d87ef057a166402b803f000e1fc400f869d073a0084193809505be249c00880d50fea15ac2638471071211b408284270372003a010c0030fda02fc3fa839101be098c2df8b46803b2d4400bc0030b7a001c00480150d3a0e743f887b70042005c30a8959195e1b945cd87f30cd20d3407c87f4802f000c01080150012005c01e800703aa008c3ea85e700061edc00387f10b7a007c34e8599073a013c3f9801d069a1fd41c88b3b17fa28ac105840107f20d8c06e80810a1a1a1c3124023868616640e480fd05fa0d82010c017001200540cd804b0fa9005e00180070012005400f869d0b320e743f887b70fda031402787f3069a1fd41c880df15b2098c00b8b46803f000c1ce87bf069a007a00bc3270b7d005600480150042005c0018217000e0e743f887fd00720c6c17f87ef0d92000c08a89f10fea14344ba40178006) (q (ReplayFast.packedGroup 3 0x2c0624001801200542cc8007000a003400187f10ffa1fb43ea803f03e600043188633002d00360048015001e00143fe812d16a200640018a09007e166418d83030356068400383470c520d141a980130202009c37b80f713ba02ec26885a104761a0c10a84cb001a050a00cc0030b32015c01f80070606085c0d08103073a237405f8361081e1fd443f82b1014214ac2cd859f0146154c4ee8681094e133400d87f3046610544a280e28027000c02b803f073a0d342638471094203c404c810518ea004c2238128800b002400780150006166400387f10fda00643ea800503e6000419e856f0c6202fc00bc0170fe9) (ReplayFast.packedGroup 0 0x9002a003c00080110dc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h32 h56 h58 h60 h64 h90 h94 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u96 := (R (R (R Z4019 u26 26) u32 32) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R u56 Z2030 56),Z2753⟩,⟨(R u7 Z339 7),(R u7 Z1145 7),Z2232,(R u121 Z2936 121)⟩,⟨(R Z545 u67 67),Z1428,Z2372,(R (R Z3233 u64 64) u191 191)⟩,⟨Z762,Z1754,Z2568,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2096 121),Z2778⟩,⟨(R Z410 u137 137),(R u56 Z1186 56),Z2256,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z584,(R u96 (R u94 Z1542 94) 96),(R Z2406 u39 39),Z3317⟩,⟨(R u96 Z803 96),Z1818,(R Z2618 u179 179),Z3774⟩⟩,⟨⟨Z161,Z1021,Z2150,Z2843⟩,⟨Z458,(R u57 Z1251 57),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨Z638,(R u96 Z1585 96),(R (R Z2460 u64 64) u176 176),Z3385⟩,⟨Z864,Z1869,(R u56 Z2654 56),Z3953⟩⟩,⟨⟨Z264,(R Z1075 u69 69),(R Z2195 u171 171),(R u57 Z2920 57)⟩,⟨Z509,(R (R Z1365 u28 28) u155 155),Z2343,Z3158⟩,⟨(R u7 Z714 7),(R u96 Z1657 96),(R u57 Z2499 57),Z3524⟩,⟨(R Z911 u90 90),(R Z1931 u166 166),Z2683,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z2052,Z2760⟩,⟨(R u7 Z343 7),(R u71 Z1161 71),Z2236,(R u121 Z2940 121)⟩,⟨Z551,(R (R Z1469 u30 30) u157 157),Z2377,Z3247⟩,⟨Z773,(R Z1760 u97 97),Z2580,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4145,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,(R u121 Z2109 121),Z2797⟩,⟨(R u65 Z424 65),(R u56 Z1198 56),Z2264,(R u57 Z3013 57)⟩,⟨Z595,Z1564,Z2414,Z3322⟩,⟨(R u1 Z821 1),Z1831,Z2642,Z3823⟩⟩,⟨⟨Z178,Z1028,Z2164,(R (R Z2856 u103 103) u120 120)⟩,⟨Z477,(R u121 Z1276 121),(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨Z652,Z1592,Z2475,Z3424⟩,⟨Z876,(R u101 Z1891 101),(R u60 (R u56 Z2658 56) 60),Z3968⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1098 u30 30) u150 150),Z2220,(R u57 Z2924 57)⟩,⟨Z520,Z1379,Z2347,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),Z1726,(R u121 Z2519 121),Z3613⟩,⟨Z917,(R u101 Z1936 101),Z2700,Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4064,Z35,Z35⟩,(R Z964 u67 67),(R (R Z2061 u103 103) u120 120),(R u56 Z2766 56)⟩,⟨(R u71 Z365 71),(R u71 Z1169 71),(R u60 Z2240 60),(R u121 Z2944 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1474 94),Z2385,Z3260⟩,⟨(R u96 Z790 96),Z1773,Z2591,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1008,Z2135,Z2806⟩,⟨Z436,(R u96 Z1213 96),Z2276,(R u121 Z3037 121)⟩,⟨Z599,Z1569,Z2427,Z3328⟩,⟨(R u65 Z840 65),(R Z1843 u164 164),Z2646,Z3866⟩⟩,⟨⟨Z183,Z1050,Z2168,(R u56 Z2869 56)⟩,⟨(R Z487 u90 90),(R Z1282 u90 90),Z2332,(R u121 Z3136 121)⟩,⟨Z663,(R u96 (R u94 Z1633 94) 96),Z2484,Z3469⟩,⟨(R Z889 u26 26),Z1905,(R u60 Z2662 60),Z3978⟩⟩,⟨⟨(R u7 Z314 7),(R u94 Z1119 94),Z2224,(R u57 Z2928 57)⟩,⟨Z526,Z1388,Z2356,(R u94 Z3197 94)⟩,⟨(R u71 Z739 71),Z1732,(R u121 Z2532 121),Z3639⟩,⟨Z924,(R u101 Z1940 101),(R u37 Z2716 37),(R (R Z4022 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4112,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u57 Z2074 57),Z2770⟩,⟨(R u71 Z369 71),(R u71 Z1175 71),Z2250,(R u121 Z2980 121)⟩,⟨Z576,(R u96 (R u94 Z1529 94) 96),Z2392,(R u96 Z3294 96)⟩,⟨(R u96 Z796 96),Z1799,Z2606,Z3754⟩⟩,⟨⟨Z157,Z1015,(R (R Z2142 u58 58) u170 170),(R u56 Z2813 56)⟩,⟨Z447,(R Z1231 u120 120),(R u37 Z2287 37),(R u121 Z3041 121)⟩,⟨(R Z620 u5 5),(R Z1577 u32 32),Z2435,Z3359⟩,⟨(R u65 Z851 65),Z1861,Z2650,Z3943⟩⟩,⟨⟨Z187,(R Z1070 u69 69),Z2188,(R (R u56 Z2882 56) u184 184)⟩,⟨Z497,Z1358,Z2339,(R u121 Z3143 121)⟩,⟨(R u94 Z697 94),(R u96 Z1641 96),Z2488,Z3500⟩,⟨Z902,(R u37 Z1910 37),(R u56 Z2666 56),Z3987⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1135 7),Z2228,(R u121 Z2932 121)⟩,⟨Z538,Z1392,Z2366,Z3211⟩,⟨(R u71 Z749 71),Z1749,(R (R Z2562 u58 58) u178 178),Z3649⟩,⟨(R Z938 u3 3),(R u56 Z2023 56),(R u101 Z2732 101),(R (R Z4028 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,Z947,(R u56 Z2031 56),(R u56 Z2754 56)⟩,⟨(R u7 Z340 7),(R u7 Z1146 7),(R u60 Z2233 60),(R u121 Z2937 121)⟩,⟨Z546,(R u96 Z1437 96),Z2373,(R (R Z3234 u64 64) u191 191)⟩,⟨Z765,Z1755,Z2573,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2100 121),Z2784⟩,⟨(R u65 Z415 65),(R u56 Z1189 56),Z2258,(R u57 Z3010 57)⟩,⟨Z588,(R u94 Z1546 94),(R Z2408 u39 39),Z3318⟩,⟨(R u96 Z804 96),Z1819,(R Z2619 u179 179),Z3810⟩⟩,⟨⟨(R Z162 u3 3),Z1022,Z2154,Z2850⟩,⟨Z467,(R u57 Z1253 57),(R u101 Z2313 101),(R u57 Z3112 57)⟩,⟨(R Z646 u69 69),(R u96 Z1586 96),(R (R Z2461 u64 64) u176 176),Z3386⟩,⟨Z865,Z1870,(R u60 Z2655 60),Z3958⟩⟩,⟨⟨Z267,Z1076,Z2217,(R u57 Z2921 57)⟩,⟨Z512,(R (R Z1366 u28 28) u155 155),Z2344,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z716 7),Z1712,(R u57 Z2503 57),Z3546⟩,⟨(R Z912 u90 90),(R u101 Z1932 101),Z2689,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,Z2055,Z2762⟩,⟨(R u7 Z344 7),(R u71 Z1163 71),(R u60 Z2237 60),(R u121 Z2941 121)⟩,⟨Z557,(R (R Z1470 u30 30) u157 157),Z2379,Z3257⟩,⟨Z776,(R Z1761 u97 97),Z2588,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1002,(R Z2112 u97 97),Z2798⟩,⟨(R u65 Z427 65),(R u56 Z1201 56),Z2267,(R u57 Z3014 57)⟩,⟨Z596,Z1565,Z2418,Z3324⟩,⟨(R u1 Z823 1),(R Z1839 u164 164),Z2643,Z3824⟩⟩,⟨⟨Z179,Z1032,Z2165,(R (R Z2857 u103 103) u120 120)⟩,⟨Z479,(R u121 Z1277 121),Z2325,(R u57 Z3123 57)⟩,⟨Z653,Z1595,Z2478,Z3427⟩,⟨Z877,(R u101 Z1892 101),(R u56 Z2659 56),Z3971⟩⟩,⟨⟨(R Z298 u69 69),(R Z1099 u150 150),Z2221,(R u57 Z2925 57)⟩,⟨Z522,Z1381,Z2348,(R u94 Z3188 94)⟩,⟨(R u7 Z725 7),Z1727,(R u121 Z2523 121),Z3632⟩,⟨Z919,(R u101 Z1937 101),(R u37 Z2703 37),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4105,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z966 u67 67),Z2064,(R u56 Z2767 56)⟩,⟨(R u71 Z366 71),(R u71 Z1171 71),Z2241,(R u121 Z2945 121)⟩,⟨(R (R Z572 u28 28) u140 140),(R u94 Z1475 94),Z2386,Z3261⟩,⟨Z791,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2592,Z3750⟩⟩,⟨⟨⟨Z141,Z4157,Z141,Z141⟩,Z1009,(R (R Z2138 u58 58) u170 170),(R u56 Z2807 56)⟩,⟨Z440,(R u96 Z1219 96),(R u37 Z2278 37),(R u121 Z3038 121)⟩,⟨Z602,Z1571,(R Z2430 u103 103),Z3351⟩,⟨(R u65 Z843 65),(R Z1844 u164 164),Z2647,Z3868⟩⟩,⟨⟨Z184,Z1056,Z2169,(R u56 Z2875 56)⟩,⟨(R Z491 u90 90),Z1341,Z2333,(R u121 Z3137 121)⟩,⟨Z665,(R u96 (R u94 Z1634 94) 96),Z2485,Z3488⟩,⟨Z891,(R u37 Z1906 37),Z2663,Z3979⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1125,Z2225,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z529,Z1389,Z2358,(R u94 Z3199 94)⟩,⟨(R u71 Z742 71),(R Z1734 u33 33),Z2541,Z3641⟩,⟨Z926,Z1957,(R u37 Z2719 37),(R (R Z4025 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4113,(R u1 Z44 1),(R u1 Z44 1)⟩,Z973,(R u57 Z2076 57),Z2771⟩,⟨(R u71 Z370 71),Z1177,Z2251,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z577,(R u96 (R u94 Z1530 94) 96),Z2394,(R u96 Z3300 96)⟩,⟨(R u96 Z800 96),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2613,Z3756⟩⟩,⟨⟨Z158,Z1017,(R (R Z2143 u58 58) u170 170),(R u56 Z2815 56)⟩,⟨Z451,Z1235,(R u37 Z2291 37),Z3105⟩,⟨(R Z621 u5 5),(R u96 Z1580 96),Z2439,Z3372⟩,⟨(R u65 Z853 65),Z1866,Z2651,Z3948⟩⟩,⟨⟨(R Z189 u67 67),(R Z1072 u69 69),(R Z2191 u171 171),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z499,(R (R Z1362 u28 28) u155 155),Z2340,(R u121 Z3144 121)⟩,⟨Z705,(R u96 (R u94 Z1644 94) 96),(R u57 Z2490 57),Z3501⟩,⟨Z903,(R u37 Z1911 37),(R u60 Z2667 60),Z3990⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1137 7),(R u60 Z2229 60),(R u121 Z2933 121)⟩,⟨(R Z540 u67 67),Z1393,Z2367,Z3226⟩,⟨Z754,Z1750,(R (R Z2563 u58 58) u178 178),Z3651⟩,⟨(R Z940 u3 3),(R u56 Z2025 56),(R u101 Z2740 101),(R (R Z4029 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4041,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,(R Z2033 u39 39),(R u56 Z2755 56)⟩,⟨(R u7 Z341 7),(R u7 Z1148 7),Z2234,(R u121 Z2938 121)⟩,⟨Z547,(R (R Z1444 u90 90) u124 124),Z2374,(R (R Z3235 u64 64) u191 191)⟩,⟨Z769,Z1757,Z2578,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,Z997,(R u121 Z2102 121),Z2786⟩,⟨(R u65 Z418 65),Z1194,Z2260,(R u57 Z3011 57)⟩,⟨Z593,(R u94 (R Z1551 u90 90) 94),Z2409,Z3319⟩,⟨Z811,Z1822,Z2630,Z3811⟩⟩,⟨⟨(R Z163 u3 3),Z1023,Z2158,(R (R Z2853 u103 103) u120 120)⟩,⟨Z470,(R u57 Z1254 57),(R u101 Z2316 101),(R u57 Z3116 57)⟩,⟨(R Z647 u69 69),(R u96 Z1588 96),Z2462,Z3388⟩,⟨Z868,(R u37 Z1875 37),(R u60 Z2656 60),Z3959⟩⟩,⟨⟨(R Z269 u5 5),Z1089,Z2218,(R u57 Z2922 57)⟩,⟨(R Z515 u3 3),(R Z1367 u155 155),Z2345,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),Z1723,(R Z2511 u33 33),Z3551⟩,⟨(R Z915 u90 90),(R u101 Z1933 101),(R (R Z2694 u120 120) u124 124),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R (R Z2058 u103 103) u120 120),(R u56 Z2764 56)⟩,⟨(R Z360 u136 136),(R u71 Z1165 71),Z2238,(R u121 Z2942 121)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1472 u30 30) u157 157),Z2382,Z3258⟩,⟨(R Z779 u32 32),(R Z1763 u97 97),Z2589,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4152,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1003,Z2117,(R Z2802 u120 120)⟩,⟨(R u65 Z428 65),(R Z1203 u32 32),(R Z2270 u124 124),(R u57 Z3015 57)⟩,⟨Z597,Z1566,Z2420,Z3325⟩,⟨(R u1 Z830 1),(R Z1840 u164 164),Z2644,Z3825⟩⟩,⟨⟨Z181,(R Z1046 u5 5),Z2166,(R u56 Z2862 56)⟩,⟨Z481,(R u121 Z1279 121),Z2329,(R u57 Z3124 57)⟩,⟨Z656,Z1597,Z2482,Z3443⟩,⟨Z880,(R u101 Z1901 101),(R u56 Z2660 56),Z3972⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1101 u30 30) u150 150),Z2222,(R u57 Z2926 57)⟩,⟨Z523,Z1384,Z2349,(R u94 Z3193 94)⟩,⟨(R Z728 u143 143),Z1728,(R u121 Z2525 121),Z3633⟩,⟨Z921,(R u101 Z1938 101),(R u37 Z2712 37),(R (R Z4017 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z969 u67 67),(R u57 Z2067 57),(R u56 Z2768 56)⟩,⟨(R u71 Z367 71),(R u71 Z1172 71),(R u60 Z2242 60),(R u121 Z2977 121)⟩,⟨Z573,Z1499,Z2388,Z3262⟩,⟨(R u96 Z794 96),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2593,Z3752⟩⟩,⟨⟨⟨Z155,Z4161,Z155,Z155⟩,Z1011,(R (R Z2140 u58 58) u170 170),(R u56 Z2808 56)⟩,⟨Z441,(R u96 Z1222 96),(R u37 Z2281 37),(R u121 Z3039 121)⟩,⟨Z605,Z1572,(R Z2432 u103 103),Z3352⟩,⟨(R u65 Z845 65),Z1852,(R u56 Z2648 56),Z3939⟩⟩,⟨⟨Z185,Z1058,Z2170,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z493,Z1353,Z2335,(R u121 Z3138 121)⟩,⟨Z667,(R u96 (R u94 Z1635 94) 96),Z2486,Z3491⟩,⟨Z894,(R u37 Z1907 37),(R u60 (R u56 Z2664 56) 60),(R (R Z3981 u26 26) u90 90)⟩⟩,⟨⟨(R u71 Z320 71),Z1129,(R u60 Z2226 60),(R u121 Z2930 121)⟩,⟨Z531,Z1390,Z2361,(R u94 Z3200 94)⟩,⟨(R u71 Z745 71),(R Z1735 u33 33),Z2551,Z3644⟩,⟨Z932,Z2011,(R Z2722 u181 181),(R (R Z4026 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2080 57),Z2772⟩,⟨Z386,Z1182,Z2253,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z579,(R u96 (R u94 Z1540 94) 96),Z2401,(R u96 Z3306 96)⟩,⟨(R u96 Z801 96),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2615 u179 179),Z3757⟩⟩,⟨⟨Z159,Z1018,Z2144,Z2821⟩,⟨Z453,(R u57 Z1248 57),(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨Z626,(R u96 Z1583 96),(R (R Z2456 u64 64) u176 176),Z3382⟩,⟨(R u65 Z854 65),Z1867,(R u60 (R u56 Z2652 56) 60),Z3951⟩⟩,⟨⟨(R Z190 u67 67),(R Z1073 u69 69),(R Z2193 u171 171),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z500,(R (R Z1363 u28 28) u155 155),Z2341,(R u121 Z3149 121)⟩,⟨(R u7 Z710 7),(R u96 (R u94 Z1646 94) 96),(R u57 Z2493 57),Z3505⟩,⟨Z906,(R u37 Z1912 37),Z2676,Z3997⟩⟩,⟨⟨Z334,(R u7 Z1139 7),Z2230,(R u121 Z2934 121)⟩,⟨(R Z541 u67 67),(R u96 Z1425 96),Z2368,Z3231⟩,⟨Z758,Z1752,(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨(R Z943 u3 3),(R u56 Z2028 56),(R u101 Z2742 101),(R (R Z4032 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4048,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z950,Z2048,(R u56 Z2757 56)⟩,⟨(R u7 Z342 7),(R u7 Z1149 7),(R u60 Z2235 60),(R u121 Z2939 121)⟩,⟨Z548,Z1447,Z2376,(R (R Z3236 u64 64) u191 191)⟩,⟨Z771,Z1758,Z2579,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R u65 Z66 65),(R u65 Z66 65)⟩,Z999,(R u121 Z2106 121),Z2796⟩,⟨(R u65 Z421 65),(R u56 Z1195 56),Z2262,(R u57 Z3012 57)⟩,⟨Z594,Z1553,Z2411,Z3321⟩,⟨(R u1 Z814 1),Z1825,Z2641,Z3820⟩⟩,⟨⟨(R Z164 u3 3),Z1025,Z2161,(R (R Z2855 u103 103) u120 120)⟩,⟨Z473,(R u121 Z1274 121),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨(R Z650 u69 69),(R u96 Z1589 96),Z2472,Z3390⟩,⟨Z871,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2657,(R (R Z3962 u26 26) u90 90)⟩⟩,⟨⟨Z284,(R (R Z1097 u30 30) u150 150),Z2219,(R u57 Z2923 57)⟩,⟨(R Z519 u3 3),Z1378,Z2346,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z722 7),Z1724,(R u121 Z2516 121),Z3610⟩,⟨(R Z916 u90 90),(R u101 Z1934 101),(R (R Z2698 u120 120) u124 124),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4059,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z961,(R (R Z2060 u103 103) u120 120),(R u56 Z2765 56)⟩,⟨(R u71 Z361 71),(R u71 Z1167 71),(R u60 Z2239 60),(R u121 Z2943 121)⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1473 u157 157),Z2383,Z3259⟩,⟨(R Z782 u32 32),Z1765,Z2590,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4153,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1006,Z2126,(R Z2803 u120 120)⟩,⟨(R u65 Z430 65),(R u96 Z1210 96),(R Z2274 u124 124),(R u121 Z3036 121)⟩,⟨Z598,Z1568,Z2424,Z3327⟩,⟨(R Z833 u145 145),(R Z1842 u164 164),Z2645,Z3854⟩⟩,⟨⟨Z182,(R Z1049 u5 5),Z2167,(R u56 Z2863 56)⟩,⟨Z484,(R u121 Z1280 121),Z2330,(R u121 Z3132 121)⟩,⟨Z657,Z1598,Z2483,Z3446⟩,⟨Z883,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2661 60),Z3974⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1102 u30 30) u150 150),Z2223,(R u57 Z2927 57)⟩,⟨Z525,Z1387,Z2354,(R u94 Z3194 94)⟩,⟨(R u71 Z736 71),Z1729,(R u121 Z2529 121),Z3635⟩,⟨Z922,(R u101 Z1939 101),(R u37 Z2714 37),(R (R Z4018 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u57 Z2070 57),(R u56 Z2769 56)⟩,⟨(R u71 Z368 71),(R u71 Z1174 71),(R u60 Z2243 60),(R u121 Z2978 121)⟩,⟨Z574,(R u96 (R u94 Z1528 94) 96),Z2389,Z3263⟩,⟨Z795,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2594,Z3753⟩⟩,⟨⟨⟨Z156,Z4167,Z156,Z156⟩,Z1012,(R (R Z2141 u58 58) u170 170),(R u56 Z2811 56)⟩,⟨Z444,(R u96 Z1225 96),(R u37 Z2285 37),(R u121 Z3040 121)⟩,⟨Z609,(R Z1574 u32 32),(R Z2434 u103 103),Z3353⟩,⟨(R u65 Z849 65),Z1857,(R u60 Z2649 60),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨Z186,Z1060,Z2185,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z496,Z1355,Z2336,(R u121 Z3142 121)⟩,⟨(R (R Z675 u30 30) u142 142),(R u96 (R u94 Z1636 94) 96),Z2487,Z3496⟩,⟨Z897,(R u37 Z1908 37),(R u60 (R u56 Z2665 56) 60),Z3982⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1132 7),Z2227,(R u121 Z2931 121)⟩,⟨Z535,Z1391,Z2362,Z3205⟩,⟨(R u71 Z748 71),(R Z1737 u33 33),Z2560,Z3645⟩,⟨Z935,Z2022,(R u101 Z2729 101),(R (R Z4027 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4134,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2093 121),Z2773⟩,⟨(R u1 Z392 1),Z1183,Z2254,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z581,(R u96 (R u94 Z1541 94) 96),(R Z2404 u39 39),(R (R Z3311 u120 120) u124 124)⟩,⟨Z802,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2616 u179 179),Z3767⟩⟩,⟨⟨Z160,Z1020,Z2145,(R Z2832 u39 39)⟩,⟨Z455,(R u57 Z1250 57),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨Z637,(R u96 Z1584 96),(R (R Z2458 u64 64) u176 176),Z3384⟩,⟨Z859,Z1868,(R u56 Z2653 56),Z3952⟩⟩,⟨⟨Z261,(R Z1074 u69 69),(R Z2194 u171 171),(R u57 Z2919 57)⟩,⟨Z503,(R (R Z1364 u28 28) u155 155),Z2342,(R u121 Z3150 121)⟩,⟨(R u7 Z713 7),(R u96 (R u94 Z1647 94) 96),(R u57 Z2497 57),Z3506⟩,⟨Z909,(R u37 Z1913 37),Z2677,(R (R Z3999 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1141 7),(R u60 Z2231 60),(R u121 Z2935 121)⟩,⟨(R Z544 u67 67),(R u96 Z1426 96),Z2369,(R (R Z3232 u64 64) u191 191)⟩,⟨Z759,Z1753,(R (R Z2567 u58 58) u178 178),Z3663⟩,⟨Z944,Z2029,Z2748,(R (R Z4033 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
