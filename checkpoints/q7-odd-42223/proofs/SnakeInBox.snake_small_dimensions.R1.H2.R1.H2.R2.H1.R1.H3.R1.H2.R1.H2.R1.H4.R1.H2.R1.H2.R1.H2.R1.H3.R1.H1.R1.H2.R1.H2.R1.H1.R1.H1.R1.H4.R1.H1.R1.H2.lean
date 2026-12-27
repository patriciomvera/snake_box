import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15302516836) (lf 286725) (lf 286725)) (lf 11745452199) (lf 6376104027) (lf 3359035)) (node (lf 3288473609) (lf 12416639145) (lf 1612345848116068390) (lf 3285391)) (node (lf 10404368998033204142098) (lf 1153027619828400288) (lf 13577312605488510992432) (lf 10201194520)) (node (lf 97867944738979) (lf 1712335) (lf 17248821441) (lf 117659958689846))) (node (node (node (lf 4630814725) (lf 139652339056726) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 14832853205) (lf 3211591)) (node (lf 14161207443) (lf 104466155389082) (lf 13282160193960349040712) (lf 3408255)) (node (lf 121506840682645) (lf 125908377247941) (lf 2023639) (lf 10469572636)) (node (lf 127005875314855) (lf 1008921229322190992) (lf 3227913) (lf 131953878499386))) (node (node (lf 40133852274697) (lf 12550856883) (lf 105784551419033653416149022) (lf 3375445)) (node (lf 14295441557) (lf 69823350956063) (lf 132507057873125) (lf 12483354682)) (node (lf 14966579355) (lf 12101532530700077006856) (lf 17181802716) (lf 11274879016)) (node (lf 101166882300070) (lf 117112149942421) (lf 3408153) (lf 1695811))) (node (node (lf 647215) (lf 1396146674501730326) (lf 9445746397716005191888) (lf 3440993)) (node (lf 7895918115861830975622) (lf 140200551866527) (lf 69826438324327) (lf 15301640199)) (node (lf 53330676293649) (lf 1679437) (lf 1148553160883421374) (lf 13892943916)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 3457321) (lf 647240)))) (node (node (node (node (lf 548899) (lf 17046683727) (lf 548899) (lf 548899)) (lf 16040452263) (lf 14832853203) (lf 3244349)) (node (lf 10805715085) (lf 12416524441) (lf 135255433986214) (lf 3441009)) (node (lf 120409073885339) (lf 1614019) (lf 132507192107217) (lf 123155503644696)) (node (lf 55528357437477) (lf 1712209) (lf 3252619) (lf 131953610063926))) (node (node (node (lf 188423) (lf 139653010145376) (lf 188423) (lf 188423)) (lf 132503030849705) (lf 15101305037) (lf 3408201)) (node (lf 46730922074131) (lf 33539064438813) (lf 1630363545496281130) (lf 3539327)) (node (lf 990878240020267148) (lf 56630687899719) (lf 16577781975) (lf 117658213859356)) (node (lf 1384489) (lf 14295916691) (lf 3211535) (lf 12885491776))) (node (node (lf 79791760605864921497911300) (lf 12550824083) (lf 140202699612375) (lf 3359063)) (node (lf 30238247673875) (lf 69823216705583) (lf 15906726061) (lf 1105987)) (node (lf 1318945) (lf 745551) (lf 17181802716) (lf 117659019165736)) (node (lf 1400875) (lf 121510330671253) (lf 3522841) (lf 14228676692))) (node (node (lf 1433745) (lf 9076653869361651925142) (lf 9445746396616225063072) (lf 3539297)) (node (lf 18143619751945) (lf 9371806279240076607646) (lf 140203907735787) (lf 16107233392)) (node (lf 106113677861009) (lf 5167947789) (lf 17249067201) (lf 125355869110316)) (node (lf 90673421238059478307651620) (lf 9076798002144061571222) (lf 3195179) (lf 15033172040)))) (node (node (node (node (lf 1335443) (lf 125358553464916) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 999920078253867162) (lf 3408193)) (node (lf 1204243) (lf 12953526425) (lf 57731273498665) (lf 3539313)) (node (lf 51129237069845) (lf 46734412161093) (lf 1153054011597390000) (lf 139648178307096)) (node (lf 30239724216359) (lf 53331750395921) (lf 3350935) (lf 13087752250))) (node (node (node (lf 1237127) (lf 131956831289446) (lf 1237127) (lf 1237127)) (lf 132503030800529) (lf 14832738461) (lf 3539273)) (node (lf 46731190509573) (lf 1564735) (lf 130857723322538) (lf 10470088732)) (node (lf 4228112407) (lf 963883583311200390) (lf 17249001657) (lf 131951865233436)) (node (lf 26940786663433) (lf 8043744303020015894674) (lf 3326223) (lf 117660629778496))) (node (node (lf 24740957921293) (lf 12349489300) (lf 53332690051105) (lf 3539287)) (node (lf 47832447000599) (lf 106115691405487) (lf 15906676941) (lf 1105999)) (node (lf 53330676293663) (lf 1695949) (lf 210015244632126) (lf 131952670539816)) (node (lf 58827831861283) (lf 990909030104334484) (lf 3326235) (lf 15033983072))) (node (node (lf 1433759) (lf 35737953558553) (lf 15839568068) (lf 3424615)) (node (lf 10330428900450345582600) (lf 11806208975238779568176) (lf 9372026984762365821102) (lf 92369177608216)) (node (lf 8264866511433774596240) (lf 15906480325) (lf 2105585) (lf 102266795671606)) (node (lf 129754184655018) (lf 123709622509781) (lf 3178801) (lf 17046683720)))) (node (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (lf 62125695672361) (lf 53332555767885) (lf 3522881)) (node (lf 10134659219) (lf 1414164371881811994) (lf 62129454227529) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 55530236715013) (lf 16510501042) (lf 102265050841116)) (node (lf 56628540203047) (lf 62128917192721) (lf 3547567) (lf 117660227125306))) (node (node (lf 22541666164741) (lf 1499315) (lf 69825498701915) (lf 3342667)) (node (lf 117108525670547) (lf 35738356211759) (lf 62129722662989) (lf 11543830572)) (node (lf 12819112095) (lf 44535120437257) (lf 140753998905528) (lf 102265856147496)) (node (lf 89464347826477860678582308) (lf 1531274456545656852) (lf 3195157) (lf 131954281152576))) (node (node (lf 112161729937549) (lf 31339772698647) (lf 1585320401457348640) (lf 3277151)) (node (lf 84023517546408279781031942) (lf 105015911309487) (lf 1957999) (lf 14362001415)) (node (lf 53330676293661) (lf 1794243) (lf 1153061708850118878) (lf 105564659515436)) (node (lf 129204361732267) (lf 188022797295686) (lf 3260711) (lf 16107044931))) (node (node (lf 1187857) (lf 12416639145) (lf 15839568068) (lf 3211625)) (node (lf 1269787) (lf 11806208974138999439392) (lf 62129856913457) (lf 105563317338136)) (node (lf 2885984291) (lf 663631) (lf 17248952513) (lf 12214403126)) (node (lf 7449468971) (lf 15101272277) (lf 3424567) (lf 14362992726))))) (node (node (node (node (node (lf 548869) (lf 15436734566) (lf 548869) (lf 548869)) (lf 12819226795) (lf 6376087579) (lf 3391803)) (node (lf 5435957257) (lf 12953526441) (lf 13208364209916567142438) (lf 3309935)) (node (lf 102815008792731) (lf 1597507) (lf 111225344864161882050265136) (lf 13892780056)) (node (lf 24741763391523) (lf 1695943) (lf 3162371) (lf 123157516910646))) (node (node (node (lf 78582687194285503361908741) (lf 125359358771296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62126769446929) (lf 14832853149) (lf 3227975)) (node (lf 14161240211) (lf 102816283967642) (lf 1925227) (lf 3441023)) (node (lf 121506572181645) (lf 116561924366530) (lf 2023607) (lf 10469629980)) (node (lf 127005875298467) (lf 1080978823360118928) (lf 3326217) (lf 139650460008506))) (node (node (lf 40134926016521) (lf 12282388643) (lf 105785658223678075989245982) (lf 3391829)) (node (lf 14295474325) (lf 34638576148527) (lf 16175177963) (lf 12885426183)) (node (lf 12819095703) (lf 647245) (lf 2097388) (lf 11274936360)) (node (lf 101166412513416) (lf 121510599237829) (lf 3424537) (lf 1597519))) (node (node (lf 9961593105864873607174) (lf 11437260579666835849238) (lf 9445746397716005191840) (lf 3473761)) (node (lf 1253401) (lf 7084410014100092207262) (lf 69826438324271) (lf 15301927012)) (node (lf 106113677910169) (lf 5436448837) (lf 2105599) (lf 116559775957036)) (node (lf 1417261) (lf 122610110881943) (lf 3506473) (lf 1695816)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047347326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 14832853147) (lf 3277117)) (node (lf 11879456905) (lf 1515689) (lf 1108016365720617126) (lf 3457393)) (node (lf 120409073868947) (lf 1630403) (lf 1153054011731837136) (lf 125354526933016)) (node (lf 55528088969221) (lf 53331750395977) (lf 3260675) (lf 139650191573046))) (node (node (node (lf 319495) (lf 126459138850916) (lf 319495) (lf 319495)) (lf 132504104607919) (lf 15101304989) (lf 3424585)) (node (lf 15944596496389) (lf 35738221912093) (lf 16040960235) (lf 10200743943)) (node (lf 990879889489035404) (lf 98530627489893313900199942) (lf 16577781943) (lf 123155772080156)) (node (lf 26940786663461) (lf 14698602707) (lf 3244303) (lf 12885549120))) (node (node (lf 92919001391241) (lf 12416606357) (lf 8265145767599913156766) (lf 3424599)) (node (lf 47830433718291) (lf 69823216705567) (lf 16175177957) (lf 1597575)) (node (lf 18144022470681) (lf 876623) (lf 2089087) (lf 123156577386536)) (node (lf 32438747504683) (lf 990910679573217476) (lf 3195163) (lf 14362001475))) (node (node (lf 1695889) (lf 9076626847213796245654) (lf 1876069) (lf 3391845)) (node (lf 10330428900450345598996) (lf 1581121) (lf 140203907735783) (lf 17046683655)) (node (lf 123708011454617) (lf 14027432133) (lf 17249067249) (lf 126455380754476)) (node (lf 90673421184014633310388236) (lf 9076770979996205891734) (lf 3309867) (lf 15301640264)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 1810525) (lf 3440961)) (node (lf 1543675923) (lf 12416524441) (lf 62129454243913) (lf 3252619)) (node (lf 33537319477269) (lf 55530505183301) (lf 2023635) (lf 92369446043676)) (node (lf 56628003282983) (lf 62128917192777) (lf 3391749) (lf 12482838586))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 132504104607889) (lf 8265136760400524181660) (lf 3195211)) (node (lf 10182981046450943836164) (lf 35738356244535) (lf 1941613) (lf 11274616839)) (node (lf 6375596055) (lf 1035941177349128326) (lf 17248755897) (lf 139648446742556)) (node (lf 57727649128487) (lf 1744981) (lf 3408145) (lf 123158187999296))) (node (node (lf 24740957888517) (lf 1458324) (lf 53332689952801) (lf 3359067)) (node (lf 47832446984211) (lf 106115691405471) (lf 15906676909) (lf 1695879)) (node (lf 35736342732825) (lf 1925325) (lf 210015244501054) (lf 139649252048936)) (node (lf 10994736874783114616866) (lf 990910679573102740) (lf 3391773) (lf 15301640259))) (node (node (lf 1695903) (lf 31339772715033) (lf 1933541) (lf 3457383)) (node (lf 119307817394313) (lf 11806208975238779568160) (lf 9372022478413690945710) (lf 94568200896536)) (node (lf 8265006124671624741008) (lf 13758931085) (lf 2105569) (lf 105565330604086)) (node (lf 129753983303820) (lf 14564384981) (lf 3309873) (lf 14227767375)))) (node (node (node (node (lf 4630585349) (lf 125358687682646) (lf 4630585349) (lf 4630585349)) (lf 62126769446957) (lf 53332555767837) (lf 3547567)) (node (lf 10403094675) (lf 1414164371814563866) (lf 62129454227497) (lf 3416479)) (node (lf 85837127663781805736230924) (lf 46734412128261) (lf 827477) (lf 105563585773596)) (node (lf 88859811084653856798556166) (lf 101553901283135817486237712) (lf 3383707) (lf 123157785346106))) (node (node (lf 40133852209157) (lf 1532083) (lf 69825498701911) (lf 3178833)) (node (lf 14295408787) (lf 35738356211743) (lf 62129722662957) (lf 12214255623)) (node (lf 14966595743) (lf 12101532530700077023300) (lf 16510550200) (lf 105564391079976)) (node (lf 89464347826474012186542088) (lf 119311307530437) (lf 3211543) (lf 139650862661696))) (node (node (lf 139271) (lf 34638307581975) (lf 1585320401457250336) (lf 3318163)) (node (lf 118209782145171) (lf 105015911309471) (lf 69826572574827) (lf 14362402902)) (node (lf 35736342700049) (lf 1925315) (lf 1153061708850118846) (lf 11543273516)) (node (lf 102815948431523) (lf 188022797295638) (lf 3375401) (lf 16107724912))) (node (node (lf 1140957193) (lf 12416639129) (lf 1892455) (lf 3391851)) (node (lf 32437673631771) (lf 1153027620231119024) (lf 62129856716849) (lf 10201096216)) (node (lf 2886000675) (lf 647239) (lf 17248821441) (lf 12214460470)) (node (lf 7449468967) (lf 14564368537) (lf 3473719) (lf 15033172047))))) (node (node (node (node (node (lf 286739) (lf 16107044943) (lf 286739) (lf 286739)) (lf 16040452267) (lf 1558297154291458074) (lf 3522875)) (node (lf 5436219409) (lf 12953526425) (lf 135255904018630) (lf 3342703)) (node (lf 102814874558611) (lf 565315) (lf 13577312605488242360368) (lf 116558433779736)) (node (lf 55528088969251) (lf 1827023) (lf 3195139) (lf 125356540198966))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 91882494582086001678942224) (lf 15101305045) (lf 3342663)) (node (lf 1220629) (lf 35738222026797) (lf 7315742763) (lf 3473791)) (node (lf 990879889489084564) (lf 125358017388738) (lf 17114783975) (lf 13892812828)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 3178765) (lf 12885450816))) (node (node (lf 40134926082057) (lf 12282388627) (lf 140202833862875) (lf 3424597)) (node (lf 954848893111279762) (lf 34638576148511) (lf 15906726117) (lf 12886007872)) (node (lf 14966579351) (lf 630851) (lf 2097372) (lf 13892911144)) (node (lf 828759099802173576) (lf 121510599237781) (lf 3473689) (lf 1695939))) (node (node (lf 1187975) (lf 1396149973036613654) (lf 9445746397716005126304) (lf 3490145)) (node (lf 18143619768341) (lf 9371810785588751483038) (lf 69826438291503) (lf 15436144742)) (node (lf 123708011454623) (lf 6241787981) (lf 17249067249) (lf 117659287601196)) (node (lf 33538393350181) (lf 9076798002144061571270) (lf 3522857) (lf 14227767368)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 14967070875) (lf 3350935)) (node (lf 14026940553) (lf 1515673) (lf 62129454243941) (lf 3482023)) (node (lf 981871590655615122) (lf 1728707) (lf 1153054011731837104) (lf 126454038577176)) (node (lf 1368103) (lf 62127843418185) (lf 3285391) (lf 105565599039546))) (node (node (node (lf 581639) (lf 131956697071716) (lf 581639) (lf 581639)) (lf 106114751766673) (lf 14832804045) (lf 3457353)) (node (lf 46731190542357) (lf 1423171021246398492) (lf 15906726059) (lf 10201653272)) (node (lf 4228128799) (lf 98531217785703672605851654) (lf 16577650871) (lf 125354795368476)) (node (lf 22542605918217) (lf 14430134419) (lf 3260687) (lf 13893107776))) (node (node (lf 83572548509830) (lf 1507506) (lf 9371954918371161129118) (lf 3473751)) (node (lf 30238650343447) (lf 69823216672815) (lf 16175177933) (lf 1105992)) (node (lf 35736342749209) (lf 876611) (lf 69826438225983) (lf 125355600674856)) (node (lf 32438613270563) (lf 990910679573217428) (lf 3244315) (lf 14362894422))) (node (node (lf 1302663) (lf 1515577) (lf 59930162274341) (lf 3359079)) (node (lf 10330428896601853558792) (lf 35738356260921) (lf 140203773485287) (lf 17046757502)) (node (lf 123708011454609) (lf 15906513101) (lf 17249067233) (lf 131952938975276)) (node (lf 90673421238059478307602444) (lf 9076798002144061472918) (lf 3326251) (lf 15435874376)))) (node (node (node (node (lf 1597603) (lf 131955623329876) (lf 1597603) (lf 1597603)) (lf 35737416605737) (lf 53332555817045) (lf 3473729)) (node (lf 1812111379) (lf 1531963) (lf 62129454243881) (lf 3449251)) (node (lf 51129237020685) (lf 55531042054213) (lf 2023603) (lf 94568469331996)) (node (lf 56628540153895) (lf 53331750363153) (lf 3482023) (lf 12482895930))) (node (node (node (lf 1630343) (lf 139654083887216) (lf 1630343) (lf 1630343)) (lf 7084346957107568115856) (lf 1826911) (lf 3244363)) (node (lf 10268876947) (lf 35738356244511) (lf 62129722712165) (lf 11275395112)) (node (lf 86441664369572614550798358) (lf 8486466157489704943750) (lf 17181884632) (lf 94569274638376)) (node (lf 26940786647049) (lf 51132995510293) (lf 3457297) (lf 125357211287616))) (node (node (lf 9887797112474236461060) (lf 1507476) (lf 1585320401457348688) (lf 3211615)) (node (lf 47832447049751) (lf 140200686117039) (lf 15906480301) (lf 14227767303)) (node (lf 53328528777241) (lf 1794255) (lf 1720444884026638398) (lf 100067101294636)) (node (lf 10994736881380318601250) (lf 1761367) (lf 3440925) (lf 15302418532))) (node (node (lf 1695919) (lf 35737953443865) (lf 15839568068) (lf 3506535)) (node (lf 7969714099905612644488) (lf 11806208975238779502624) (lf 1974385) (lf 100065759117336)) (node (lf 1335331) (lf 15906611405) (lf 2105537) (lf 12214362166)) (node (lf 3288719399) (lf 15101272279) (lf 3359031) (lf 14228774996)))) (node (node (node (node (lf 4630618117) (lf 126458199326806) (lf 4630618117) (lf 4630618117)) (lf 35737416572945) (lf 53332555702301) (lf 3178821)) (node (lf 10403111059) (lf 104466155454634) (lf 57731139051561) (lf 3359103)) (node (lf 121506572230805) (lf 97926090784102505085681668) (lf 2089207) (lf 10469531676)) (node (lf 100616656707747) (lf 132506252353741) (lf 3178761) (lf 125356808634426))) (node (node (lf 40134925950981) (lf 1466531) (lf 53332690001951) (lf 3211601)) (node (lf 10537345173) (lf 69823350956087) (lf 62129722466349) (lf 12214919222)) (node (lf 10671579287) (lf 12101532526851584983048) (lf 17181638840) (lf 11274838056)) (node (lf 89464347826477860678582280) (lf 119311307530389) (lf 3277079) (lf 589891))) (node (node (lf 647185) (lf 1396149973103861798) (lf 1585320401323032608) (lf 3375457)) (node (lf 118209782210711) (lf 140200551866551) (lf 69826572574823) (lf 15033171975)) (node (lf 53328528744465) (lf 1925339) (lf 1153061708849987774) (lf 13087637548)) (node (lf 129204227498147) (lf 188022327394326) (lf 3408169) (lf 17046683715))) (node (node (lf 5435957261) (lf 1515703) (lf 1612349146718330950) (lf 3211631)) (node (lf 32437539397651) (lf 1153027620231119008) (lf 62129722499121) (lf 13087473688)) (node (lf 11476983971) (lf 778319) (lf 17248952545) (lf 13893025846)) (node (lf 12819243183) (lf 15101272217) (lf 3506487) (lf 15034081376))))) (node (node (node (node (node (lf 548883) (lf 16107823216) (lf 548883) (lf 548883)) (lf 12819226791) (lf 14967087323) (lf 3195197)) (node (lf 82209907429036952849055752) (lf 1581241) (lf 135255904018598) (lf 3375473)) (node (lf 120407060603027) (lf 581699) (lf 13577312604388730732592) (lf 117657945423896)) (node (lf 24741763391493) (lf 1958095) (lf 3227907) (lf 126456051843126))) (node (node (node (lf 73735) (lf 131956428636256) (lf 73735) (lf 73735)) (lf 106114751783085) (lf 123709890928797) (lf 3375433)) (node (lf 15944596496403) (lf 35738222026781) (lf 7449960491) (lf 3506559)) (node (lf 990879889489084556) (lf 1630279) (lf 17114783959) (lf 116558702215196)) (node (lf 8486322024707295297670) (lf 14698586323) (lf 3162383) (lf 13087801408))) (node (node (lf 79791760533807327459983364) (lf 12550824099) (lf 140202833862871) (lf 3539285)) (node (lf 1237015) (lf 69823216705591) (lf 130307900350637) (lf 1597447)) (node (lf 14966841503) (lf 745549) (lf 1933532) (lf 116559507521576)) (node (lf 101166882300040) (lf 119311307415701) (lf 3490073) (lf 14227767363))) (node (node (lf 1302673) (lf 9076653869361651925158) (lf 9445746397715736690848) (lf 3514795)) (node (lf 18143619768329) (lf 9371810785588483047582) (lf 110620845065368920025317422) (lf 16107044871)) (node (lf 123705863938201) (lf 5436448781) (lf 17249067233) (lf 123156845821996)) (node (lf 59926403915789) (lf 8191327264458147414166) (lf 3162411) (lf 14362001480)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 14698569883) (lf 3375425)) (node (lf 14027071633) (lf 12953526441) (lf 57731273498697) (lf 3506545)) (node (lf 1286173) (lf 1613893) (lf 1153054011731607728) (lf 131951596797976)) (node (lf 30239321546787) (lf 62128917192781) (lf 3293443) (lf 12482797626))) (node (node (node (lf 1122439) (lf 139653278580836) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 14832803997) (lf 3490121)) (node (lf 46730922074117) (lf 1423172670715166748) (lf 16040943787) (lf 10469212167)) (node (lf 6375596059) (lf 98531217821735768159698950) (lf 17249001689) (lf 126454307012636)) (node (lf 57727112241189) (lf 14698569875) (lf 3293455) (lf 116561118134336))) (node (node (lf 1155085) (lf 12349489300) (lf 1843297) (lf 3490135)) (node (lf 47830836387863) (lf 69823216672799) (lf 16175177901) (lf 1695751)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 210015244632158) (lf 126455112319016)) (node (lf 58827831877675) (lf 972894631594852500) (lf 3277083) (lf 15033172035))) (node (node (lf 1433735) (lf 35737953558569) (lf 13134568226422339960868) (lf 3408231)) (node (lf 10330428900450345598984) (lf 96716463925156082222497824) (lf 8855513644349823500462) (lf 85772107743256)) (node (lf 7084274890716363292816) (lf 14832738501) (lf 17249067201) (lf 139649520484396)) (node (lf 96768634470540) (lf 9076798001593970114710) (lf 3391789) (lf 16107044936)))) (node (node (node (node (lf 106663500726406) (lf 139652204838996) (lf 106663500726406) (lf 106663500726406)) (lf 26941055115281) (lf 53332555816989) (lf 3506497)) (node (lf 1812127763) (lf 1414164371881812010) (lf 57731273269289) (lf 3187075)) (node (lf 51131384569877) (lf 46734143692805) (lf 1728691) (lf 100066027552796)) (node (lf 56628540137507) (lf 62127843385361) (lf 3522821) (lf 116560715481146))) (node (node (lf 1122313) (lf 8855234388183685070992) (lf 53332690034775) (lf 3260747)) (node (lf 10537312403) (lf 69823350956091) (lf 62129722712109) (lf 11543085063)) (node (lf 10805829787) (lf 57729796874309) (lf 17181884600) (lf 100066832859176)) (node (lf 89462576903014139050622984) (lf 6241820693) (lf 3490065) (lf 126456722931776))) (node (node (lf 95118293082253) (lf 1499191) (lf 12986944728738600452128) (lf 3244383)) (node (lf 84023517438318590189256710) (lf 140200686117023) (lf 8855504637150434525356) (lf 14228185172)) (node (lf 35736342732817) (lf 1925327) (lf 141304358887615) (lf 102266124582956)) (node (lf 102816082665643) (lf 52232641372183) (lf 3522847) (lf 15436636262))) (node (node (lf 927837191354318982) (lf 12953526455) (lf 1876164) (lf 3539303)) (node (lf 7969822186296669536392) (lf 11806208975238511067168) (lf 62129856946257) (lf 102264782405656)) (node (lf 2617548835) (lf 1695823) (lf 17248952545) (lf 13087719478)) (node (lf 7449485359) (lf 14564384921) (lf 3408183) (lf 14362001487)))) (node (node (node (node (lf 2483200005) (lf 131955757547606) (lf 2483200005) (lf 2483200005)) (lf 62126769446953) (lf 15101305051) (lf 3227973)) (node (lf 12013723795) (lf 104466155454618) (lf 62129453998121) (lf 3383707)) (node (lf 88521223348365) (lf 97926681079912863791333380) (lf 2023655) (lf 13087506460)) (node (lf 127004935774371) (lf 132506252353681) (lf 3211529) (lf 126456320278586))) (node (node (lf 22541666230281) (lf 1466515) (lf 69825498701855) (lf 3342673)) (node (lf 117108525703317) (lf 69823350956079) (lf 59930162339885) (lf 12482723847)) (node (lf 12819095707) (lf 12101532530700077023240) (lf 17248919773) (lf 13087604776)) (node (lf 89464347826477860678565896) (lf 121510330785941) (lf 3375385) (lf 1597512))) (node (node (lf 647199) (lf 1396149973103861782) (lf 123709622460577) (lf 3408225)) (node (lf 6715326495144419672198) (lf 140200551866543) (lf 69826572574767) (lf 15033491552)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 1153061708313116862) (lf 11543314476)) (node (lf 129205167038635) (lf 1540282755446259734) (lf 3424553) (lf 17047249022))) (node (node (lf 2214731785) (lf 12953526455) (lf 1612349146718330918) (lf 3260783)) (node (lf 50031738724379) (lf 9445602264933327044768) (lf 13577312605488510992464) (lf 10201137176)) (node (lf 12013854883) (lf 909391) (lf 17248952513) (lf 116560447045686)) (node (lf 16040468655) (lf 1008925627905638552) (lf 3522871) (lf 15301640271))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117241bc5150499 0x11fa41cc38f083a 0x1a5c2f8483b832a 0x17c603182250b4e) (w 0x18d241ec5f504bd 0x2c1a785870d26 0x21060528252907f 0x210e033806905c5)) (q (w 0x190a422c4cb08e5 0x166430c48478d36 0x161e2c485869093 0x1a642d445898016) (w 0x212e00580630b0a 0x46402980fd01f6 0x9f429b484d8236 0x214634a8612909f))) (q (q (w 0x183c429c69f0be9 0x654177825d10ab 0x19b242bc26f042a 0xa2c29b48598d3e) (w 0x217611c851890b7 0x14e242fc0c104a1 0x1a6c308486187f6 0x219628e853690c7)) (q (w 0x17ec2ca867308fd 0x21a6143853690cf 0x16c603185910b61 0xa2412a486b8c4a) (w 0x30c129486d8182 0x169c34b859c90df 0x14da438c0630092 0x147442d4873851a)))) (q (q (q (w 0x21de1d283e490eb 0x146243cc69f0c1d 0x1a54325487b874e 0x1a542fc464b8d46) (w 0x5a43ec6a30bf3 0x93411f887f847a 0xfa2440c6cd0f7e 0x34421a87e7074a)) (q (w 0x1a7412f8553018e 0x220e307859b0bea 0x1364442c4870fd9 0x9742a8818d032a) (w 0x1aa2443c5f50d3a 0x54c17c48898b32 0x223621d84589117 0x27609e809d01bd))) (q (q (w 0x86c17b8879110d 0x1bfc3a082bd02be 0xa2c3f887e90f52 0x15cc2ba8531051a) (w 0x134c3f7875f0ac6 0x9f43bc826d0996 0x220c17b488788e6 0x1de410f82bd02be)) (q (w 0x1fa43d486ff0e82 0xa2c13e87ef0fe2 0x15d42998531051a 0x1f942b885630ae6) (w 0x9b444387eb0a36 0x9a611c82689107 0x1a8a443c2390499 0x2202447c6710d2a))))) (q (q (q (q (w 0x9d417b48819106 0x224634f869c9107 0xa62449c5170499 0x56422c489581f2) (w 0x16642ff48978836 0x2266290853a8bff 0x154a338c6950ce1 0x1a7230cc6191112)) (q (w 0x2ec127469d90f2 0x21fc1264879847e 0x2226448868690ff 0x197a44dc3a507d5) (w 0xfec29d489d8d36 0x1992450c28d113f 0x228e30b86658cce 0x147c29b48a588b2))) (q (q (w 0x22a621283cc914f 0x22a2455c42f0a89 0x8fc12948a987f2 0x11da457c0bb115b) (w 0xc3c1e748b18776 0x22d628f85349167 0x94245bc51d0a69 0x50c07048b98a2a)) (q (w 0x942070c26704d6 0x14da45dc23904fa 0x22fe12888bd8a2a 0xd3c2d486990c65) (w 0x1a7c2df48c180c6 0x1a7c34348c38bea 0x231e10a875e918b 0x21fa464c23d0499)))) (q (q (q (w 0x21fe45786cd0f7e 0x2204465c3c50a89 0x14841f98538919b 0x1c840a980ea919f) (w 0x16fc12980a50186 0x34412f85f50b36 0x14843f887e7057a 0x1ea413685150a3a)) (q (w 0x1de414686ff050e 0x14d22fac87f04fa 0x504086487f9102 0x23342fa887e91a3) (w 0x21fe42985da8beb 0x5c466c23d04a5 0x17d445786cd0f7e 0x22be1b785488beb))) (q (q (w 0x215a469c8910cb9 0x134419148578566 0x1fac3df847308ee 0x17d62fa87e50a36) (w 0x14e246ac28b0a79 0x176246bc27d0a46 0x15b440b45d98d02 0x30407b48d9901e)) (q (w 0x236e2b387b281ef 0x1e463c886c1002d 0x237636b87f500ed 0x14f246fc5750a79) (w 0x1f2400b48e18ae6 0x238e11d824c8f93 0x17a2431c8630ba5 0x23962dd85e98d32)))))) (q (q (q (q (q (w 0x190a473c4d30a85 0x227622e8643913a 0x8fc474c0b5049d 0x17be34d85ee91d7) (w 0x1a642e548ed8c22 0x150a477c5bb0b97 0x1a6c33548f1899e 0xb4e16980768cd7)) (q (w 0xcd628f85210669 0x13ac2ad48f38a76 0x23861fe88e091eb 0x174a457c371115d) (w 0x134c23945d38d36 0x23ce01a88f291ef 0x14ea47cc20300ed 0x158c29a48fb8a46))) (q (q (w 0x231433648fd8a3a 0xb5416b80768cdb 0x2fe05f80f485ab 0xa7c151813911f1) (w 0x10ec2a940f5826e 0xb4616882d285af 0xf32169c5910c71 0xa7a2c8c42f074a)) (q (w 0x76c15148c58562 0x23fe16387ba91f3 0x159c22385270ab9 0x1ed426587b89203) (w 0xb7c17080769207 0x24162b1854485bf 0xd3a16cc2d90539 0x137427f49078c66)))) (q (q (q (w 0x75e0eb82d889ff 0x1dc08182db053d 0xb1c12f410383ae 0xb6634a864483af) (w 0x7fe10481ff0389 0xb6e40a8577101d 0x5060a0840d0899 0x1fe040807f05ed)) (q (w 0x191626e84951075 0x13c410582050539 0xe6428349098956 0x8ac03b490b8446) (w 0x1304238422b8466 0x243615e82f08983 0x432487c3a707a1 0x244e04d89118816))) (q (q (w 0xf4a324c69f0c91 0x243a48ac42507f2 0x15fc29b490f8842 0x12440ca81b8922f) (w 0x246e1e083229233 0x2476014802b04c1 0xcfa48fc19504b9 0x170a490c49f0726)) (q (w 0x199c2e3492390a2 0x644161825c8b8f 0xd3c2c686368587 0x18de15282f08b1b) (w 0x14e2492c187037d 0x114078492787fa 0xee2495c1551253 0x24be20d892d862a))))) (q (q (q (q (w 0x3aa498c3f70a75 0x1a342e2493382be 0x54c17949358bc2 0x18d631a834e926f) (w 0x117249bc2a7126d 0x214431549398726 0x57c1a082f71277 0x21442ef493d8726)) (q (w 0x6fc49fc2f710a3 0x250e2b988289283 0x11724a2c57110b5 0x2b449549479146) (w 0x252e05e82529293 0x177a4a6c2830499 0x21440df45df8d2a 0x2546136824c929f))) (q (q (w 0x17824a9c5750a6d 0x17e448f45958b2a 0x34441e45e18c26 0x30c127459b8b36) (w 0x25561498860907b 0x11f24abc29110c1 0xa1c12649598652 0x16a62d4806292b7)) (q (w 0x170a2ccc5990b91 0xf1c23b45c38d2a 0x8b411380768b93 0x2576068825e844f) (w 0x14e20cec19d01c1 0x324425495f87ea 0x21544ae4961819a 0x9c415982ef12c7)))) (q (q (q (w 0x259e330845c92cb 0x25a61288517079d 0x237a4b5c51704a5 0x248c17c496d850e) (w 0x9f4134496f81de 0x25c611d825284d3 0x14f231cc639069d 0x147c29d49738ae2)) (q (w 0x25de46180ee92eb 0x15024bcc28b04a9 0x149428c497b899a 0x1494275848492fb) (w 0x168634985a092ff 0x2a30fc6930c3d 0xf622c1c6970b06 0x12bc0f04437886e))) (q (q (w 0x260e27585589303 0xf924c2c3930a0d 0x1e62204c409080e 0x261e3cd87a30876) (w 0x16b24c4c40b053d 0x144c1f645ad8d02 0xe0423343e787ce 0x6340e243ed870a)) (q (w 0x77e0ef829c88cf 0x74a4c5c4070ab9 0xf92002c101000a 0xb4c2f6498d886a) (w 0x19f2169c1d3069e 0xd3c27386330d32 0x2c2c385cc869f 0x76c14e45878202))))))) (q (q (q (q (q (q (w 0x180634f86008bdb 0x1582302c61b0c09 0xc5419e4561886a 0x16162c2800a862b) (w 0x18a319c0f9024d 0x137423f45ad8b5a 0x276018809c8cfb 0x244a0a0c3850281)) (q (w 0x8144c04913823a 0xcce1858332840b 0xcc2279c38709e5 0xe1422543318616) (w 0x13c61c384f08897 0xec2192c3090649 0xe1422643b1861a 0x69e01981a6889b))) (q (q (w 0x13ba0d2c0330349 0xc406f44ef870e 0xe861c083a081bf 0x1321d1c3810745) (w 0xc24191404d805e 0xcd618583348647 0x35a134c52304d1 0xa406c40d78052)) (q (w 0xcae016832a81b3 0xcba196c02d0659 0x9c023432f805a 0x1260138048808f) (w 0x110218ec3050639 0xdf4221444186fa 0x139e1bf84e68887 0xe6a18fc305063d)))) (q (q (q (w 0xac0cd439b86f2 0x246e184891a8337 0x21c2479c30b11e5 0xa9442b4871804e) (w 0x3d603980f490af 0xd3a484c3871211 0x904081434f86fe 0x90601489608207)) (q (w 0x2a426c2a91099 0x163c005458b8b16 0x163e2c980228017 0x18a011c5970045) (w 0x169c03145938b56 0x18e2d780628b2f 0x21a2d3c5b7010d 0x16cc04345ab8b6a))) (q (q (w 0x4d62eb8134810f 0x12a2202c6530809 0x1a7c20244a98cf6 0x16be346862c880b) (w 0x1a2a2d9c68d0ce5 0x1a342d545b58d1a 0x16de333862e8b57 0x169a2ebc6670c9d)) (q (w 0x1a6c30145a78cce 0x163e34d858e8c07 0x18aa254c69b0951 0x186c2f2462b8d2a) (w 0x8e30d80228bcb 0x179a09ac61b0269 0x1a5c2cb45e78d2e 0x16e634c85b88b2f))))) (q (q (q (q (w 0x1612303c6990c0d 0x1a6448345858d32 0x188e34986228c37 0x162a316c6810cfd) (w 0x196c005458b8d02 0x18e32d80628017 0x17422d1c60d0b45 0xc2400b45d18c1a)) (q (w 0xc3618680168613 0x5a1adc35b002d 0xc2c00b43038606 0xd661ac80168617) (w 0x5a306c6c7002d 0x1f1400b462f8f86 0x194e3df80168c9f 0x5a32dc75d002d))) (q (q (w 0x1f7c00b46678e7e 0x19ee3ea80168ce7 0x5a33fc71f002d 0x1f3400b46818fae) (w 0x1a363d380168d17 0x5a349c777002d 0x1f4400b46958dfa 0x5e3ed80168d2f)) (q (w 0xd7a009c01306bd 0x1b2c1af4015802a 0xcae183832a86bf 0xcba196c3070659) (w 0xdec195432f860e 0xcb61bd832c8657 0x193a197c37b065d 0xe0c199464f8da6)))) (q (q (q (w 0xcc61c183308667 0xc0a19ac3830669 0xd418543038d92 0x96012860c8617) (w 0xd7a306c6d10c5d 0x1b34329435f8da6 0x194e35c865a8c5f 0x19ca32dc6b50ccd)) (q (w 0x1b8c33d46678dda 0x19ee358867e8ce7 0x1a2a33fc6e50d01 0x1b5c3e446818db6) (w 0x1a36362868c8d17 0x1a52349c6bd0d25 0x1b7c34b46958d5a 0x5e37480168d2f))) (q (q (w 0x3d234cc38311e5 0x4c34640f580da 0x1a7e18483d08d37 0xd62358c0130d15) (w 0x91c15146b98216 0x1b2628a829e8d8f 0xd6235cc6b9053d 0xcca365c249048e)) (q (w 0x1b361f383e90a52 0x1b463a1873d1095 0x11a2369c287049d 0xe5c1ca880f05b6) (w 0x11a602885a70712 0x90236bc19104b9 0x3c407784690156 0x9cc3f987c7008a)))))) (q (q (q (q (q (w 0x63c0c181b688d3 0x9cc02284690db7 0x170c2ef86d70fca 0x183c309861710a6) (w 0xacc49b8153042a 0x25b43d7446984e6 0x1c9c3a3870508d2 0x6240df44698ec6)) (q (w 0x1ba62b985348dbf 0x169a376c5750a89 0x90237ec051072a 0x3bc05586fd0db6) (w 0x1f9440780451256 0x177c40686d707ea 0x185c4b288530b86 0x54c10a860f0c26))) (q (q (w 0x1fcc3e382b3126e 0x8da37ec2a904e6 0x1bb43d7423780ce 0x1c9c3b184690dfa) (w 0x1e5c38287470efe 0x1ba628f86e888d3 0x147c37ec5710a69 0x11741c9870e8e3f)) (q (w 0x106c38f81590e7f 0x247c38686e90e12 0x183c30b88530cca 0x1bfc10a82b305e2) (w 0x972374c6f30dee 0x1d7636b8241031e 0x11401f87bd0fc2 0x170c07580f10072)))) (q (q (q (w 0xbcc307861310a6 0xbe449180f08eef 0x1d5c3c98215008a 0x54c3bbc7770566) (w 0x1ba637487a7815a 0x1efe12081cb052d 0x1efc3e1c1cd052d 0x3ac078803b0082)) (q (w 0x183c30986010b86 0xacc49b80ad02a6 0x1d0c39e87410de2 0x1ba637487350e72) (w 0x1efe15382ab0ead 0xdc419146e98dd2 0x1f2623b84730f8b 0x127c0df81890e5a))) (q (q (w 0x247c397871f0e62 0x183c30988530bbe 0xa94159804505e2 0x1bbc3898721042a) (w 0x1ba637487150e32 0x1f3628f85211039 0x1efc38a82a50e31 0x9bc13886f08f7f)) (q (w 0x1f5610d85068fa3 0x1de2374c7d10dd1 0x170c05680f1008a 0x8540a982f90c26) (w 0x1bd438b87d784ea 0x1efc37487550e6e 0x21ac19746e988d2 0x60c0dd47db86f6))))) (q (q (q (q (w 0xa1c3dc47df831e 0x141c2ef868891e7 0x258610c8506920f 0xe4c4b3c5c312cd) (w 0x106c0aa892b12db 0x15c43d487b30f72 0x260605685750ae6 0x175c1ee498f8a8a)) (q (w 0x1e324c9c5fd1323 0x1bb438d49958dda 0x75a4c7c98f132f 0x9024ccc0ed1186) (w 0x72c425499b831e 0x265e1548996933b 0x1d624cfc6ed0df1 0x1bb439d49a18dda))) (q (q (w 0x15d42b987b29347 0x263e139898e934b 0x263c4d3c6ed0ee5 0x11a4374899f1346) (w 0x73420185868dd3 0x73614b82990aa6 0x117422d84150885 0x9042c483950cae)) (q (w 0x3340e686db019a 0x1ddc07780a9015e 0x1ca41fa872b02be 0x177c332895d0dae) (w 0x214c30088910b86 0xbc430786130c2e 0x1c7439082b3008a 0x1e9c38c86af0e46)))) (q (q (q (w 0x73610a87bf04e6 0xcdc3ef82c31099 0x46c1dc845d00a2 0x174c42385950cc2) (w 0x17042e285c310a6 0x1ea4022892b0b7e 0x9cc36187a50f56 0x1c6c0aa841b015a)) (q (w 0x26542a28575134a 0x266a19bc995132e 0x73419b44438322 0x73c1a741cd88d2) (w 0xcde14b85510872 0x1c3c19b89830e21 0x11641c58393086a 0x1bec20d815908ba))) (q (q (w 0xcde38682b30552 0x62438784cb0e15 0x1442d381ed072e 0x163a021c4b30086) (w 0x14c18b803d030e 0x55c02140b18162 0x150405885890b26 0x97406a80d3031e)) (q (w 0x1c241fa870704be 0x1aac37d86ff066e 0x18442f788910e02 0x180436b86170cca) (w 0x214c48f870d0a3e 0xaa410a82f10c1e 0x10e446040438566 0x11640e783990266)))))))) (q (q (q (q (q (q (q (w 0x75c14b883908ba 0x1c44387841b02b2 0x15cc2b185710e12 0x180433286d70086) (w 0xbc4307861710a6 0x1bec10a87d10566 0x267c15487010d56 0x11a40e686f70dde)) (q (w 0xaa43eb40438dd2 0x1bd43b88717134e 0x1e9a021c4690086 0x268413987150f7e) (w 0x11a402186f30eaa 0x117419c83b88087 0xfd43a0874b0836 0x19944ae80f10e92))) (q (q (w 0x185c42988470b86 0x24dc30786110c26 0x2b43e882b302a6 0x1cdc38989a30de2) (w 0x11a437480430e72 0x2c600a86b08087 0xc9c06ac0451241 0x10d41f387e502af)) (q (w 0x205c0eb8553018e 0x15142b98563101e 0x2034409871f102a 0x2244315895d123e) (w 0x24dc307861310a6 0x1e5c38287270566 0xcde3e68534839b 0x11a63e787fb0eb9)))) (q (q (q (w 0xee41bc83050eb9 0xfc234841b08ba 0x2b407880eb0072 0x170c494888088d3) (w 0x54c15989370c26 0x257448f8337015a 0x1f4449b860f10a6 0x4c33d43378566)) (q (w 0x55c3904587802a 0x1ca4063843507ce 0x18ac4ae81d70aa6 0x183c30988531122) (w 0x1cc40af821f05ee 0x158c2b8872b0e66 0xacc19b85450ae6 0x24ac3c941578fa2))) (q (q (w 0x87c17b86130b86 0x1e6c3d187a1057a 0x15142b985630ae2 0x55c38c80ad02a6) (w 0x239406b41578fa2 0x3ec25381d30876 0x154c0c8818f01fa 0x97414c82970aa2)) (q (w 0x214c300889103ae 0x1c3c10f890d0c1e 0x158c2b887090e22 0xacc15385450ae6) (w 0x78c0ab86f70dde 0x55e3e881cd0fa2 0x129c0c780ff05a5 0x97414c855103f2))))) (q (q (q (q (w 0x205c40a8839052e 0x18044488665101e 0x15cc2b1857110a6 0x24dc2a2860f0c2e) (w 0x1c9c15982a702a6 0x78c3cb87c70fe6 0x170c3328468839b 0x184c30b8853108e)) (q (w 0x54c49b860f0c22 0x24a439042d38566 0x184c12785c3014a 0x87c33d82f7047e) (w 0x1cac39888c902be 0x14cc2b9857105a6 0x932169c2b30a8a 0x23243c88337847e))) (q (q (w 0xb4c2a2853308d3 0x7442541cd839a 0x6440c780fb00fa 0xa6408d83b908ba) (w 0x211c33280a504ba 0x93c42986010ba6 0x8fc30786110c2e 0x56410f890d0122)) (q (w 0x1c4438786950836 0x158c2b888c90e12 0xa9c2a285330ae6 0x1aac38086ef0566) (w 0x73437b87050df6 0x75a00ec7d102ae 0x24616382730eba 0x25220abc2870a79)))) (q (q (q (w 0x7360aa841b12da 0x18da021c2570085 0x214c48f42d3842a 0x180444a81248b1f) (w 0xbc43bb860f014a 0x203c10a82a502be 0x184231bc2b30ec6 0xa9417882990c06)) (q (w 0x8f428c4657842a 0x57c10f82f68d63 0xb4c3b3876d0db7 0x16ac1cc84408dd3) (w 0x1954273803f02b6 0x173c2e5862d0b5a 0x73c0938101009e 0x195c14b80f90806))) (q (q (w 0xdfc0878215054a 0xd041da845c824f 0x11424f83931252 0x18ac3328793076b) (w 0xbdc30986170b86 0x40447780d68b97 0x4cc21d8439012e 0x1c440eb85530cae)) (q (w 0x18b626c84868267 0x5432946558aa2 0x33409346578026 0x24742a885530192) (w 0x1b5c48f895d03ae 0xed43f841278566 0x20a441a815f0daf 0x57c1da4719902e)))))) (q (q (q (q (q (w 0x18dc3b3876d0ebb 0x199438c81270ebe 0x180444885c30c56 0x184c30a861710a6) (w 0x158c2b886e90c1e 0x49e15985450ae6 0x49a31bc5710a6d 0x4cc38441278fa2)) (q (w 0x22442a285730ac6 0x1bcc169860f10a6 0x43c3e882b3024e 0x1e840af85ca824f) (w 0x15142b985710f36 0x24143d14133842a 0x1e5c37b8133057a 0x10c3e881270eae))) (q (q (w 0x18ac33283b48087 0x7600e8042824f 0x2e00585eb03a5 0x248421a832707cd) (w 0x114448862b0aa6 0xbdc3f2860f0c26 0x2054406815f043e 0x121c4124133901e)) (q (w 0xc52374c7cd0ae6 0x1fbc1938045093a 0xc5640f882d07ce 0xeac1d680150619) (w 0x1d5e1f383e9006a 0x242c3bbc38f1181 0x1f2c40d849b0a0e 0xc5410f84db0eae)))) (q (q (q (w 0x12cc26484d509a6 0x10e42a3837f0f9a 0x154c26c84350dd2 0x224431585b50aa2) (w 0x15c430786130c2a 0xee42008440862b 0x18a444888470aa6 0xc5c32c833d0c4e)) (q (w 0x39404885ad0fb6 0xbdc022849f02b6 0x1fec413821f0fd2 0x247448f895d0f9e) (w 0x9740c881d7019a 0x16bc19e46298566 0x1fbc07883170b8a 0x20143ec8443015e))) (q (q (w 0x87c0d981b10fb6 0x18a40af82f7043a 0x6340c88133062a 0x97448e80c7019a) (w 0x25742b8857303ae 0x1b5a099c2b3123e 0x185c2e1862b0cca 0x57c10f82f70c26)) (q (w 0x4cc40b8829106a 0x15c42b185730566 0x203c36d88148267 0x126c18f83b88363) (w 0x6dc0dc804501d2 0x74c000818f02f2 0xd1c20084030536 0xc441c683408003))))) (q (q (q (q (w 0xf741968045093e 0x4220863901a2 0x18742f586590c4a 0x165c03185ad0b62) (w 0x136c17b814d02b6 0x209c10f84df09ba 0xdfc15986dd0f9e 0x25406480ea8003)) (q (w 0x2741f440958202 0x5c05b83ad024a 0xa6c25381d302ea 0x16b42f585cf012a) (w 0x207c373852100c6 0xbdc10e8211043e 0x57c21d843f0872 0x154c1bf84350002))) (q (q (w 0xacc08782570aa2 0x20a436d88348003 0x183c35181b10002 0x16542d785c70bae) (w 0x214c2fc8603108e 0xacc2fb85fb0bfa 0xf9c06381d68003 0x1fe41c283831016)) (q (w 0x78c000895d0266 0x15c42b185730566 0x8fc05b824e8003 0x5e6464868b0267) (w 0x23240d8c1330d2d 0xc5624388308367 0x136418a83b51109 0x170c31586650aa2)))) (q (q (q (w 0x183c30986171122 0x23240998016862b 0x9740c68314863f 0x170c0bc891f0e32) (w 0x185c33286130c56 0xacc18f821f05ee 0x183c42981b302be 0x57c18f821f05ee)) (q (w 0x4299852f0366 0x15c42b185730566 0x1c42000c7d10a8a 0x5e628f85630caa) (w 0xe4c0e984a50a0d 0x25c37f829b093e 0xc5c1a040d781ae 0xcb424f8393007a))) (q (q (w 0x34c21d858907b2 0x17ac2de862501ae 0x18c2d685b10b26 0x16d417b816102a2) (w 0x212430285b70bae 0x5e435486a70d4a 0x1c340c68191031e 0x78c48f81d704ba)) (q (w 0x1c0435586fb0566 0x158c38885730e12 0xf62b8870f043e 0x2941dc83110dfd) (w 0x132425840d3824a 0x27414d87570392 0x1f341b080d301f2 0x11442d886390e0e))))))) (q (q (q (q (q (q (w 0x136c21a843b0872 0x54426c84df09ba 0xbdc2a8855302c2 0x180c423860f0d46) (w 0xf42fb88530bf2 0x1bec15987d104ae 0x1c2438187010d56 0x87c2b187110ae6)) (q (w 0x1a5201ec5710e1e 0xf429988c90266 0x600087050a8a 0x57c15e821f0b95) (w 0x15c43cd87a30f42 0x1bdc2a285730ac6 0x10c00e80010f2e 0x16bc2e240018fa2))) (q (q (w 0x18c34184e6803b 0x154414d81f9094e 0x87c24f893c807b 0x21f42a84043808a) (w 0x34e0c884df04ba 0x57415786070b51 0x117206bc155029e 0x16b42c683990832)) (q (w 0x154421f843909b6 0x17e433286a30aa6 0x7449041798bfa 0x2bc3d4801d81e2) (w 0x3240c785890072 0x247c0eb825d065e 0x182c311817912ba 0x1eac3d286c30c12)))) (q (q (q (w 0xaba0d9c27301a6 0x1b0c06b81b31302 0x1ee406989a50f56 0x15d42b187bb0ae2) (w 0x129c00240d784e6 0xa5c2a985510806 0x17e430186a30532 0x100c08040058bee)) (q (w 0x180444882990aa6 0x39c3d489210c4e 0x247c0eb832f0192 0x17ac312800512ba) (w 0x16b403185b10b9e 0x1b0c0aa814f02ba 0x1613980d30f56 0x154c09784030129))) (q (q (w 0x171c35185cf0532 0x17f42fc81790c06 0x2bc00e40958bee 0x75c06680910fb6) (w 0x18ca00ec04504e6 0x18042d58299009e 0x21a097c5bf0b8a 0x3e402782990c06)) (q (w 0x24a405281250256 0xe4c00e8221025e 0x257448f87a9008a 0x1e94361871b012a) (w 0x260413980d30f56 0x1eec3dc80d7000a 0x15d44d285630ae2 0x5434d400584e6))))) (q (q (q (q (w 0x1354264804f8f5a 0x15d400287ae810f 0x23fa002c1e30a8a 0x151400285750ac6) (w 0x141c24f87a8800b 0x114c26d8639097a 0x1a8c2a985510872 0x1e942fd85f90b6a)) (q (w 0x18c204ac2190f56 0x127c49081bf0bca 0x1f6c07381870f52 0x257448f81d70122) (w 0x53c0ae85b1012a 0x8643d587a50d86 0x1ea204ac27301a6 0x16bc2e38665076a))) (q (q (w 0x20fa06bc5fb0bfa 0x105420c80af09b6 0x1a9422e89290aa2 0x39e1c986630b8a) (w 0x16ac0df81e70a0d 0x7407385950b6a 0x1ea4022849f0726 0x75c12e80c9031e)) (q (w 0x25406b895d123e 0x1ee43dd821901a6 0x1b0c3d287ab0eb2 0x26942b185710f5e) (w 0x762a282730aea 0x7204ac51b0f69 0x158c3dd4005800a 0xb1c2a2801d8aea)))) (q (q (q (w 0x4c3394005800a 0x1db4266865681af 0x1440f640e78ec2 0x144cf4051842e) (w 0xeac28c40058002 0x11424f81be825f 0xfc0ae80f0829f 0x10e421f88c082bb)) (q (w 0x6ce080829a82f3 0x16b42f585cf03a6 0x133c2a441d380c6 0x85e2b4854483cf) (w 0x600080051329 0x1a22002c5210a6d 0x13742a842218c56 0xc3c193833a855f))) (q (q (w 0x12cc26c8471090a 0x16bc2da85070a0a 0xc5e13e8886862b 0x199422e432d8dea) (w 0x136428043478d1e 0x106431c43618966 0x192c1ec438d882a 0x13c2228c54f0883)) (q (w 0x129624284890412 0x1de225ec2d70f01 0x170c3158665076a 0xadc17b86130c2e) (w 0x15cc3c1878b02be 0xed613a821f0ac6 0x18ac2e182750eb9 0x13c630b86650c26)))))) (q (q (q (q (q (w 0xed2297c27d0a75 0x14621dac32d062e 0x199434740a18142 0xd1e1a385048b1b) (w 0x37606e844d07c9 0x41da83170ee5 0x166409343b58aea 0x141434886890d1e)) (q (w 0x211c1dc41278726 0x16ae32485be8b2b 0x16de49985af87b6 0x1dc22dec66508b1) (w 0xed600083b5062e 0x15c41da83170f11 0x13c417b43b58002 0x172e13a821f02be))) (q (q (w 0x1df400a80130d25 0x181e28d87848bd7 0x18260af81530e55 0x18ba312c523109d) (w 0x18a639088c9016e 0x3b2319c4ab09dd 0x94413580a5018e 0x192e11c81bd031a)) (q (w 0x192a32ac2b705ad 0x151232cc5e50b32 0x211c49643b5876a 0x2b420d89490b82) (w 0xafc16085928cc7 0x183c44885548583 0x1a6e26c84848d07 0x1e2a06ec0dd07d5)))) (q (q (q (w 0x5a361c51d0a46 0x200a36bc013002a 0x9fc29b46db8916 0x1d643aa86e98a46) (w 0x11424f864a8e33 0x184c2e185df0fca 0x57c15b821f05ee 0x203c40b881504ea)) (q (w 0x15cc2b185710f5e 0x14dc13e85230aea 0x148c382879704fa 0x1d7615b89368eaf) (w 0x41da87570efd 0xed626985468003 0x1d5e31c80cf0b61 0x9323d2c4c50a8d))) (q (q (w 0xb2c2a9427784ee 0x136c25a85008597 0x141422985548f4f 0x116c27d855488a7) (w 0x1f7e26e854e8faf 0x213606382b104d1 0x55420d8393068d 0x57c27882f8868f)) (q (w 0x1ba2278c21f04ea 0xadc157484f8afe 0x54009865a9103 0x66c2ec85ce910b) (w 0x7ec0bd84030202 0x154c2a880c9019a 0x97414b82991102 0x214c300889103ae))))) (q (q (q (q (w 0x66e15982f30c1e 0x1766068843b0b6d 0x5e2440c23f0cb5 0x11740fd84a700fa) (w 0x154c2a8811b1072 0x174c332825d052e 0x185c42986011122 0x106c49b860f0c22)) (q (w 0x57c15982a7015a 0x75c4618932912b 0x23be28d874c91cb 0x66c152873511ee) (w 0x1d443e8815f112a 0x15c439d874b0ea6 0x1d0c2ba85730ac6 0x2256378873d0d66))) (q (q (w 0x221247fc52112bd 0x22542a248858e8a 0x1ce43a383170e6e 0x137c2a840018002) (w 0xb2a164c2c9112b 0xdf42a742cb887e 0x10e4202491d86fe 0x15e441a4405882a)) (q (w 0x15943dc49218ad2 0x9da490c9210f76 0x247c01e42778472 0x24f62bc88269267) (w 0x257e1bc837d08b5 0x20b24b6c30d0a31 0xd8c1dc498189a6 0xdfc282498386ca)))) (q (q (q (w 0x1594413498f86f2 0x15dc41449958ace 0x1eea4cac995106a 0x15ec41448db91b6) (w 0x9c07745698ad2 0x105422c49978052 0x267e05b86949337 0x2686153815905e5)) (q (w 0x268e01f815b01e1 0xb3e16782cd0b51 0x16a610c821f0eb1 0x1cb24d3c2b10ab5) (w 0x1da24d4c7310996 0x26024d5c76d0996 0x5406b4981899e 0x35e4168801099a))) (q (q (w 0x134436bc8070dad 0x135436b49ad8996 0x26b406b49af899e 0x26c6265854081af) (w 0xbca058c7f50161 0xb1412f49b382be 0x6fc0bb81bc858b 0xe40c581be82ef)) (q (w 0x26de1918478936b 0x26e612e844304bd 0x24924ddc1010531 0x1b8446049258072) (w 0x1a4a370c7ff0fa6 0x11419f47d3847e 0x1cac05b8696937b 0x138e2718550937f))))))))) (q (q (q (q (q (q (q (q (w 0x94c11f823d0ccd 0x270e11f86949383 0x94c11f823d0d29 0x271e0d18486938b) (w 0x272611f823d0f21 0xbe24e3c52b138d 0x272412949cb82be 0xb3c44a88c09393)) (q (w 0x96c0de42cf8c36 0x1abc38e88c084b7 0xb1606682c4912b 0x1a2a0d9c4a70365) (w 0x8b416a49cd816e 0xcfa4e7c2fd0602 0xc9c19f49d1865e 0x2756022879293a7))) (q (q (w 0x275e39780b70cfd 0x146207fc0ff0809 0xebe1d78405847e 0x276648f887d055d) (w 0x15bc43249db858e 0xb5c43e895c93bb 0x4624f0c2c713bf 0x1dca0a5c0fb0296)) (q (w 0x222a4f1c27304ea 0x88419f488b843e 0xcfe1bc837b131e 0x14ba4c7c0b704a5) (w 0x2224282452f8a46 0x264e4c9826093cb 0x9d405681531251 0x14841fa853493cf)))) (q (q (q (w 0x121410481a493d3 0xffa4f5c51f0912 0x22ea4f6c5370a42 0x27c607889ef814a) (w 0x19824f9c27313c1 0xa1c4e749f58b86 0x13644d3825c939f 0x269e139819508fe)) (q (w 0x19dc4fbc5ff123d 0x125c0ca826f0902 0x17f42eb83da93f3 0x24642c785da93f7) (w 0x32c425458f8312 0x91418440cb819e 0x2ac07849fd8486 0xc941e549ff8072))) (q (q (w 0x64c435832a9403 0x18520c9c47f08fa 0xaf417b847f0b66 0x9fc29c486b832a) (w 0x15f429a427f8a46 0x924082829e9407 0x17b612385ec820b 0x21da502c28b11c5)) (q (w 0x1852503c52107e6 0xbd42838a098b6a 0x283628b83cc9417 0x1b324a7c94f05f1) (w 0x952507c0c7086a 0x8f41844a11850e 0x9461288969047e 0x6543d1897d0f3d))))) (q (q (q (q (w 0x214c12f8261057a 0x6f24b4c0ef0b7e 0xca44c9485190a2 0x1dc24c9c19512fb) (w 0xa2c4b94a138a46 0x285e4578324942b 0xdbe1e6836f0649 0x286613a821f029d)) (q (w 0x3ba50dc5630a71 0x127402281bf126a 0x10942b98544926b 0x287e30982ee943b) (w 0x22fa493c28d124d 0xff429e48bf8516 0x288e2b1855a9443 0xac426c84dd0f46))) (q (q (w 0x9d40af85cb024e 0x19d2512c495043e 0x13744354a278bae 0xbda435c495043e) (w 0x1e72514c91f10aa 0x28ae3cb851b0f92 0x27e2516c4cb0a85 0x224416b49f98652)) (q (w 0x28c60aa80ea945f 0x11a2519c51d0a31 0x9e40ce44698516 0x15cc4f4419d847a) (w 0x9cc509853a946b 0x284e234873904da 0x264e06889930f25 0x147c290879f0f32)))) (q (q (q (w 0x1dc437e84690e72 0x25a2509ca130a5e 0x1dc43c6860901a2 0x8f413e82870186) (w 0x9b423487391392 0xfe43cc8793008a 0x1ce44e483f3077a 0x1e721deca1308d2)) (q (w 0xef43cb851b145a 0x9cc4c943bd8ae2 0x14843b8879f0f32 0xef429b85230a3e) (w 0xef623487390ae2 0x65426e886704c1 0x1e6413980d1092a 0x14843d187710f3e))) (q (q (w 0x1ce428e85230a3e 0x2754076486788d2 0xcc424449698b8e 0x9840c681950f3e) (w 0x34423487390d82 0xef43d088670f32 0x1b044b485fc8d83 0x1ce44e480a501a2)) (q (w 0x1892360c79908d2 0x16ac07549698ac6 0x271c3cf499387b6 0x32a4e3c4d909ba) (w 0x3c44d182bf0072 0x1aa4424859905ee 0x87c4c989c70a9e 0x1e6c4c3878d02be)))))) (q (q (q (q (q (w 0x1e8c31285730aea 0x1e54360877112d2 0x272405286bf0f1e 0x1e840ba84690e72) (w 0x1e32065c799077a 0x9b413a85370aea 0x21a20bac4690e72 0xc542e246bf8aea)) (q (w 0x127c494879d0f3e 0x57c28d8393144a 0xfcc3cd87970f26 0x2724052853513d2) (w 0x1ce410f886702ea 0x153422d431588d2 0x184c330850505ee 0x3c42e285c30b6a))) (q (q (w 0x87c0228393093e 0x1e8c3c986c182be 0xc542b985630f36 0x5d406586bf0f1a) (w 0x11a439c89c9014a 0x32e1de87a110ce 0x32c37b80c11455 0x9d436040cb9392)) (q (w 0xc56504850082eb 0x32c4e480bb0f21 0x178448640cb9456 0x163a1dec21f057a) (w 0xecc3e44469842a 0x19d42eb83d88b1f 0x57c44146c188fa 0x1e3e14688608e73)))) (q (q (q (w 0x14023c8c4210a89 0x127c28247938976 0x10d42ac47958726 0x1e7645182f68f33) (w 0x156c21a82b108b6 0xa344b948678ab2 0x261e34e87389107 0x1dda4d1c2b105dd)) (q (w 0xca422047778732 0x271e1d283ca8883 0x272615f821305ed 0x137c10989e50aa9) (w 0x169402a49d5857e 0x131423940558b2e 0x116a4f2c4a50b4b 0x13ec2a84a139146))) (q (q (w 0x15544448794944b 0x51404c80de9113 0x116a04cc3eb07ca 0x289c1ef4a2b8726) (w 0x22de2b788b6944f 0x9424acc4dd12b1 0x123433e42518182 0x28de26e847c8cfb)) (q (w 0x223c2414a39891a 0xff429d4a3b855e 0x28fe188833a947b 0xb962ab820b05c9) (w 0x13fe1c9849309fd 0x155e179892301dd 0x2302520c8910aa5 0x14da521c4df09b6))))) (q (q (q (q (w 0x3c2522c5230502 0x160429e496792ce 0x14742b78860948f 0xef613783bc90c3) (w 0x28ea524c57d0a79 0xfdc29e4a3b89ba 0x14742b689269497 0x14742b5885a949b)) (q (w 0x14742b58536949f 0x24c6149893094a3 0x294e22383f507cd 0x61410e824104c1) (w 0x17940dd81bd0316 0x61615c82730bfe 0x16642f2825b01dd 0x2bc2c2418b84e6))) (q (q (w 0x15b44f441bb8152 0x6f443f826284b7 0x295628f84888b0b 0xf724f4c57d13d1) (w 0x113252bc0d10652 0x2640a283cd080e 0xfcc2908a071136 0x234c22c4a59874a)) (q (w 0x6541304a5b8aa6 0x3bc2cc86a894bb 0x120252fc15f05ae 0x17fc4ae4a618b66) (w 0x25f6068897c94c7 0x2772532c287122d 0x51406f4a67850e 0x6440c7884a94d3)))) (q (q (q (w 0x29ae19483de9097 0x2262523c28f148d 0xa3c29b4a6d87e6 0xe941f983cc94df) (w 0x29ce28f885a94e3 0x133621884cd0a8d 0x23d62b2852511e9 0x160e2c1861d0639)) (q (w 0x44e089811708b9 0x45e25984130a91 0x23a253ac39308a9 0x4ba474c23f050a) (w 0x81c0c0412f8a4e 0x9c448641818406 0xfc42128a0094ef 0x10ec3604a01874a))) (q (q (w 0x147c4f246c18652 0x161e392858693cb 0x9aa392c23b053d 0x70a050c2450142) (w 0xc2a045c1c10116 0x11142ae4a798486 0x57c13a8928888b 0x26ee2e789ba94f7)) (q (w 0x99223fc48d08fd 0x12ac2794265858e 0x29f6288850f0412 0x29fe1c383850ab1) (w 0xb5a540c23f0d19 0x344163826510fa 0x2a1620d8a5a9507 0x24f43d94a878876))))))) (q (q (q (q (q (q (w 0x78610181e0927b 0x80e3dd82710f15 0x2a26346857f002d 0x1eba545c2c7055d) (w 0x15fc40f4a8d8aea 0x16043dc4a8f8f62 0x15c43dc4a918afa 0x86c3b54a938aea)) (q (w 0x158c3b74a958f6e 0x2a5c10d801c952f 0x2a6e2b188349533 0x1a4a54ec571104d) (w 0x2a861268a9f847a 0xb5a551c7170266 0x23244e14aa5858e 0x13942a84aa7849a))) (q (q (w 0x50c17242bf857e 0x684243826704d6 0x23243e9824c8287 0xb9611f8a9e84cf) (w 0x1396018803304d5 0x21921b7c36f079d 0x1f4e13683cf8ac6 0x11f21f0c3e10ab1)) (q (w 0x289e19480d1144e 0x282e0af83931415 0x150a54fc3b10a31 0x156410584ef0956) (w 0x9c43d74aa98aba 0x9c43d94aab8efe 0x198422b4aad8f06 0x2ac602681c6955f)))) (q (q (q (w 0x7041178a7d073e 0x29f40e04ab3845e 0x71a55ac50914fb 0x2ade1d0808d811a) (w 0x70255cc4f306a6 0x2ad42888ab90412 0x143c1b68ab68383 0x2acc0e0c1c10a1a)) (q (w 0x9b42bf822f114e 0x1f4c0e042098fa6 0x146c38541c184da 0x1e1255ac7051567) (w 0x2aac28d87b504e2 0xfe41048625156a 0x826136853d0382 0xe74104832308ed))) (q (q (w 0x1f4c0e083f914fa 0x706539826d0a7a 0x70411488c9034d 0x69e312826d114e) (w 0x69c026c04d0385 0x69e13681c10462 0x1eb438182710ef9 0x1af413886ac8383)) (q (w 0xc6441f42098d8a 0x110416b42298626 0x30c4bc42318876 0x69e2b881a68647) (w 0x11061ca816108b9 0x36e1d680db07dd 0x32a026c08b0099 0x9b4133408b8476))))) (q (q (q (q (w 0x9b44644a7d84e2 0x1a3411f89509557 0x24ba555ca7d1556 0x55420d889d015a) (w 0x11cc1e387c4913b 0xf1e46a88bf08ee 0x1f1624984dd0d81 0xcc246ac51707c9)) (q (w 0x13940704331806a 0x24be262854281c3 0xa8a55ac64907b9 0x441ae86b903c2) (w 0x222a085c10b0492 0x232433341e184ea 0xbda445c1330d73 0x1f1440d4ab78c26))) (q (q (w 0x4c3334ab98fd6 0x25f255dc80b002a 0x2afe3f88abd832a 0xa2c14687530e22) (w 0x9cc55f4ac184da 0x2b0441b4abf8ea6 0x208428f88330d86 0x28c2361c51d0a42)) (q (w 0x13242a14a3181a2 0x22e614588b89583 0x199a459c0a51165 0x146c4174ac3816a) (w 0x120a563c7c9158b 0x15c447844838cda 0xcce01a83328cdb 0x195a19ac0350669)))) (q (q (q (w 0x26044d546578ec2 0x236e2b488da91e3 0x26ba4c0c4c51359 0x2f44cf49ab8992) (w 0x26b606189cc933f 0x11c2430c29110c1 0x2a4449e49af8996 0x36e29680da927b)) (q (w 0x39a033c06701e9 0xb43ed40e79356 0x1f6e11f898e81eb 0x25624c7c2731579) (w 0x1acc368448d891a 0x37629680dc8da3 0x2296c2710bb1 0x1c8c44a45d98352))) (q (q (w 0x25662b789ce912b 0x160a0cec0110339 0xdf40bc4583860a 0x239613888e482f3) (w 0x212a4e6c26f1451 0xde43bb484b8056 0x273e1bf8a428eef 0x8a2050c52b0141)) (q (w 0x9cc4dc4229860a 0x49e24f81269373 0x42a167c91d059d 0xcd4501410b801a) (w 0x676007819c866b 0x21aa021c2750085 0x9c40cd486b84de 0xb9611c82e48337)))))) (q (q (q (q (q (w 0x2922514c6c30a69 0x18b2521c3fd0526 0x2641b7462d831a 0x6144fb4a91874a) (w 0x6f20c2c195008a 0x230c131493f927e 0x127436f4abd81de 0x2b26158855c8dbf)) (q (w 0x287a565c56d0c49 0xe5c4e84a1f8bbe 0x6ec06882410c42 0x18ac07880ef015e) (w 0x6540c8818f0b86 0x9d417b893f0c26 0x64624f821f008a 0x28f2120c8c304bd))) (q (q (w 0x296a12fc27d0a46 0xaf43c246218876 0x8ec437493f905e 0x2b3611e824e93a3) (w 0x17aa567c4c30a85 0x150c26684230986 0x2b4e211854495a3 0xa7a56ac4ad0539)) (q (w 0x8bc1804ad78212 0x28861488a2095b3 0x94a56cc28f15b1 0xdb42864adb8116) (w 0x10ac2a2450d8a1e 0x151c26885ea95bb 0x8ec0ef4adf8f4a 0x42436588f883bf)))) (q (q (q (w 0x108421685ea8d97 0x2b8611d824e91f3 0x16212ec2c704b9 0x16609281290112) (w 0x2263a887c50ea5 0x4962a183750a89 0xfdc19841298ac6 0x20b424e87ee95c7)) (q (w 0x126c24f87ea95cb 0x12f43c14ae595ca 0x1d24044874e897b 0x52044c74b0e82) (w 0x1eda573c4d50992 0x1ee43d487bb0f8a 0x6041734ae98f66 0xb7c363813f0206))) (q (q (w 0x3c123805705a2 0x12643a6405783b6 0x209a081c4f515ca 0x17b20c0c74b043e) (w 0x2b9c0f9405780ae 0x3c36581db00ae 0x1a2422982f680af 0xc9c4c641db8c26)) (q (w 0x21644488a390fbe 0x1b1e05e825488a7 0x2322365c98f0fdd 0xfd419847df8516) (w 0x202c2b18558931b 0x28e63618387070a 0x2ae64158ab91045 0x24b2575c57315b9))))) (q (q (q (q (w 0xa0c46446438c86 0x10c42118014925b 0x2bbe28f848495db 0x2592578c2911495) (w 0x9e44434af382a6 0x2bd6145824c84f3 0x2bde40389450a2a 0x2be61c1838715dd)) (q (w 0x200a57bcaf70e89 0xd544d54aef95de 0xa1c41b853695f7 0xe1c287823515fb) (w 0x6a403a806b0702 0x2bdc4038afb0ae2 0x2bde0b583ec846b 0x252a535c43b14d5))) (q (q (w 0x244c129494b8476 0x2bfe15989a095f7 0x1d84155894b0b0d 0x1eb41aa835706a2) (w 0x252e04d82528ec3 0x9ee11c827b0499 0x183a580c4851005 0x15c42854a2f945e)) (q (w 0x201c1c38381046a 0xe061fe8af6846b 0xeb61f383ad01bd 0xf9e40586c314fd) (w 0xeb2285ca090a09 0xeb61c18073070a 0x200a0bec17d0349 0x29fe3e2880795f2)))) (q (q (q (w 0x2bc43fc83e7046a 0x1eb43818af78fc6 0x18943be826f04e6 0x148c137877c9607) (w 0x1ff41c089270f5a 0x18943be4b039606 0x2c0e581870304e6 0x1ff232cc6590cd1)) (q (w 0x32a1c0c38115ee 0x2c164f98af791c6 0x4cc06f889307dd 0x281c3fa81cd0b0e) (w 0xd5c1c283510a42 0x2c0c1c1835500e6 0xe043818625050e 0x1fe206fc2350fc6))) (q (q (w 0x1ff41f380df160a 0x1c0c312877d050e 0x263c40340df8702 0x1894403c77d0fc6) (w 0xa1c06f88ff0ff2 0x1b6a06fc3810e06 0x8f43be81a5131e 0xe0c03a83870472)) (q (w 0x1c0c12685150352 0xfb41fe83818fc6 0xe0236dc8ff0ff2 0x23fc3fc86db02ce) (w 0x1c0c13e880682cf 0xf921c0c167051a 0x14841fa86db875a 0x9f414683810ff2)))))))) (q (q (q (q (q (q (q (w 0x59e1c1838502ce 0xf9413e828d0759 0x14841c183850a72 0x28ac13e86588703) (w 0x202c15e854d0efa 0x57c15881270abe 0x1c0c24f80450b96 0x1fd41c083f70fc6)) (q (w 0xe141c38521140e 0x1eb410f8b030706 0x1f8a093c23501be 0x49c3fc823514fe) (w 0xe064b18738824f 0x59c3fe812707cd 0x1f8c0c887f482cf 0x5bc0a983ed07f2))) (q (q (w 0x1cc03589270e06 0x161c3e086cf06ee 0xd441aa835702ce 0x1df41f382bd046a) (w 0x59e06f87ad0c4a 0xf9c0b381270ff9 0x1b2457d8544824f 0x147c40189db0196)) (q (w 0x152c17381270a2a 0x37c312877d07ce 0x8d403a80731606 0x1d63e287e280e7) (w 0x76a06fc57500e5 0x200423f86710d46 0x12540ca84dd11ee 0x9bc15e8af91006)))) (q (q (q (w 0x37c3d6821f0efa 0x202c2b987fd046a 0x49e18b80730ac6 0x1d84381815f10d5) (w 0x9bc4ed83bd0196 0x49c06f87ad0efa 0x158c40585730ffa 0x8d457c880300e6)) (q (w 0x12cc0f54073862e 0x49e0ca867c81bf 0x1d120b3c32907b1 0x64438407380e6) (w 0x58411182f88033 0x64600d887082df 0x84c25a84b902f1 0x15cc29c41db8446))) (q (q (w 0xd562ba854286a3 0x14dc1abc5151299 0xdde2ba8073051e 0x141d6c28b00e5) (w 0x14841c38b0087cf 0xbda1f6c3830ff2 0x834558447f8a16 0x1df40e082bd08fe)) (q (w 0x1eb40af8a3900d6 0x1f8c1c9870306ee 0x8d42b987fd00e6 0x36c3ef864e80d7) (w 0xfb426e849300d6 0x28e411a80730fc6 0x1fe41f38383070a 0xa0429986da80d7))))) (q (q (q (q (w 0xe0c1c283e700d6 0x24c43fc852100e6 0x1ae03987f90a42 0x8d206dc28111f5) (w 0x1d60358a3900ea 0x2bba11ac43b13f5 0x1d61c1838700ea 0x1cc140c29311c1)) (q (w 0x295c531865080e7 0x1df40e082bd0707 0x1eb429b85230fc6 0x1cc381857306ee) (w 0x1ac03a87fd1472 0x15cc1d688a71006 0x161a035c0750ffa 0x1ce2178421085a))) (q (q (w 0x1d622c836508b5 0xc520e0c5710e61 0xc9c44d436589b2 0xe1650b83ca86ef) (w 0x2624009835f12d9 0x132455d438780d6 0x1ac03b43ad8846 0xb4603582d080ef)) (q (w 0xb52115c06b0455 0x1ac16f42d580d6 0x56035801485bf 0x4a113c06b044d) (w 0x1ac4ac401380d6 0x15e035805687cf 0x2bb21f6c06b15cd 0x29a41f2406b80d6)))) (q (q (q (w 0x12e621a8a2a896b 0x142e0af8a1305e5 0x1fb22a6c3c308e9 0x1d3a2afc49d0922) (w 0x157e2af8741091e 0x3543158155155d 0x10b4027464f8726 0x19c610d89ca8cb3)) (q (w 0x250a33ec563102d 0x4c407746c98ac6 0x108c26488848263 0x1b6e473875e8d9f) (w 0x151426484230161 0x20a421587328e07 0x203c21587268e8b 0x1df628d88228ec3))) (q (q (w 0x1eb6018803507d5 0x18ba3e0c5651361 0x68c07047e3802a 0x4c00a867e8347) (w 0x4c00a83088feb 0x1a5a190c32106be 0x271a3fcc013002a 0x1a023fec51913fa)) (q (w 0x1042400c013002a 0x91453c44118756 0x10b42108aba848b 0x68412284889007) (w 0x201e21687f8848b 0x7ba405c5650a89 0x17aa0f7c29b0392 0x122a435c4230862)))))) (q (q (q (q (q (w 0x159c2ac44ed89da 0x1ccc1d6876e90e3 0xeb62a281250a86 0x1e52449c4231575) (w 0x228c17c48fb843e 0x24c6198897e924f 0x250e3b384c90ff1 0x1b3e38986cf0e69)) (q (w 0x253600980150ce5 0x1da4acc0130d29 0x11e203bc16902c6 0x544ac44c7898e) (w 0x25b24b1c42d12b3 0x15c431249fb8176 0x68e00881a293fb 0x19522c8c0c30b21))) (q (q (w 0xadc34ec9a10d3a 0x285e28d86729427 0x116251cc4b30a85 0xdcc1924a5782a2) (w 0xb0410882f686e7 0xf7436c42c18b26 0xf62016c029005a 0x2d44b64a638876)) (q (w 0x29e61fd872694d3 0x1fe2449c4c31125 0x5645424a7f8846 0x146c3e48822950b) (w 0x13840bc4aaf901e 0x1a7a0bcc551057e 0x175c53142bf861a 0x1a7e32a83290d4e)))) (q (q (q (w 0x266a51bc493146d 0x1cc393499b8872 0x2ac621d881c94c7 0x19621d8c40f0761) (w 0x1f143b646598842 0x1c82573c7650ebe 0x2bb639787310f8a 0x206a577c7c50c5d)) (q (w 0xadc3b84af98a36 0x13243aa4771857a 0x1324009862e95f7 0x108c26188849603) (w 0x2c0e2a281250a86 0x1b1a582c23b0a31 0x18dc4f24b07851a 0x21143c44b098a3e))) (q (q (w 0x1de458487870f8a 0x2c3628f86369617 0x2c3e00a835f0619 0x1f24588c51b0e59) (w 0x1e0253cca791627 0x2a1e0ac877f150e 0x87c3b1866d1029 0x2c560ac82f7042a)) (q (w 0x273410a88f70ec9 0x206c1468b09103a 0x106c28d8a5b0876 0x28bc58a49cd82b2) (w 0x273654389cd101a 0x1e041468b0b0c0d 0x29e44e682bd0efe 0x181a4e6cae307ee))))) (q (q (q (q (w 0x2734137877f0f92 0x1d224e6cb0704f6 0x106c0ac83f70c42 0x1cdc3a38713057a) (w 0x1886583827b139a 0x9324e6c7c90f69 0x2732517c23b051a 0x188631087af0a36)) (q (w 0x29e64138a9d1459 0x93a543c85504b9 0x2aba534c23b14d2 0x1e7451546218c42) (w 0x1084403479d843e 0x18861fd8620900f 0x117246ac51511a9 0x6942434b098106))) (q (q (w 0x2c2e21d8896834b 0x18c51285f30449 0x65412e4063810a 0x17ce1468254844b) (w 0x28962b88ad10a89 0x1484568c28d0a75 0x2c5e21d8781162b 0x2c6613d8b070e2d)) (q (w 0xe3453a8a410cb9 0x5844ea84db0b62 0x1e741c9888902a2 0x54613782bd093e) (w 0x155435285b30c89 0x1da2322c2bd09ba 0x2a4eac82d0cda 0x1f34568400b812e)))) (q (q (q (w 0x108c26180b0812f 0x29062a281250a86 0x154a58dc28d0a71 0x2b4258ec25d10fa) (w 0x5443904ad18a3e 0x2c6c2b88731043e 0x1c7439186af0a42 0xaf44fc872082a3)) (q (w 0x1c8c4ba872e8e47 0x188414681510e52 0x54658387271632 0x54421d8b150e51) (w 0xbda0a8c621160e 0x1a0e10f84dd0d06 0x32c29088c914d1 0xbd458582a70f02))) (q (q (w 0x1aa435388490cca 0x56410f84dd0aaa 0x1e22391c28d0d7a 0x1c8e146872312e6) (w 0xa3439189750f0d 0x29a647187708e47 0x9ec310828d0e46 0xe6442c81928e47)) (q (w 0xbdc23f860f0726 0x137410f843b087e 0x43609f810c9617 0x9ec3bf8b170e45) (w 0x5a391c1510c42 0x8ec12788c9016a 0x191458e80cb051a 0x191613782bd032a))))))) (q (q (q (q (q (q (w 0x56410f861905ed 0x20c230cc26f057a 0x220c322861915a2 0x32c54389a08c33) (w 0xaf40ca828d11c6 0x186421d809704de 0x25e31081510e46 0x54604b8b070e25)) (q (w 0x2a1230cc9cf0aa1 0x28fa322c747057a 0x129c11182cf01ea 0xabc2a882c905ea) (w 0x2244424862b052e 0x197433486610c02 0x3d615e83931272 0x191421d88990e91))) (q (q (w 0x25c39b8151051a 0x2ba204bc62104f6 0x2c543d8897509ea 0x2a4c29e4151851a) (w 0x25c3108151051a 0x8fc11e8672812f 0xb3e11e865a82a3 0x283c2a94645847e)) (q (w 0x1a141c885b08e47 0xd3e3bb84e7069e 0x17ca1c8c2470a31 0x25e04b84e78182) (w 0xa8a2f9c66d0f11 0x952086c29d021a 0x1c8c0eb46858182 0xb5c4fb86a88e47)))) (q (q (q (w 0x220e4df82548eef 0x25d441289d914f1 0x27624fbc26f057a 0x1df24ecc26f057a) (w 0x1e0c310828d13ee 0x203c3d9874b04f6 0xbca04bc4e7012e 0x1222310c1590556)) (q (w 0xa4c133419f833e 0x1552133c09704f6 0xbd213dc37f06fa 0x1a322aac9391146) (w 0x1a2a4fbc8c911d6 0xa24507c8c911d6 0xbdc042845c947f 0x7dc031416182c2))) (q (q (w 0x295a543c2f708ba 0x2f44bc4a57887e 0xfdc46a824c95a3 0x2a1421a843b0d02) (w 0x23ac1858ad10cf6 0xaf404b82930fbe 0xe4c3ea426784ce 0x1ca23eac4990976)) (q (w 0xa4c4fb48d595da 0x25a133c267012e 0x2042133c267147e 0x1f143bc49f78f92) (w 0x1e1c542c7890f02 0x25c436826695a3 0x2324475869684cf 0x209c54e8ace90db))))) (q (q (q (q (w 0x2ba40928a7e95d3 0x146c4074a7f8a8a 0x99c5574ae99046 0x8fc11e8696955f) (w 0x25c557828910be 0x23ac333426784ce 0xa26144885f9192 0x205a557c28d10bd)) (q (w 0x99c5574aed9142 0x2a1e543855084cf 0x2c5621884d50a8d 0x150c21184c312b1) (w 0x2c5e2b884cd0a8a 0x1f5a58cc43f139d 0x1f5e17b8619087e 0xe3e20c838f08b9))) (q (q (w 0x151258fc9890865 0x706209841b0382 0x2c7a53fca9d14fd 0x2c2a54ec545024a) (w 0x3c2341c683092a 0x2c642a94b0b8072 0x108c0274b198aa2 0x168c31f4b1f8862)) (q (w 0x260c19c839b0092 0xee422e80f10106 0x2c8626885468b47 0x50a591c4db0c69) (w 0xe40114143848a 0x9163e48ab28047 0x1f7c4cf4b2584ce 0x1bd2594c979164f)))) (q (q (q (w 0x1bc2595c26f1176 0x168a595cb2b12f2 0x88c3eb45a38036 0x228c17947d785ee) (w 0x2cbe10a86de965b 0x18ec30d84e30b2d 0x2a1a271c39b0c7a 0x2c64271461b94ae)) (q (w 0x218c08c44e38672 0x37a31dc2ab05f2 0x8ec14e85470392 0x17ce2f9875481bf) (w 0x18f639a866d0ea1 0x2102431c5f31372 0xc142714a878476 0x9ec07883b91306))) (q (q (w 0x186443144e3932e 0x21042714b3184f6 0x2cce22e899b0476 0x6ec33c851b0941) (w 0x6fc0db8195031e 0x20c42080f08377 0x199452b845d1666 0x185c44888470b86)) (q (w 0xbdc30786110c26 0x17ca041c23b02be 0x19e639b84a1843e 0x57c420c43f14b5) (w 0x9c0158abc94af 0x170c27140298052 0x18443098891108e 0x138e22e899b0c1e)))))) (q (q (q (q (q (w 0xc442d089b90091 0x10e40fb8b310b26 0x2cc600d8a5b0aa2 0x198c4ea88f108e5) (w 0xe6e2d8863f0736 0x8c31fc8531371 0xd8c1b386410c8e 0xab41cd83451306)) (q (w 0x84410f85ad0c16 0x6441dc40238cf2 0x1a842cc884701e2 0x84c49c80630d52) (w 0x8c39a866d0ea2 0x257c22e84e31366 0xc14598402382be 0x211c13d80f10772))) (q (q (w 0x197c42988910b32 0x19e4011865d0cd2 0xa5418b8af502be 0x8e0418a870476) (w 0x19b4359821f0dcd 0x3c2031c6b7140a 0x2044b3434593ea 0x21040318023010a)) (q (w 0x8e0af8083150e 0x2c64031c00903a5 0xdf426f838f09b6 0x154452d843f0872) (w 0x241a681d28103 0x17cc12e81fb10c6 0x2044bc80099176 0x29405680af0152)))) (q (q (q (w 0x19942a8899709c6 0x214c30088910b86 0xdf430786130c2e 0x20652d843f0872) (w 0x18e435081d10951 0x16c4368873d0c36 0x87c1c784fb09fa 0x10fc21c837d0426)) (q (w 0x20e22e82f714b6 0x23c442281f10ed9 0xcac240849113aa 0xa6c0bc81c90716) (w 0x180c2d986a3007a 0x212c2fb85fb0bf2 0x10ec21f837d10c6 0x19b43ec403d8c46))) (q (q (w 0x40401e40858eb6 0x84416085ad0b9e 0x1d7421f843906fa 0x57c17b8679041a) (w 0x20c01ec63d010a 0x2bc065808114b6 0x117405288bb0152 0x5ec14d417982be)) (q (w 0x1cdc368810104ba 0x242d6821f0b9e 0x1804448855103ee 0x25e40bc865d10a6) (w 0x29405780a91176 0x296c21f843906fa 0x57c040875d05ee 0x2dc39840098196))))) (q (q (q (q (w 0x3c400d83b882f3 0x3242cc88470106 0x186c47286a90d42 0x296c1be821f0e6e) (w 0x24ca041c15f05ee 0x16fc42986011122 0x40401e803901e2 0x10e433c88e50192)) (q (w 0x8442d685cf0eba 0x10fc1be815f05ee 0x74e0af808114b6 0x7d42a8887d04b9) (w 0x1cdc0f8c5f103ee 0xdf418b808303a6 0x20417b8a5b087e 0x117401180090196))) (q (q (w 0xa2c314408382be 0xe4c0f841d392f2 0xa2c18b8aa303a6 0xdf422e80830352) (w 0x1d7417b8a5b087e 0x8c065815f0102 0x273c18880488107 0x126182801b043e)) (q (w 0x1242f880910941 0xc142c985a1062e 0x3c41dc81f70036 0x22442cc88470aa2) (w 0x1974334865f10a6 0x10e41be80090106 0x20417b8a5b087e 0x2601180cb02be)))) (q (q (q (w 0x9f446481330049 0x2401486af0d76 0x32c0af80810eba 0x251c17b40098046) (w 0x6ea00dc2230732 0x199422085f3010a 0xbdc30986170bbe 0x25e431e803f043a)) (q (w 0x6c02d80a51176 0x2c24078402382be 0x184c30b85c30cca 0x1fc1a28160804b) (w 0x57c0048023004a 0x8e3de89b88013 0xfe59283b70011 0x1cd402b80b70cb5))) (q (q (w 0x1fe57a805b8e26 0x8ec20d8adb043e 0x1f344b640818196 0x1a0c02b80b7019e) (w 0x1d5438b86bd0c32 0x9ec11d815f0eea 0x3343de86188107 0x106420d85cb0106)) (q (w 0x3ac56d807f082a 0x184c44885c3132e 0xc5c04082f70c1e 0x32c11d841b02be) (w 0x15c3ed801680ff 0x1fc041c1c10eda 0x104c06585450ae2 0xff))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257819062239384),(2,17181630648),(4,21103462054623752994911824965143920665),(5,17613609697087759711067297850243203076),(9,128657491853459),(10,128657491853475),(11,131952268165232),(12,193140408490553005318760169481),(13,279803768724115274511644098577),(14,17248010304),(17,6287740117541098747795518462754820),(18,794786825066792919978278551569),(20,2287648496957834600455),(22,22952984583),(30,1078472745580587030573268776889213370210175925099072017795897400279044),(31,23203836464681670453236209441164418434162493784085),(33,279803768023152512159233417241),(35,9740205143287027277828),(36,24116193267106079557263323442808384454195599712262),(38,101166412513432),(39,1053962173263904832),(40,742796666782169733297973993489),(42,1582216129874555527191914881269764),(43,102815948365981),(44,8117486221324723634324),(45,6899838970221339934748),(49,234972378682401630751502596952781774210456565739290630),(51,102816283893919),(53,128657692844189),(57,128657693253660),(58,1585320401457225760),(59,869290396399902854),(63,1416229365119059510378244911531647883282645008),(64,279803768761098836301012410412),(65,72542448763617808675938348),(66,7516741676),(67,1067472971340554304),(68,76775645018635407138816040),(69,1466426),(70,941353489002733713),(72,51510160895823749418672850371321397252),(74,125357211164736),(75,9371954901325375021183),(76,609131789255712101706524459157),(78,100065961246871),(80,1040432681274622099),(88,1053962173800874068),(95,65289853292827638014066824),(101,1523770),(105,38387564016179101569507369),(106,99136086609449551411879961),(107,1067481769177907300),(108,10256777044239291965458),(109,14497013929),(110,628941247846624910751009652919),(111,742830521501911917075330531340),(112,609131183648982553635815882898),(115,1067481769177907244),(122,52250444832507818819995011397320896111634519135890982665831301126),(123,7969952807728494854280),(127,124826276785104381853261853),(129,1026913081601368137),(130,104466155282579),(133,120409074008211),(134,8043622687135627444370),(137,12986944721039938265109),(139,17180762205),(146,2097357),(147,108203546837467422882455593),(148,2089165),(151,140202431144114),(152,84627131914996503032307720),(153,12349317267),(154,130869688240410236721250326),(160,139653010940059),(161,636375537653852316441593176233),(165,703177749821822150881258446868),(167,732894658104826098746225098777),(168,15302287460),(171,17181638849),(174,84628386293598462681448465),(179,1540287703718486089),(183,96718234970215894344990737),(186,314470925711887851907893633044),(187,89464347826477860678557704),(188,1080945834051108892),(190,819750801170038951),(192,8855446054062535483441),(194,4828252910062378182784755912204668817268613145),(197,8782540868951955669640180626825224),(200,193140409339130255956431208457),(201,487302628425351562695454515688255405555718),(205,21103786506321093292463018965465268249),(206,9076761955202013356184),(207,1108012515215089827),(209,609136322690525066581593317528),(210,74357719596910361150029986),(211,132502493790265),(216,1008907482473668704),(217,52177918748921208590256281481117925394),(224,702623121031274581),(230,279803768465896882977187799065),(233,11341987868),(235,11437553315291949621270),(237,21103786615272209641360240988515606534),(239,129205368479917),(240,96718234826097956214775833),(243,140753663393965),(247,94907170872862041486876698),(255,1076461477756739720),(257,9371810780636921667609),(258,131403183644834),(260,864791194214916153),(267,17114562753),(272,3023177),(274,93696436957031684236566569),(275,869292046472691846),(276,2150185509078721673959301611405318),(277,1085473624947933318),(280,4685936918815998287934),(282,1400689309610860566),(283,8855234388183685071007),(288,1265545583910117398),(290,116558433787928),(296,972894629849669766),(301,17114603735),(302,11437553315291949621286),(303,15100993689),(306,11437553315291882373142),(307,139653010686105),(308,12752183446),(315,1581239),(316,1499305),(317,210015244378174),(319,140751985451191),(320,15100879001),(324,139649319379070),(343,1720444884228038718),(351,8117526748223207784582),(353,11437247068867953811497),(354,11437247068867953680409),(356,1720444884227678255),(357,1720444883153936415),(359,98417566171176),(360,869299743993495686),(361,96716463925155532466659369),(362,1148524020670529670),(363,1720444883154165822),(364,3449173),(365,1157541659983741012),(367,1148522920890466438),(370,1466422),(385,10872832067),(388,108312768168070),(389,13355991186),(390,116009349562502),(394,11843318662559813140528),(395,183),(398,11953868503918762827780),(399,131953744650352),(400,1053968221517553861),(401,14295572637),(402,15302492357),(406,10200989720),(407,179227241136199),(408,1753287),(409,1884359),(410,132506252411079),(411,1507475),(415,4169432578455213834248),(419,2292184663456931902743279120392217),(423,151102985252886795056965713345359145844742),(424,135255031480504),(426,1933505),(427,16577470633),(428,120407396073606),(429,129203489095814),(431,128657491853447),(432,13577880128860883583024),(434,11843886117762129264688),(439,1026939476592181396),(441,15302434957),(443,9076770979996406825031),(448,1967609152768379904525398819807257),(449,31133049917342388127719449),(450,9445759907415107215570),(451,609137229643234270426850279586),(454,123314344747336099095494722),(455,12987016787981436035104),(456,135254024609955),(464,123159329734800),(465,131955422757008),(470,1153061151039651868),(471,16510574739),(472,963886882651070610),(474,15369732269),(478,38387564200831634429632553),(483,17181745321),(487,2089144),(496,77380661402830223833751751),(499,1148524019462701190),(502,130306759041187),(514,16510501011),(516,9076793500193768792262),(520,999920078253908122),(539,1540284404982276166),(545,1582191373794258791633498526580740),(546,9445881518899301408958),(549,1008928926708973726),(550,1144037465621479582),(552,572017632124526662),(553,8377244298097395597152884011884645),(563,828759099801927719),(564,255046175868089589565036535849),(575,2292184663456304623366733671301152),(577,13614192579538177277990),(582,108203546837467422882717769),(594,9372054006909886062790),(602,4990007617582793537179848369430674),(604,12987512192737345085472),(606,115460680878412492402311222),(608,132506923606212),(611,129207985799341),(614,16174915741),(625,32156615463763789516973066429942822874966451716112),(626,1107986675685277831),(627,1745049),(630,9408947492308324499622),(631,1080995317913796782),(632,279803768465896887926265290777),(633,1144045712696983726),(639,111225861386506744732852297),(645,240188780329896536974230487065),(646,1153054011731583152),(662,38386973832963681350262804),(663,1769655),(678,1062975420973654229),(682,2292152473388247490218667104665632),(683,160950945671164970507236982792),(687,126455112343653),(688,1148553160883159135),(692,141300197212256),(705,207996898847158477818741964804),(706,2109524120271635943892842774183944),(707,1053962173263609884),(708,14647012050793696116740),(709,14794586003383372529668),(710,3023201),(711,1876053),(712,118761685950621),(713,14610172612439680614406),(714,1878051627853185044),(715,14351918195407746891782),(716,3547417),(717,15237402452140289875993),(721,263428731118374719630776184887090389699699191748657161),(722,1925349),(723,129660245848911147956273160),(724,864785694038827049),(725,2810137),(726,14794640053176776130566),(727,154487692648470),(728,15089787958356128956422),(729,3481959),(730,3481969),(731,240188780588150950705280237588),(732,3219733),(734,1932097572764876832),(737,3449113),(739,3514649),(740,125908645748885),(741,279803768465896887926399508505),(744,3350811),(745,3416349),(747,3514711),(748,8117522257818525302825),(751,3449129),(752,11843273600171770306601),(754,3547433),(755,3186987),(756,3219755),(757,1053962173263822902),(758,104466155413667),(759,3416365),(761,100063074762796),(762,72),(764,3449143),(767,3547447),(768,3383611),(769,3416379),(770,3547451),(771,125356540076086),(772,1008892082800304153),(774,10872832079),(780,63473212944551049206940270579064897542),(783,3252549),(784,96717644530288698027515933),(785,3252551),(786,2097335),(789,3449161),(790,135255433273383),(791,10872832072),(793,1080995318115123374),(794,14610298737421724516418),(795,16510755000),(796,15053020595190753755202),(797,1866142632667793343154345931390996),(798,92366493286440),(799,8376828304903832072040141583155204),(801,13023856230184547590164),(802,12013862952),(804,3383639),(805,402940850404171992541148535043096561524744),(807,2292152473993411412333976445231129),(809,94568872820780),(810,14093884482798926438459),(811,1053962173263740972),(812,1053963823135326272),(813,92369849565224),(817,250093207523047756379608817689),(818,3514721),(819,139648849559678),(821,3416421),(822,1974445),(824,792315780876008606474164346905),(825,125355198398564),(828,6715371483305427214380),(829,89070912028700),(830,141301472280660),(831,126454710026342),(832,117658617004118),(834,14295695513),(837,116559105376340),(838,105563989098560),(841,100066430959670),(842,89070643593240),(843,123156175143008),(844,14497145016),(845,135255433986159),(846,314466089639638481471925583901),(847,38387195238940657974779963),(856,16510501027),(860,139650325954686),(863,2015425),(864,38387453524891685003911241),(865,2023550),(867,12349317273),(868,17248010336),(869,72539681711468855488225305),(870,8191327264458147020934),(871,71637009191874044136587292),(872,415961757322706005379592093700),(873,12953469076),(875,1080992568060772464),(877,140752856875052),(879,732891031327367254858969456648),(880,564532698138107373520033136656),(884,17181450423),(886,1802433),(894,16510755032),(897,77379997166902488308359252),(908,1153016066902245420),(911,16175128792),(913,520002968621563489741314776941167919956023),(914,12752216218),(924,96717644530288697490612249),(927,871582328814331689433458540568),(930,1144035809843478556),(939,144294679154193265947890597661805279051782),(942,96718751334931471333040153),(944,995412072324562972),(952,837769594772398143),(955,314467903397401864081479491625),(958,125359358738517),(967,140753998880921),(968,17181663445),(969,111225344864159682825420845),(970,111225344864155832655675433),(972,1153061708850118751),(974,2292152473992710400025981423525920),(978,15772459228),(979,111225861386506195044180016),(982,1108004270019068039),(991,837764099160416317),(992,140203907653852),(993,11584834534455804010531),(994,4685981958111478079561),(996,1876180),(1000,756688304644497463),(1001,2089017),(1002,111225344823623436009480237),(1003,285878492840040710202758571819125588268642360264753158),(1007,1384611),(1009,1053962173263528008),(1018,1053968771273293926),(1020,1053965472738410592),(1022,609132998218447730729471631494),(1024,1053962173935091798),(1025,1144042963045359742),(1027,1053965472939810912),(1029,17114734812),(1051,2023608),(1052,12987016787980898795549),(1053,13208364209916567019561),(1054,117110337847453),(1055,2150158270771006118228631549427716),(1056,4685909894467776938015),(1057,864796144299327633),(1058,1974501),(1059,3416405),(1060,3547457),(1061,1582191373794258791636246970105860),(1062,12281438231),(1063,16174817463),(1064,97020134199069293020495880),(1065,3383607),(1066,2629943),(1067,31132238197548901095252000),(1068,3383655),(1069,17181884585),(1070,16510501047),(1071,139650326012030),(1072,140202028310681),(1074,17181958328),(1075,42540468488704673102582772172042141728),(1076,17181884609),(1077,1053963821054664758),(1078,123157651595360),(1079,14295646365),(1080,1148553160883445982),(1081,17181884569),(1082,17181958313),(1083,9076798002144061595846),(1084,14295695507),(1085,135254628802738),(1086,3137847),(1087,2548009),(1088,98417566302248),(1089,1008907482473168924),(1090,1053962173263708200),(1091,1507511),(1092,2576145827361679770914531381215273),(1093,139650326044798),(1094,12987079838376689066016),(1095,3137895),(1096,3383679),(1097,76775681943647102010892414),(1098,386269332112014665571836854288),(1099,12986944728738130567197),(1100,14497276088),(1101,9076770979996407218326),(1102,30528955996469640005132313),(1103,135254225911961),(1104,16510525593),(1105,2892097),(1106,1445708813008863264),(1107,17181761720),(1108,123709354033300),(1109,17181614237),(1110,1212563),(1111,17181548741),(1112,125908645748947),(1113,972894631593811989),(1114,17181761752),(1115,17114529985),(1116,16577274004),(1117,1499284),(1118,17181376691),(1119,17181253780),(1120,2150158270771006118235229424582662),(1121,2547993),(1122,102816283836479),(1123,774658722688802857),(1124,1507491),(1125,140752052723861),(1126,1335444),(1127,140751918506168),(1128,1004422574141300882),(1129,3137889),(1130,72544035643007747563986972),(1131,17181638839),(1132,1157541660923265108),(1133,141295700672576),(1134,954858789118541908),(1135,14497095864),(1136,15101001881),(1137,1532088),(1138,314466088827954716780368412692),(1139,17181745325),(1140,12953264275),(1141,12349284499),(1142,2629933),(1143,125355600551976),(1144,130299644903468),(1145,131953811390528),(1146,140203907670206),(1147,1876141),(1148,1053963823135244342),(1149,111225344864155832655814697),(1150,2089176),(1151,140752589611192),(1152,140202833797310),(1153,1067458672320086080),(1154,2089180),(1155,10957874945921974403120),(1156,9372026984762566992050),(1157,111225344855152483302383633),(1158,96718751334932021089067056),(1159,120410819035284),(1160,995382389537726610),(1161,121506639339669),(1162,123709353918612),(1163,135256105033912),(1164,732891636823294734149783724068),(1165,116012168552597),(1166,25636626511),(1167,11437445230550160171049),(1168,141295700803648),(1169,2629913),(1170,732891937394506636878170759173),(1171,13023694083003829846048),(1172,84627500849882925092773908),(1173,693275741144415467583658205204),(1174,12953395363),(1175,17181794533),(1176,140203907670230),(1178,2048704126141286925042070294044694),(1179,96716463925155532466528281),(1180,12987016787981905764384),(1181,2695489),(1182,141294761148480),(1183,9371972910221762240575),(1184,2109531549725297279084583215955976),(1185,8744765617115316879404),(1186,16510754985),(1188,693275741587213894793495289881),(1189,11946647699),(1190,1053967671761666148),(1191,2109531549120834369277268628602888),(1192,1458233),(1193,16510361784),(1194,1153056758832636057),(1195,1153056758832832665),(1196,1053962173263577112),(1197,1581234),(1198,11437373172956122243097),(1200,111225344855152482161369129),(1201,8634071641874781896728),(1202,215421214094099937019488895001),(1204,2089143),(1205,1728660),(1206,1107983375740846214),(1207,160950341060645181805954252808),(1208,1532052),(1209,16175005880),(1210,15503917240),(1211,11474127033020337799176),(1212,1384596),(1213,140753663393997),(1214,31133049917339089525587993),(1215,140203907670214),(1216,130307497607280),(1218,111225344855152483302449200),(1219,115758226189219106992234521),(1220,995415926924337330),(1221,9445881518899032973502),(1222,15101272263),(1223,3800421132487614603289),(1224,235851083202582),(1225,28412966746631784064270356),(1226,141295700803680),(1227,1261038684137005063),(1228,314454603700608953585051533320),(1229,12987079838376621940768),(1230,106179065807071620372715647736749119029252),(1231,89070979162136),(1232,96717644530288698228932637),(1233,96721112518173455911616544),(1234,17247764544),(1235,59489240992254495541658438208569286681),(1236,1067438881110786076),(1237,130306759041136),(1238,89070979162196),(1239,16175112388),(1240,140753663467740),(1241,96717644530288698296041497),(1242,732891939054749633958316810245),(1243,129757741744332),(1244,6287740115727710018373574700695556),(1245,8113741295008457996234248828452882),(1246,99135754491495030974652441),(1247,1008895386972848156),(1248,17046863998),(1249,98417163567128),(1250,10201759768),(1251,990910679707459780),(1252,96718751551107551981854752),(1253,96717644530287598515912729),(1254,116561118265408),(1255,2576145827663652890332513010057222),(1256,14295720093),(1257,12101960385859286540296),(1259,1035916984737120284),(1260,4685981958109330333737),(1261,38387564200828335626313769),(1262,17114341560),(1263,38386973832962032150175769),(1264,38386973832960382882734105),(1265,864791187838803993),(1266,1144046262251462854),(1267,84627943648315082530856985),(1268,16175079639),(1269,1040440377788924066),(1270,9445741891367061618840),(1271,1499157),(1272,10331000870797630971912),(1273,38386973832960382815510553),(1275,14227898452),(1276,31133049917344037797814313),(1277,9076757448853137039494),(1278,1974455),(1279,84626873593025476553809925),(1280,1026944424528748748),(1281,135256105296088),(1282,1532073),(1283,122060220833990),(1284,3023169),(1285,18777536198219978401174215792364224537),(1286,990910679572963476),(1287,116560581828692),(1288,1581204),(1289,38386973832963681618952221),(1290,16175005865),(1291,125355198398549),(1292,89464679944441726964629529),(1293,140204243091640),(1294,1843413),(1295,89765140462371964467937312),(1296,140752589430937),(1297,140204243271870),(1298,132503366246454),(1299,272378244514546306219145355289),(1300,17181638782),(1301,12987016787982039982112),(1302,17181843685),(1303,1532057),(1304,693275741660924309344107044884),(1305,17114480818),(1306,1843415),(1307,13208440776058034790470),(1308,2097261),(1309,38387564205356125449076774),(1310,135255031218329),(1311,116559575195732),(1312,1153054009986359380),(1313,132506252026009),(1314,17181368489),(1315,123709555220649),(1316,132506252411064),(1317,140751918268569),(1318,17114603673),(1319,17114734761),(1320,17114734776),(1321,1148541614467629206),(1322,15503769766),(1323,38386973855481679956926489),(1324,76775054655265005635027096),(1325,4685909895569302077472),(1326,11437445227251558064150),(1327,2576106206327918440216363035443208),(1328,1914087023149891622),(1329,1053963819309236252),(1330,16510755009),(1331,2089153),(1332,828762395517657151),(1333,103367843513969610435665942),(1334,14430150840),(1335,140753998717097),(1336,120960709206164),(1337,17181761705),(1338,12987016787982040137801),(1339,96718751334932021021900825),(1340,125909114683488),(1341,84628386370172851560062996),(1342,100059920670745),(1343,123155839320160),(1344,105565130080320),(1345,38386973832960382815485977),(1346,72543445203066256253263926),(1347,1531925),(1348,1157514174474879040),(1349,14093884491596093153335),(1350,141301471936576),(1351,1157542759495286848),(1352,609135416070086959987015729304),(1353,17247895616),(1354,8486367059600433004593),(1355,141298787926060),(1356,1157519670690848817),(1357,141303351328880),(1358,77379517551548876218319004),(1359,9076779986645838872722),(1360,101167284764726),(1361,101167284011036),(1362,14093884482798926389303),(1363,12349276184),(1364,9445881518900308132062),(1365,105565330546713),(1366,8265006136212335304729),(1367,17046904958),(1368,8486466114052485292127),(1369,125354526810136),(1370,227054990180374),(1371,15495557789980421390368),(1372,69521647352062761900056676),(1373,1144042962843959422),(1374,153521491862174761383691993096),(1375,76772988219047902739619865),(1376,17181794477),(1377,1144003376062832766),(1378,139653278580821),(1379,139652204838997),(1380,1153061708849987647),(1381,17114603703),(1382,12349366420),(1383,17181843691),(1384,72544035643022041215148086),(1385,17181663389),(1386,1067482317055287474),(1387,986392784549593245),(1388,1153054008711389344),(1390,17181712541),(1391,1031445275578122294),(1392,12550865044),(1393,14564253849),(1394,131956697014313),(1395,72543445158030259979558956),(1396,125359359688800),(1397,1843357),(1398,1144049555551010900),(1399,48966882715681286760702039),(1400,140751918342297),(1401,215421214094099937019488870425),(1402,1458345),(1403,1507386),(1404,125358687567957),(1405,1067482316517326892),(1406,2097345),(1407,96717644530287048760156189),(1408,8744738587818891427912),(1409,1153054007033569320),(1410,16510501051),(1411,1286297),(1413,84626873593025476285333509),(1414,16175128760),(1415,1053962173733765266),(1416,125354795245596),(1417,116558702223388),(1418,13758734493),(1419,132501688483864),(1420,63473212944553165343678468441432522758),(1421,140753998905497),(1422,38386863039905949941162022),(1423,1053963821725753408),(1424,15369732301),(1425,980486898678258051896658460738),(1426,9371954912322101354520),(1427,92919269859352),(1428,11342684184),(1429,684628511583313944),(1430,13023694084103609974816),(1431,732891031327407791653662302216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7442c4803b0e81 0x181408080f10536 0x164c35485cf0b32 0x32458c88c10b5a) (w 0x1cf43a188e5019a 0x272410f86b30e6e 0x18a01dc15f05ee 0x265c30c84db000e)) (q (w 0x9ec16585510592 0x184c30088910b86 0x25e401d80638c1e 0x7ba01dc15f1176) (w 0x1aa42e786050202 0x3340648b190b5a 0x1cf43a1811f11ca 0x1acc39b87130e6a))) (q (q (w 0xc0a067c2950002 0x119a08fc71d016e 0x17fc078825d006e 0x47c58c86a90b32) (w 0x1f7c1458aa30052 0x83410f8317019e 0x18c0af82f71392 0x23c201dc15f0076)) (q (w 0x1fc01d85470a36 0x106c20c8415007e 0x99c59280090826 0x26ac208881e807f) (w 0x1d02031c5470cda 0x3c40ae804103a6 0x184c2e18a8700ff 0x106c0af822305ee)))) (q (q (q (w 0x32c2a285710106 0xedc03f40838826 0x88c17b86130b86 0x1db203fc41b02be) (w 0x4dc2a280630ae2 0x44f081730276 0xa5445d89790be6 0x33e2e18ab680c7)) (q (w 0x4de0af815d043a 0x7042b880b7002d 0x1f7c09dc4130a8a 0x18c05281370c7a) (w 0xfc03c808300fe 0x2c9413380090826 0x1c5c09e82688013 0x1a4a01fc11d1226))) (q (q (w 0x26c18b87550bda 0x32c031c72512e2 0x2415882bd056e 0x1e2451287168013) (w 0x1c4c2b88b028107 0x9ec4dc413d8ea2 0x1cf406a802282bb 0xa430c83070006)) (q (w 0x224413d862b10a6 0x19941c7899b0c1e 0x170c07580cd0c2e 0x138a001c15f0c26) (w 0x185c332815f1082 0x5862e587788047 0x275a0b9c3170e6e 0xabc291826b0342))))) (q (q (q (q (w 0x5cc3ef828b1546 0x31c30788910476 0x29430985c301d6 0x86c17b817382be) (w 0x5a0ddc97102be 0x5e63ef894502f2 0x6ee0dd83170105 0x186408f87df0005)) (q (w 0x266c30788910052 0x33430b8665071e 0x29430985c301d6 0xa2c0e240cd82be) (w 0xb9c10381fd0e82 0x7ac0e482a3027e 0x104c06f85470966 0x6c09b804100f6))) (q (q (w 0x170c0788037019a 0xbdc30886130bde 0x95c11d815f0436 0x1ee4b880a50376) (w 0x24a42a285710fdd 0x184c01185c30826 0x3360af821505ee 0x1ec57a813d026e)) (q (w 0x1ee11d8971014a 0x117402a84f703d9 0x17bc05783b70036 0x184c2e189970c22) (w 0x185c332838f0436 0x37e0af82a505e6 0x273c2d680071375 0x1cdc1458aa2800f)))) (q (q (q (w 0x37c00381370336 0x9ec30082c9071e 0x183c44885510596 0x266c30985c3132e) (w 0xa9417986170cca 0xe543de400782be 0x173c22e85890b5a 0x2a408083b70b9a)) (q (w 0x265c165827b015e 0x19944cd86130b86 0x15440fd82990c2e 0x214c12e817b1122) (w 0x18040038083052e 0x57c15282f30c1e 0x1043de838c81bf 0x173c2e885ad004a))) (q (q (w 0x37c064810101e2 0xa5c14c81fb039e 0x1c04181d704ba 0xb2c13d860110a6) (w 0x265c30788910aa2 0x19944cd86130b86 0x57c15282f30c2e 0x1e03d80cb062e)) (q (w 0x1884012c0250045 0x1c056841b00f7 0x2b7c303400782be 0xfc18b87170212) (w 0xee201fc72512e2 0xb6432f80f10b46 0x8542ea85d30b86 0xaac31d81190436)))))) (q (q (q (q (q (w 0x3e401f80ad0836 0xaf415b80cb0e4a 0x57c00480070562 0xe4c44e4007964a) (w 0xfe18b8aaa8013 0x1ea003cb25000e 0x1ee20d80ad02be 0xadc0af8025126d)) (q (w 0x220a012c41b015a 0x53c3f440df9192 0x4fe30985df0203 0x21fc0db41bb85ee) (w 0x3a4072884b04c6 0x402054c0af0152 0x692072c6a90bca 0x132425881dd03b2))) (q (q (w 0x421184310ff2 0x16b430582ad052a 0x1fec2a884d909be 0x1d9c33688270dba) (w 0xbc2074c51f0e56 0x53407280e9027e 0x6040dd814902b6 0x9f43c189d9104a)) (q (w 0x1d9c336882701be 0x40453f40df8e96 0x39617b86130bbe 0x3a61ee85ab01d9) (w 0x10c4590410181a2 0xeac2d287f8827f 0x19442ff89b8834b 0x34408083dd0072)))) (q (q (q (w 0x2c1409f81a51032 0x1f3c3fd89e5064e 0x29fc27a87830e96 0x2764412877d0a3e) (w 0x56c0a680a914fe 0x8543c1872b01ca 0xe63fd87cf0e96 0x16c4201831b0c71)) (q (w 0x24414c85530772 0x224442384a30586 0x18443fc88530c02 0x104c21184310c1e) (w 0x1e6c00082a505a6 0x56c0a680a90072 0x1f3c3fd80e50292 0x1d2c10a872b0dba))) (q (q (w 0x99c06f83170f06 0x1e0a01cc007164a 0x2a615e8091862e 0x37e3ef828b0361) (w 0x37c3a582750071 0x1c592872b0152 0x170c49487e88073 0x85417780e58c26)) (q (w 0x39417b41018556 0x394336818081cb 0x6963a580ad02a6 0x54c0d281010ecd) (w 0x312080c74b015a 0x6961268979047e 0x406080828b021e 0x40413688871559))))) (q (q (q (q (w 0x2c9400380390152 0x2bc585400784ce 0x2be10e815c8073 0x184c31f85c30071) (w 0x21f416541018c1e 0xe4057415d858a 0x224442485990e72 0x57c32e866910a6)) (q (w 0x6de3e4870a8363 0x152c17583b3000d 0x6d40118738800f 0x62449f41bb826e) (w 0x26c1d980c4838b 0x18c56f81c48137 0xac43928109023a 0x94c04d823b04a6))) (q (q (w 0xa2c13e87370e4a 0x152c065823b11c6 0x18e15e82b70562 0x26e38581890de5) (w 0x152c1338063000d 0x9bc196406385d6 0xbac2a5826704ea 0x152c1338aa6838b)) (q (w 0x172c09d41cf85d6 0xfbc21a84590c5e 0x6c4063830b0d02 0x2a8408f88e50a5a) (w 0x145c11f823d014a 0x18c12682550a2a 0xc5c065802502be 0x47e47181c5039e)))) (q (q (q (w 0x154417a84f901e9 0x9e444888490dea 0x1974334843b0872 0x106c49c8a5b1082) (w 0x1bfc38782a702b2 0x1bc459381a70dde 0x99c35586fb1656 0x32c03182eb0a96)) (q (w 0xbac01f811f11c6 0x251439f86fe807f 0x185c38386650a42 0x268434e81590836) (w 0x3d63788b290dde 0xea0e2c6431271 0x104c03f84150832 0x1fe4698a2a8077))) (q (q (w 0xfbc21a862f0aa6 0x196c185868102f2 0x2944ef88e5018e 0x145c11f823d1546) (w 0x93418b82550a2a 0xfc07a815f004a 0x99c47180cb023e 0xfe03182eb0a96)) (q (w 0x26e33688450135 0x1f2438581c50dfd 0xbac2a582670766 0x1c3c052841b02b2) (w 0x1c11d82530136 0x99c01f828b0de2 0x117204dc2eb0a96 0xb2c2a884a7069e))))))) (q (q (q (q (q (q (w 0x1994161891f052e 0x214c300889101fe 0xa9c4d0860f0c2e 0x56420d809b0196) (w 0x1bec355826d00c6 0x1bd414586f10e02 0x152c133803f04fa 0x6240db409b85d6)) (q (w 0x94c4cf80570de6 0x1bbc00383b30476 0xfc14586f10136 0x3d6175854b04ce) (w 0x122c1a789d30dfd 0x6b426c84db0872 0x15442a9818d035e 0x2244315825d0596))) (q (q (w 0x1aac307861310a6 0x1c3428f87010df6 0x7ca07fc0d313b2 0x108c03583ed03ba) (w 0x1bcc2ec806b8246 0x3fc17b82d30292 0x1c3c10f83b3133e 0x3d44e280cb162e)) (q (w 0x18c003809b0dde 0x1bd414586f104da 0x152c133803f04fa 0x841dc409b85d6) (w 0x214c4488847015e 0x3c439c85bf0b82 0x4dc0af81bb0046 0x3c4461825c8043)))) (q (q (q (w 0x40439c81b50356 0x19e2057c15f026e 0x3d64d9873903ca 0x8c20d81730105) (w 0x4dc13e828b01ea 0x1c11d8253014a 0x26c01f826d00c6 0xc142ca85c081eb)) (q (w 0x57c0dd802101e2 0x70402b813a8043 0x1ce40f280810eda 0x8ec12982951366) (w 0x20620985450ae2 0x4ec06680570ed9 0x15c404080030382 0x3d401084130a8a))) (q (q (w 0x8ec12980a5026e 0xa2c1368063000e 0x20a010c09b007e 0xf422e408182c2) (w 0x171c0578039076e 0x6c42fe837d0192 0x21412e8b1d157a 0x6d40d5821d043e)) (q (w 0x204014873905a6 0x840658025000e 0x9b4031828b04fa 0xf604d815f007e) (w 0x162c1a785cf0365 0xc1419e85f4810b 0xedc22e40af860e 0x6b407880af010a))))) (q (q (q (q (w 0x266c064818f035e 0x247c48e85510072 0x19940eb82c304ba 0x180444885c30c56) (w 0x183c309861710a6 0x204014815d007a 0x1c01080cb004a 0xfc13e826d00c6)) (q (w 0x3c2010c09b02be 0x1f5c35485990032 0x8c4e48939071e 0xee200cc15f0036) (w 0x211c2a880f10092 0x19a432f88910b32 0x296c21c80190cba 0x27242cb859d05ee))) (q (q (w 0x660af801b0046 0x1cd452b866d0ea2 0x1cf4359807b0836 0x1043a0401b8e86) (w 0x184c00185c301e2 0x4f402d821b05ee 0x8ec12980a50036 0x8439b815f000e)) (q (w 0x26c031827d0516 0xea001c03f04da 0x4f40cd8019054a 0x152c13383b3014a) (w 0x57c031800705d6 0x5743a1873d0d66 0x32c012827d0e6e 0xa2c04d826d0006)))) (q (q (q (w 0x94a001c021007e 0xfc14580030c8a 0x279c3f440038042 0xbdc00cc6130b86) (w 0x1c2413a872b0c12 0x152c175806304ce 0x15c4df401b8006 0x19b40c0801b021e)) (q (w 0x6e00187670352 0x9d43958019126d 0x17640a480e48033 0x19b44df818100d6) (w 0x6a40658019021e 0x18c133870904ea 0x1d9c2a582eb0766 0x6600d80a50006))) (q (q (w 0x2334129823f0d2d 0x5f200cc0030032 0x121c39282a3040e 0x8ec5828909081e) (w 0x97431685508037 0x183c010c8531122 0x32c012c2d30047 0x131426887f90036)) (q (w 0x2764412851f08e6 0x9d40d48a79108a 0x1e0c03182670e12 0x208c2a582eb062e) (w 0xc00380190312 0xa2c06f81a4800f 0x152c17583b304ce 0xe00180070e96)))))) (q (q (q (q (q (w 0x29a4003c23912a1 0xca451b401984da 0xc2b986248037 0xe61fe89748053) (w 0x1d2201dc7d10de9 0x1d4201ec78104de 0x6a01fc78904de 0x6e15786a50b66)) (q (w 0x1263c3826f0e9d 0x9b400d8a49007d 0xf200dc00307fa 0x124136801b1132) (w 0x1d0200dc00307fa 0xec00d877904de 0x264200dc0290032 0xabc51d86a704b2))) (q (q (w 0xfe3838329007b 0x69c387849307ea 0x9b41a840498dfe 0x16c290803e80b7) (w 0x1c3c37f84930092 0xc37a870d034e 0xfe00d80290032 0x1261d987c915f1)) (q (w 0xc1fe826d1131 0x1e142d9848c80b7 0xca4157803d0d4a 0xf61d987c90926) (w 0xc521851b1059 0xf61d987c9007a 0x1f2401e851b1055 0x17d41d9805b0092)))) (q (q (q (w 0xfc00d80290032 0xec2b98a728033 0x6428f8029147a 0x1c3a00cc00304da) (w 0x2aaa00dc03b034e 0x6617580190052 0x143c28884c309e5 0x279c49181e08077)) (q (w 0x56c020896e807b 0x12615e85e0807f 0x6f202dc2cf0499 0x26344f24063808a) (w 0x11cc1b0848680f7 0x170c2ef864a8103 0xff41468a48810b 0x2be04286128137))) (q (q (w 0x1142066c98f0f09 0x1fdc1bd837f06fa 0x2acc14688e081cb 0x276438640f58006) (w 0x195a07fc70f0dea 0x131420f85870556 0x4062a18545024a 0x3d61d987c901e9)) (q (w 0x132408fc41f0b0d 0x1ee03d88b48247 0x494261841f1299 0x17aa09bc5430a8a) (w 0x150c092840b095a 0x8ec392829d0a8a 0x2bea09dc2b10ee2 0x1c5c20f85eb0556))))) (q (q (q (q (w 0x2b742a28543024a 0x10a426a8548827b 0x1514091854282bb 0x5863df815d0247) (w 0xc01e8aeb0e59 0x2534264876882e7 0x494396841f0556 0x5cc56e85450a86)) (q (w 0xc2b9851b105a 0x1f44dc417381ea 0x54c05685070236 0x150c39084130966) (w 0x1ef43f08add0a8a 0x177c2da89b5043e 0x184c30a88530ba6 0xaf453b860f0c22))) (q (q (w 0x15cc00c80290ef2 0x1fac57280f50006 0x2c02014c7ef043e 0xaac03ec75f07da) (w 0x150c0928721083e 0x5cc0148add0a8a 0x94a014c0030ae6 0x107c2618013018a)) (q (w 0x2b742a28543024a 0x146c09b411b8476 0x1f8a09bc0030ae6 0x4dc01441738026) (w 0x260401e85868053 0x151409284c5083e 0x26da01ecadd0a86 0xf209bc4d302ba)))) (q (q (q (w 0x2b74080403d8ae6 0x5e626886568203 0x4de2b981370201 0x1fbc1de86250ef1) (w 0x211403d803d0fda 0x15cc2a583b3026e 0x3d40018029007b 0xa8c4a5810c8053)) (q (w 0x3d626b84ad0476 0x4de291827d06a1 0x12320c7c02911dd 0x22120cdc2af111e) (w 0x150c092841f098a 0xa400185730a8a 0x24fc1c14029831e 0xa0438586250f0a))) (q (q (w 0xa2c47f881b0fd6 0x15cc01480190a96 0xa200cc51b0006 0xe001857314e6) (w 0x146c00180191055 0xa2c02640038b1e 0xa62b983c68033 0x3aa026c57d078d)) (q (w 0x5f20c7c153015a 0x263419a417d8402 0x6ae2c08a20834b 0x23c20d6c23d10dd) (w 0x149427641af88d6 0x6ce28e8a1a8363 0x201a0dac51d1445 0x147c0cf41b7884a)))))))) (q (q (q (q (q (q (q (w 0x6ee21183b4833f 0x2bca0e0c57f15b1 0xdd436741c5854e 0x68e12181a2839f) (w 0x29020e8c4911075 0x239c08041d39156 0x34e16680d28203 0xe02054c0a91051)) (q (w 0x12740c241d984e2 0x68e29581a2830b 0x6120a1c52b0285 0x2324329418584e6) (w 0x106c0ac855483bb 0x7ae1fa835083cb 0xec20f7c01512d9 0x9040c740a38146))) (q (q (w 0x28c582418f84e2 0x4de1fc81368147 0x7c638387c50dfd 0x4dc384852f07e6) (w 0x7cc31b870e83e7 0x2ec34a41f38a46 0x8e40d1824f03eb 0x1c140f9870d14da)) (q (w 0x97c13341a38006 0x14ba0f9c54b05d6 0x7cc0d141f787f6 0x11ec52480fe8347) (w 0x25d438641f387f2 0x1bfa0f9c3f903e6 0xaf41f9870713f2 0x14843bb87068403)))) (q (q (q (w 0x9bc15e82010a76 0x7ce0f987090dea 0x56437780c304a9 0x1c1c37f843b0f3a) (w 0xaf41fc83f30e12 0x2c3438786f504de 0x147c29d81f30e1a 0x6a0f9c1f30e1a)) (q (w 0x1bdc509865500fe 0x2ca4377815911c6 0x1c2438386ff0876 0x7cc37883f907e6) (w 0x1bfc0cd87068037 0x15cc01488cf0e16 0x1c2453681f08403 0x1c344b9870f0402))) (q (q (w 0x7cc378801b12ea 0xc38286f5057a 0x26c40a401b8346 0x152c175826713b2) (w 0xe4409409b8efe 0x152c17582670136 0xe451f87468073 0xe6001801b0346)) (q (w 0x26e51e85131151 0x11bc0df83390a0d 0x185433585df0b6a 0x12ec0c486110c26) (w 0x25c060809a8347 0xe42a582eb0352 0x1ad412840978036 0x26c45c853a8137))))) (q (q (q (q (w 0xe404b80c107f6 0xb5c383401b8036 0xe6307889107e6 0x126c10f81a30dfd) (w 0x26e1f68546812f 0x1bcc28c83a7077e 0x3fc17b851f012e 0x1bd415e84f5043e)) (q (w 0x2b3c4ac409782b2 0x6fe2a2842d0842 0x1bbc04b870f0ae2 0x9b406181f50496) (w 0x1c2414586f104fa 0x222204bc28d143a 0x1bfc198843b0d36 0x1bd415e83f30e0e))) (q (q (w 0x13d407f851f043e 0xa3413e828b0de2 0x25ac4e1851883e3 0x13d407f851f119a) (w 0x25c13e828b0de2 0x25e146870b051a 0x1bbc310866d0de5 0x12438641f3962e)) (q (w 0x1c3c0f980390e3e 0xa2c378826d012e 0x1c2413e86f5057a 0x146201cc28d143a) (w 0x11cc23b84d11236 0x14fc23940498496 0x22d4024833114e2 0x7c407f851f13ca)))) (q (q (q (w 0x1bc413e854b09ea 0xa3450e87090516 0x211438740498072 0xa3438280390092) (w 0x22d200dc0030036 0x144c1c240398afa 0x1262b9842506a2 0x297a04bc18d0031)) (q (w 0x26b207fc2bd01a2 0x7c612a824d047a 0x7ce1f985211521 0x22ea01cc3f90071) (w 0xfcc29742018186 0x1dd407f87ce840f 0x2ec00b42118f96 0x87614589748427))) (q (q (w 0x2e61e580b90611 0x3fa111c8790cf5 0x1c8439580ff808a 0x1ce2120c2750e2e) (w 0x90e10f80d51276 0x26e2127c215129d 0x184c42985df136a 0x9d4178803f0c1e)) (q (w 0x33c077403f893a 0x9461b983d2819f 0x96644888530e45 0x18ac53d88b30679) (w 0x271a12fc0450b86 0x2e41e64263861e 0x6f40c680808173 0x87c28f8045093e)))))) (q (q (q (q (q (w 0x9ae30789368103 0x1d02140c5211135 0x1fb214ac493092a 0xa6e14a874f093e) (w 0x20643c1898f1049 0x101c3fe42ad8fd2 0xe943d68a0701ba 0x943b340dd8a46)) (q (w 0x9615b87830e96 0xb0606d85c91175 0x93a135c25904d5 0x1224568424f8312) (w 0x15c4298817d0152 0x4ec534829d0ae6 0xac42a583170476 0x4ea054c331057a))) (q (q (w 0x1dfa09dc2bd062e 0x50400186cd074a 0x1af404e85730a66 0xc5c392813b14d2) (w 0x2a415e82b10a96 0xc5c53440a981c6 0x29143bf413b8516 0x2a609d80a882fb)) (q (w 0x32a09dc54d0a79 0x2a600d82b70152 0x33a15bc33314b1 0x1c9c40a8153043e) (w 0x38c2b98aeb0236 0x1e7440a411b8e8e 0x203c38f815f0876 0x114409811b07fe)))) (q (q (q (w 0x1dfc3f2898f01a2 0x29f40018747101a 0x93a08dc0e3062e 0x1e7404185f30556) (w 0x1274022815f0876 0x1cdc3bc87810f06 0x1e72041ca7d0f0a 0xab44ec815f1562)) (q (w 0x5d215ec54b0112 0x277c3a44175950e 0x3fc40f417582ea 0x94207fc1750ea2) (w 0x30c41e812b0a66 0x33c0a48609085e 0x60440c804501a2 0x20c53e80ff0e96))) (q (q (w 0x46c50e823b062e 0x26ac0ba81b681ff 0x151421080f50992 0x3fc45581250a86) (w 0x287418b808314fa 0x87c0ec40ff8236 0x1d043f387ef0fd2 0x287418b808301fe)) (q (w 0x85406740ff8236 0x39c317804501a2 0x4c44280151002 0x151430484c30842) (w 0x15c40e981250a86 0x29f404180ff09ea 0x46c1d98a1d062e 0x10ec0af879c8107))))) (q (q (q (q (w 0x34418b877e81ff 0x1c9c0a982a70aae 0x114575874704ea 0x46e0018747101a) (w 0x1b7a095c0031029 0x1f920bac215143e 0x9d407f42518006 0xc3a3880d101e)) (q (w 0x1a7c40940ff8256 0x1c7c001880d101e 0x94408d83ff01fe 0x23c1d140ff81c6) (w 0x118c230891506d6 0x154c0788435014a 0x183c30988910b86 0x10941fc857305ee))) (q (q (w 0x1c5c068803e8237 0x1ca4396871d02c2 0x87c19f811b02a6 0x2b940228a7d0ae6) (w 0x54c1538556807f 0x207c3c4873101a2 0x4dc0228a7d007e 0x183c42981d6807f)) (q (w 0x1c4c39b875d01a2 0xe74192411b8e92 0x10d40528461122a 0x22442e1855301e2) (w 0xfe42b9860f0c26 0x24dc0b042c3884a 0x5862b982c305e6 0x1ca438b898f0e5d)))) (q (q (q (w 0xb0c0a981608587 0x46c022803f0072 0x2bac09b8a7d0106 0x25dc0eb403f81fe) (w 0x1cc402280d102a6 0x46e3a8881f0f12 0x58640d81750ec9 0x60440f8a130e61)) (q (w 0x45422e42c5843e 0xe5c2d388190e52 0x46c25e844301a2 0x27c40de801f0422) (w 0x177c332827b01e2 0x184c30b88910b86 0x250417b80cf0c1e 0x11413a8609058a))) (q (q (w 0x151429983cc803f 0xecc0f882530a2e 0x7c08ac0c3085e 0x7e01f80ff15ca) (w 0x10ec32a815f00fd 0x7c3a487510e96 0x19b40b0401f807e 0x1e0a03fc729054e)) (q (w 0xa9c509855701a2 0x18244fe807f0482 0x22aa03fc04504ea 0x1d5a03fc07f0ae2) (w 0x1b0421b83df09c2 0x2c343a7855f0652 0xbcc17a826d041e 0x1d439a8395054a))))))) (q (q (q (q (q (q (w 0x175c33281e708b6 0x1aa435384131092 0x57c21d865514b6 0x1acc39e87490e96) (w 0x15c403f874d0e86 0x7e07f803f003e 0x2bac3bc81c50e41 0x261c32a403f826e)) (q (w 0x1d610f803f0fd2 0x109401f81e7118d 0x804390403f8ae2 0x1fa44f98a130ef2) (w 0x9d403a87ef007e 0x3fc00f87410fce 0x2a400d80830196 0x107c26280b0803f))) (q (q (w 0xf42a281250a86 0x20c201fc573143a 0x2b4415e881f131e 0x152c18b89e5055a) (w 0x211401f82750662 0x87c0ec877880eb 0x1f9c3f787e9062e 0xfe422803f00ea)) (q (w 0x22203acad10f05 0xcc44228a1d13ca 0x152c01f80030e8e 0x1cc41008788807f) (w 0x207c4138a1313c2 0x26bc1e189b080ff 0x7a041c5710e3e 0x7e054801b007e)))) (q (q (q (w 0x26d40bb87a70015 0x16d40eb82970532 0x68c42986010bbe 0x243430786130c2a) (w 0x9d4069821f008a 0xf2c1b885488017 0xfe1d28a01084a 0x273a044ca35003d)) (q (w 0x16d421f84391216 0x1e7423f831308da 0xe4c02186151282 0x1f1c407873902be) (w 0xc10f88110daa 0x944095804504ea 0xe444fd404395ca 0xe943d6823b04a6))) (q (q (w 0x2c12069c3f30a42 0x148402180ff874a 0xa9c00580908237 0xac41187cf0e56) (w 0xbdc30985df037a 0x9d410f80450c12 0x27c41938a588017 0x184c2e1800b0486)) (q (w 0x38c2a5821f05ee 0xfcc2c8860904ea 0xddc12f400b808a 0x26842ab8613018e) (w 0x2c4138731054e 0xe9413a8521008a 0x2e1f985910c12 0x183c10382590ef1))))) (q (q (q (q (w 0x2c3f487211342 0xfcc1d285910f5a 0x2b9413a85210086 0x2a4044811b0196) (w 0x5d2005c01b003e 0x1d8c531815f0556 0x9d4408880f03a6 0x15143368003008a)) (q (w 0xae2b885430986 0x942021c2a502e9 0x2c054801b0056 0x9f415b402b8112) (w 0xac1f988cf0e3e 0x7c00d80e30a96 0x2e044800b0ae2 0x15cc01f80030e8d))) (q (q (w 0x9b4536402b87ea 0x104c131833a807f 0x199443b8939064e 0x184c30b84350c56) (w 0xe4c01f89370a16 0x57c29087510206 0x1c4c15387410e96 0x2a4201fc3f30b22)) (q (w 0x1c7c467833304fa 0x34c065803f0ae2 0x38c001874707e6 0x2a400f802b0a42) (w 0x1dfa005c00b0036 0x9f4409881513b2 0x7ac4f4807b007a 0xae290854b0ae6)))) (q (q (q (w 0xc9c26e89e51025 0xe4c121815f08fe 0x2054407821f093e 0x2a42a582510006) (w 0x7c005802b04ea 0xae00588450036 0xfcc13e869901b9 0x1de40408788807b)) (q (w 0x185401085df0b6a 0x1efc4d9860f0c26 0x296419988f7004a 0x287406980cb007a) (w 0x2a4071854b0b22 0xfcc37e801b04ea 0x7c290800b0056 0x29f413587368017))) (q (q (w 0x34c01e87130196 0x2a400d854b0b22 0xfcc51a83a50d6a 0x7c00580030e8e) (w 0x7e25682a28017 0x183c57589370e4d 0x32c0be82710b36 0x23fc001880d11c6)) (q (w 0xa2c054801b0ae6 0x1f1440740218016 0x4ac001880d1026 0x9441ff8a1512ea) (w 0x2c145801b01c6 0x13fc0ed8504804b 0x1a9433285b51456 0xe4c26e82af0d4e)))))) (q (q (q (q (q (w 0xa2c0a1402b8932 0x8c49b403d94e6 0x26b44bc40238a42 0x8e0cf80230e4e) (w 0x3240bd84db0451 0x75c14b85510676 0x2244315843904ba 0x184c28588530c02)) (q (w 0xe4c49b82a70c1e 0x1f7c345403f8932 0x1c9a03dc28b0266 0x8c193807b007e) (w 0x204c01e8aab0efe 0x203c40a815f0056 0x204436a87f30f8e 0x94450280cb0006))) (q (q (w 0x840128521128a 0x2c054801b05d6 0xfe402440218f92 0x19fa011c28b0052) (w 0x232443c86810336 0x37c39540259572 0x1e0c2cd860f126e 0xa61758aab1032)) (q (w 0x154441c86231645 0x10e44488665065e 0x142c3078617007e 0x1fdc3e586d90f02) (w 0x57c50982a7126e 0xc8c394402b8726 0x2aac1458aa313c2 0xac40d403d85d6)))) (q (q (q (w 0x11ec014803d1426 0xbac13c8aab004a 0x1de2012c0230516 0x1fa413c8aab13c2) (w 0x281406580250fce 0x8c054801b05d6 0x2b82012c00b0042 0xa614587df0426)) (q (w 0x148c0ce82131175 0xa4065807f14fa 0x8401180e3004a 0x2b82012c01b0016) (w 0x20dc4a240299196 0x96005828b004a 0x183c49b88d50e55 0xae03a825d10a6))) (q (q (w 0x2aac015851f0949 0x238c08a80cb0582 0x642b8818d0b4a 0xbac1988025078e) (w 0x2a400d80e30a96 0x2c01080230516 0x84005828b14da 0x6602280428017)) (q (w 0x6e4e588ed03d1 0x49456e84c3023d 0x862bb85430a8a 0x9656b8105153d) (w 0x235a015c40d11a1 0xf6134855d07c6 0x11242578015070d 0x15742ad81250a8a))))) (q (q (q (q (w 0x24e40c8403f853a 0x149c2b1803e8087 0x200201fc23b0562 0x4a42a284af1312) (w 0xfc14e8563036a 0xfe065823b0562 0xf629385630079 0x1262a184ab0bd5)) (q (w 0x6d42ae84490252 0x6e203ac5270ac6 0x1d203fc49b0312 0x4c0f7403d807a) (w 0xac4159803c80eb 0x25a43c0403d807e 0xf601f82b3007a 0x262c23a88af0bd5))) (q (q (w 0x146c3c289b10996 0x1b0c2b181b509d2 0xc15880d10f12 0x860108730807f) (w 0x2060a980ad1325 0x157456e84350042 0x35a010c2b10ace 0x150c21184e90a36)) (q (w 0x2262b2880b0ab6 0xacc065823b0049 0xac41d980890f12 0x293c52e8712804b) (w 0x2b42ff87170e5e 0x10d41ed89930ca2 0xac42b288f50aba 0x2b421a85b68113)))) (q (q (q (w 0x209c54d87310aba 0x8401286090112 0x147415883d50006 0x21aa010c969007e) (w 0x962a285430956 0x1b0c22281250091 0xc2b182b1036a 0x239c3aa403f81a2)) (q (w 0x19a43c288490ce2 0xfc3c188970a36 0x157421a80250e2e 0x3443618563036a) (w 0x8601080030562 0x12bc01fc35f00e9 0x1c9414e840d024a 0x20438b40498476))) (q (q (w 0x12406582b3004a 0xac42ae855b086a 0x25a42b1851d0042 0x12605187248043) (w 0x4942a184ab007d 0x156c2a2898b00eb 0x86010803c8103 0x962b180250369)) (q (w 0x32c15382b30e2d 0x2262b18080807b 0x141422d84d90ac1 0xac436180888123) (w 0xacc01240a38006 0x8e411d82b10196 0x8ec11c803d0146 0x29f2010c0210146))))))))) (q (q (q (q (q (q (q (q (w 0x860108007800e 0x107c012cad51575 0x8ec2a281250a86 0x1e2c15987a30562) (w 0x150a01ec0030042 0x2a740848125004a 0xecc01e823b0e4a 0x1e2c15987a30562)) (q (w 0xeb2012c0030042 0x9201ec2a5054e 0x2b408c40258c4a 0x47412940a382a6) (w 0x3263a285468153 0x34e11d80a90e49 0xee40b781e10085 0xb64308865f01e2))) (q (q (w 0x28c2ea85d30b86 0x34c39980ad0087 0x1c942a380f90826 0xacc15c82bb0196) (w 0xac417582030f16 0x842b88a9b1012 0xc01286c902be 0x77c3b740a3862e)) (q (w 0xa9c1558abb0f46 0x20a4064841f0852 0x7343f840c98a8e 0x34c3998a050ea6) (w 0xbb43c582b30f46 0xac405180c90a8e 0xc01085711536 0x1d4a051c317004a)))) (q (q (q (w 0x62447180c98516 0x20bc3b78a990036 0x2aec0e4813f09aa 0x8ec56b829d15aa) (w 0x80c3c582b30196 0x2a6c25982b105d6 0x9436480210ae2 0x28c39983170006)) (q (w 0x10a00dc0030042 0xaec065872501f2 0x80c3c582b30572 0x8440482b105d6) (w 0x106c056815f0006 0x15c454d801b062e 0x6e00180250d92 0x2b5455d813f1589))) (q (q (w 0xacc3d1823b15ae 0xc01082b10f16 0xc0108733062e 0xeac29983e88087) (w 0x50404e8abb11c6 0x8ec56a831709aa 0xaac3d1876f0e4a 0x1b0c2b98043054e)) (q (w 0x208415880e30036 0x9400180210146 0xacc02487a28037 0x1b0c15883b30f16) (w 0xf540018021062e 0x1b0c42d401b8036 0x9659689388043 0x22d427583e112fd))))) (q (q (q (q (w 0xffc45a40438ad6 0x28e42882ee8093 0x159c38a81290245 0x2b741d98b1281a7) (w 0x13c431740dd8ace 0x1fe400a8013110a 0x4942a18981098a 0x16f206fc5450846)) (q (w 0xbcc2ac8617086a 0x208c4a6815f0956 0x150c00d885b01be 0x15142118413024a) (w 0x158c28d80030d86 0x130c41640df81ba 0x209a06bc98101ae 0x1cba078c7f90986))) (q (q (w 0x101c234855909d6 0x19b44d484330e2a 0x1c4c2a18545024a 0xecc3618731149e) (w 0x3e638b80030036 0x216c38984f10e41 0xc39586c301f2 0x37406f85630c4a)) (q (w 0x14241b683a281bf 0x111c421887108ca 0xb8a07cc5271202 0x3e409c88710416) (w 0x3e62938901088e 0x279a06fc00701bd 0x63a082c2ef1246 0x3e42a0410981a2)))) (q (q (q (w 0x42600d810881f3 0x181a082c21f0209 0x1f2412d8af90212 0x41208cc0df0766) (w 0x462082c1530036 0x85405141199596 0x1da40228497032a 0x6c28d87850e9a)) (q (w 0x198c41240a382a6 0x28e051874f1056 0x1fac3a084690ebd 0x19b405187ed0ef2) (w 0x46406f801b108a 0x229417940a3949e 0x1b0c2b1885a8237 0x414413411d8006))) (q (q (w 0x46a082c7e90e96 0x2aa421a81050836 0x37c0a9801b0ac6 0x28c08c80030d86) (w 0x42440c40a3823a 0x1b0c021411b8f06 0x41208fc0a30006 0x37c08f856314e6)) (q (w 0x1db2082c0a30232 0x184c17788f7042a 0x24ac33185c3105a 0x2b40a9801b0ea2) (w 0x106c0a9801b004a 0x47c08e80258bea 0x122082c0df020a 0x28c1d980e30ad6)))))) (q (q (q (q (q (w 0x92024c119020a 0x12408d856314e6 0x46408280a301be 0x2b1a012c7d312d2) (w 0x9600180250766 0x574264841f1575 0xa2c44540498a8a 0x37e09784328147)) (q (w 0x8ec01f80a9003d 0x108c2a181290d86 0x2a62b180030a8a 0x26ac07384c30ed9) (w 0x39c2e5807c81cf 0x32c15281cf1286 0x4a408e801b0152 0x108c575810f0a86))) (q (q (w 0x1f601285630a8a 0x1514094825b01bd 0x2be2054c23b0ac6 0x40406e813d0212) (w 0x22405482dd0ac6 0xc361807d0476 0x23f206ec3b3004a 0x38c05480dd07fe)) (q (w 0x1562054c07d0766 0x126c20382f706ca 0x1cb42c38609043e 0x132406987130e62) (w 0xa94153866d11ce 0x47400d80cb0f7e 0x12cc2a281290d86 0xc01285630a86)))) (q (q (q (w 0x70a03ec0a900fa 0x1f2054c02f0066 0x224c2a14007800e 0x1f62b884cd0a8a) (w 0x20d4069c5cb0fe1 0x2bac3a9882900fa 0xc003801b0146 0x15cc024854281bb)) (q (w 0x37439982ab0ede 0x1260038003004a 0x20d4069c0d30ea5 0x1dbc00d866d140a) (w 0x12441480250556 0x1c00180dd0e66 0x1b240698a9a8093 0x1ccc00d80a300fa))) (q (q (w 0x1243d1803d054e 0x1e0018007004a 0x156c21a84d9144d 0x1d1a00dc2b11592) (w 0x158c2a2842f00f6 0xfcc40c4025800e 0x158c43a403d901e 0x1ee1f988fc8093)) (q (w 0x1f6265854d0f81 0x28e06587bf12c9 0x2b22069c3f31451 0x19242cd83df086a) (w 0x1ec3a340dd81a2 0x44422b407b800e 0x194428781350712 0x10f451383df09b2))))) (q (q (q (q (w 0x65c17786d1041a 0x157c4be801b0332 0xfe43a5807d0e9a 0x2ac053804111fa) (w 0x183c32e80eb01de 0x1d3c19480dd0b7e 0x1d443a0833112fe 0x152c36180070e8e)) (q (w 0x1d24068856302a6 0x1d42ac401b8e6e 0x22421082e10896 0x1b0c11d8a1d0a8a) (w 0x28c020c5630a96 0x1ec3a4801b0436 0x1c4c39a81530556 0x1c02487470e6e))) (q (q (w 0x6e2b18625004a 0x34a012c8b50665 0x11e203dc54b0ad6 0x1c0c2a140898782) (w 0x108444240a3962a 0x150c2a284c90157 0x1243a385630252 0x4c200dc0070036)) (q (w 0x9f42724049825a 0x247a06ec23912da 0x62439d40df8566 0x1d62075c7b50eb2) (w 0x150a080c00b0aea 0x86403f4105934a 0x4261f989c680ff 0x6ca088c3f30661)))) (q (q (q (w 0x263c3d8411987f6 0x46e1fd83f30df2 0x2c40b80070e21 0x96431380d4823b) (w 0xc9c06587a9058e 0xe9452c83f3160a 0x1ecc3b986c50a3e 0x28c208fc6f90f76)) (q (w 0xa341e74123815a 0x56415582f88257 0x4be2108962825b 0x1eba098c58f0129) (w 0x1eda09ac13109ce 0x15f445a87a9131e 0x1c6a09bc73b0df2 0x240c23a413993a2))) (q (q (w 0x13409b413d8f6a 0x280c2918773026a 0x1ec42c787af07f2 0x4da026c7b913d2) (w 0x1dcc0f987b10516 0x1ee41fc8a49034a 0xfe4524827d009a 0x13404a41378f72)) (q (w 0x13609a81370f5e 0x9209bc51b0f5d 0x4dc012c1f307e6 0x4de09a846b1526) (w 0x121421d84d90a9d 0x1edc28f897f0f76 0x1343d987b9131e 0x50609a86f90ee6))))))) (q (q (q (q (q (q (w 0x29cc3618a6b0f6d 0x22440a0873b10b6 0x1c6c51885bf0c92 0x146c06887af0186) (w 0x1be409b87b10662 0x2945498773026a 0x1892026c04d0f66 0x2734026c04d1526)) (q (w 0x506145873a826f 0x5020a1c5c90f69 0x148c3d88773131e 0x50629a87b70a42) (w 0x1be40a188b50a7a 0x2a4c0268137026a 0x4d455586f8809b 0x9b429b8523026f))) (q (q (w 0x1eda026ca93009a 0x1343d4414392fe 0x1ea445a8140809b 0x4d4549853d0df2) (w 0x5764668a808283 0x5865498acf0f71 0x982031c49700c5 0x34409185bf10a6)) (q (w 0x1c6c58f85448247 0xee4187813c82df 0xb1c4d387ba827b 0x19bc48f89710f1a) (w 0x125c0268a930bee 0x1ea44c787b10a42 0x5d63b981350df2 0x5bc20d80ad0279)))) (q (q (q (w 0x5840ba88470a36 0xfd43d9811b0f5e 0x1be43d4898f0f62 0x2a4c3128773026a) (w 0xeec28c411b8282 0x1f4514413d916a 0x263c0a1407d8a96 0x1dcc39d87b10662)) (q (w 0x278c37c41418f52 0x1cec08d81350c4a 0x22fa0a1c8a70f6e 0x50e0a1804d809a) (w 0x46c3db80830f91 0x13439d826d0f72 0x46e04a80838286 0x1140aa85af01dd))) (q (q (w 0x1e3409c843b01a2 0x1ecc39d877313e6 0x263c3dd87b70072 0x1ebc01287b10282) (w 0x1dcc3d480830236 0x1cec09a827d0df2 0x1ee40a1826d009a 0x81c3b940399526)) (q (w 0x95c08f8038809b 0x4d437c804d04e6 0x1f1452c87b0809b 0x1ecc01c87b70666) (w 0x20e3d481350f76 0x1cec4f2804d0661 0x136041803909ea 0x36c10e80230105))))) (q (q (q (q (w 0x14bc026402391fa 0x8e47e8023143a 0x12fc0f6836908dd 0x20e0438758809b) (w 0xfec06dc2910a79 0x29b41188a8e8237 0x218441a82911062 0x25d4175893d0fde)) (q (w 0xa4429e83fb0522 0x46a08fc81507f6 0xa4452841398afe 0xfdc118880c8283) (w 0x1f940d5853d101e 0x229c4098141102e 0xa4408f857f0272 0x3ec07e899c823f))) (q (q (w 0xb4207ec299052e 0x50618082fb02d2 0x50e0c18187107d 0x1c340b0c7d30035) (w 0x5be00586c282d3 0xa620bac23f0cfd 0x13243fa40fb81f6 0x5f645e895a82ef)) (q (w 0xa1c46481750499 0x1c095870c82eb 0x1edc00588331026 0x87c505418382ea) (w 0x1d3c38687ed0536 0x1e1c159885b1142 0xa9c0c1816f062e 0x28e40ba87b70f3e)))) (q (q (q (w 0x158c0c1807d1062 0x5d43db800b1066 0x16d43ea87ec830f 0x1dac54a82f50c2a) (w 0x56418b87870566 0x61c415879f054e 0x5da0c3c1750f6e 0x15142a181290842)) (q (w 0x2c41985630306 0x1cba0bbc1750f6e 0xfcc4188591030e 0x57c4b2881d00f6) (w 0x1e7c15283170f0e 0x1e3c0b482150e1a 0x20cc0b781830ac6 0x1dac0ba87b70016))) (q (q (w 0x71440e407b82ee 0x109457580f90e5e 0x5a410a807b104a 0x5dc3b5878f0e1a) (w 0x1e7c18b87870ac6 0x1edc005883302de 0x3fa03dc18302ea 0x1ec0ba87b702de)) (q (w 0x2c419807b0082 0x1c3207cc1750f6e 0x3e44098007145e 0x1ee03d81750f6e) (w 0xbf4180823305a1 0x15d42b1826681f3 0xbf411682d081ff 0x249c49c41698602)))))) (q (q (q (q (q (w 0x5d610584f282df 0x44123802b053d 0xa84124802a8023 0x15740088205053a) (w 0x1b2c3c440118ab6 0xae3878751103e 0x1af20bbc42d06bd 0x148c007800d01ba)) (q (w 0x10840bb41838d7a 0xd40188a5282ef 0x63e28e8a64830f 0x29520c8ca550dc9) (w 0x6420cbc0350066 0x64601a8033092e 0x2420ccc7c90dc5 0x170c15885b50cc2))) (q (q (w 0x57c07780cf0b8a 0x3c00686670726 0x60c068800b0d86 0x199c52686ac8123) (w 0x34345800b000e 0xa3c0e140cf801e 0x6a0cdc033005e 0x199c0c1825714fa)) (q (w 0x676007800d0016 0x67435682930151 0x146c0cc40a98d1a 0x64404841998d16) (w 0x8240ce821f008a 0x95c007800d0d1a 0x1ea048c0e30306 0x11ec199419f914e)))) (q (q (q (w 0x6ae275807a834b 0x13ba0d9c48900f5 0x14ac03d41b988f6 0x70e28f807a837b) (w 0x1ea0e4c52900f5 0x68403d41cf8a4a 0x74e45a807a8343 0x1ea0ecc97f00f5)) (q (w 0x25d403d41db93d6 0x286050807a83bf 0x1ea0f3ca7300f5 0x6c403d41eb9262) (w 0x7be586807a8363 0x23520f9c9e500f5 0x11ec01d420188f6 0x80e23d82c28077))) (q (q (w 0x1ea102c47b0559 0x11ec31940438086 0x4f609e807a840f 0x1ea0bac47b02e9) (w 0xa3434a407b832e 0x1b0c03d898f0a72 0x199c0c386810ada 0x3c006868d0016)) (q (w 0x3432d862f0306 0x16040ab407b801e 0x61e523807b80f6 0x199c361856d12a9) (w 0x67400580cf0d2a 0x1ec0d481870d1a 0x285a03dc00f001a 0x1ec1fc88dd0f92))))) (q (q (q (q (w 0x1b4032800f001a 0x340cc406580de 0xfec05f406f801e 0x5640af867b0d2a) (w 0x1a5c01780310292 0x1ee007800d00ca 0xd401883f30501 0x15ac0058666817f)) (q (w 0x3c00680171512 0x3fc0488694819f 0x19434b80cf0aea 0x3403780bf0d02) (w 0x199425c4091801e 0x23ec23f868f1592 0x199c361886709b2 0x9bc005821f00f6))) (q (q (w 0x1bc32d81910306 0x19434b83930122 0x85a03dc00f001a 0x1a544c781b102ee) (w 0xd4019866710c2 0x2fc340865b0306 0x3403d868d00de 0x12b41504033801e)) (q (w 0x1bb445581771222 0x27cc15880cb0a86 0x255c34a827313be 0x1a3401987c50386) (w 0x19434b806d00f6 0x1bc05f86810cb6 0x2440c1800f001a 0x263c3c786948067)))) (q (q (q (w 0xd433386c303b2 0x2fc340865b0306 0xcc00b809100de 0x3da019c00d001e) (w 0xbc01883fb0522 0x3c006800b0d1a 0x263c143819e805f 0x2c346802f0d2a)) (q (w 0x1a0432d81830066 0x3c048806f017e 0x3c006862f001a 0x3c00680a8805f) (w 0xbc0cd802f0352 0x3e25a83ea801b 0x3a017c2190a01 0x28cc333403187e6))) (q (q (w 0xc3413882e50016 0x19b400b4033801a 0x71410a821f0ca6 0x241401880730d02) (w 0xc2c06e808b05ca 0x1c34580e306b6 0x6c1868a330d86 0x34019800b0cce)) (q (w 0xce15480fc8063 0x5a01ac23b12b5 0xb42032c2470492 0x34115406d801a) (w 0x1ce00682d480df 0xc3203dc00d05bd 0x341ac408b801a 0x2a600683088123)))))))) (q (q (q (q (q (q (w 0xf9a05fc00d044d 0x344fd40cf801a 0x1de006807681bb 0x2e207bc00d057d) (w 0x340a040b9801a 0x3e600680f881fb 0x1b5a006c00d02d1 0x43207fc42d0842)) (q (w 0xd744a5806510de 0x7e032801f095a 0x1961d281c90a31 0x1ee400f80ff0dd9) (w 0x23a400b401f8f42 0x3f40b180be81ff 0x2ad42df400d801a 0x3f613480c701de))) (q (q (w 0x46a086c28f0a75 0x1e24068870f1526 0x207c175810d0a46 0x43640a828f14da) (w 0x1e241758a930dd1 0x29b440f80d10283 0x4341fd870f051e 0x6c41a410d8766)) (q (w 0xa4c3dc870f0016 0x5260d4826d051e 0xa3c0cf416394da 0x5de2bc897a82d3) (w 0x150c092842101e1 0x209c41489951016 0x60e00c87e881e3 0x1a5a0c3c1ab0ab1)))) (q (q (q (w 0x64614288e91192 0x1bb414383c504a9 0xa1c2ba89ec832f 0xa1c2ba853d032e) (w 0xa3443641918322 0x203c0038709032f 0x4a42a189430842 0x1b2441481e3120a)) (q (w 0x6660c887b30016 0x60a0b0c1a902c1 0x3d42ad80cb0562 0x150c0db84210956) (w 0x1d9c41189050252 0x5843a582750332 0x1c2445586091052 0x1b243618ae90f1e))) (q (q (w 0x60e0c887b30016 0x66e00c884d1269 0x13d400380f1101d 0x6443d9800b0306) (w 0x3c4095870881e3 0x6443d9800b1052 0x3f430989a281e3 0x9f40cf80850652)) (q (w 0x10406589650f06 0x9d436183f3007a 0x127c02281810c12 0x209c0b0874b0fd2) (w 0x1f40cc87670556 0x22ac395882901e2 0x65c3848007101e 0x6443d9800b0d92))))) (q (q (q (q (w 0x8ec4628584807b 0x226c06580c7013a 0x6941028857032a 0xf446b81d30f06) (w 0x1fa43b38045093e 0x182441381990302 0x1d2c455807d04ea 0x1c240038161101e)) (q (w 0x1b0c36480f1032e 0x6443d9800b1052 0x10614581de807b 0x29ba042c2730449) (w 0x2b8c0f9409d8d86 0xa0c47140c783be 0x3f6148889e81e3 0x10841e184c11575))) (q (q (w 0x1b0c37e89b1085a 0x44608885348303 0x60e1bd837f08f9 0x183204fc09f0a31) (w 0xf20c8c0150026 0x15b401e41978af6 0x6762b9803c8333 0xf20d5c3f90079)) (q (w 0x15dc01e41b187ea 0x7261fe803c836f 0xf20ecc4250079 0x109c01e41df8856) (w 0x826214803c840b 0xf2106c39f0079 0xfc401e420f88be 0x5ae0b5803c8423)))) (q (q (q (w 0xf2109c41f0079 0x5b401e416582ca 0x5b6227844a807b 0xe8210bc44f0899) (w 0x113c1ff421d889e 0x89e2278432844b 0x1d820b8c44f02e1 0x15c403e422983b2)) (q (w 0x12640d1407d8302 0x6613a80188303 0x18320d1c1d90a89 0xa1c464824d047e) (w 0x2012115c00b0f56 0x64444a864f0986 0x764210842f0e02 0x1741be837b09ce))) (q (q (w 0xd241a1806100be 0x7aa0c8c4130696 0x1b82021c1cf0086 0x6443f9851b0f92) (w 0x158c0f385430e86 0x17c02e8129120a 0xd2c1a4834300c2 0x17611588090fc2)) (q (w 0x17e14381970a79 0x1863ff848f0fc1 0xa2c1e780e51011 0x39602e84950e86) (w 0x18407288451009 0xdec1ec406180ba 0x60c33a85d706fa 0x1863fb805d00c2)))))) (q (q (w 0x292c3f089bd0e01 0x158c030837b06f2 0x17424b87e081cb 0x1842b880048307) (w 0x1c06987f28323 0xa343d587010016 0x1842b88191050e 0x65424185048323)) (q (w 0x9f43d5877b043e 0xdfc1bd8379050e 0x141411080e483d7 0xde4005821f1012) (w 0x64440281eb06fe 0x72c05d0306 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257819062239384),(1,8523522113),(2,17181630648),(3,5704785945),(4,34155881083312061513179161),(5,1040449),(6,9445602263284059578521),(7,609131789255712101706524459154),(8,77380661402803833541066908),(9,128657491853459),(10,128657491853475),(11,131952268165232),(12,2048704128861886609078791503609881),(13,1148453642865803289),(14,17248010304),(15,8855504625597776658490),(16,17181253758),(17,1031443076219404352),(18,9445759904666126565528),(20,1153040815914180792),(21,72543445203088799530090599),(22,22952984583),(23,111225344864161882049978409),(24,89070240276505),(25,427407614164450169278957153608490192781316),(26,1581243),(28,12885819456),(29,77380624486807582851580007),(30,106113677795424),(31,1108014165824995506),(32,14496899174),(33,17114734694),(35,9740205143287027277828),(36,10330460438842279403528),(38,7221280614359363798183568682098724),(39,1053962173263904832),(40,742796666782169733297973993489),(42,1582216129874555527191914881269764),(43,102815948365981),(44,8117486221324723634324),(45,101166345240616),(46,835663),(47,14497095776),(48,1753167),(49,732891635790277062173288349721),(50,118211795632230),(51,102816283893919),(53,995390636344713365),(54,106115691405456),(55,132504104607902),(57,140200686117008),(58,1153056760577867954),(59,106114550341785),(61,140200551866512),(62,1153054011127668862),(63,89464680070537568997154854),(64,1153061708849725618),(65,1067472971339661356),(66,93696436957031684169343001),(67,1067472971340554304),(68,1062975420436734101),(69,14161297554),(70,941353489002733713),(72,14698168466),(74,125357211164736),(75,11342643239),(76,609131789255712101706524459157),(77,120960910205091),(78,140750441750654),(79,135254024315027),(80,828762947891388518),(81,1153038064450510932),(84,13221773458),(85,8634071639125398978600),(87,53340263259249494361631855066935926792),(88,1053962173800874068),(92,8117540287063797285021),(95,106114751766686),(99,9372026979261451804774),(100,139650392899624),(101,1523770),(102,564555667839405557962009550873),(103,140200685969568),(105,140751918506110),(106,99136086609449551411879961),(107,130306758541412),(108,10256777044239291965458),(109,140751985451161),(110,1108002618268205205),(111,93695551342179360338010153),(112,609131183648982553635815882898),(114,5302132777),(115,130306758541356),(116,26296719373003828391739400),(117,8412580083309285474341),(120,12953542825),(122,594282856124491893223240073372),(123,990909026882715794),(124,9445818439364909662368),(125,11584834534455803895837),(126,135254225985689),(127,1080970024313888880),(128,141298787934252),(129,1026913081601368137),(130,15838478400),(132,120960709206212),(133,120409074008211),(134,8855396528215429087255),(136,140753998880967),(137,12986944721039938265109),(138,1745053),(139,17180762205),(140,140202028236953),(141,140751784124569),(142,139652205051969),(143,869278848238911550),(145,240186664894139115863856619545),(146,2097357),(147,108203546837467422882455593),(148,2089165),(149,2089113),(150,96717644530285398955761693),(151,1053963823134998552),(152,12885598272),(153,12349317267),(154,12886155328),(155,105565330604089),(156,132505446916249),(157,9445795941160264048824),(158,9445840968358833832038),(159,15369609373),(160,131954348261430),(161,17614096554156082120578501895277133830),(164,131953811857520),(165,703177749821822150881258446868),(167,732894658104826098746225098777),(168,15302287460),(171,17181638849),(174,105565129965632),(176,140199074471961),(177,1080982122364477552),(178,106113677910112),(179,1540287703718486089),(180,140750441750630),(181,106113677860960),(182,1004422578033639521),(183,2292152473388247490217567324602400),(184,5940563246247708852321),(185,128657491853384),(186,1144045712696664167),(187,132505916776641),(188,8744810659159844683820),(190,17181450424),(192,794791661102189346211097845801),(193,7047077929),(194,71946554610135212425623432577906188313),(195,9445881518900375175270),(197,8782540868951955669640180626825224),(199,17114734785),(200,1974351),(201,487302628425351562695454515688255405555718),(203,17248559200),(204,17249067104),(205,2040655671872312040845203492353116356842094617),(206,2105440),(207,17181376614),(208,100616656707686),(209,17181614176),(210,1630311),(211,132502493790265),(213,14564368480),(214,14295523485),(215,130307496738860),(216,14564384864),(217,135253219131494),(218,17114710206),(219,17248952416),(220,1080995317913337959),(221,125908779638941),(222,16577388646),(223,1153054010053427224),(224,132504104542368),(225,2023526),(226,26296534919090384597655577),(228,14563876960),(230,279803768465896882977187799065),(231,17114783846),(232,13208364209366676987945),(233,17181638758),(235,11437553315291949621270),(236,14832803936),(237,891812793053102182),(238,101166613676076),(239,14832345184),(240,96718234826097956214775833),(242,2292152471272627305893066048929821),(243,17181253734),(245,6825804271211944468521),(247,16174743654),(248,12349317204),(249,1144046262116991078),(250,959355791273533464),(251,14295687321),(255,1076461477756739720),(256,72543445085972665941631004),(257,529893348694783285178199670809),(258,121510330343520),(259,1080995318114664551),(260,14832738400),(262,132505178087520),(263,119311038685280),(264,119311441764448),(265,14832853088),(267,1144036915529629793),(270,114912656490593),(273,959367886572584988),(274,977398781111894113),(275,8154442781860312612961),(276,121502478008348),(282,1400689309610860566),(283,8855234388183685071007),(290,116558433787928),(295,2109620682314967801158933888106504),(306,11437553315291882373142),(315,1581239),(319,140751985451191),(324,139649319379070),(330,92366560895079),(361,96716463925155532466659369),(363,1720444883154165822),(365,1157541659983741012),(370,1466422),(394,11843318662559813140528),(395,183),(398,11953868503918762827780),(399,131953744650352),(400,1053968221517553861),(408,1753287),(411,1507475),(419,2292184663456931902743279120392217),(426,1933505),(427,16577470633),(439,1026939476592181396),(450,9445759907415107215570),(471,16510574739),(474,15369732269),(483,17181745321),(487,2089144),(514,16510501011),(516,9076793500193768792262),(553,8377244298097395597152884011884645),(611,129207985799341),(627,1745049),(639,111225861386506744732852297),(646,1153054011731583152),(663,1769655),(692,141300197212256),(705,207996898847158477818741964804),(710,3023201),(715,14351918195407746891782),(716,3547417),(724,864785694038827049),(730,3481969),(732,3219733),(737,3449113),(739,3514649),(745,3416349),(751,3449129),(754,3547433),(755,3186987),(756,3219755),(757,1053962173263822902),(759,3416365),(762,72),(764,3449143),(767,3547447),(768,3383611),(769,3416379),(783,3252549),(786,2097335),(789,3449161),(791,10872832072),(794,14610298737421724516418),(795,16510755000),(804,3383639),(809,94568872820780),(811,1053962173263740972),(812,1053963823135326272),(818,3514721),(819,139648849559678),(821,3416421),(822,1974445),(825,125355198398564),(830,141301472280660),(832,117658617004118),(834,14295695513),(838,105563989098560),(842,89070643593240),(856,16510501027),(860,139650325954686),(863,2015425),(865,2023550),(867,12349317273),(868,17248010336),(873,12953469076),(877,140752856875052),(884,17181450423),(886,1802433),(908,1153016066902245420),(924,96717644530288697490612249),(967,140753998880921),(968,17181663445),(969,111225344864159682825420845),(970,111225344864155832655675433),(972,1153061708850118751),(978,15772459228),(991,837764099160416317),(993,11584834534455804010531),(994,4685981958111478079561),(996,1876180),(1000,756688304644497463),(1002,111225344823623436009480237),(1007,1384611),(1024,1053962173935091798),(1025,1144042963045359742),(1058,1974501),(1060,3547457),(1063,16174817463),(1065,3383607),(1066,2629943),(1068,3383655),(1069,17181884585),(1070,16510501047),(1071,139650326012030),(1074,17181958328),(1076,17181884609),(1079,14295646365),(1081,17181884569),(1084,14295695507),(1085,135254628802738),(1088,98417566302248),(1091,1507511),(1094,12987079838376689066016),(1096,3383679),(1101,9076770979996407218326),(1104,16510525593),(1105,2892097),(1109,17181614237),(1110,1212563),(1112,125908645748947),(1115,17114529985),(1117,1499284),(1121,2547993),(1124,1507491),(1125,140752052723861),(1126,1335444),(1127,140751918506168),(1131,17181638839),(1132,1157541660923265108),(1133,141295700672576),(1135,14497095864),(1137,1532088),(1139,17181745325),(1140,12953264275),(1141,12349284499),(1145,131953811390528),(1148,1053963823135244342),(1154,2089180),(1155,10957874945921974403120),(1159,120410819035284),(1163,135256105033912),(1164,732891636823294734149783724068),(1168,141295700803648),(1170,732891937394506636878170759173),(1172,84627500849882925092773908),(1173,693275741144415467583658205204),(1174,12953395363),(1175,17181794533),(1178,2048704126141286925042070294044694),(1180,12987016787981905764384),(1188,693275741587213894793495289881),(1190,1053967671761666148),(1191,2109531549120834369277268628602888),(1193,16510361784),(1196,1053962173263577112),(1197,1581234),(1198,11437373172956122243097),(1200,111225344855152482161369129),(1218,111225344855152483302449200),(1220,995415926924337330),(1221,9445881518899032973502),(1223,3800421132487614603289),(1225,28412966746631784064270356),(1228,314454603700608953585051533320),(1232,96717644530288698228932637),(1235,59489240992254495541658438208569286681),(1238,89070979162196),(1240,140753663467740),(1242,732891939054749633958316810245),(1244,6287740115727710018373574700695556),(1248,17046863998),(1261,38387564200828335626313769),(1262,17114341560),(1264,38386973832960382882734105),(1271,1499157),(1275,14227898452),(1279,84626873593025476553809925),(1282,1532073),(1284,3023169),(1285,18777536198219978401174215792364224537),(1286,990910679572963476),(1287,116560581828692),(1288,1581204),(1292,89464679944441726964629529),(1300,17181638782),(1302,17181843685),(1311,116559575195732),(1314,17181368489),(1317,140751918268569),(1319,17114734761),(1320,17114734776),(1328,1914087023149891622),(1331,2089153),(1334,14430150840),(1335,140753998717097),(1338,12987016787982040137801),(1341,84628386370172851560062996),(1345,38386973832960382815485977),(1346,72543445203066256253263926),(1349,14093884491596093153335),(1350,141301471936576),(1352,609135416070086959987015729304),(1353,17247895616),(1355,141298787926060),(1357,141303351328880),(1361,101167284011036),(1362,14093884482798926389303),(1365,105565330546713),(1367,17046904958),(1369,125354526810136),(1375,76772988219047902739619865),(1376,17181794477),(1377,1144003376062832766),(1378,139653278580821),(1380,1153061708849987647),(1382,12349366420),(1385,17181663389),(1386,1067482317055287474),(1395,72543445158030259979558956),(1398,1144049555551010900),(1399,48966882715681286760702039),(1400,140751918342297),(1403,1507386),(1406,2097345),(1407,96717644530287048760156189),(1410,16510501051),(1411,1286297),(1415,1053962173733765266),(1416,125354795245596),(1421,140753998905497),(1431,732891031327407791653662302216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7ac07289530f55 0x1742908191100a 0x1763a1818300c2 0x1c02072c8a315fd) (w 0x20242b181611496 0x174030800b0516 0x18429089528307 0x1740c187ab0506)) (q (w 0x186104854880bb 0x148414381b10a71 0x6460ce8a288307 0x7ae06083fb06dd) (w 0x88637980070eb1 0x1a5403583b51565 0x2f411080b7000e 0x2dc3ef868c8457))) (q (q (w 0x6ec04a422d8456 0x15c0358000812b 0x1a34090809a8003 0xecc0008095016e) (w 0x8b405b868d017a 0x605e82210456 0x8da027c00b009d 0x15d4537405780e2)) (q (w 0x25602e863480d7 0x26e205bc05d0b2d 0x1740c9412180ba 0x15602e80548327) (w 0x50a0c2c05d0309 0x174019414380ba 0x17613989da8067 0x2c6a0ddc1ab1451)))) (q (q (q (w 0x263c3f2422b8392 0xc7430f8094845b 0x8c6005873a812b 0x8de3d2813f0025) (w 0x14620c3c1cf030d 0x1f220e7c239037a 0x2bb2120c6c31142 0x14ea121c6c30a36)) (q (w 0x90c41742478392 0x92610980b08487 0x13e1098209009d 0x1eba114c2290a89) (w 0x14f40cb88d90016 0x19f42a142518392 0x19dc2ff81d684b3 0x123c036847d0f2e))) (q (q (w 0x8941948811041a 0x69c28887e5078e 0x3441168747045e 0x5d408f84ab0e0a) (w 0x205c0cf84f50562 0x18943bf853d031e 0x15fc29b8521101a 0xbea106c4d9050e)) (q (w 0x96e143857f045e 0x944116c22d0e09 0xbec033806e84a3 0x8b2033c51501f2) (w 0x19c3cb82c7023e 0x13d4106825b0e8e 0x1dfc0cf818f102e 0x14dc290880d0c4a))))) (q (q (q (q (w 0x942037c2870afe 0x1c140cf81951506 0x63c40b82c7023e 0x2034312877f09ea) (w 0xa1c2bf85370a42 0x75c11a820e841b 0x8bc0d382ff0a1e 0x1c14068820d0e8e)) (q (w 0x19c3cb82c7023e 0x1dfc0c7881709ea 0x1484406853d0c4a 0x1bc143857f0a6e) (w 0x704112820e80cf 0x8343a3822f0a1e 0xac408f806f0a7a 0x14dc29084f500ce))) (q (q (w 0x143a0e0c2870afe 0x1b407c8233011e 0x1bc03381c10f2e 0x8a2033c2870afe) (w 0x130c124406d8332 0xb6c2a18545024a 0x1324058406f902a 0x1512047c543024a)) (q (w 0x1ce207cc08f080e 0x24142598213062a 0x13642a5808f04b2 0x3e42ae82b10ab2) (w 0x8ec126828d0e0a 0x147401a87af043e 0x1d1c24d8a050e8e 0x6143f2408f940a)))) (q (q (q (w 0x20540c381d10cee 0x156426c87c7011e 0x3e42ae82dd0efe 0xd43d78a050e8e) (w 0x93414687050a3a 0x205a047c9f70476 0x1eba047c08f0016 0x257201ac08f006a)) (q (w 0x15741e782b104da 0x214c55288170d86 0x3943d7408f9122 0x1f9413682871272) (w 0x18943bf85210a6e 0x26843d740e582aa 0xf3c158826d050e 0x223440b86c30aba))) (q (q (w 0x2034047860f0cba 0x554312877f01ca 0x1c141468a0e811f 0x205401a8797011e) (w 0x84c2038413099e 0x2c405187270a8a 0xd62a184d50992 0xbea047c6250efd)) (q (w 0x59401e80bf00e6 0x58451f8704807b 0xbd2039c00b102e 0xac40ac87d51412) (w 0x440e487e50556 0x86c5838b1b0e4e 0x1b0c40b80350ec6 0x249409040a38016)))))) (q (q (q (q (q (w 0x183c30988530bbe 0x1ec177877f00f2 0x54c00882b105ba 0x86c3e3810f0556) (w 0x4613a849b0ec6 0xac417b81810fc9 0x44036808102be 0x1d1c051870504ea)) (q (w 0xd43b1821b00e6 0x205c11d86c3102a 0x12ac3cc40118016 0x49420984d708aa) (w 0x1a3c33289050a86 0x7243f287d50726 0x205401a87631636 0x204400586c3102e))) (q (q (w 0x1e5c159808e80db 0x152039c8110022 0x640ad8153029a 0x11bc0e5831900e6) (w 0x19ac0f481ed009a 0x1f9450c85dd0bde 0xa9410d84bb0daa 0x1d8c0c480110f2e)) (q (w 0x204440a849b006a 0x2c40b81610e8e 0x1eba008c06d0e0a 0x205a008c01115fa) (w 0x19c3d7800b0086 0x1b0c4d340198022 0x176c42c88530922 0x9d43f28045165e)))) (q (q (q (w 0x1d1c38280191022 0xd43b18817149e 0x4403387af0016 0x57c4f789288033) (w 0x1d1c382806f04ea 0x178c2e380190efe 0x9d43f28045165e 0x1d1c40884f50e0a)) (q (w 0x1ebc0058817149e 0xd43b1801100ce 0xd61468a508033 0x1ebc00588170032) (w 0x463e4801100ce 0xacc06f885505a5 0x2743dd401984de 0x15d41448711000e))) (q (q (w 0xa2438880070f76 0xde01b81c68087 0x10c40b88790d71 0x22ec3c540438516) (w 0x131c1e489c080ab 0x1b626985471006 0x6b405c83a90ccd 0x2c1c399406f8356)) (q (w 0x1ce0af81590e22 0x1cc361828d048d 0x1ccc102806e80f3 0x1e4388811d02a6) (w 0x200c2a2406f80e6 0x16e405940739582 0x1e604980d90b76 0x1e203dc57f033d))))) (q (q (q (q (w 0x1240c5811307ae 0x3bc4da80d508b6 0x199439c82f914f6 0x21242cc85e50c56) (w 0x126434886890d1e 0x9d4022821f0726 0x62c05280548093 0x21242cc873914f6)) (q (w 0x208202ac045043e 0x104c084893507ae 0x24e422d830f08da 0x18c433480d50682) (w 0x9d4024850700aa 0xecc2738711008a 0x1bc10f83930932 0x124557811c8093))) (q (q (w 0x1262b88835003a 0x1b2402480430ea5 0x15647586728093 0x81a037c4c30155) (w 0xea404540798416 0x22e203816c8103 0x42047caef0ccd 0x1f0c01940938a36)) (q (w 0x27610087328067 0x28e41787c51059 0x14f2055c5750a71 0x2b12058c1c90332) (w 0x2ce0fb88170482 0x2e626884c50025 0x143c28884ab02e9 0x3560058758817f)))) (q (q (q (w 0x36600581610edd 0x1dba06fc51b0ec5 0x3962bf856f15ce 0xe12077c51b0ed1) (w 0x40454b40f983b2 0x29b407281c28203 0x1d640cb829101fa 0x1b0c45040e58016)) (q (w 0x39637980e501fb 0xfec08d80d51451 0x2c6a06ac6f301ca 0x72400580e58d86) (w 0x44e06d87588213 0x44a06dc1c901b5 0x39437981c90016 0x1d8a072c6f30392))) (q (q (w 0x211457340ef81de 0xa4457880ef033e 0x354379800b0eb2 0xf3c3b740d581ca) (w 0x404379828d01aa 0x6ac0cc8a2881ab 0x88400587630ede 0x39606a80e30eb2)) (q (w 0x35438c898f0ebd 0x44e072819705d6 0x39208dc28f0a79 0x6ac0774121850e) (w 0x3be0728197078e 0x67c07781130e69 0x3940cb81b10eca 0x65c090853d0242))))))) (q (q (q (q (q (q (w 0x13140bc40e581ca 0x150c2a2842301df 0x48608086e88227 0x10843b181cd0ebd) (w 0x15142a181af01de 0x1cd4090875504e6 0x44c38a80e501aa 0xd5c03541138202)) (q (w 0x772089c1130243 0x37a099c2870266 0x150c2a280e70842 0x37e08987690202) (w 0x21e41e28acd0ca5 0x49426b835d044e 0x13d40ab85430a8a 0x44c08080e501be))) (q (q (w 0x1d7a06fc133050e 0x6d43df82b11416 0x12ac2d4849b01ea 0x195c07387690986) (w 0x150c21084b301de 0x1dbc07289050252 0x1d8c45580d90e6a 0x2c06a80e30442)) (q (w 0x35608080df0eb2 0x5b206cc1970345 0x8441e640df828e 0x8dc58740e5874a) (w 0x10bc3d2890f07a2 0x12ec483814e81cf 0x21bc11e80f681df 0x39c02c8321020e)))) (q (q (q (w 0x10bc3d2813f0186 0x39e546801080b3 0x7c408a82870f5d 0x1d440a4853681eb) (w 0x1174200845a81ef 0x41e0d585388203 0x2ae29081b10155 0x24b41118b110021)) (q (w 0xbf2089c28f0aea 0x456142816b032e 0x4ce14282e50499 0x14d209fc42d02ed) (w 0x1a320a3c5210362 0x139c43c86950062 0x54e10f816e829b 0x1bc20adc1350df1))) (q (q (w 0x57c0a9401b8036 0x23410e415384ea 0x596287850d011b 0x127410c839301dd) (w 0x1c00840ef8312 0x1b0c00587b082db 0x1c385416f8a42 0x20bc00587b482ef)) (q (w 0x20d4005803882f3 0x61e0338814830b 0x62e14288c901fd 0xe6421d843f0325) (w 0x153c24a84dd0726 0x64e26e88591122 0x4be2a2892f025d 0x6b6109820912b1))))) (q (q (q (q (w 0x6be0d5851b0e09 0x6b62a2892f0359 0x1c2a02fc1af00bd 0x17e0ce805f035a) (w 0x1c120d6c3b30489 0x1be400581ad0376 0x5c202fc19d00be 0x2582034c06900e2)) (q (w 0x8643c940718976 0x1c4400586f882e3 0x6b631285630aea 0xbfa017c02f01a9) (w 0x2b544a641af80ee 0x151409285431312 0x134c01741b58476 0x22b4346402f8966))) (q (q (w 0x151410980868383 0x239c06a40878a86 0x1c3c0038a928397 0x65c0d5811a83a3) (w 0x207c2fc86a305ae 0x9920b1c2c702c6 0xb1c08f8163012e 0x14da04bc187021a)) (q (w 0x52404b86c31242 0x238a04bc14105d6 0x25e04b80cb0292 0xf1c416410d8a36) (w 0x25c07181d1021a 0x1c3c49680fe812f 0x2a6c07b4097812e 0x61428e800b0352)))) (q (q (q (w 0x6e204bc0970f72 0xc7c39840f78416 0x4360f184d681ff 0x16a208fc4c901a9) (w 0x33c06a414183c6 0x42e0f1810a819f 0x3aa0a4c66d01a9 0x26c06a40eb83c6)) (q (w 0x58e56080d48137 0x15a006c00d01a9 0x1b406a405783c6 0x1ce03980d480db) (w 0x16201ec03d01a9 0x21c06a405983c6 0x9cc0ca8122810f 0x1ba42908789103e))) (q (q (w 0x1c3c04b875112a6 0xc479818b033e 0x23cc07f854b030a 0xe0018a930006) (w 0x262c0cf80790ab1 0x4a42a18227080e 0x4ac41a4079920a 0x27743dc40d58006)) (q (w 0x354387800711e6 0x1eba001c003106a 0x2aac37a40d5823a 0x13c08f810481ff) (w 0x674027c7bb0a8a 0x6ec08e4105850e 0xa34082812b8016 0x72408e4105833a)))))) (q (q (q (q (q (w 0x2c36181070a72 0x9cc0688998830b 0x4140ce817c8377 0x4140c2804e82fb) (w 0x33a027c17d033a 0x13c0cc8287007a 0x33e0bb87b4807b 0x416027819910c9)) (q (w 0x68c02f816d010d 0x13c0cc8105051a 0xc434a403d807a 0x1c8410186ee809f) (w 0xbac3e880fe810f 0x108408f803e81ff 0x158c2a189050252 0x4e009804e820b))) (q (q (w 0x41600586c30209 0x8f411f84e7009d 0x1243f84105820a 0x1b403981790093) (w 0x1b6082800b05d6 0x67a039c43b0d01 0x10842168801011e 0x233c0a480170dda)) (q (w 0x15d40b188c910f2 0x53200bc03d050e 0x1a32047c0171192 0x23c2988081080a) (w 0x1b421080830a86 0xefc28c4081802e 0x14c404088cd047a 0x1b421080830a86)))) (q (q (q (w 0x26a00bc08f002e 0x1514047853110f6 0x3741294081802e 0x5c2a285310102) (w 0x92c5064081811e 0x5c2a285330102 0x2064828017811e 0x158c2a1811f0cb1)) (q (w 0x572041c01700da 0x5c533825300da 0xf1445b808280db 0x5e00b808100da) (w 0xbda036c8cd0381 0x19f40084081862a 0x146c00580170107 0x5c3e4408f80da))) (q (q (w 0x4742b181ca8137 0x2042036c06d002e 0x5c03680cf819e 0x233402a406d811e) (w 0x23c036828d0136 0x15d400040559422 0x5c06288c9135a 0x1ea2036c0e300aa)) (q (w 0xcdc036408f8aea 0x4744648ac280db 0x158c0058055002e 0x1b6036857502b6) (w 0x26e00580b30f15 0x1dcc3bf80070de9 0x1c6c0e687a88167 0x1cec0ad80390002))))) (q (q (q (q (w 0x15401e811d01aa 0xa34143828b04da 0x1b62b1801700da 0x3fc10f849b0101) (w 0x82c0dc81e70de2 0x262c2ac8ac909b2 0x47c3858959080e 0x6b409489050966)) (q (w 0x1bbc2a181590396 0x1c02a8001023a 0x1b0c00b806d0022 0x20601e84f50016) (w 0x4a44828091044d 0xa3400b803d1192 0xa3442f8055016a 0x4402a80010102))) (q (q (w 0x206005801700da 0x2c361806d10e5 0x2d40a4870e816b 0x1b400880070102) (w 0x243d44081802e 0x1ed402a80010e36 0xf401c815b0396 0x5c03680110102)) (q (w 0x2603688690003 0x4004851512b5 0x2600a80128003 0xbfa009c0970ea1) (w 0xa440d74015817e 0x206c066870a802f 0x28b202ac7eb007b 0x15ac049406d8ad6)))) (q (q (q (w 0x1b60c7806d019e 0x4a421084c30011 0x1b42b589050a86 0xd427a818f0072) (w 0x146c0f5877e8013 0x21cc28985230f0a 0x15fc04d8038806b 0xd600484f5006a)) (q (w 0xe2036c51b030d 0x20627a80db0212 0x2c049c6c30f1d 0x2d628d88168137) (w 0xe40bc800b0136 0x1b204dc00909ea 0x2fe04d806d89ea 0xca40b38a610c99))) (q (q (w 0x206c24b81950876 0x2fc41787eb0e9a 0x7bc57880810012 0x4e401a809b0522) (w 0x2c12140358136 0x13d401a857f0072 0x82c0b240358012 0x46c0e4822f0526)) (q (w 0x592040c0350afe 0x20417f80f303fe 0x46c0e4822f0526 0x1432040c0350afe) (w 0x12c10e835302ea 0x1dc11781c7002a 0x2040b481c9002e 0xe42bf811b045e)))))))) (q (q (q (q (q (q (q (w 0xd414980430016 0x5e422800909ea 0x2c01ac6c30c6d 0x23e44c788008097) (w 0x150c2a284c30842 0x15fc28d8067024a 0x13d4025803900f6 0x13d4025803904ee)) (q (w 0x12c01c857f000a 0x1b401c400589ea 0x1c8203bc4f50096 0x1b402583b301ea) (w 0x13d40258039000a 0x9cc09187e680db 0x19c4278779032a 0x12c01c807b000a))) (q (q (w 0x1b4a002c06d09ea 0x14dc29e85151196 0x12c01c857f000a 0x233c03b400589ea) (w 0x12c01c857f000a 0x6fc382400589ea 0x15fc00b80050a36 0x1627a804b0072)) (q (w 0x23400a80690075 0x2411788ab027e 0xe403d857f002e 0x150a00ac4f50096) (w 0x4fc2bf854500de 0x12c01c8067002a 0x16002851b09ea 0x1d344d884cb0275)))) (q (q (q (w 0x13d402580390afe 0x148c23880548077 0x10841e180d7122e 0x15fc467807b002e) (w 0xec27a804b0072 0x15fc2a28005002a 0x14f427a804b0072 0x13d402580390afe)) (q (w 0x2b4c06b8542802b 0x21446189488077 0x213c3c2405584e6 0xd43f58af700aa) (w 0x5c385818700f6 0xe42bf803b0e5a 0x5442284f50096 0x10ec4c94055800a))) (q (q (w 0x14843c2881b01a2 0x1d340d38637148a 0x1cb40aa80ad00aa 0x61c422870b0076) (w 0x5c01a8005002a 0x13d402580390afe 0x2b401b80e8800b 0x206c0c380d10652)) (q (w 0x51c0d587850fd6 0x69c08d822f148a 0x5c385857f0e9a 0x13d4025803900f6) (w 0x6c4427803c802b 0xec3968015002e 0x12c01c807b0afe 0xd600287eb09ea))))) (q (q (q (q (w 0x14e413f85210079 0x1fac3968015006a 0x142bf80170076 0x13d4025803900f6) (w 0x6ac0c3851b108a 0x1427a804b0072 0x12c01c857f0a7a 0xa1c01c400589ea)) (q (w 0x5c004812a802b 0x1427a8015036e 0xd655f878a802b 0x24d201bc2870009) (w 0x1fc4410818901a2 0x15c403e802502f2 0x413e82150f16 0x57c08e800504da))) (q (q (w 0x2c00a80170e22 0x2427a80370072 0xdc01c800b0192 0x1627a8009000a) (w 0x2e2004c0a70285 0xf3a00ac3550216 0x1ccc0b086ef0526 0x1f2200bc71b0016)) (q (w 0x960cb811b0356 0xde290809d0385 0xa3c4ee802500d6 0x44c00bc005002e) (w 0xf628d87268077 0x1cb2025c1990455 0x1bbc08c8017007a 0x1c6c005873302c2)))) (q (q (q (w 0x2c39940178076 0xa3c377871b02c2 0x3a00bc0170526 0xfcc1d2889b013e) (w 0x1c6a01dc521001f 0x1ccc005803d850e 0x21c0d2800e80ab 0x1c9c28e80170e26)) (q (w 0x1bbc143871b000e 0x158c02a400f80aa 0x11dc0bf813c80cf 0x147408881db0366) (w 0xf6003803c80d3 0x5c03380690f91 0x1bba007c00f00aa 0x1f540d1403d807a))) (q (q (w 0x1c6c0a785df0d12 0x414382190312 0x9b401e87270e42 0x1cc4007872d0dde) (w 0x158c00b8713000a 0x3e146827d00aa 0x1c6a01ec1c30a6e 0x15d42b187330016)) (q (w 0xf3a01ec03d00ab 0x15429b4067801e 0x148c0434069801e 0xf400b871300d2) (w 0x1ccc005871b0156 0x237a00bc00f00ce 0x2c38d80170392 0xdc00780670e66)))))) (q (q (q (q (q (w 0x15429b800500ce 0xc40fa400f801e 0x60a00bc0c10176 0x1b0c4a94031832e) (w 0x52c0ea4037850e 0x179c05b80a7082e 0x129c30e8583012a 0x14418e81fb02f6)) (q (w 0x11bc03f817103d2 0x12ec3ea89b5009a 0xaac00381890936 0x184433585ef0ba6) (w 0x18542da86130bbe 0xf610c8275025a 0x40420e84b70011 0x54c4c2892b1432))) (q (q (w 0x19943f8849f0726 0x185c2e185df0b6a 0xaac09686130c2a 0x410c87dd0dd6) (w 0x1d4c13a8005106a 0xdc3dd815f0086 0x13602c80008013 0x13441780491155)) (q (w 0x1eec08e8009001e 0x642004c0e3006e 0x38c08e80498356 0x41c05a404d8012) (w 0x1343dd88db050e 0x21a2026c0090d86 0x15636187bb11b6 0x22ec01ac03503e5)))) (q (q (q (w 0x81407288210662 0x16600280430186 0x1441083310069 0x6ac36481d2806b) (w 0x38c01d803480cf 0x2bc0f04035834a 0x114033803504fa 0x86436187f1093e)) (q (w 0x1d4c13a8005106a 0x3c00082ab0086 0x15408e805500b2 0x38c004804d105e) (w 0x2455787108013 0x1ea43e2816e8013 0x2c07340358016 0x237a01dc4e70012))) (q (q (w 0x2400581350522 0x2400581348087 0x1d043e28748809b 0x141c2c6845480ab) (w 0x3425984130432 0x15d414883550dda 0x64c0398454801b 0x1a3c3248665005a)) (q (w 0x154209802f0d0e 0x151426e82950a86 0xfdc06383c71192 0x24002818b0522) (w 0x13447485750392 0x2a94099402d8086 0x45c283402f9122 0xbc32e868714ea))))) (q (q (q (q (w 0x40c10c800d0196 0x28c21d81690e9a 0xb43f5881b0726 0x62c00083f70aea) (w 0x7240048005009a 0x146c01d400d8086 0x12c378400d801a 0x2c00380090d86)) (q (w 0x36058800c805b 0x16a017c6b10151 0x1cec01dc28710f2 0x3fa021c0090016) (w 0xec39d801b062e 0x2201dc4e70086 0xa1c118873b0036 0x22044ad401b84da))) (q (q (w 0x1b1c03c40439192 0x2401680050ac6 0x1c378800b0d86 0xec3a380430e76) (w 0xb4146801a805b 0xee061800e805b 0x10e10a81410f71 0x12e0d081bd01c1)) (q (w 0x6ea026c0bb0d01 0x4b202ac045015a 0x20a02cc2150302 0x65c2a2405b8016) (w 0x1a600287d880cf 0x1b9a035c0050e1d 0xad407d406d800a 0x1ce00287ee80df)))) (q (q (q (w 0x61c03bc05b0f5d 0x1ee02d8a8c80f3 0x19a00dc28b0035 0x25c01540678426) (w 0x1c624d80708057 0x1ba01ac0350d85 0xaa4019406f854e 0x1f62b180088067)) (q (w 0x22040c2e10011 0x157400440838ab6 0x262ac8008810f 0xba2046c54b042d) (w 0x2f400740958a96 0x26e217800e812f 0x312007c1df001d 0x18943b9409d821e))) (q (q (w 0x2407b8086813f 0xfac0a2808c810f 0x28e0ce8106811b 0x76a010c01d0041) (w 0xcc44c788b10d62 0x8c1f987a90f62 0x1cec361813100ee 0x29e0ad82570042)) (q (w 0x24041890f01bd 0x140c07684d9014a 0x6ac3d8839301a2 0x1b0c098807707e6) (w 0x178c2e38045003a 0x11bc18785df0d12 0x56c0a785dd0cd6 0x140218257026e))))))) (q (q (q (q (q (q (w 0x1cec01c849b0976 0x1ed4000802101d6 0x743618535014e 0x7600e809f0f52) (w 0x28c07788871555 0x409880770072 0x3bc0d1402182b6 0x1dc01c802104da)) (q (w 0x1cec00081c30262 0x2a42021c15b03ce 0x11629083f311ae 0x1143d887c50345) (w 0x1dc01c8043034a 0x1ed409a801d0262 0x217455540438f52 0xfcc020873b01de))) (q (q (w 0x40988077074a 0x6743d480390f6a 0x1060e1815b0086 0xe4077826d0041) (w 0x6743da815b0002 0x860e187a90086 0x8e40d080a10095 0x2784471878c808b)) (q (w 0x6c0228773026e 0x1043d880210e76 0x6740ad8135003a 0x14bc548401b8086) (w 0x1f1401a87b107e6 0x6743d4801b034a 0x4c403b80390086 0x1dca00dc135003a)))) (q (q (q (w 0x73c0c6878d1506 0x70c45881b3160a 0x1ea43d883310f8a 0x6c01183f30356) (w 0x4c403b803902b6 0x1c02d401b803a 0x8fc11e804e803b 0xac4041402181c6)) (q (w 0xd601082528047 0x94c04b803b019d 0x189201dc2eb02a2 0x32a020c00b00fa) (w 0x79415882b3036a 0x1a1403e805b0fd6 0xec155828d001a 0x14416821b0016))) (q (q (w 0x10e02087850002 0x20404580750011 0x68c0da85450f22 0x8417580cf0d86) (w 0x1e140e280cb07aa 0x86c021870b0082 0xec0008005105a 0x34c40d40098016)) (q (w 0x10c067807d0012 0x932004c00b05d6 0x243da828702a2 0x3e00785448013) (w 0x1da006c28d0019 0x2201dc0090a36 0x12401d40418a36 0x1161438aa28087))))) (q (q (q (q (w 0x1263c4895d103d 0x150c09284ab0219 0x68c02080108097 0x1e22020c0430ad2) (w 0x1f42a24043800a 0x16e01d804f8136 0x26c002800300ed 0x3fa03ac07d0a8a)) (q (w 0x1bc0ea4081835a 0x167c2ce85e9016e 0x129c029817b008e 0x7b403f850103f2) (w 0x177c2da805103d2 0x185401386010bde 0x253c30786110c26 0x62410a82f900b2))) (q (q (w 0x12ec24d82ab02b2 0x204342803a808f 0x104004804704da 0x11e00d800100b6) (w 0x1f403580930075 0x13c03b403b808e 0x11ba023c01b000e 0x9c335803d060a)) (q (w 0xaac096824f0c22 0x40c484bb008e 0x57c004849b043e 0xec00d82750082) (w 0x344032881e804f 0x140048073126a 0x12c01182ee807b 0xf448c85df0c26)))) (q (q (q (w 0x9d4020815f0042 0x1f40008189042a 0x8e36180050012 0xa4039819b0195) (w 0x8c3c488d704fa 0x9d4020815f000a 0x1f40008189042a 0x1d400082ab0012)) (q (w 0x6c0038077004e 0x1e016803b0082 0x1b0c145807d0a6d 0x26c2a24007800e) (w 0x1e01b80068047 0x21a011c0230021 0xc03c4027880e 0x8a014c00509ce))) (q (q (w 0x1c00580031526 0x27fc0194023800a 0x17bc30185c700a2 0xb1c02485f70bfa) (w 0xaa4009825704e6 0xcc18b80428067 0x4446784b3003e 0x1a40018a9306aa)) (q (w 0x2c01c828700da 0x140098189000e 0x1ac01181550012 0x65c007401f8052) (w 0x1ca011c01f001f 0x8e4065804300aa 0x1e4011824d11c6 0xc40d1806b103e)))))) (q (q (q (q (q (w 0x65c0098287001a 0x1c0058039000a 0x7f404a400d803e 0xa1408a830100ae) (w 0x42009c19702d6 0x2428d801180f6 0xa144718012803f 0x24b443c862e8027)) (q (w 0x24b402682548047 0x79a014c0230f8a 0x148422940338aea 0xa434383a507e6) (w 0x3400484bb09fe 0xa1c016801f0046 0xcc003800b0036 0xb4003800b0036))) (q (q (w 0x41c28980f88047 0x8c0cb801f0356 0x1c005801b050e 0xa60e186be8047) (w 0x1c43438859024e 0x6c00485f50726 0x1c00680230016 0xa418b8a848013)) (q (w 0xa1c27a8575119e 0x34003800b0036 0x7a004c009003e 0x240cb81570356) (w 0x1e003800b0036 0x26204808d07c9 0x2005c00b0035 0xebc0174007800e)))) (q (q (q (w 0x11cc003400d874e 0x8e2688006803f 0x1a014c477000d 0xf1c003402f898a) (w 0xe619080068067 0x1a01dc6db000d 0x24bc003403d8f92 0x10e09780068083)) (q (w 0x1a00ac015000d 0x2240034025804a 0xbc0068038800f 0xfa006c01f0052) (w 0x3200fc023005e 0x182006c03d0386 0x2a2c00640238046 0x341ae80268053))) (q (q (w 0x2404c83cc804f 0x1e429083a507e6 0x1401580310006 0x62a001c00d034a) (w 0xca001c003000a 0xd52004c2eb011e 0x1a942da84ff0966 0x3c406580030052)) (q (w 0x94006802d0012 0x42c0484009805a 0xa1c46481730196 0xec020812500ba) (w 0x34175808f0dfe 0x22440148af6804b 0xa1c10c87950d0e 0x3426e80250002))))) (q (q (q (w 0x19c0208172804b 0x8e175808f0046 0x36400a809d0da5 0x214065823b001e) (w 0x8c03185db10a6 0x17c00082730432 0xc0048195004a 0xd1c0334009801a)) (q (w 0x23e42f582190022 0x151402081250e6e 0x42ba84930066 0x2402287790dea) (w 0x26006800309ba 0x1a02007c1210059 0x232431787c515e2 0x13d4009857511d2))) (q (q (w 0x6a400082850006 0xdc0068009001e 0x26005800384ee 0xd4007c0030035) (w 0x21ec00f80068023 0x1b0c00880170d62 0x1e00780210012 0x1c004807d0085)) (q (w 0x1514013801e800f 0x64065823b0a86 0x6b442d80b30de2 0x1b0c002800100fa) (w 0x3c003801d0012 0x3f2000c003001a 0xf400180010016 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h58 h64 h66 h82 h90 h94 h100 h113 h116 h124 h125 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4121,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),(R u37 Z2278 37),Z3589⟩,⟨(R u7 Z340 7),(R u124 Z1429 124),(R (R Z2618 u49 49) u59 59),Z3823⟩,⟨(R Z621 u5 5),(R Z1658 u94 94),(R Z2881 u64 64),Z3949⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 (R u71 Z1988 71) 101),(R u124 Z3309 124),Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,(R u126 Z2361 126),Z3644⟩,⟨(R u65 Z428 65),(R (R Z1497 u94 94) u125 125),(R Z2668 u60 60),Z3882⟩,⟨Z691,Z1755,(R u124 (R u121 Z3028 121) 124),(R Z3968 u100 100)⟩,⟨Z952,(R Z2059 u100 100),Z3353,Z4061⟩⟩,⟨⟨Z159,(R u121 Z1274 121),Z2404,Z3707⟩,⟨(R u90 Z482 90),Z1563,Z2780,Z3908⟩,⟨(R u71 Z746 71),(R Z1844 u44 44),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R Z3987 u100 100)⟩,⟨(R (R Z1018 u82 82) u116 116),Z2152,Z3433,Z4082⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1365 u25 25) u59 59),Z2482,Z3760⟩,⟨Z541,Z1595,Z2817,Z3927⟩,⟨Z778,Z1905,(R Z3263 u125 125),Z4007⟩,⟨(R Z1072 u69 69),Z2201,Z3512,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4130,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1174 71),(R u101 Z2307 101),Z3601⟩,⟨(R u71 Z362 71),(R u90 Z1434 90),(R (R Z2644 u113 113) u116 116),Z3828⟩,⟨Z635,(R u101 (R u65 Z1692 65) 101),Z2888,Z3953⟩,⟨Z877,Z2011,Z3322,Z4046⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4152,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1215,(R u126 Z2369 126),Z3653⟩,⟨Z444,Z1508,(R (R Z2722 u49 49) u61 61),Z3886⟩,⟨(R Z703 u94 94),Z1773,(R u121 Z3039 121),Z3972⟩,⟨Z970,(R u121 Z2100 121),Z3384,(R Z4067 u100 100)⟩⟩,⟨⟨Z164,(R u121 Z1280 121),Z2420,Z3716⟩,⟨Z496,Z1568,(R u126 Z2788 126),Z3913⟩,⟨Z758,(R u37 Z1879 37),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z3991⟩,⟨Z1023,Z2161,Z3439,Z4086⟩⟩,⟨⟨(R u71 Z321 71),Z1390,Z2487,Z3764⟩,⟨Z557,Z1605,Z2834,Z3932⟩,⟨Z801,(R u37 Z1912 37),(R u126 Z3294 126),Z4011⟩,⟨Z1098,Z2219,Z3519,(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,(R Z2325 u125 125),Z3615⟩,⟨Z387,(R u124 Z1439 124),Z2651,Z3832⟩,⟨Z659,Z1723,(R Z2911 u116 116),Z3959⟩,⟨Z922,Z2026,Z3328,Z4052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1227,(R u126 Z2375 126),Z3660⟩,⟨Z458,Z1553,(R (R Z2748 u113 113) u125 125),Z3898⟩,⟨(R u7 Z722 7),(R Z1813 u100 100),(R u124 Z3085 124),Z3976⟩,⟨Z976,Z2112,Z3390,Z4071⟩⟩,⟨⟨Z261,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2439,Z3724⟩,⟨Z503,Z1581,(R u126 Z2796 126),Z3919⟩,⟨Z768,(R u101 Z1889 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3995⟩,⟨Z1041,(R Z2168 u122 122),Z3449,Z4090⟩⟩,⟨⟨(R u71 Z330 71),Z1400,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3787⟩,⟨(R Z572 u44 44),(R Z1628 u64 64),Z2856,Z3940⟩,⟨Z806,(R u101 Z1937 101),(R u126 (R u124 Z3301 124) 126),Z4034⟩,⟨(R (R Z1124 u82 82) u94 94),Z2250,Z3545,(R Z4113 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1195,Z2340,Z3619⟩,⟨(R u65 Z415 65),(R (R Z1470 u25 25) u61 61),Z2659,Z3868⟩,⟨Z675,Z1728,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z3964⟩,⟨Z935,Z2031,Z3339,Z4057⟩⟩,⟨⟨Z155,(R u121 (R u90 Z1265 90) 121),Z2385,Z3670⟩,⟨Z473,Z1558,Z2765,Z3902⟩,⟨(R u71 Z739 71),Z1831,(R u124 (R Z3101 u122 122) 124),Z3983⟩,⟨Z992,(R (R Z2139 u41 41) u44 44),Z3413,Z4075⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1349,(R (R Z2458 u44 44) u64 64),Z3754⟩,⟨Z519,Z1590,Z2806,Z3923⟩,⟨Z774,(R u101 Z1898 101),(R Z3258 u125 125),Z4002⟩,⟨Z1053,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3503,Z4095⟩⟩,⟨⟨Z334,(R u90 Z1422 90),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3794⟩,⟨Z599,(R Z1632 u64 64),Z2866,Z3945⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1962 7) 37),(R u126 Z3305 126),(R Z4038 u100 100)⟩,⟨(R u7 Z1145 7),(R u124 Z2261 124),Z3575,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4123,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),(R u37 Z2291 37),Z3591⟩,⟨(R u7 Z341 7),(R u90 Z1431 90),(R Z2619 u59 59),Z3824⟩,⟨Z628,Z1659,Z2882,Z3950⟩,⟨Z865,(R u101 (R u71 Z1997 71) 101),Z3317,Z4043⟩⟩,⟨⟨⟨Z61,Z4147,Z61,Z61⟩,Z1202,(R u126 Z2365 126),Z3645⟩,⟨(R u65 Z431 65),(R (R Z1498 u94 94) u125 125),Z2700,Z3883⟩,⟨Z696,(R (R Z1760 u66 66) u100 100),(R u124 (R u121 Z3029 121) 124),Z3969⟩,⟨Z958,(R Z2060 u100 100),Z3359,Z4064⟩⟩,⟨⟨Z160,(R u121 Z1276 121),Z2408,Z3708⟩,⟨(R u90 Z485 90),Z1564,(R u126 Z2781 126),Z3909⟩,⟨(R u71 Z748 71),(R u37 Z1873 37),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z3988⟩,⟨(R (R Z1020 u82 82) u116 116),Z2154,Z3434,Z4083⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1366 u59 59),Z2484,Z3761⟩,⟨Z546,Z1600,Z2821,Z3928⟩,⟨Z790,(R u37 Z1906 37),(R u126 (R u124 Z3291 124) 126),Z4008⟩,⟨Z1076,Z2203,Z3514,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),(R u101 Z2311 101),Z3602⟩,⟨(R u71 Z366 71),(R u124 (R u90 Z1435 90) 124),(R Z2646 u113 113),Z3829⟩,⟨Z644,(R u101 (R u65 Z1698 65) 101),(R Z2906 u116 116),Z3954⟩,⟨Z880,Z2022,Z3323,Z4049⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4153,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1217,(R u126 Z2371 126),Z3654⟩,⟨Z451,Z1514,(R u101 Z2729 101),Z3895⟩,⟨(R Z704 u94 94),Z1787,(R u121 Z3040 121),Z3973⟩,⟨Z971,(R u121 Z2102 121),Z3385,Z4068⟩⟩,⟨⟨Z184,(R u90 Z1317 90),Z2430,Z3719⟩,⟨Z497,Z1569,(R u126 Z2790 126),Z3914⟩,⟨Z759,(R u37 Z1880 37),Z3211,Z3992⟩,⟨Z1025,(R Z2164 u122 122),Z3443,Z4087⟩⟩,⟨⟨(R u71 Z322 71),Z1391,Z2541,Z3776⟩,⟨(R Z569 u44 44),Z1606,Z2837,Z3937⟩,⟨Z803,(R u101 Z1932 101),(R u124 Z3295 124),Z4012⟩,⟨Z1099,Z2220,Z3524,(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,Z2329,Z3616⟩,⟨(R u1 Z389 1),(R u124 Z1440 124),Z2653,Z3854⟩,⟨Z664,Z1724,(R u121 Z2937 121),Z3960⟩,⟨Z924,Z2028,Z3330,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1228,Z2377,Z3663⟩,⟨(R Z465 u26 26),Z1554,Z2753,Z3899⟩,⟨(R u7 Z723 7),(R Z1814 u100 100),(R u124 Z3097 124),Z3979⟩,⟨Z977,Z2117,Z3393,Z4072⟩⟩,⟨⟨Z264,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2444,Z3733⟩,⟨Z509,Z1582,(R u126 Z2797 126),Z3920⟩,⟨Z770,(R u101 Z1892 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3998⟩,⟨(R Z1046 u5 5),(R Z2169 u122 122),Z3452,Z4091⟩⟩,⟨⟨(R u71 Z331 71),Z1402,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3789⟩,⟨Z590,(R Z1629 u64 64),Z2858,Z3941⟩,⟨Z809,(R u101 Z1938 101),(R u126 (R u124 Z3302 124) 126),Z4035⟩,⟨(R (R Z1127 u82 82) u94 94),(R u124 Z2252 124),Z3550,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4141,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1197,Z2342,Z3620⟩,⟨(R u65 Z418 65),(R (R Z1473 u25 25) u61 61),Z2660,Z3875⟩,⟨Z678,Z1730,(R u58 (R u57 Z2954 57) 58),Z3965⟩,⟨Z940,Z2034,Z3341,Z4058⟩⟩,⟨⟨Z156,(R u121 (R u90 Z1268 90) 121),Z2388,Z3689⟩,⟨(R u90 Z476 90),Z1559,Z2766,Z3905⟩,⟨(R u71 Z740 71),(R Z1839 u44 44),(R u124 (R (R Z3102 u116 116) u122 122) 124),Z3984⟩,⟨Z994,Z2145,Z3424,Z4078⟩⟩,⟨⟨(R u7 Z303 7),Z1358,(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z535,Z1591,Z2808,Z3924⟩,⟨Z775,(R u101 Z1899 101),(R Z3259 u125 125),Z4003⟩,⟨Z1054,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3508,Z4096⟩⟩,⟨⟨(R u7 Z335 7),(R u90 Z1423 90),Z2594,Z3803⟩,⟨Z602,(R Z1654 u94 94),Z2869,Z3946⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1971 7) 37),(R u126 Z3306 126),Z4039⟩,⟨(R u7 Z1148 7),(R u124 Z2265 124),Z3577,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4124,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1171 71),(R (R Z2299 u41 41) u61 61),Z3596⟩,⟨(R u7 Z344 7),(R u90 Z1432 90),(R (R Z2641 u113 113) u116 116),Z3825⟩,⟨Z631,(R u37 (R u1 Z1666 1) 37),(R Z2884 u64 64),Z3951⟩,⟨Z868,(R u101 (R u71 Z1999 71) 101),Z3319,Z4044⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,Z1205,(R u126 Z2367 126),Z3651⟩,⟨Z440,Z1502,(R u37 Z2710 37),Z3884⟩,⟨(R Z701 u94 94),(R (R Z1761 u66 66) u100 100),(R u121 Z3036 121),Z3970⟩,⟨Z964,(R u121 Z2093 121),Z3372,Z4065⟩⟩,⟨⟨Z161,(R u121 Z1277 121),Z2411,Z3710⟩,⟨(R Z488 u66 66),Z1565,(R u126 Z2784 126),Z3910⟩,⟨(R u71 Z749 71),(R u37 Z1874 37),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z3989⟩,⟨(R Z1021 u116 116),Z2156,Z3436,Z4084⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1367 u25 25) u59 59),Z2485,Z3762⟩,⟨Z547,Z1603,Z2824,Z3930⟩,⟨Z794,(R u37 Z1907 37),(R u126 Z3292 126),Z4009⟩,⟨Z1087,Z2217,Z3515,(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u101 Z2317 101),Z3613⟩,⟨(R u71 Z367 71),(R u124 (R u90 Z1436 90) 124),Z2648,Z3830⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1703 65) 101),(R Z2907 u116 116),Z3955⟩,⟨Z917,Z2023,Z3324,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4154,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1222,(R u126 Z2372 126),Z3656⟩,⟨Z453,(R (R Z1525 u26 26) u62 62),(R u101 Z2736 101),Z3896⟩,⟨(R u7 Z713 7),Z1788,(R u121 Z3041 121),Z3974⟩,⟨Z973,(R u121 Z2106 121),Z3386,Z4069⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2432,Z3721⟩,⟨Z499,Z1571,(R u126 Z2793 126),(R Z3916 u100 100)⟩,⟨Z764,(R u37 Z1883 37),Z3231,Z3993⟩,⟨Z1028,(R Z2166 u122 122),Z3445,Z4088⟩⟩,⟨⟨(R u71 Z327 71),Z1394,Z2560,Z3784⟩,⟨(R Z570 u44 44),Z1607,Z2843,Z3938⟩,⟨Z804,(R u101 Z1934 101),(R u124 Z3296 124),Z4013⟩,⟨Z1102,Z2221,Z3525,(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4136,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1193,Z2330,Z3617⟩,⟨(R u1 Z392 1),Z1447,Z2654,Z3861⟩,⟨Z670,Z1726,(R u121 Z2938 121),Z3961⟩,⟨Z926,Z2029,Z3335,Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4164,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1229,Z2382,Z3665⟩,⟨(R u90 Z469 90),Z1556,Z2754,Z3900⟩,⟨Z728,Z1817,(R u124 (R (R Z3099 u116 116) u122 122) 124),Z3980⟩,⟨Z982,Z2135,Z3395,Z4073⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z512,Z1588,(R u126 Z2799 126),Z3921⟩,⟨Z771,(R u101 Z1895 101),(R (R Z3236 u59 59) u64 64),Z4000⟩,⟨(R Z1049 u5 5),Z2170,Z3454,Z4092⟩⟩,⟨⟨(R u71 Z332 71),Z1411,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3791⟩,⟨Z594,(R Z1630 u64 64),Z2859,Z3943⟩,⟨Z811,(R u101 Z1939 101),(R u126 (R u124 Z3303 124) 126),Z4036⟩,⟨(R u7 Z1135 7),(R u124 Z2255 124),Z3572,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4142,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1199,Z2344,Z3632⟩,⟨(R u65 Z424 65),(R (R Z1495 u94 94) u125 125),Z2663,Z3880⟩,⟨Z685,Z1734,(R u124 (R u121 Z3026 121) 124),Z3966⟩,⟨Z945,Z2051,Z3351,Z4059⟩⟩,⟨⟨Z157,(R u121 (R u90 Z1270 90) 121),Z2389,Z3690⟩,⟨(R u90 Z478 90),Z1560,Z2769,Z3906⟩,⟨(R u71 Z742 71),(R Z1842 u44 44),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z3985⟩,⟨Z995,Z2147,Z3427,(R Z4079 u100 100)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1363 u25 25) u59 59),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z538,Z1592,Z2811,Z3925⟩,⟨Z776,(R u101 Z1901 101),(R Z3260 u125 125),Z4004⟩,⟨Z1056,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3509,Z4101⟩⟩,⟨⟨(R u7 Z338 7),(R u124 (R u90 Z1424 90) 124),(R (R Z2615 u49 49) u59 59),Z3820⟩,⟨Z605,(R Z1655 u94 94),Z2875,Z3947⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),(R u124 Z3307 124),Z4040⟩,⟨(R u71 Z1163 71),(R u124 Z2268 124),Z3578,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4125,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1172 71),(R u101 Z2304 101),Z3599⟩,⟨Z360,(R u124 (R u90 Z1433 90) 124),(R (R Z2642 u113 113) u116 116),Z3826⟩,⟨Z632,(R u37 (R u1 Z1672 1) 37),(R Z2885 u64 64),Z3952⟩,⟨Z876,(R u101 (R u71 Z2000 71) 101),Z3321,Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4149,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,Z2368,Z3652⟩,⟨Z441,Z1503,(R u37 Z2716 37),Z3885⟩,⟨(R Z702 u94 94),Z1765,(R u121 Z3037 121),Z3971⟩,⟨Z969,(R u121 Z2096 121),Z3382,Z4066⟩⟩,⟨⟨Z163,(R u121 Z1279 121),Z2414,Z3715⟩,⟨Z493,Z1566,Z2786,Z3912⟩,⟨(R u71 Z751 71),(R u37 Z1875 37),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z3990⟩,⟨(R (R Z1022 u82 82) u116 116),Z2158,Z3437,Z4085⟩⟩,⟨⟨(R u71 Z320 71),Z1389,Z2486,Z3763⟩,⟨Z551,Z1604,Z2829,Z3931⟩,⟨Z797,(R u37 Z1909 37),(R u126 Z3293 126),Z4010⟩,⟨Z1095,Z2218,Z3517,(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,(R u101 Z2320 101),Z3614⟩,⟨(R u71 Z369 71),(R u124 Z1438 124),Z2650,Z3831⟩,⟨Z652,Z1712,(R Z2910 u116 116),Z3956⟩,⟨Z919,Z2025,Z3325,Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4157,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1226,(R u126 Z2374 126),Z3658⟩,⟨Z455,(R (R Z1526 u26 26) u62 62),(R u101 Z2742 101),Z3897⟩,⟨(R u7 Z720 7),Z1791,(R u124 Z3084 124),Z3975⟩,⟨Z974,(R u121 Z2109 121),Z3388,Z4070⟩⟩,⟨⟨Z247,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2435,Z3722⟩,⟨Z500,Z1572,(R u126 Z2794 126),Z3918⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3994⟩,⟨Z1032,(R Z2167 u122 122),Z3446,Z4089⟩⟩,⟨⟨(R u71 Z328 71),Z1399,(R Z2564 u49 49),Z3786⟩,⟨(R Z571 u44 44),Z1627,Z2855,Z3939⟩,⟨Z805,(R u101 Z1936 101),(R u124 Z3297 124),Z4016⟩,⟨(R (R Z1123 u82 82) u94 94),Z2222,Z3528,(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4139,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1194,Z2333,Z3618⟩,⟨(R u1 Z398 1),(R (R Z1469 u25 25) u61 61),Z2657,Z3866⟩,⟨Z671,Z1727,(R u121 Z2944 121),Z3963⟩,⟨Z932,Z2030,Z3338,Z4056⟩⟩,⟨⟨Z141,Z1231,Z2383,Z3666⟩,⟨(R u90 Z472 90),Z1557,Z2757,Z3901⟩,⟨(R u71 Z733 71),Z1830,(R u124 (R (R Z3100 u116 116) u122 122) 124),Z3982⟩,⟨Z991,(R u58 Z2136 58),Z3397,Z4074⟩⟩,⟨⟨Z287,Z1341,(R Z2457 u44 44),Z3753⟩,⟨Z515,Z1589,Z2802,Z3922⟩,⟨Z772,(R u101 Z1896 101),Z3246,Z4001⟩,⟨Z1051,Z2188,Z3467,Z4094⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u90 Z1421 90),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3792⟩,⟨Z596,(R Z1631 u64 64),Z2862,Z3944⟩,⟨(R u1 Z814 1),Z1958,(R u126 Z3304 126),Z4037⟩,⟨(R u7 Z1139 7),(R u124 Z2259 124),Z3574,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4143,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1200,(R u126 Z2358 126),Z3635⟩,⟨(R u65 Z427 65),(R (R Z1496 u94 94) u125 125),Z2666,Z3881⟩,⟨Z689,Z1735,(R u124 (R u121 Z3027 121) 124),Z3967⟩,⟨Z947,Z2057,Z3352,Z4060⟩⟩,⟨⟨Z158,(R u121 (R u90 Z1271 90) 121),Z2392,Z3696⟩,⟨Z479,Z1562,Z2772,Z3907⟩,⟨(R u71 Z745 71),(R Z1843 u44 44),(R u126 Z3198 126),Z3986⟩,⟨Z996,Z2150,Z3432,(R Z4080 u100 100)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1364 u25 25) u59 59),Z2479,Z3759⟩,⟨Z540,Z1594,Z2815,Z3926⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R Z3261 u125 125),(R Z4005 u100 100)⟩,⟨Z1058,(R (R Z2195 u44 44) u59 59),Z3510,Z4102⟩⟩,⟨⟨(R u7 Z339 7),(R u124 Z1427 124),(R (R Z2616 u49 49) u59 59),Z3822⟩,⟨Z609,Z1657,(R Z2880 u64 64),(R Z3948 u100 100)⟩,⟨(R u65 Z851 65),(R u37 (R u7 Z1974 7) 37),(R u124 Z3308 124),Z4041⟩,⟨(R u71 Z1165 71),(R Z2271 u100 100),Z3579,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
