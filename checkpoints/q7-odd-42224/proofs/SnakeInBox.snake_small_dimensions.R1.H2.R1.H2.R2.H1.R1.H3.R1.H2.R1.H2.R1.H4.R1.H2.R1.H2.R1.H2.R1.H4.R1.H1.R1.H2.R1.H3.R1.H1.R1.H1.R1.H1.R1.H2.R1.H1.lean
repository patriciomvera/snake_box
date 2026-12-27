import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1862802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597575) (lf 57349) (lf 57349)) (lf 8265006124671624773776) (lf 105015911309471) (lf 8523817079)) (node (node (lf 385041) (lf 11275108392) (lf 385041) (lf 385041)) (lf 57727112241161) (lf 647239) (lf 3219847)) (node (node (lf 117110136283269) (lf 12885721152) (lf 117110136283269) (lf 117110136283269)) (lf 35737416572945) (lf 6376087579) (lf 3457325)) (node (lf 120409073901723) (lf 136901614297269) (lf 8781695141208057757862) (lf 3244383))) (node (node (node (lf 872488965) (lf 17046757502) (lf 872488965) (lf 872488965)) (lf 29139809902627) (lf 11806492703664705503264) (lf 17114783927)) (node (node (lf 3288604689) (lf 15435874348) (lf 3288604689) (lf 3288604689)) (lf 6789194545579406164104) (lf 14430150867) (lf 3211529)) (node (node (lf 84023517546408279781031942) (lf 16643981379) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 140202833862875) (lf 3506487)) (node (lf 10805813397) (lf 136901614182553) (lf 2040041) (lf 3391851))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 98967322140834) (lf 1613893) (lf 16712122552)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 26941055131685) (lf 117112082825364) (lf 3424537)) (node (node (lf 48930482233365) (lf 117661971955796) (lf 48930482233365) (lf 48930482233365)) (lf 1387137825643986964) (lf 6913040483) (lf 3547567)) (node (lf 10671579287) (lf 12953542813) (lf 16040911023) (lf 3449251))) (node (node (node (lf 9731907717) (lf 10469802012) (lf 9731907717) (lf 9731907717)) (lf 100616656707747) (lf 114362498449544) (lf 115457138711704186097745982)) (node (node (lf 46731190509573) (lf 13087752250) (lf 46731190509573) (lf 46731190509573)) (lf 11879702699) (lf 999917328870719638) (lf 3178789)) (node (node (lf 6789122479188201341064) (lf 16643981412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437512780695877238806) (lf 61029942616103) (lf 3490133)) (node (lf 88521357631641) (lf 69823350956079) (lf 974899) (lf 10201653272)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228185172) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 140200551833775) (lf 8523800679)) (node (node (lf 9961593105864873607174) (lf 12080021548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920688686960707141640) (lf 1695943) (lf 3293443)) (node (node (lf 1237015) (lf 1597519) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 14967070875) (lf 3244337)) (node (lf 1286173) (lf 101717107875993) (lf 1908841) (lf 3514795))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (lf 24741763391493) (lf 12953575585) (lf 9372063017957162926262)) (node (node (lf 14026940553) (lf 102266661453876) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123400) (lf 14430134419) (lf 3211535)) (node (node (lf 100615985504407) (lf 14227767375) (lf 100615985504407) (lf 100615985504407)) (lf 12148170915) (lf 140202833862815) (lf 3440955)) (node (lf 2214846487) (lf 1531963) (lf 7449960547) (lf 3285391))) (node (node (node (lf 581639) (lf 10469343260) (lf 581639) (lf 581639)) (lf 1368103) (lf 11953940561512599404548) (lf 8523833435)) (node (node (lf 29138736029715) (lf 13087719478) (lf 29138736029715) (lf 29138736029715)) (lf 1351106279510458404) (lf 48934106587159) (lf 3244315)) (node (node (lf 10330573011789929414664) (lf 136353669906516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170917) (lf 6913024035) (lf 3227975)) (node (lf 14966579351) (lf 1581237) (lf 1958121) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 11274649640) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 127557309071496) (lf 140203773386943)) (node (node (lf 99516071190675) (lf 117660227125306) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 9076798001593970114710) (lf 3309863)) (node (node (lf 828750302635278472) (lf 139654620758136) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015642841255) (lf 61029808136231) (lf 3473751)) (node (lf 123708011454623) (lf 69823216705591) (lf 811091) (lf 11275395112)))) (node (node (node (node (lf 1597573) (lf 1835143) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 1581121) (lf 7986798647)) (node (node (lf 1302663) (lf 548908) (lf 1302663) (lf 1302663)) (lf 10920940892388331913224) (lf 15101206673) (lf 3424517)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 12953460881) (lf 51132995575837) (lf 3424565)) (node (lf 51129237069837) (lf 106115288703129) (lf 66527500738601) (lf 3424613))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 55528088969221) (lf 565315) (lf 13872528070710259417176)) (node (node (lf 1543675923) (lf 12080242740) (lf 1543675923) (lf 1543675923)) (lf 58827026571307) (lf 48933972369477) (lf 3326223)) (node (node (lf 118209782210711) (lf 1835215) (lf 118209782210711) (lf 118209782210711)) (lf 12282388627) (lf 9371950412022486253726) (lf 3211583)) (node (lf 4228112407) (lf 11584834533905444192282) (lf 13355992209000575549482) (lf 3359091))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 1630343) (lf 1630343)) (lf 56628003282983) (lf 12027664488512300269574) (lf 2089087)) (node (node (lf 46732801122323) (lf 117659958689846) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 47834326425623) (lf 3473693)) (node (node (lf 84122774184073) (lf 126458199326806) (lf 84122774184073) (lf 84122774184073)) (lf 828761849185206420) (lf 57731139264581) (lf 3195211)) (node (lf 18144022470681) (lf 1564735) (lf 16040730801) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 105564391079976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6715398561535624495238) (lf 876623) (lf 140203706269886)) (node (node (lf 86321931657349) (lf 136351925076026) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 66526426865689) (lf 3424553)) (node (lf 32437539397651) (lf 9076653869361651925158) (lf 108203214782563847118569510) (lf 3227993)) (node (lf 123705863938193) (lf 96114251522628260181950494) (lf 2023651) (lf 12080701492)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 15235080355) (lf 1441187619047604256) (lf 16712130775)) (node (node (lf 1187857) (lf 14227767340) (lf 1187857) (lf 1187857)) (lf 101716705222823) (lf 5839167571) (lf 3514795)) (node (node (lf 47832446984211) (lf 819267) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 69825364418591) (lf 3359031)) (node (lf 10478164980977407000588) (lf 136901614280857) (lf 15638257833) (lf 3359079))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 1614019) (lf 1693423836756508760)) (node (node (lf 10134659219) (lf 15033860148) (lf 10134659219) (lf 10134659219)) (lf 10994736881380318601250) (lf 12544182333624451366932) (lf 3227927)) (node (node (lf 48929945346069) (lf 16643981391) (lf 48929945346069) (lf 48929945346069)) (lf 1482805) (lf 123709957996704) (lf 3375425)) (node (lf 10805829787) (lf 11585104749883086422042) (lf 69826438291503) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 13892812828) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 14027382981) (lf 69827243663423)) (node (node (lf 29138736029701) (lf 136351656640566) (lf 29138736029701) (lf 29138736029701)) (lf 4228243499) (lf 103367511405016791359471638) (lf 3178785)) (node (node (lf 88520954912905) (lf 15436873830) (lf 88520954912905) (lf 88520954912905)) (lf 65424633159703) (lf 1603336999258325028) (lf 3195219)) (node (lf 35736342732825) (lf 69823350956091) (lf 130857454665904) (lf 3539327))) (node (node (node (lf 9887797112474236461060) (lf 13892911144) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786663461) (lf 1794243) (lf 211114890559552)) (node (node (lf 117108257235077) (lf 13893107776) (lf 117108257235077) (lf 117108257235077)) (lf 35737416622121) (lf 1794139) (lf 3309867)) (node (lf 102815008792731) (lf 9076653868811560468630) (lf 135805726941383) (lf 3195229)) (node (lf 123708011454617) (lf 140200686117047) (lf 1859763) (lf 12483354682))))) (node (node (node (node (node (lf 155653) (lf 1105999) (lf 155653) (lf 155653)) (lf 1335331) (lf 140200551866551) (lf 8121147495)) (node (node (lf 647185) (lf 126455112319016) (lf 647185) (lf 647185)) (lf 26940786647049) (lf 778319) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 126456722931776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11215841098488869093392) (lf 6107586587) (lf 3522861)) (node (lf 837756402579759250) (lf 106115288719529) (lf 9076843046387410583718) (lf 3277151))) (node (node (node (lf 1409359877) (lf 85772107743256) (lf 1409359877) (lf 1409359877)) (lf 55528088969251) (lf 1441222253865205792) (lf 16577781975)) (node (node (lf 9731940489) (lf 16643981356) (lf 9731940489) (lf 9731940489)) (lf 8560118009301034123428) (lf 14698586323) (lf 3227913)) (node (node (lf 87421443301523) (lf 16644595832) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 123710025195679) (lf 3522871)) (node (lf 720662262378037388) (lf 7084382990303170461848) (lf 16712016041) (lf 3211631))) (node (node (node (lf 73735) (lf 136349643374616) (lf 73735) (lf 73735)) (lf 92370051022980) (lf 55531042086981) (lf 136905708339384)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055131661) (lf 117112082825364) (lf 3490073)) (node (node (lf 10330320810210796666888) (lf 15034122324) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387137825643986964) (lf 7181475939) (lf 3178821)) (node (lf 12819095707) (lf 1581243) (lf 17114718383) (lf 3473785))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 1044949476048404616) (lf 115457138711701987074490430)) (node (node (lf 46732801187861) (lf 12482895930) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 1108007568553951382) (lf 3211559)) (node (node (lf 720660063086346376) (lf 17046683748) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437512784544503480342) (lf 57731273252903) (lf 3539285)) (node (lf 123705863954589) (lf 69823350956063) (lf 1007715) (lf 10469212167)))) (node (node (node (node (lf 1106053) (lf 14362001415) (lf 1106053) (lf 1106053)) (lf 6644097059) (lf 140200551833759) (lf 8523800663)) (node (node (lf 1187975) (lf 12214255660) (lf 1187975) (lf 1187975)) (lf 10920940892388331929636) (lf 1827023) (lf 3326211)) (node (node (lf 17044108140563) (lf 1695939) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 14698569883) (lf 3260721)) (node (lf 18143888236565) (lf 136901614297257) (lf 66527500755045) (lf 3228003))) (node (node (node (lf 4630683653) (lf 100065759117336) (lf 4630683653) (lf 4630683653)) (lf 55528357437477) (lf 12953526433) (lf 2039929)) (node (node (lf 11879587985) (lf 105565196386356) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034107016) (lf 14698569875) (lf 3244303)) (node (node (lf 118208171548823) (lf 14228774996) (lf 118208171548823) (lf 118208171548823)) (lf 12148170899) (lf 140202699612375) (lf 3473723)) (node (lf 4228128799) (lf 34638576050203) (lf 8255299691) (lf 3309935))) (node (node (node (lf 1122439) (lf 98966515908636) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 14295801989) (lf 8523833403)) (node (node (lf 46730922074131) (lf 12214460470) (lf 46730922074131) (lf 46730922074131)) (lf 1351106279510458380) (lf 52232775720983) (lf 3277083)) (node (node (lf 10330573015638421454856) (lf 139652204838996) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12148170901) (lf 106993846205060452603936802) (lf 3260743)) (node (lf 14966841503) (lf 1581213) (lf 1958097) (lf 3219847))) (node (node (node (lf 10268844169) (lf 98967321215016) (lf 10268844169) (lf 10268844169)) (lf 100617059360931) (lf 647245) (lf 140204243271902)) (node (node (lf 117108257235091) (lf 15033909306) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 66526426882133) (lf 3326247)) (node (lf 828750302635262088) (lf 100617327796375) (lf 108203214782563847118798918) (lf 3490135)) (node (lf 88521223381137) (lf 69823216705583) (lf 811059) (lf 360455)))) (node (node (node (node (lf 1204359) (lf 819207) (lf 1204359) (lf 1204359)) (lf 12013838499) (lf 70922862583857) (lf 7986667575)) (node (node (lf 1433735) (lf 1597484) (lf 1433735) (lf 1433735)) (lf 97318121824421) (lf 1712273) (lf 3449251)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 1567303803656044572) (lf 3473717)) (node (lf 18143888187405) (lf 136902151184565) (lf 1621361843598295080) (lf 3457381))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 29140078338053) (lf 581699) (lf 1693423836756623464)) (node (node (lf 1812111379) (lf 13893009460) (lf 1812111379) (lf 1812111379)) (lf 32438613270563) (lf 48933972254741) (lf 3490067)) (node (node (lf 6715326495144419672198) (lf 819279) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824099) (lf 123710025113761) (lf 3244351)) (node (lf 6375596055) (lf 11585104751532957909034) (lf 1957999) (lf 3391859))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 12027736546106338197510) (lf 70927023824959)) (node (node (lf 15944596496389) (lf 15033876534) (lf 15944596496389) (lf 15944596496389)) (lf 3288719399) (lf 52232641372183) (lf 3490077)) (node (node (lf 101715094462613) (lf 136353804124246) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 1603338648727339076) (lf 3244363)) (node (lf 35736342749213) (lf 35738356244535) (lf 1908945) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 8486285992611741450374) (lf 745539) (lf 70927023808577)) (node (node (lf 99516339658901) (lf 139650460008506) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 1549287205854937112) (lf 3457321)) (node (lf 50031738724379) (lf 9076653869361651925142) (lf 108203214782563297027211302) (lf 3359067)) (node (lf 123708011454621) (lf 106115691405495) (lf 2023635) (lf 12214255623)))) (node (node (node (node (lf 1597603) (lf 16643981319) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 1441222253865320496) (lf 16712130743)) (node (node (lf 1140957193) (lf 14362001452) (lf 1140957193) (lf 1140957193)) (lf 97318121824393) (lf 6107603027) (lf 3547567)) (node (node (lf 47832447049751) (lf 1597540) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 12913148743045081579550) (lf 3408183)) (node (lf 10478164982626875768844) (lf 106115288604825) (lf 16712016103) (lf 3408231))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 88255274378863047984037892) (lf 1630403) (lf 136905775456441)) (node (node (lf 10403094675) (lf 12080414772) (lf 10403094675) (lf 10403094675)) (lf 102816082649251) (lf 12544200348022960848916) (lf 3277079)) (node (node (lf 48930482233367) (lf 16644694136) (lf 48930482233367) (lf 48930482233367)) (lf 1387137825643986964) (lf 123709957996704) (lf 3408193)) (node (lf 10805829783) (lf 94905178124557991190806554) (lf 13503516619794991923246) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 116558702215196) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 14027382921) (lf 115457138711704186634747998)) (node (node (lf 46730922074117) (lf 139650191573046) (lf 46730922074117) (lf 46730922074117)) (lf 7449468971) (lf 103367511432038939215052822) (lf 3277089)) (node (node (lf 101715631349909) (lf 16644833400) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579116744491030) (lf 1603338648727093284) (lf 3391829)) (node (lf 35736342732817) (lf 35738356211759) (lf 1007735) (lf 3178881))) (node (node (node (lf 9664831620) (lf 116559507521576) (lf 9664831620) (lf 9664831620)) (lf 22542605918217) (lf 14631420098) (lf 3162371)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 6376104027) (lf 3375405)) (node (lf 120407194837147) (lf 106115288719541) (lf 131407143297191) (lf 3244381)) (node (lf 123708011454609) (lf 140200686117039) (lf 1728691) (lf 12885426183))))) (node (node (node (node (node (lf 286725) (lf 1695879) (lf 286725) (lf 286725)) (lf 2617548835) (lf 140200551866543) (lf 8121147479)) (node (node (lf 647199) (lf 136350717116456) (lf 647199) (lf 647199)) (lf 57727112224777) (lf 909391) (lf 3252619)) (node (node (lf 7822122132367603810436) (lf 136352327729216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783081) (lf 104576584825608357357961242) (lf 3359023)) (node (lf 981871590655615122) (lf 106115288719513) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 55528894275619) (lf 12953575609) (lf 16577781943)) (node (node (lf 10805715081) (lf 17046683692) (lf 10805715081) (lf 10805715081)) (lf 8560081976655523119240) (lf 14295916691) (lf 3178765)) (node (node (lf 100615582834835) (lf 17046683715) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 140202833862871) (lf 3359035)) (node (lf 1302559) (lf 9150449853405433594008) (lf 1908905) (lf 3244399))) (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (lf 98967120789636) (lf 46734412128261) (lf 16712007864)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (lf 26941055082509) (lf 14295793812) (lf 3522841)) (node (node (lf 84628054144109948558278664) (lf 14227898452) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 169328347742228) (lf 6778806307) (lf 3227973)) (node (lf 14966579355) (lf 1532085) (lf 140203773452463) (lf 3506553))) (node (node (node (lf 10268778629) (lf 136349911810076) (lf 10268778629) (lf 10268778629)) (lf 100617059377319) (lf 127556637982856) (lf 115457101795695841518534718)) (node (node (lf 46732801122309) (lf 13893058618) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 1108003719927611542) (lf 3227943)) (node (node (lf 828750302635278484) (lf 136354877866086) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015777091735) (lf 61029808365607) (lf 3359063)) (node (lf 106113677910169) (lf 34638576148527) (lf 1007699) (lf 10470088732)))) (node (node (node (node (lf 1204357) (lf 14362402902) (lf 1204357) (lf 1204357)) (lf 6644129827) (lf 7084410014100092207262) (lf 8523800631)) (node (node (lf 1302673) (lf 12482723884) (lf 1302673) (lf 1302673)) (lf 10920940888539839889416) (lf 1958095) (lf 3350935)) (node (node (lf 30238247673875) (lf 14227767363) (lf 30238247673875) (lf 30238247673875)) (lf 12953460905) (lf 122060489244826) (lf 3375413)) (node (lf 18143888236557) (lf 136901614297241) (lf 57731273498665) (lf 3375461))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 12953460897) (lf 66528440295513)) (node (node (lf 14027071633) (lf 12080144436) (lf 14027071633) (lf 14027071633)) (lf 1400875) (lf 8043744303020015894674) (lf 3260687)) (node (node (lf 118209782161559) (lf 14362001487) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 140202699579551) (lf 3506491)) (node (lf 6375612447) (lf 67624193450027) (lf 7449960491) (lf 3342703))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 116561454579844) (lf 8255266875)) (node (node (lf 29139004465171) (lf 13893025846) (lf 29139004465171) (lf 29139004465171)) (lf 1351106279510409228) (lf 48934106488855) (lf 3391773)) (node (node (lf 10330573015638421438472) (lf 15034138710) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12416622741) (lf 15504007331) (lf 3342663)) (node (lf 8191210140627843104918) (lf 1482909) (lf 16040927441) (lf 3416479))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 127005875298467) (lf 630851) (lf 140204243271870)) (node (node (lf 117108525670547) (lf 12483067962) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 48934106603545) (lf 3375401)) (node (lf 1269787) (lf 105015642742935) (lf 108203214782563847118798886) (lf 3539287)) (node (lf 106113677893785) (lf 69823216705567) (lf 679987) (lf 1105964)))) (node (node (node (node (lf 1335431) (lf 1106020) (lf 1335431) (lf 1335431)) (lf 15235063971) (lf 70922862583841) (lf 17114800375)) (node (node (lf 1433759) (lf 647212) (lf 1433759) (lf 1433759)) (lf 92919941079177) (lf 15101206673) (lf 3457285)) (node (node (lf 47832447000599) (lf 1835075) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 1826911) (lf 3506485)) (node (lf 51129505521677) (lf 101716973658265) (lf 16712016103) (lf 3506533))) (node (node (node (lf 13221568645) (lf 10201194520) (lf 13221568645) (lf 13221568645)) (lf 55528894341157) (lf 680003) (lf 1693423836756623448)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 58827831877675) (lf 12544200349672429731908) (lf 3162391)) (node (node (lf 7895918115861830975622) (lf 1695844) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824083) (lf 15101313232) (lf 3277119)) (node (lf 6375858207) (lf 11585104751532957909018) (lf 69826438324327) (lf 3424627))) (node (node (node (lf 13745036271621) (lf 13087506460) (lf 13745036271621) (lf 13745036271621)) (lf 56628540137507) (lf 15503909063) (lf 70927023726655)) (node (node (lf 29139004497941) (lf 12214632502) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 103367511432038939215151174) (lf 3522845)) (node (node (lf 88520954929289) (lf 139652339056726) (lf 88520954929289) (lf 88520954929289)) (lf 30239992635415) (lf 1603338648727339044) (lf 3260747)) (node (lf 35736342749209) (lf 35738356244527) (lf 1908913) (lf 3441023))) (node (node (node (lf 24740957888517) (lf 13087604776) (lf 24740957888517) (lf 24740957888517)) (lf 8486322024707295297670) (lf 876635) (lf 211114890608760)) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 1549304248486510616) (lf 3522857)) (node (lf 10404368998033204142098) (lf 9076626847213796245654) (lf 128108608413863) (lf 3490139)) (node (lf 106113677861009) (lf 106115691372719) (lf 2023603) (lf 12214919222)))) (node (node (node (node (lf 873787397950718084) (lf 16644104312) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 1441222253865320480) (lf 17114783975)) (node (node (lf 2214731785) (lf 1835052) (lf 2214731785) (lf 2214731785)) (lf 128105521160359) (lf 5704933395) (lf 3383707)) (node (node (lf 84022336846697872777953286) (lf 15435874371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 12913288357382577569822) (lf 3424567)) (node (lf 10805813403) (lf 136902151184553) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 13221666949) (lf 15033630744) (lf 13221666949) (lf 13221666949)) (lf 99517145063587) (lf 1728707) (lf 16712122600)) (node (node (lf 12013707411) (lf 126455917625396) (lf 12013707411) (lf 12013707411)) (lf 11678343330) (lf 14295908548) (lf 3375385)) (node (node (lf 48929945346057) (lf 17046683727) (lf 48929945346057) (lf 48929945346057)) (lf 169328347856932) (lf 15101198496) (lf 3440961)) (node (lf 12819112095) (lf 12819325083) (lf 13503584176538449985582) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 117658213859356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88859811120685952352403462) (lf 15638077637) (lf 115457138711704186634747966)) (node (node (lf 46732801155093) (lf 105565599039546) (lf 46732801155093) (lf 46732801155093)) (lf 7449468967) (lf 103367511432038389123694614) (lf 3359011)) (node (node (lf 101715094446217) (lf 17047486590) (lf 101715094446217) (lf 101715094446217)) (lf 11437512784544503578662) (lf 1892455) (lf 3424597)) (node (lf 35736342700049) (lf 35738356211743) (lf 974947) (lf 3244417))) (node (node (node (lf 10470137988) (lf 117659019165736) (lf 10470137988) (lf 10470137988)) (lf 26940786663433) (lf 6241755205) (lf 3187075)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (lf 26941055115281) (lf 6241869851) (lf 3391789)) (node (lf 120409073885339) (lf 101717107974313) (lf 9076870068535266394310) (lf 3277149)) (node (lf 7084274890716363292816) (lf 140200686117023) (lf 135255098540210) (lf 12886007872))))) (node (node (node (node (node (lf 548869) (lf 14227767303) (lf 548869) (lf 548869)) (lf 2885984291) (lf 140200551866527) (lf 8121147447)) (node (node (lf 647215) (lf 139649252048936) (lf 647215) (lf 647215)) (lf 57727649128457) (lf 1712335) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 139650862661696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702697) (lf 14967070931) (lf 3178801)) (node (lf 981886983952621714) (lf 136902151184567) (lf 9076870067985174806694) (lf 3342687))) (node (node (node (lf 4630585349) (lf 10200907800) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 12953575601) (lf 16577650871)) (node (node (lf 11879456905) (lf 100067638165556) (lf 11879456905) (lf 11879456905)) (lf 8560118005452542083208) (lf 14698602707) (lf 3162383)) (node (node (lf 118207768879251) (lf 17047249022) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 123710025162911) (lf 3391803)) (node (lf 2214846491) (lf 9150449853405299277976) (lf 16712016041) (lf 3260783))) (node (node (node (lf 319495) (lf 92369446043676) (lf 319495) (lf 319495)) (lf 98967322140804) (lf 55531042021381) (lf 8523833451)) (node (node (lf 15944596496403) (lf 12214362166) (lf 15944596496403) (lf 15944596496403)) (lf 11068262641749675245580) (lf 1761367) (lf 3195163)) (node (node (lf 10330573015638421454868) (lf 126458065109076) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12416622771) (lf 7181492323) (lf 3342661)) (node (lf 12819095703) (lf 1532061) (lf 1144045712428351662) (lf 3539321))) (node (node (node (lf 11342520453) (lf 139648446742556) (lf 11342520453) (lf 11342520453)) (lf 127005338443943) (lf 127557309087880) (lf 140204310388927)) (node (node (lf 86321931657363) (lf 116560715481146) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 1108007568553853078) (lf 3260711)) (node (node (lf 828746454143238280) (lf 139653412798566) (lf 828746454143238280) (lf 828746454143238280)) (lf 135802505339063) (lf 56631493189671) (lf 3408215)) (node (lf 123705863954585) (lf 34638576148511) (lf 1007667) (lf 11274616839)))) (node (node (node (node (lf 1335429) (lf 1835015) (lf 1335429) (lf 1335429)) (lf 87650737709102135901454371) (lf 9371810785588751483038) (lf 7986798679)) (node (node (lf 1433745) (lf 12885426220) (lf 1433745) (lf 1433745)) (lf 10920940892388331929608) (lf 1843409) (lf 3416479)) (node (node (lf 47830433718291) (lf 14228676692) (lf 47830433718291) (lf 47830433718291)) (lf 11879653521) (lf 51133398294557) (lf 3391797)) (node (lf 51129505521691) (lf 106115288703145) (lf 66527500754985) (lf 3391845))) (node (node (node (lf 78582687194285503361908741) (lf 105563317338136) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894308389) (lf 869299194036617376) (lf 70926621024345)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 1744981) (lf 3293455)) (node (node (lf 118209782145171) (lf 1835087) (lf 118209782145171) (lf 118209782145171)) (lf 12282388643) (lf 9371954918371161129118) (lf 3522875)) (node (lf 2080595991) (lf 67623924883483) (lf 7181459499) (lf 3482023))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (lf 30239724216359) (lf 1630279) (lf 8255135803)) (node (node (lf 46731190509587) (lf 116560447045686) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 52232641470487) (lf 3440925)) (node (node (lf 88520954929301) (lf 14362116182) (lf 88520954929301) (lf 88520954929301)) (lf 12148056213) (lf 126459072495778) (lf 3162443)) (node (lf 1318945) (lf 105565599989916) (lf 16040927409) (lf 3359103))) (node (node (node (lf 11342651529) (lf 102265856147496) (lf 11342651529) (lf 11342651529)) (lf 127005875364007) (lf 745551) (lf 140204243140798)) (node (node (lf 117110136283283) (lf 126456320278586) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 66526426882073) (lf 3408169)) (node (lf 32437673631771) (lf 7010591510958326464662) (lf 108203214755541699262988326) (lf 3178841)) (node (lf 123705863938201) (lf 69823216672815) (lf 13651140118577370775602) (lf 12080021511)))) (node (node (node (node (lf 1335443) (lf 15435874311) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 70922862469153) (lf 16712130791)) (node (node (lf 927837191354318982) (lf 1695788) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104447402149) (lf 1728595) (lf 3482023)) (node (node (lf 30238650327059) (lf 1835203) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 69825364451415) (lf 3522869)) (node (lf 10477894764999764770828) (lf 136901614280873) (lf 1908967) (lf 3539301))) (node (node (node (lf 11074117765) (lf 13892780056) (lf 11074117765) (lf 11074117765)) (lf 55528357404677) (lf 811075) (lf 1693419988264484952)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10994736874783114616866) (lf 12544200349672429731860) (lf 3211543)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 15101313184) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 11585104751532957843482) (lf 69826438324271) (lf 3539315))) (node (node (node (lf 22541129293829) (lf 10469629980) (lf 22541129293829) (lf 22541129293829)) (lf 56628540203047) (lf 8486466157489704943750) (lf 70927023595583)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 103367511432038939215151126) (lf 3490079)) (node (node (lf 101715631349911) (lf 1835108) (lf 101715631349911) (lf 101715631349911)) (lf 34638307581975) (lf 13134550210374361710628) (lf 3342667)) (node (lf 18143888220177) (lf 35738356244511) (lf 1712305) (lf 3506559))) (node (node (node (lf 42334217805837) (lf 11274936360) (lf 42334217805837) (lf 42334217805837)) (lf 1384489) (lf 12175328519692063703106) (lf 211114890608704)) (node (node (lf 99516071190661) (lf 12885549120) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622125) (lf 1549304248486494232) (lf 3195179)) (node (lf 10404369013426501148690) (lf 9076653869361651826838) (lf 131407143526567) (lf 3178845)) (node (lf 123705863905425) (lf 106115691372703) (lf 1859795) (lf 12482723847)))) (node (node (node (node (lf 1089541) (lf 17046683655) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 11806492703664705503264) (lf 17114783959)) (node (node (lf 3288473609) (lf 819244) (lf 3288473609) (lf 3288473609)) (lf 97318121808009) (lf 102157552558725185994768402) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 15436636262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 123710025195735) (lf 3473719)) (node (lf 10537361557) (lf 136902151184537) (lf 15638257833) (lf 3178857))) (node (node (node (lf 13221798021) (lf 10201366552) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 1859779) (lf 136905708339384)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (lf 12483674283) (lf 14295908500) (lf 3408153)) (node (node (lf 18143619751945) (lf 17047347326) (lf 18143619751945) (lf 18143619751945)) (lf 169328347856916) (lf 1859683) (lf 3522881)) (node (lf 14966595743) (lf 855786745484361882) (lf 17114718439) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 15033663516) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 96218610196643) (lf 127557309087940) (lf 115457138711704186634616894)) (node (node (lf 29139004465157) (lf 12482797626) (lf 29139004465157) (lf 29139004465157)) (lf 91277957943850287122169894) (lf 1108007568553951430) (lf 3424547)) (node (node (lf 101715631349897) (lf 15435874404) (lf 101715631349897) (lf 101715631349897)) (lf 11437512784544503578646) (lf 57731273482279) (lf 3473749)) (node (lf 10625473221738958618640) (lf 69823350956087) (lf 974931) (lf 10200743943))) (node (node (node (lf 253969) (lf 15033761832) (lf 253969) (lf 253969)) (lf 57727649128487) (lf 5167947789) (lf 3195139)) (node (node (lf 117110136348821) (lf 15033958464) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605713) (lf 6376087635) (lf 3440941)) (node (lf 102815008776339) (lf 101717107974297) (lf 9076870068535266394278) (lf 3342685)) (node (lf 8264866511433774596240) (lf 105015911309487) (lf 2023543) (lf 1105987))))))
set_option maxRecDepth 524288 in
private def p1862802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x845038357000a0e3c1aa8a2510d113ce25184be86ab015c02a882500fe020450383550212027c01280230042014c2798868945307e40b14a2189d626e624c84b889e726e4435835986b213ca1c7c00500fe020402a8057140e0d541ab82490212027c04e8099004a008c0108053071e28844138023004a027404f807f0102015402b8a0706ae0d5450e82490212014c5148a2c9387149430f84e28e7f1cfc4e186329443014c0108023004a026402a8057013a027c084824900fe0204503835706aa00141c7882700a6008401180250132015402b809d0212092403f8081140e027c1ab8355000a0e3c510839b111d28d6247844d08d128862d282a9111e0c143f68897144128ce35b8a318f961b1a1c7c9b9071e289620c82c70e761bf63e686fc93730cec16384c9800e1c421c7c4c9071e20ba264c4c911c226e42d288e105520c3447a88f90ffa25bc18380e9012e28940b040078f821bfa002c057000e00144344a2f889a1192002c00700aa00144134a29872a2222511ca270681284e186888e800b020402b80071426001403f8055140e0d54124810901320094011802700a628a41a08a230ab201fc040805500ae281c1ab809f013a1e3c347873b083128b644488930fda16941538a2b92de03a40b34a298102015c0028025004e289e38986970f261562002c005000215042a1825b056e1bdc3714a2583ce23fa511c8e1111e222444987ed144625bc074816103f22272511c8970fda0a841828a21812e07940b44a1f8f7a18da50ec4190676286e4b9873a943303ac0b346f78f961bda509c007113d283625c8a0b93061ef24dcc5a5054d25ae4dc86cc91c30e541cd88aa8d0b1a14455400780fe020402a8057140e0d5c04f809d004a008400384190e761a3c2c947db942e08f407487b1921e00723cfc48f08cd1dbe1d08395117d1d6645d891b12d5001e03f808100aa015c5038355013e009401180211416001a35ac3a1073624122b3c8091256025a1d7c48f0a79001e02b800101020014084824900fe0154503835706aa000c003811f0ace014c01080270046009404e809f075e13f450686810dc6096c35a874b8a821bee16685590dfe1f043c846e791c21fe400e46b5907e19e4455886b0d0b22e41cd82b88cf30d6433b44f389e605a233bc67702d10ebe0cd86cf0d261d7427b83ae8cef24040fc89568acf027c04e805700aa0094011802100a6164c347873b0832282c2b345938dfa0b322b3c2cd0e021a5c368819b0a220ebe1d7882f104a0e3e414838f0ac3169424f43af875e21ac264c5a509910ebe1ac8a17128623ec15cc1f902d1001e03f808100aa015c5038355013e00940118021000a000c00086b50d6e1ae435d867d0d021a1434386c70dee1d643c087a50dce1d2c12d8a0b057205dc50683af056a027c04e802500460084003819b0abf1b4434b8701059913de24c84ba89e721c40fc887e899322ac435839b093f0c34154435987220e5443840078fb61dbc03f808100aa015c503835506b20d5c04f809d01060094013802100a6001c0018511059a1bec37e86ff0d3a1a3c34987650f321ec43e7873b0f7a1e4420c856709e617a424f8559099e132427b86650cbe158433c44f789ee16f42b544f78fb613dc33b863489ef1e7c2c944f3821213dc27985ef0a82157c31b883f1426251450a8a1781f6059a50ac399072a2212509c8ab116e22fc1cf89fe9423255c4b1894f141f149430f866a8acb0c342ec44f7941e13dc26585ef0aca157c31986650ced283e26a851d0bde15942af865d0cf318dc33c456780fe020402a8057140e0d541ac8083000e00042b3845109a217ba15cc47502e60ae2506c7510d8e020c03f8007000605dc15a847694170cec504c7110d261bfc1664a07800a000c000811d04b21aec3d486e6940b0e0430d864094070f4c4d44a0193461bb24ffc6190c8127f61f4865e93f70d7c4fcc14713ef1c643e886bc93eb022423b86a90f961d424f9c37106ea071c09a49f18c2e27be2ca863c93db10744d2835e93d7185431f49a7934e106a4f4c4a109c91c8e34d872293cf1f443e747bf8f821efa4f2c32b065200724f1c5150cb52786198801c8e3b1f0438e49df8d361c5a4eec4a109bd276e2e5853893b31c3c4ebc7cd0d7d27564dd871493a703ac25284be93a307dc04b49cf8f6217ba358c30d03ca10ba34fc08900be1a9c3e4869e8d1b022434686b0939b089c19e49cb846a0cf24e4c1e9138f07ec04b49c58e2e18dc4e1c69b0f8d270622084b8937f0c3c03482a8937b08bc19e49bb8d321d824d8c5a3136126e63e6873a936f0e3432049b5892a14e24d9c9a30f7526c61cb863e935f18442a0822b04a615542b689ad8f1a26ae3e887989353184417d82530832269e1ae89a58e72268e3e887189343003400b8242933f08542a7499d8b4618fa4cdc41d13331efc4cbc7c10e79265600480890cfe1f2c354499380121a0e342868293231c4c4c7c7af0f25263625384e893170c5419f49898832261e34d873e930b0fe420183ce93071f343ad4981811a023c206497f888625f600484770d061ee43a9497b8d261c424bcc495061e17624bbc7cd0f7925d63de89738f9a1c3a383c08906061a9c3e4870692e307c40f1809692df08f411f801c92db166413482a892d703a407b823d0039) (ReplayFast.packedGroup 6 0x22e40f385a50b2505e604c8053003e05e408483950ec205a40b380e9039a079c4ad41cd903a248c4b7801d072a24ec0cfca5b012d05e600f80530046009404c809d013e29d40c486b502120d5445f8a870712236418a833b0e1e1a3c39d841906aa2a1c1c488d9103a24ec1e883d307be23c44b4819f012e05e40f081cd0a52256a0cfc355150e0e2446c83d311e20f44491881d14e2039c00e83330576067c1df4a8988060dca35ac1090d692a1e1aa808112b529d6000809d004a008c0108355117e219452ec1970d9e1a4c388834492d709941ff836e86ab0e84527400592d6065a000c057000a00044238355079a21aa51ac0f502c50d5602b800106a91dbe2d0863c8003001402a80010ede27961e688228edf00041e6876e906f18144a6476f803e014c084800500020e5450b885510be169451a4007859a001c3ae47618b4e2972000c00100aa1dbc4148761105e00141e588228ec3015441b8833013e0274012802314da19cc41e8845091e1b1e29a852108f51a0642882b910bd140e0f788fe80031dbc0008005109601fe00188b88003279438a86990ec2000438886930dfe00140848053150e01fc07a816303de24c448b8a7480ff250c001c48f03de14f2000c00500aa01fc011802700060004510811f0d6e1a0436381750a0613f425d4a87813e00940108a85859a2122540c09703ce217a4bbc9770fca217c0f385938b26025a3b7c00502120154029876f15010ff61fd83fd012d2a0e154821105552a0635a882f108629fe2d3839d0c8929f61f983728d6b1ad453e8865120a07b40b44a7d8d6a293a537c265012d1e4e4ea84b88edf01543b788430b4e0154029863d106e1f844198a5708ce123c41e476f804a009c3b785890b3e169c4b28961117e15042ab87930d2e1c4c4f2c02500460d123b7c0050212027c04e8099004a008c029801f13ca0e841c4876f10ca236418a83410e1e1a3c39d8a6e94e3058c0f7895a94df10641e983c711e12796322886512762074491879982ce05a407381e1003a025c12f8359860e0aa2040c1ef02d10016084805700aa014c040882514e20d64537858900ae02040028109004a009c53e85971102220c301854114961e343c7869d0d1e1e643de856f089e279431986370ce61334443887d0942187c27249e5889e015c43a8053003e21fc24789e494fb16844424a7b92ea18ca53cc55714ef1e4c34b8713068929be02b80550102209443c887500a6007c538887f091e11a453780fb14eb12fc539c4a308f529c6040805706aa21aa537c87508990d561aa88688d9b1f343664a6d884629ae50d8344823b185431e408180aa04740408099107a10440c4848f14c929a634986ff14cf0b344134a658a6a14f40df81fc94c71884205837294c309a41534a5d872e19122c9c307058d04760138023004a0274040811d0b260d541a287130d2e1e4c04f870f0d1e1cec211867308320f4452e88a51496228452fc61d146716fc336411d8b26027402a807f004a008c01380210006000452f85890b3e169c4b289610a82155c3c887930d261a5c367871303360d0c27e8315062e05dc519811c94bf164c52f83a106aa228a4b5c96b0845297e2c983550c8a228a52ec355113d296e12f83070541164e2d2859294b31e4c3198a418d2e1f0a516c4870912279622684608b270424029801f0b26200402887f1072a27924ccc3d308311d6622a862309c91d2e4cc84228b271d2c040809f013a026401280210eb20e5444488b31172123c2c98a2d012d164e18385930d1e1cec21186730bb2170c4604a2d83ce14f23acc10900a605a400f8053004e009404c8109000a1d2c3ac8a41058e22cc51688b89483285c520816902ce03a4523896f003a0a9c12f8a5903ce025a52cc01d145e0984131844f11a62564303858b0a82292c4d6856e94ab0f4c4754759821202640298759117528ae39f84228eb3295449a895702d2059c0f38759012e0b8c153474b8b4a0424029801f14561d2a52bc6170c32115a515c76f100201443f889e5942e28ba3a5c05302121dbc3a58645124628ac45f474b803e014c01080270ede027c01282a714ae19144518923117e27941a880e9003a098c3a5896494af19144b04a558552013c155816701d2291c4b7408180aa020452a8355104d295641783c91051294e130832f06e929464ef8340949f169c3224a4d862a0d02525c5410b16155a524c01d148f10e421d8464948b0d04521c9910aad29064858487091211342314a3f8f261ebc3af4a0984ca28241fa8a3d8bea0dda51dc261065e0dba51cc2e5146f06f404b4a2d83ce2896183809694130fd41b74a07860a09941544977890e122423346d58d361b5224fc7af0e01020608480530102127c447468592ee1e3a33bc305012d127e1cd82b9113902060028109013e0094013802100a6007c04083550d090eae3e6878e86ab027c0128023004228241a242c785560aa410882448103169404083c911e90206040839506aa0b1c027849f0ff90b1e1ca8a2b058d0e3e1e488fe858f27941ca82a705560d44074801d04c2098c18688c51206181c2a0858b0aae1e343c8869d0d260f1438c86ff11ba0b1c18e83ab06b90d561aa83950c8a20721aac39514560e54155830d0c8a2412040c3950ced001604f809d00ae0154040807f004a)) (q (ReplayFast.packedGroup 6 0xcfc4ec814295bf0af41df4add8a8216345408ab70aa9290630b861b14812b6e0a689d9067d2b6618b833e946f0dd41b982ef146d266e4cd863495af0bec3a54ad581ba0532569c3d3063a10644d286c495a3179425b4acf822204344ca4acd845e2932565c5ed096d2b26124828e958f09844f946c5822a184c1af46c18f821b0234dc69b0d891aa63548088958b27640a64ac3873e19020e2ca730c6d061e0e2818695831cf438e8a9294832b0446d46f394821bca34bc6970de52b064b38a03863a280a38cc9b30c6d1a7638c858b0d3a1eec31b4abf85c20afa51fc26906e11d2e3a5863894170bcc2ec49978c0a126431b8a0b096d1bc63e086f08f1f265c378468f8f1e1a3c3de86370bba177c2ab8a3f09712af609783749577181c46d47538ea611da55cc1d908391e3e3ad878f1561275e4eb875a956f0eac3774ab5825a1392559c24905152ac62ab85e909712abe0968372955b0f441b84aab8c06259a554c12d07120dca553c0dd09712a9652186d295232a4431a4aa382aa0a82550c6030c0e259c46d8a9f825a1d623aac26106e11a1e23b86870ea92a7612783e506b92a6e0a387c50d871e243614a9986ea0dc408483d1028e10644cb86c0952f0c5c4e649d183ce274254ac12d06e92a4e308825306b916762c485530ab6150411a822f114216744344a9192ea0cfa545c045008e0d82543c6250c4e251c275895095031634129828a94e725d419e476581ba0d12123c7d10ec90906120800f048d296e0fa830b073610ba39ac08907e21ab43d48734938f06fc0558096921f128c26148598a4a19aa363c6010ce618d2316c90f0c5a217c42c8855091e296c31a89c714e6214433986c710cd29ce42c87e5061207a429e49c78b12176454088590fca17042df88670ce621443e7c5350a7a06fc4e3462d90be216442a8a810c5a217422a862308f61ad628f84a709bd18b6275885b09de208c540862f0c5a217c2c4885910aa1f9424788610b22211c0378469089629cc35a854d150d1ad63f2885510b213ac42d885f091e13bc411806f08d2112c539847b15162a3443387cf109a18941c486b50afe0aa41ba85c1061e2a3e0948096951b18744bbc5bf12df148433547cf90be13bc411848f10b213ac42d885514e625bc428886112ee0f7c54687d10f9d25de42f848f00de11a4225864b0a7a213c0fb83c5097e056c4bb4a8d8e1a12fc06280fb1096293411a88488f9f1c643e7865f09960d7c18a84bf01f6212a545c8550fca098c543c01d01d612fa542c4a309792a06431858b10c129d619f87cf0fa21c32534c0f90981299e032844b08c9296e2c485ff0c02180c302860710ce218c42e884d0b7e11542c2826910c216444234a2d8b7e09a42bf490f90be243c302885d0c06218c30088670bfe285e29289e58b7e19aa487c85910aa18cc31b890b10ce19cc428885f0f22278441184ef121d2786247896f83f214f2487c85d0a3e11ea485c85f0eba1e4624785348ebb217c290874f90b2215423d430986220c2404b47118926025a380c495012d19f633e874f08ed1b4e18b833c8da315042aa46cf8f9619fa34cc59f08ad070e0e181828d2711543ac85f70b051a062d485528cc7126426b46618cc6176c33046798c960eca2c9c5e10bce197a2afc9910679140e45f822f12c1097e2e183070bb1015e17882e7055101563e0875c800b18341f4835e8003015c0028055104a097c02b80050002211a274c3c510dd000602b80050002027c04e802500460084434855f032d097e001887e83c3168432241798c4e0dca040c45509d101fe3a88476800b027c04e8055000a00840118025000201fc4148081032e2792040c055000a0084012809f0da21a5c3808a6680ff0d145348710803f1a6436940058002042404e80570132009401180270042014c00f817900fe0e54002808101e605840f6850281030e542c9838f072a285c15c868103c205a40b38081032e079c07486cf012e25bc00e869304be1e4433c82a71496167c481400580fe0f3400247db8846073439d85df0d1e1d6c25c419f8c420dca002c053021201fc1ca8a1702f2000404e80250046009c010801f000a200402887e5032e205451786cf0b3e1a4c40c87911495001600f8053021201fc1ca8a170102059c07481690132001448787db003a250c0f3819e800b007c029810900fe0e5450b808102f2000404f809d0132008c0138021000902064858a2c800b0e540b380e902d2001442a896f003a020454041cd8e9618d2002c39502ce03a40b481970d9e1a4c3ae8a21000a19cc0f0896f003a020404b81e7037e06f44a689e112b902061ca8a5a80ff073403f8080880f0c5c1a14405880a101c04b40818212014c040839b000623fa040c08102d207b447f4a718a4a278630f866e8f330fa448346b5865e278203fc1cd003e014c01180250132027404f81090d6a01fa387c5250a6d1bfe25084be8d6b1ad41c483450e1e1a3c39d84190dfe0f4c1e3879894bb07bc0b14799800623aa37fc00311a51ad60408917102224c42d287988b271ff415dc2b91021073600f80530042008c0128099013a027c0848001039907862d28a46839b07341c481e11096213452687110d261bfc54241e194ba065c36886970e020b3444441cd839a16944bb8168839b29743f881691166) (ReplayFast.packedGroup 6 0x8ac540413d85f60764211873d0de21b0439d83ab0e72279c4d184ed07a6280c09e895312b614dc13dc5150a4a25a4306864b0cbd04f6276891b063a035c09e835f06b6050c2ee828104f618f42cd855512bd04f648d813d0c7a16242cd82910456257a158c0d703b20bec211873d0d82051c08a814d00b6016437882b107a60f6c1ab88df11c623a45508619043e18f42c4828a8563035c0ec82fb08461cf43608147022a053402d805900861cec4c186fd0d4e23a430c82b1063e247a158c11511d2186447188df021a0bec06b8aa1132619ec3a1891f0bda12dc25c85110a1e11243a9822b05620b2248fc1d9135227bc47746a783b2035c17d84230e7a1b040a6805b00b2051c39c872513460c7450188af123e092c10f82b306ba1774353491f822a246c31e859b126e2474550491b8c2e18644a84917904e20b417d8913863a0f4c20d87391213268c54988f593e22102464c60d06b922be18e824f055e0d742ed83b29127255c2c8887e90eb2454497880f1329215625185210a19048e0758125024605844b58069012d20ce3d484ef0f0920264a684ef1079201618a87b7067e20064b9871a8fcb0cb420183be8fa30cd419984788f9b01ac24980ae8f970c6418d89928f931804555826d0ee11f062a187508f7315143a84123866a1294091817f01851ede18a835e8f6b0c541ae45818b0217c42c247b380321e22261c43909851ec63098b32803b204400e47a98fc21ea23d3c81d0f4d1e863fa87a08f3b1ff43ce478b8fe21e2a3c4c8090f611e1640687888ef320643c247758fca1de23b9c8150ee91dc641087728ed71fa43b846998fda1daa244c4890d3111ee402847a8e6f200c39b443b80a210ea3d7c48914ad115e244845688a71204229445189021142229c43308a51146219845088f7200423d401b803611ea008c01108f5006600c847a803b245c00e47a9906600723d3c92300391e86464801c8f3b23d400e478b915e00723c4c91300391e1648f801c8ef3215400e4775923600723b9c92700391dc643a801c8ed7224c00e47379212007223cc479003910ee21d801c887b10f400e44398872007221fc43f00391a2e39b868a8dd71cdc37540898f0a0222004c78500111d263d487a68a971ee42a547418f721dc2372c7b90dc91ae63dc86b88e4f1ee43a4407f8f9601fa33fc7cb0cfd1c163e587788d2b1f2434a46f58e821bd2381c7410e051ace3e086b28d4f1f04353402f8f8200ba357c7cd0d5d16c63e685b08dbf1f3439346ab8f121aaa0dbc789036d02de3c480b68dbb1e243b546898f5e1a2236bc7af0f3914163e8850485bf1f4416f420f8fa2083a2f7c7b70bdd1ace3da85ee8d5f1ecc2f745b18f4216c22a5c78b0a9514163b985048d571dd428242df8e0a0b7a107c6dd041d1a9e36f820e836f1b5c0db40b78d6602da044c6af01111a5635380888d231aac044402f8d2200ba344c695005d002634480088d171a2c0044a6f871229ba520c61514812a860228ace88ef121423b499789d6265a523c601154128be5238a2e935f16344d7469f80861a7a599c4ed16651d6e205875a95ab13c456a46938c461a4a358c39b0d612bc62d28af095ef187457b4b3d8946143259dc58b0da11a6621d869892d70cb44b54005863a0012503c383140d2ce61cf82b884bb011c12e4259808e096212dc04704b5152e21b854a8b7b12142de4449886211222ddc4850b75146e241851a8a3b120c28e405f8086017a02ec04300b9114e024845288a301242284121808a048208fc045023d271e24589c694af10ec52b4071809601c209ac04d026904ce026813284e7013c1394271809e09c213ac04f04e9267e5898942895b10f425645c7887e267a2a7c43f0a9d14c6245853088af10ec22b448d891a171a176c2ed05792cde2a0856c966b0fe4217457d8c4611542be4b338932045426b46ad8d5a0222367c0090d9e1ada598c31b063208b44c9467f8cfe0022397c7410e5d2cbe1da870d0e4b1f443924a39815628e2596c5eb0aa92cae09783729653148433749cf8bd60d023a8c7d1139d1a0e0ba80090d061b2223bc4770b761d443e587a28e17279c3dd46db8e161ea436d4b2789d613c441d4acb8c4e04c41b9475b8c4214a433747178f8e1ef43a087cd0e2e1d6c565833e964b013402788210c420de2591c013009a002c025810702c12c8609684e095eb239457a4b1f80de05aa36cc825045e20fa273c0890d4e1f2436c44e189c217cc2734b1d8c46115427346ad8f521ab2269c4d30add2aee3008aba963713c441e4b19843a0a9258bc22f113d2c5618a8a92962713ac4a64b118c0a181c468444d88721132587c5970b7e1762586c3150c0e164411781c4961726cc31a4b09824e138a583c499096d29be1b98371025229ba582c03b020d2aae3008aaa93c716cc4f14b0387ee0fd404b4b01846a089c4404677861619da57fc4090816025a57ec12d02d12bee12387ba95e72bcc2ac4af98932136257bc2670b8a15fa57ac7f9012d2bce220846895e30c3c577c06d055119ee3e4867b00111d163dc874495db0b4c1ae4aeb80de0aa2351c7b90d452ba630e85bf0af92b9e30e854d0bf928261c18a088a5f139427384a70a5d2b964b3861111b5275619f89d5096d2b8e31a87bd0f9a1d6c0718acb15211d5e3ab847695c3))) (q (q (ReplayFast.packedGroup 6 0x2d6632583e90c1a21ec18e882510d6037419f870d16af279c32f85150a6e21fa5aac3d90cbd1dae008801b00321daa5a9c5a10c7d2d1e372825c821b04345a34b4f85f6228a5a5c3ed0cbd2d1e1d7895a968b182c4a9490982da145428643e78aaa0a2c29f82490afd043608683e711ce233c30d8a05116a0c5c48488fb0c7e162444c82270b2a25144a3833d0a821c4c4c785549213239c45a8317128a24241178a1b067924264958899159e0f441ec894b128619bc29087b380221eca353c3d915710f9e08683e70d4e2d142d089088f2b155c3cb879513be26ec1a085ed154d24265a3863f121102de11387650e26127c38a8b51059a0b2403b8075016d24261d788d282170b341648079056a19f435240b781ba0c5c15982af056a1d4c3ab89930d1a12740b8810b016d18fe30d83870c7d23e647c8908968f22cc4624b458b422d12393cad907b21c9a5a2cb4505f622cc4454b45968a22cc4614b4581ba2b644b9873b08360f6431e8b438c2a186c46d4b17844e2c5a59fc04500860522393ca1b0839114639387cb08a20d042b58b338dae1c4a536c22714d92a861f083e30d211a9e08686a7114e249e2d088b38c3618f2353c6a7140a249a353c3e7140a230c1e6888b109a0bec0ec84230e72279c353478b91661e2a489c84910c6244c43049af84561552491c109029123361b88375038e216605c81348f1f076442f4749919a006c00880190f411b463c7828a8a03091c35e43e7905a20ac30d83e7107e1b64280882f070e168431f45018da61c4c4c785011082166e2c686d08a030c5c59983d107b228cc42243e79056281441443e58d221c9c22942818c22094c2c685410add04f610a85fc821b04f408688dd11e2239c41688df111a0c5406e822706821c3438a871313461b0c4dd849f111a0f2c427828111d50cee0088aa0850309f44748619167d043609e831d021a24144a4884305020f441f4896911460f241e588bf10ca03741138a970e1a1c54389895b13461b0c4dd849f14e209f44a942819086241418e828112d2228c1e488bf152e1c344d186c51526254c4b2861f0b7e21644ad42819086183432588a3079222fc54b870d13461c944f3865f0a02197213dc0111245043609e8281168e09ec1e883e9021a252c44c86150cda16cc2df8945135e251a086c3e907ca0f9c1e88339063a037448d870d0e2a1c4c4d182470d8626ec24f833b0e92089c5a2827d169604345a2427d8c2613b408a8b4306c2052413e82cc821b127c5a889a3063a166c308825306c204341598549041d043634b863d021a162402c828c821b04345a7863c968b0f2c43386150cda21845a285b3135d2d2e30a861912a92d0e2768499022a12dc0ca81468e93229430a866f0a2a1ec444d8a7111390cee1a983a3120e185433685c90c7d09ee18e8b4b0e922d0c4a588990c2a089c19d871b152609ec4a34b43863a246c5a1870c96a30bf403982cc969f174c43a4b4590ce09ec4314b3f8ba618f23a4c31d0c1a192c3a48899044e0cec3e9865f0a2a14dc4a1433b92e60cec1e580d510b51d26325860d063a246c38689a30e4a279c549865f0cba2d14280c60d0f6a093c0028111063a2a4c362864b0cf20ed415a85bb0e9214043c1851a912f225c0088b3e969b00643b94b4b86720c741a988fb07462d2c48386150c7e246c38689a3152616544814b4b8c1a037418e891b100a1c3408a89a311fa2a4c30c8b4112052d1e5a383e916960f245a488c0968f2d1c1e483af11711e2e00d801900221e2a5a3cb471697241c5a4c6150edd2d1e47f831d0c962d1c54989f112052d1e306871d0faa197c28a85369213006c00c80110f390a0641783c9104e0a041e883e9108a185433685b30b7e21044d7883e850320a4413831d139a2424386427b8b2a16fc31f84250cd904f61408949108623c41e9813d01ba2b644b9873b159e228a09ec28111e20f4c18e8843129222fc4518acf0e721cf44d189e70d821b14549895312ca0f3443281d901ae04f40a384550212256c13d84e085030a0418a8b4711ce20b4446891b05f61c344b982470e76106c47583d107be23cc30a866f14e214543d888e8968f0c541e98b33168e246c4e68898968f0f4c386897313461cec5498acf168b27c44504b33904e2b3c39d89731399246e06e833e922f210437cc61716810eee325865d07760b6c2d680890f5616ea1abc4e109c6014425384a9003610f2158c0090df20ada140cb3306ae213c44688e7105a0a041584357922e0f4c18e8b4510922ae439c89a30d8a2a4c48d8356968b0f4c18e8acf0e722d0e4d18a930d8a166e48d863d0ba6166c4ac45d38ba614f25a0c5950c7d2cfe00c801b0d312cce2088353079a222445483a305f60c741e986410836185c39c88bd13462a4a567c2fb08352a8600d80190dcd295e4f889468f67006c3d9491f849e247a520c3c9117127be36287b107a2145433748af87ca22ba4d4c147022a2532493c8a707922312491c01b00321e9a48fc24b1541244e11586d091bf23741e488a88d4f1dbc35383d914811a9e3b785ff1482192c32f85150a6e234a140c28111462234413831d07a62ae427687391136268c30c8a9306af18f42cd88a085030bec140882d1226210a140c2fb03b213b4211873d0de204f447888e90c3218f42cd88ed11de) (ReplayFast.packedGroup 6 0x268c549886e979316845e488ef0c2e18f25e4c5a10c7a185447988dd0c36230c1ef8645172e23a4476860f179220b408a8bcb11520e5c4378add11192f2e06e880495bb0bec56e4ab38d2e2aca3cac0dd0f292f261d0839910de22a41178253062a0d74400833c978f1d443864bc589ae14040a34bc386520df45634bc18a0213625dfc3990c810ba617782f10cd9085e1748216977b03645d9814d0d7e25cc4c18341005a2a9a5ddc23906812ece012802717652e563628b950f612ee630680e3176d085e10b82bc944b0c3c5124bb787be20125dac31507be0d7a53ec32d14f91e5611787950bd617a45d9c79306811e5611787949763123c2344baf94f60cfa5d6c0f5097d2eae36b871e973b0e140968b9d05711c0629b853d0a521c025d4c05901a605325d3c0d5067d2e962f3865c951f0e14581837106e609bc5474ba3864e0dfc1ba4ba1865e0cc421c4b9f8226043c4ca4b9d870a07e40358b03085d2e6e18f83210cfd2b761158adc97331354089851c972f186431e49d78972275c0a44b958dba1c825c9c12f09521d624dcc4ed13712c1e2768b06972318045c7c3af12b92e3622a894c8f47150c4d7470b8e16197a0d3c3d7034e107237bc6f70f4616ea5c5c3230a8a1aba0d3c1a707692e262a18552953b0c7454e4b798ea615144c94b738fc6214c4fa42f985f20f8420d4b638dee1aa25aec6250a9a09b42bf4ab18756260c223823115612a2e1f4865c93830c040ee8422833f0fe40cf492b86561e8248fc435086212d243cca8b0fe5088e2a282228f6703144e0413f9266246440989f4821b043409f886f125621ec412891f10d60c5c06e84f110f21fa454886010c0a181c301888710fa21b444185bf0f6621fa5a6c3f914e1247e27883c910e22d3448f86c6969b221c4408a118b16265e3b588830b7e1874335852110fd24d625385fc925721ec41284f10c72247e3e3898713be247c43883c916b621aa48fcb5b10d6247c3538b5c923f221c1e688470ed62ae41e883d310fe21b429086210cdd0206311808092270d7448f835e8fb7077434847b38a4a26d457f86708e97016411882908bbf1794326864f08fa1d5a09fc13f075e250a10fc5150cbd065649587b2827f043409f83bb105a065430086330f8e261c4ef821f10522a5c413421f879220bc5bb8826832b211410f81950777164441f41958c721f1c4ef883f032a20a418b86d90679087e58d870f164d06561e483cd105e209c411822b032a1e5c3e3821e832b0bec41e89870e062b3c21182cd07a2064c0ca8a71132e20ea10fc5550bba18ca09fc10d027e13c447685910c72087c3e388a913be08bc3b2421f87920f3446e888d109e0bec0ec874a827f13c409f86010c6a1f1c4c389df043e16445ad88bb16f20f243538900843f13c430086350f8e261c1dd80dd01ae2de410f884a877713c430086350f8e277c4c385df16b6087c4258889077622ea2efc4f10c0218d43e3898707922de435385df111d0eee27886010c6a1f1c34d864b0f761ef44c1850516d62cfc4f38b6307561c0c1158ab10886111c1dd474380b6075c0a643bb8456180432589e70cb61c9459d855516a20eea2efc4f10c0218d43e389870d4e192c3dd87bd130614145b5869b167e279c5b1865b07561c0c392890104562ac459d855516a2110c22383bb8bd617a42a1807f0f721aa40b883eb0775064649a801b00222d3209fc19101ba035c09f859111760f34430413f81b6032c06b80dd09e218e43e387bd130e1bd41d585df0fde22b4458884b079622ac4448b65159e0bec1eb813e8bbf244c5b941918bbe163c2c8819109e222ec18b8a910c0a258c4af85bf1421177e0c884f10c721f1c4ef8b5b0bbe230233ec6050cc5177e27886390f8e277c5ad878b1172176e2908285891e14e20c8c3c9079a2e242c888611202164444f84f103b22e2c21181cd0fb61ce439d873d0bc2176c2ef860508621c9437e89830d82141423e84b7029a016414284490e860b341648191056a0ed433e83d1125e24f4538892c97170bec44f4b89879213c431c87c70f7a261c1d58b89075e23fa5c4c91303b22ae421183d107a60bec4458b87914a22743108b858cde148444b4913879a219c5b88acf07a2297c489421f879622ac5bb8888827f1d2c0ee813f0d520a4410f867e97071d94113888c8447088c2aa4b8186320c6c116899315412dfe02d81dd02992df618b83b496f711f45b6428f851600941474b7996e22dcc5bbc3d9159d2dd6022804302952dce1e483cd10a12dc61e6884896df10f421f85fc8f731d5c33e868b0e860c8c3dc844888fb12dc23e84b896db1a1c3be85128eef2d7c34a86ad0eee1e0c28d8499144212dc23e85128a0b126c0b9850f16be14125b5c435086212e25b4c2f505152d9e0ea83d708392d9617c83d508352d8e3258b591696051a5b0c1d50366051a5afc49b09f612da5adc0dd15b11b3e36781209697192c0d98b4a96b306ac0d6865e8cb71214241865a96af111c33f410d821a21bc43d8885124e2d645ab8b49110d2d5e43683d3104a18343258b5b16ba2ae45ab873896bb0f34423476b90f21daa5adc86d0c1a0f4c208882510d60e8c06e8805022a27fc43e4b5990de21ec493886d063a209443883c910d62d6406e88870c2a0cfc38689a3048e27bc43e870f10fd)) (q (ReplayFast.packedGroup 6 0x230418a828b0dde25cc19e4c77817205a263ac6150b4621141d0864498e7168430a884507321912638c2ab05c609d2511c0f7047e0d4231dc63b0be6288c01e84bc944718ec2f9844b098118ee5a186150c7631ac4b180ff11820c54062861712ce15042f984bd0882229411a8a2298df17d41cb83508c77185431d895c98db0f4c20e463b8c2a31b446081e10c2a20843d7863b072e0e645f54c6d867231b400b86150be6258c6378103097d31be30a8c7106aa221a636c61510ce1dc46368c6f11822d0c18a861510421ebc30c89550b4e29fc4838c6b018a03ac422811503b22b84029879e98db18544b188210be6221c6368c718c2a185c4b3858d0a8217cc1178a7898df185441085f3188931b662288c098d717cc25f4c69927e006c00c877098cf17cc5d64c65929212844a94c6386621e9a4f9cc5313e53186196826507fe0dc2321c6190c85278e00b89e298bf0dd40e3837098bb12342ec49ad935a15aa62dc4ad0bf931661bb875098af129462a85fb06a1315611e823f0879314e026804f06e93146132840906e12b1e15180330551278e1978ac68eab0cbc3aa41c184d20dd205fc0bf03811abe18986ae8afb11542be89e309bd313e30483e10b721972626c5510ea1312e11e823f0ee131262268462988f111c34f4c45897e12f40778438988709245e74c4187f6170c3364c3f907a250c61ec4ed129930ee616845e987301b41554c37878a0f2447883d9120907060e08134986b0cbc1368374986705940188168985b00d42264c17865e10ea55ec2a3014e0a9a51ec0e301aa20e249dc33115790dbe51e836e8e17180436383df0e1509ee49d827a8b0b188c2cf84550b09303617582ef043524d630f8934931b11e43c2843b009a187c4c64be388f6006400d843d08761e14292861f09bd0cde00d8336973b0c5430381c4866f0064008847b066e2dba5bcc4b90bd2154a342c5e10bd61a1431b47018e0223aa5a6c607062a30321bbc54316f10c2e1cd830b060a2c0c04b812906ed1fe60928a188f9f04b431389e883ff0c341c182690c4a25b4578806f160610bc1bb81bb03fd1c066168c1711ba0c3460b88dd169a30cc13e88f10f9e18dc61688e50ff230d4477854117c620b41cd81f9085e22341e882350e02239c07184eb11d201bc5ce816911860424402470194f214dc25084a3039614c41fd870097c7305c46e8b4d186609f447887cf0c6e13c427788e711d212845f18a788e031fe447289c90e0130d647287f90b320ebc4e485c1180d1f3e60b88dd185a09f447888e50ff21f3a619cc2d182e237413e88f111ca1fe461987cf8b12162c477848f061a301c2e087ce98671ef41d587c713be2234617c235165930b660b88dd04fa23c44378591045e30b441680d511d62d34617863718631f1c4ef8344985f09f4478886f0b2208bc616882d03120ce427884ef11ce23a42508a79097e12f42a0844b11de040c05c8758969b09f447886050c0e180447488c3169a23ca379c28b0de618da547c625151d30b661688ea9467301430e8a3306120fec38849cf897a12fc22080c5139e155a342c6850aa930b660b89e111b929861c48a6098571cec39e89730f7e0cfc2f086349853027c39a4c2788821562612c389025205a2611c38912d930860b581bb02cd307e1c48269055205ac0b381bb144929e625f84bd018a110453c4c1d832e066c27e817698370b5c169856c983317742f58591045e29cc3194c178822062419c83ce982b089411c87cb0cfe304e066833e98230cf42f58556981f08944c94c0d846a0712605c22f0ab530262278bc8980f123c2ec4711961e1c44602c5bf0c3a300e33581cb0cd93006301858f0c652ffe54982530bd615b25fecb3b17f71a1431b4bf9862a0cf25fbc2f5055127ae2d189ea97eb27dc3624bf3849e092c4ca4bf1888212f25f7c39317bd04ce29284df09c212a409981c70cdd2fb608a86c50bda13725f5c48f08be119c01a8071014a0eba138c5bf14662ba42c2854d05de09c25f4c5ed09b12f9e07f84be8197032c06d867e97cb031c4c94be3846a22325f0c5f309812f7e30a864097bb073c0b04bdb81aa0764562cac506892f6630d89b697af186c1c5899c97ab1aa4348867f0f96032419f4b2d965a0cf25e9c03100760a9a5e8c035007e0a9a5e7c05305512f362fb85f115692b2e22085528d4b0cbc312826d06f109f613e88ea8d2b139426f81c9017204ca297c4e109ca14bc2fd81cb159501e634a86a500f129a63238a689793126426a4b83894212f2534c64913e926f607c84c1006a059a46fc44b14d11d1e2d08b968b3708bc2cd45d388921a2c3a3459d862a26f222ec4d513061d9a13ec1e117920e4c454839d10de223411383cb109e1174473839f105a0e1c4618b830e26127c38a89bb0d861c344d1831501ba16845cb827d11d1117622e863d1792167421585d288bb2f24446841111be16741ce886f044e2d4c461845d105a0c542f985ff0c2e186425f88ef11d20314129811515870d1440083608b3b2f245a988c30822237c18a86450c8217cc25e84bf0882031419f88ed0e26263c2ce445d83f20e7c561853d0c8a17cc22e84bc979323742d08b9711d22f2447386450c7a17cc2ff86150c36185c25f88f3118623bc062834d07be22a44028315022a0cfc416870d0742) (ReplayFast.packedGroup 6 0x305a5d9ccd50c06256430388d30f2a334c67a85990b7e2ecc19c85ff04d22d74667866b061e14ac2ec80a9002233de12282a499eb16642df8bb31622297c6028409144a1c42679c403065a0de2678c52d09c533be1328096982f0cc460b4ced8022006400d8784995312842fe8ca9170533ae00c801100360072674c47b19cf006400d8438996f006400d80110ef12da62df8a0e95130cb454447958f2a2da465b8ce316d2337c3ca4ce580a61182671c6050c0617fc58889510b2e16fc5ae866b0a420064008878499c302e408149f384da27ca66fc5250f2132de2f08339195622142818b690f2a258465b894901ba0d04389898f0bba17fc66ec5550b1a25942df8cdb8cd6148413d4cb78bba178419e8713131e15642208a8504f52da63ca8cb719aa250c06e860711a6180c4ac887f0c0a17844ab8893171a08bc1a087130b7e165c52f869717661604204871104922da2574c59715d1336622584c499af0cb42fe4c63865e318a65bc87f19aa180c4ac8cd50c0e1e5466b84a108aa1d6466c8957045e32da66cc5890b22235452f85bf06da160266bc83719ab32ac4ad47959962221c6698cb119aa252c6588cab12d213c4302895515561154656844112c616443ca4cd5996232ac4b4860512aa12844b1822f0b2232da669ccb112b93346026805109c9333e57f866f0cda14b4666c5c3012d332e026804f06dd33264ac861111a5042e27c810a998f16fc2bf43658a4a29c41b284e0998b16845e14cc3998a18446614cc591ae184c4a84cc38c1e2342641cb01162e21a2243c487190519de24386768617121c1854be3890e2f8a19bc487066d07fe24381fe8e23121c388452f890e14ba5d3c487174d28ce2438a32951f121c5474a25890e2892008c4870021006624380188247121c0914357890e0d5a00dc48700352c0e2438b029473121c51c4aff890e2bfa202c48708090ff624383fc94df121c53749e3890e278a184c4870611274624389d09393121c4e44097890e025a4b8c48712e13306251809c997f156465ec441098932ee253850c997312f401e84be996f17742f084bd097e0314522c441148932d6253817c996711544784cb19956180430589530c1225944ad8caf8bfe115435a827a995b165c247845e995717fc3b74ca9897e00f45d04ca787b21072652c32d06e9328e1e9841a994311042314aa98c4e0cb4554474d8d161d325e5c115179526561028994993f08bc5ff4c1f983e0d1255bcab705193276351805c841f15141074c9b839e0432038c03500e12cc659887649933032c3544c97824a0dd264ac22706892abe3138aae992717c410d4c5180ba1a8c348493184a60d6a245c31d18a104ce30f8132890f24c4243848b0a693246117828c991f27144724c8d83b213bc0e648c9862a0f7c4644bf597ea1c4a52cc58b14b1322e20d82c1167532260ec8ad294b3296459d4c8785f6089c1644c85845e166c4c886d28abf08bc2af859a934f09244d34c8398be318404b4c81917621ac2c888be98ff06c40a34c7d928a037441f4a019436262a352ca0115010d8e4af822f11790d6e1b185e106b5055e312826d002e1a941b88157026931ee43d89450b22252263cc9d9028d31d630588b68e9717ac2ee835c88a318242a082910e96016c2288aa098e7186c1c68a94968f2d1c5504c6f8756292a539c93b062a29ca634c3150d8931461f488c8983f037c3e54bff8d0a0d02558c0db15612fd64c78b3a97e708cc3e54a5194a21f1a495c32912552c262548b0882431ab435d812085d7258c1ef88d4845b317c1b8821b05d6103a110c22d0442264a5f6c54117f626ba273c4e703bd27de4fb835e8b27164c5494beb931e166a599c58d16652ed63068bb4966715043088253159a2ccc2b7417d82fa14325e1c0230c79048e0098122956b005455a4bb78b561dba5d9c04f00a216023dcc4310f711dde24187768afb188c2be4ba78b32307a5cfc61317d92dce0238bf296c318445ff4b43808a2e7a561c60d176d1416327850482470e2409142718c3a09c255ac017178528de42b8b7293c7314c51b493f802a278a49dc6070c6523c62d08bea91cb0c5c5d347c98c4231423d7c627156919f6275867c8c771f2455d45bd8c4e24ea19dc8e50675122602884888b5701443d7445780a2115a2b8c27d11e1027649f801118d1008e30a809d120e008c53f88868047185401185a10ae102762d0809d004618542b8c8210f5e09dc09b85aa8a930c5406e8ac2813b2d0c01185490c2a18ec4a5861912aa13b408a84990c2e259c49e85ff110e1d84460831501ba0d0438687151346091c36183610f62051c0a48b6104ae02745d9869e8a93185431d894b168618644aa802309da15244608571110e087463780c5022a0f341e483c510ce241c47981d9063a0f4c5fa81468ae318542b889628b572fac4ae45718c2a08ac45245498c2a258c2a3c2351149008e30a8c73118231d44438023099b08bc4b140238c2a185c4b38c75110e008c2c689628047185430b8967168631d444382530c76252c63988c1062a18644aa8499127a207c49285ff18f20cf43868713134626ac34b8a9306c20a3416a811b0232027c348868d0f5a16ac2a48547132616f40118571099a2eca2d5c9ab0ea215b42d585bc98f3185430b8967168631d4443825318e6)))) (q (q (q (ReplayFast.packedGroup 6 0x279c4d58673019a038c5718a91068a144428785e70bd617b418c8c4f097200b433d868b00121f2c37087570dd234642da8259039a10742b68aa10b160bfc11d40e792b622e447f86731022069c1c480e71a0a267c07a806f03d62eb444e8c2102d6255c04b85f3039e08d46308d0711d534160d3895b1172255c47f86c70f8e277c68280c51ac326f41a24d0591fe19cc03783890d8e1f1c4c3816b078e073c65388ea98e731cc47540e78c4e039a244c54d091103c61348625071204b460985bd1a0a294c659843a81cf0e246a080e701e1356603785a5144a299c6ac4d5f944a0aa26aec04b02cd347e2d28d1e9ab703e43d34d599506292266dcca519b60dba078c389025a35046098a5301e210ea6abc04d009e02440498ccb194a103a5e3c317178d069e5ec81a69aab125c26a4d1f8926119a609c12d0a5d069e47f895b034e19cc43f8d1f0e7a1efc3398c12834f256c47f8673034e304e4498632834f22e447f895b0ce621fc4078915125e04dc3dd87c70e4a261c4ef8c1310be069c6884d5381d2354607b843a855b0ab410d4d4f86fe0c9c0968d3f186a342a285c50b095935364c389df1825352e1138a6b159d35262d986609a8f1f1c3194d4593be261c4948807121a304a6a1c3c51171304e68d822184420c6c6094d1b85f2346420e8d1b08453506313812d0a5e34fc0b38065182d34fe313812d1a7b059c0b280a513c534ee35987289a7317ec60b87ae9a0f341c6534cdb837a336c2074d37847a08fc00e4d358b16255a699ca25054134c620e841b01420bdc2734c73871225ac4088261147610046394d2f847a08fc3c24d2d8cfa34ae57d863497bb03145ee4cef999633bc1b74b558c962d52694cb771a4f0f144754bc7978e1b4a5b2c41b083a0c0427341a78c960c5c6538b65034e139c1ec80a108352f4e0258bd29a4b18941348ba3024a04b4193837f18be0dc46298351078a08f411f840f087e122617984889a3f0f1468f889c9a470bec2114d21821219f268fcb7711d52ab63e3898713be2ab268ec70111d92d8e5b182b6955b0e24134862500de167c53082a9043a0bd419e841b06262ab268dc301154134660e981db0d2108861108c1e819b0c6c0668a909a2f02842734d1581c60d14689c22f12ad34461e388ea9a1f004c005801c87cb12041f24d0d808a012457c880a983f307c19e4c199832155267fc0f519fd30d63128c349a1703a407b87a684bb082c12e4d09871a18945a04d0794361b4a67fc0e701e21e22536c2fb14d933f611386d314362dda671c62504de0ffc1bc4caf843a0a4417d88a4995708f411f87a698eb0df413483270a9a08f41164b918a9a33f25a2c033007e118a4f9c01713e51e56077810116dd17765a289688b8b140c63a88c08a0717fc3ca85030c56180c30385c519aa2aac42088d712b2149409684e100a219ac53882f30bb929f652d8a4794fa19ba4dec23511391f3e09687cf137a10ea41bc011003632aa2e2c8371722291c2ff8caf0a4a19ac2e28ce3009a33fa671c52509c2014467f4caf906e140c6718a46906f20dc5c885030c0e234c2818a470c0a2e345e68ae8906f20dc2814b918f2a140c302883b148e2da46574a478a062e443008795108a18144aa8abb025a20842ff8d0713a209bc52384550bee17ec2c382f306f12e465c885029a0f140c300895c9a0b0e24134836e961f124c5874a638252298a185c269061529f629680968eb709a418582a883cb07d40f280968c1704b453e45038eb6140c46c861312a618444b287951086182c2ff895b0a4a207433585c519ff27443874cdd8a5619aa655c0190f512f8e0088be28eb72d2430545038c161e542ff8cab1086140c3ad812d19ba33fa678c0f101ce1e9a66ec2650f2a210c3ad812d071220742ff8cdd00d205a40fb895a99bb04b41c48a6f012e17ec678475b92b61e544218cd5071220742ff875b19ba01a4681ca2512d933fe1c4881d06ea0dbc6598c6299bb09a41c48a6f012e17e42f0c5c50911177657f89d11369140e655860b0672221428189610bba17842ff895b067a1c4c4c78cdc99fb09b42c14a6f98a62bfc5374cdb811e08020f5c06b03d52f4e035809683d707ac0b5460b8c162f4c4b4860d11b12f4e4f88ae595ca182430688d68c872114306882a8c171e542ff864317ae25a440e88430c12182c1c4896512a609a4096837518c61664031838904d20dbc1ba8cd317a628e40b04cb380c630cc0b38a3900760a82657c795107931ce57880968c8731cc32189690c16254c3048caf12c9190e639895a8aeb04b42ba864298e717fc3208c730f2a0e344228cf50c1632cc41d4c738bfe336c320457589421f3c4de8575182e31ca67ac8450c12210266dc795071a20f2658c51f01392ece1fc866e8f2b2ecc6558cb10f2a335466f8cfa942f16946034795976617fc3ca8a170c0e2c4422a86b50e91285e6588cab0f2a33e446c8cab0c26254c2df8bb30a4a17fc33544898b0e12242bf4795976617fc67e8cdb142e33d43ca4cdb99562ecc67e83391a06207457f849119b619a467f853899b717fc66d4d03995633f45d985ff1a032ca413d4cff83e2261267eccb1195625a43028955176617fc22a86b5013933ee555896899f32aec4b44cd599aa180c302895099ab254c307896499a717e41348583158e) (ReplayFast.packedGroup 6 0x123c505cd5706e2317c5128a0b012d2b4605d83be8f431fd4133826313a231dc3d04a3f995622124d4c5410b1a26ba25bc49909d612da3bfc625147d00c6018803d17611d16434823d047e1a62224c651082212bc224412183ba1aa206dc0450241016606d80588893037c3bf844915a22c6c3a2876110fe035c0ec8a0511a6227417d84190e7a1b043a38c3f13512c6e2248b19879a217a568c4490efe037c4ad867316361b1c3e38987079a0f1442f86a711d5290e5bd8ad080f3317c6994021804201e24f6c4370862156448c4449889222e23bfc0df10791d161ec83c504f9112622488fe80b301640a64449928610d621a80df107a03744078915125e22743bf885f0f1e27b41ef83e111a62f5c43f822714da0d14329870d0e2a16845cb86c3137630fc4a68ba9028e2dfc24c8b0713722d0c0878aa108fa143c18c874518b211224f6c0dd13da286617d822714d610620bac49b093a05d24f6c9ed10fd1dfe0c483c711d60f6418b864b107a03744ab8235068a1c3439283b50cf20abc4f6887f0efe1d1c61f49ed8b462f5c4698bcb172e25323bfc0dd046a0d144bd873d0e2a26ec361880f125e0bec5bf841903aa16843468b970efe253424c8b07134f11f427e8512932b1b3403981969263246c5f98764886b10d44ad474d86361d3221ac0df0ce620f44978915101e250c06e8b1b0c6a1f1c3de898713be1a6c4c18b5b11d62a441a285ed154e00b43e583c70f1e10740e6814d013e2a82012c09f004a2f52073c435086224345538830816300a43db80b101cd037e06f895c919303a407b877090eb290c5fc46a58d4a2a4a073c41b083a1ed405082d31329037e49880df11720e540738a4f12b5039e07388d31262037c45c83c511d60c7447f89a7072a03ec1ef867300de05ac0b381cf021227b206fc93106aa039c46988ff134e24c44ad867300de037c2d28b191276255c2c588c910ea217a464c33901ea2eb427985f3066d037e498806f134e256c47f867301ce234c1e3885f01be16244ab858b10eb08144ab833907be203c4978277113a08d45fc870d12f6268c39e88c90836107412482f505a60bfc0e982a50d220914372820304b5081607c8cd881bf19cc18a83df127629cc3dd87c71346261c4ef87b71192106c20e833f0162081416981d30142037c43a49a792620d544a188ff01ce234c1ef893112b619cc5dc88b9072a0f14475831d0b4a01bc4d38a2f1432267c31a87bb0f8e268c4c3848b083609245fb4a1991a60f14475831d0ce6255c32584c708aa28644ac85410b1624ec3dd87bd0ea20eac25885529773256c07388d3062a250c47f867312ae2eec42f80e317722a4419f8109133e1c344b989a30f7a232449d82490b12162c3498958977723fc07388d307be203c49781370312227411a8bf90e1a25ec4d1873d0f6e2d2e20e81a91a610cae19580e906a1269e11f806305560a9c17a89a6943319cc46986350f8e261c3dd89e70e4a268c1ef880f125e04dc325831d0916001432e8b4b05ba0f3442f841d076a34640b88a1889130e54037848896c31aa43488c15183d1e4e031816681cb0394223879316c11d36068874c96c303945dd4b37890a120c3304b1987be1eec3e389a3130e277c464841b17f2092417a8b18955b0e54074812700de059a498c93111fe21fc07388d307be27c44ac8aad11722b8e1cc81e0955b0c5458a871b12e6273444e4a198d72047a498c0e710fe23fc4ad8673112618cc3e38987113a234c1ef8ace8643344442f428f8ce60f7c2c78c010f761f1c19086f5051d0cce2a683330bf91f3e24c849d023d1d3624e89d48e97094c59b46e185a60b5c5d2835c8d6f280420e4593945e00fc23242318462164a33dc30103b610822b6c0e31315011e022804706b5134e00c801b08f6004421e44538e9a114a190c9ab1346094c2c7856d12621d2c269431f843a155a147c9ab13460f7c1298a930ada24c45b0831f064206cc2dc811f0d6e1aec147867e8b6b0d741af811916e5164e22385568adb268c4f3859289870f7c1ec88c2851f1ab4180828e81cf039c4ae4259846a0d120d3c327071201bc11d848881cf069c03780e7064e069c1c4823b0912096431282691aae317c681448981f6059c1a88a23009a08f462a84c284b3069c1c480e7064e09643138457144616945174259834e0e24073823b1aae096422b8327071216940f58a2f047e0aaa12cc389025a35046098a531aa108ee074812502cd07ae1c48a25061e04a44f18c2481cf069c1aa80e681e3168c6af40e7834e0e2447f881112b622e4073862504d203c40f584890d8e267c2b6823b04b115b640880f5174d122647f86731559096666d8168847704a468141eb84d21894408838900c601a40f581250252007404b84890ea907ae3128c3506ea0cc400e40e792b2256c45c88ff0ce620440d3838901ce217c0f5856d0476115c4ab858b0c661f1c4ef82588adb19cc40883891286267c071812d00de05a40e7872711d62aa41e88a39083a1cec39e89730f7e0d14319821d0b120aaa0f5c95912b623fc408880f122a24bc0d3838904ee0d4c36387c713be07ac4a1823b08ae096612c81250252356212cc06f0712059c50c80c501f2007456c8c7284770e24313812d1a82128452980eb0f9d07ae36387bd13061f1c4ef89870f76)) (q (ReplayFast.packedGroup 6 0xabc12885b905bd1bee11586911326111c03a86fa8f0f19e41da82af05660ad40b88173031a1aa433f89f5088a1bea137cd33108622fc321826f11b20f142b888a30f0e2b0450a8d848f0f34cc1e28571063a228c1e6886518b224e4490881b115e16a63758739182a107420d81d305ee1a3404487870f5a1ba423a87d90e461cbc28b44758cba197c2dd84750b5a16a428d8679093234ea375c31d13461c944f3848b0cf2197416e85ad0a2e16ec37587ac915f0c745bb87390e76268c39289e70d9a001424588af0cf20ed432e865f0366092c2d6817102e616ec23b87a50f5a144403b89930d1a03840ed819a9b0b34cc22483c50ae2228c40e8843095e15745608ae599b62212560c31d15822dda137cd33108622fc3218ae50ae209bc4518d3310860dfc224823b0c9634cc2248885159e1ce4685c9e70cbe2d0628a879084df0dfc1938d330892194420886250b2e09bc5d1837118be049420782f316ba342c3d3806506a200fc5d8426f86fe2074136826f1a1632aa572cd33078a22fa321cb4107be19446c28643114e23641cc8ae49b0b0f642b883d10ca20cb42858829117e17141c68aae968334cc61b88be95cb17fc46c8b4115c9360e312826906f1036e0d780b501b536062f3865a8d930f8c6b980d703b224c43648aa100e6065c0cd81778a1e05da6bfc8bf110a29b44514d7d87b234161e6884e974b0df43bf41c186fa18940e0417986fa05e24fbc9f71ad12d7e30689a313ce2e94362450b87b23152060c0c10a151d06008801b16dd1aae0d48b590bce0d7a28bc31d0c96341424544f780ea1444070819a89eb074c68c874109ea29a44fa849b0d5513d627a868d0f0e13dc4fa44f58a2e13d45af44f78a36110c27b4ca9878a229a646c3c7109131c60968b1c835b107420d80a103590a5e14b8c70945f01bc517475b8c4a1d6a21bc6271951010e30184368043010c0104487865a121a3a5c6110e9529be3108a6e93e718944f94575871a15d2305c6270c1511462c684508b6b184c2da428988620a22638c26918e128be0d38a2e94fb187c53e4c3f8a06266a03ccc5300f12f1e2818bc68eb70e0c3ad4bed8c0a323221bc58d17d9026e1bf8c3e8043026c01040cd8a0603321bbc43706ed31d63128c749967002c6594ccf8c42333a243cc53090d1c2e339870a8a5f189c29748058a0620120e2c50303892a462818a908e9716343a54a6f871229ba185c625061527ce19789f299a717d46694bcb8c262f2a0abc32f02ad29663018a588a93140c2a443e580920f9268fc06d1a3d288e1ca8a228c170e143054cd78c42335a3dbc5030f6d1ed628187b499c70cb46714cdd8c3e33726bdc6150cd933ce3108cf2951318845444b918c4a2e42495c327125535e603482a09aef0f144444d758c4a25926b9c0d11ae30c6c19f4d6f87be1fcc46388cb07c60f843288b6105d535b607189df068a0f8c1f08d6d10e62d844404d6d9a9a089c4484d479a9a351a098c04d0262025a0ccc51100ee06623e5c1db08450a2660f802d067d097637286a30f9601743a8825d051135ae2f28d6a933707644cd4b9b97360d7a6b5c47d14d135a60ec80d7028d08fe3dd87c71346261c4ef8bb5083a262c11f8bf89acf16f444d4d6582122be26b1c6470c92290e2f28a42952b189c54a4c3b8b462e5c22b848f18762ee2090c1d50241356618a891a9aa704dc4784d33889212bc5db8d329aa32c54400859c9a970f1c4264d41878e212a699c48f0b4230b622f8c2d08cd23c65db88f0835b06b427347db83aa1f6a505c987141534161d98b818412096a598c431086e154a559cb31123500b601687ca9417277c4e0891b17021d9211fc1a90161051617d8d4b044e0f441a2837115661c4a082c1050c4a09a45788a0a820b0f3443280d7186e123c44285a518b20c9c09b8651095e04141a88a3f047e31c457885bd12a6115c22684ed08c6014c14f85d918ba16cc04a82f319de07f40848285028a145435e89e70cc931c6132829318b904161e684af091e1694193881d026e19441a78c39012a31c408280b91a0a189c22b8c5d089a118c14d836f039606f41424d05811a02e41b989e303960a12638c5a5006130e62d28a25182609941514c138b4a289461c809697ef115c2314b7b80de2ee40b3812d08ad0b965bd82c6845b08b46924243864e08b41a88625103a165c2478cab048617041b882e50bb1090e137826d13a2090c019816a845b1894685834f04da153411647a19a160c9c24785350ca20f143d08627025a149c5d18c1306e51e8607b848f08ae0ebc0ac844d08c1107e0e789d1083e099c5fb42ab80de166415582a7144a308407b87a097a331c45e84cdb80de16945dc8bb108ae04ac357c23f089904ae2d2806f054e0aac1718a2513a204ac0b4431f8756260c24c86af063d3366034816a845b0c9c1164cab93a205940b5812917a50c7e24c8a21096a031407080cf0a22143c1a88377063d08b61e2822c987f0c9c313812d1a7e30fc5298d5298ef01bc5dc4c738a22110c25a4c1583b6305262cc64b18ab0f142b84c3f864e189c0968d3f0f5e355c52980f701d210f260ac2ff083d304e135840e9777115c5dcc5a50f3d08ee193881d00de1694247823b08ce32ac22b82ab16f7189c0f54b1b8c4a0c9c1348c5f06e216641e2840f011e) (ReplayFast.packedGroup 6 0x54e1c4806f15521dfc5dd4075800e063c45f85030ca2104442180df103a064c4b28075110a1664247822d0bb228940f383ae80eb001c0c989611292063c45f85030ca2104442180df103a24e440d8921045e054c386871312f61a5c24f873d091e2d3c13d88a3075e14d416681cf03de274428f84191a46219416789530ca62d4403a849915420f7c12e422d903a17044e8853c84430f845a34193800e25840c788bf0a061944208884301be15040c9822111b201bc2d28bb10882228c11a8a2717f10886003818f117e140c32884111086037c4b081930aba20741c4806f0b4a2dec5dc803108ae305c1724193800e063c45f8949110a08bc0a98beb0e25057e64e8d1882a71b4c1a2857101c60f1c43240078326054c00383551101001e0a9800713e2257a003c18f0326001c0af81530ca22f6446a82eb162a1c6c4b98b1703220d140d2c0c509e5054e0c98355031e064c003815f034a2f640a989f11105082e50d8bf882a708bc28186510822037c0a985710986192c18b86d30e1a25ec4d187250e7a21e41da83b313e2235c3da87b7035e082c13f822c8417092c11786d30e1a268c2818a9d13e224dc4bd873d0442150c105822d933208a60e783ae84170bec1808b6282a708bc5db89f1126e247446b83c702a60f7c18a859d10c6254438687131346127c45087b716a20bec08d82cd00ea16d20d2c18f0326001c0af854117b20694105886c84432f1c24b8a788417320c5fc87130ed6263c2518bf10ab106962a0822f0b1a082c2c6822f0a8235440d2420b87be069653c84a30e91057e2088651034a037c5db81e10b420ebc247815f08cd054e30c89ff0dfe054c4f441a58ca2182430685c5117a15d445340078326001c2818d3317b2233c4a2820b07be140c699859d0e1a268c58a8a56800f063c00388b48327063c4148193104a20fc47a85410a0634cc41c8bd71056168c31e85f3097e12f4062844113161c4c4c78559033708d44134193905223d441f82770db220d441887df0b3632143cb882d130e277c38183c7068a208c413822105f62d441668aa10326106207ec0ed01fa1ea20c7c339000e063c0d289490336210a0d2c39910720e641cb8825070220ac1a684bf104e17cc31e883f15ba1654420418f8672001c0c781e10349082e1aa887a831f063c421820b149e2092105c917105620fc56e8826831f0ce4003818f140a06964a4819b81f60666279827a831f2814421418d820203bc3d441718c3635d208fcb7b0b4a00c4517405588822882017cc010f7a0eac2c7854104621f1c37a898704560bec691829103b60172003c651000e1824306802f117e210c2ee89651a9e2362017c0070c1a1824328802f1052229c68488bc805f015437c802e80ab0e641c0882a805f17fc5df8cf4800f190c69988bf108609bc62c83cd078a21942b88229005e28541bf8006805f34cc11489650892228c1e28571079a219462c89391242207440d88430ca2104402a88850b3208b446c831d005e0bd417f841705ee05c4394871d000a122c084824905460aa41a78a3f00d2047c0d2811b012e254c2e086230bb22c242998164823f1ab404486bb0dd2047a0b8c31d0cf20ed415982b5058605c40b7817301121a444fa86e91326144428b80e10e361b340cd402f9a660f142b884110ca2210c4b28885045a236418e89610b32228c1e6886518b224e4490881b005e1ca439587250e3a127c39c800509161064124818d055e210c164821d00de0a9a0c6c1d31a321ae4372811f8f9e096c10586b2805f0c7433c83b5055e0acc0b8816f005e106468c818d0dca264c28b8237059a127c38f402f863a19e415982af0e721cf44d180050a2e1b8c374867f0112038403a8237088e000401740559a66259422483c50ae20f344328c591086194420882770486001e46c831d1a66228c17d89651272248440d8961000e1ca439687250dbe1c7402a801f0e721f4c002848b153a10640e981db1a321ab404486b90f061eac3e786b30a8616ec332811f02e2033c08c819909ea143c28d411f8f9e2dcc08f80e1088e132c25c40079a66228c4b0822b063a0bec49c8921103619e41da82af05660ad40b8816f02e608ec2f482df03b634640c5818f031a27d44c98445000e12ea16fc8a304560bec49c89211036106439c873b13461b3437e848b16a22dcc27b89f484770c741da816f1a66258411582fb1272248440d823b0832076c3c3423b863a1ce44d18751000a125c24c81090eb2254a114cd33108608ec50a837f0452236211dc55d1a66112440e8843095e08ec46c8ae504530f142b8831d11460f344328c591272248440d82fb1526280c38d871f0dbe1a5c33c83b5055e0acc0b88d19132608a4540896084771574699844905be08ec44242df9a6611244518411095e19442ae89610b1a0bec19383c50ae224e4490881d10360b7c3d1848f0f4232ac24d85351a7e025419183250a6213e42dc449b914625842c687a30456150462c89391242206c37d87290de21acc145849b093a09342dc42df91460bec3c6879705be262237dc8a3078a15c41e6886518b224e4490881b0cf20ed415982b502e205cc4b085b98a8216341158557046225fa16fc3c50ae2228c17d82df0e4a0f344328c591272248440d81d303b625842a0822b0f0e0c8c19286fa85bf))) (q (q (ReplayFast.packedGroup 6 0x130a017c3d907a205c416f8105005e23b445487010006213a017c17107a20f6416f8105000e1804339832d005e204c48c893311760f1c430848f02a622046a687c70c6618d4600858909d6257c02e894e805f0cb40b883d107b20b7c0828007005e35040a98c830006211c2c880070c0219cc31987c70f7a277c1d58345067a30442598684805f0cb4003860107a219cc01780e3091e054c641834512e61ef431986350b12162c2c884eb110621f402ec15718e100be19683d107b20414003862b11621fbc0a9886b1902222400386730c0218cc3e389871a361a8c11d86f5005e08ac17d844700ba0a42017c0070ce6180431987c7130e08ec68d86a3000e19cc30086330f7a0eac3e386f507be08ac17d802f0aae0a2c2a28220820b0f1408280070ce6180427586350f8e261c3dd8247078a123c00384eb06fe0c9c3008673075e14d444681cf0a2a348c5e4886f089e2e9408f42df800e18041ec81710ce6104441f882d078a20a41e38823147a0a643e386330c6a162c2c88b271082209414ec4550a650a664ef819b83360d120ccc4b90bda2a420b8c0070c02194420880df089220e20abc12d0a4e11546718bd308cd050e196862b02a631ea082c82d11d2019e193837f155d001e265895b0996019c45f810511b2001c0a1886501aa2b0c08a8953091e0a72033c4cb12b6001c26583cd10ca07641e285711146041446c8067103a04dc2088199091e0ebc0778101069a14d414e8a65037e02943d3895304de2b4c17d8884820b132c4ad84cb020a21940a1c0670996190c0cc41058996256c00381d90312132c4b08067103a04dc2088199091e03141d78a650a6a0a7413d81bf011e128c45184bd197211045d08105117e0b7c1a28713131e156429f854102e217f2082c007026e216403384cb103a1944208834d069e30dc1e280ed1872103c4f9888506de259417d822b04921634368841880cf132c4a4800700ce23641ef860d0892123c0828865079a22fc5e58450820b132c46c860d08920f7c0038137082206240ec80d7020a22fc1d282df062a2fe438689a306ba0924451848f026e104450c888515e22992082c00709961834224848f07be0f142b8831d16822e5422840678996252449c8921000e19442088157020a22fc281843501ba123c16f87650e1a1c544bd89e713761cf4033853d0a6a228c0e785151432106444282f50b4a09ec2ec851f0b66254c33284ed1ac5019e00384cb1292041445f85030822194421a848f05be1d94389898f0e2a1b0c06e815712c2076414c89530c4e194c4b285410b62050c08488a3091e2864285888504f6019c28f83568b63150402988a30a1728642db88848533001c27685b0820b132c4ad84cb1292001c247810509da1142082c4cb1292055c247829912c20414228c953053b14d428f827a8533194430485dd0ca625920abc4cb1292001c28588bf05be1d9400384cb12920f441ec85710a1622fc28184110ca210d406e848f05be0cb41e3886502ae195c32a841303b2258449c881b124204dc38a87130d861a5c4c7829d09da254c329829912ca04242a084510286221402985b78b4a2bca14ec71513761b0c386824705be252445f80dd0a0604dc2088bdb1ad2014c084829912a626e45e48441089e118214cc6270ca60dcc1bc83a7053a099414c8c5c82af123c1968137082206240ec8d7f04f614d4299853d14ca147c284852308ae055c0478ade8a0b2b140a38419022614122d8c499000e1d9438a89bb154e111c06e897b0e7a1b0c265893903b22f6c6b484190226228c282c09f14320bdc34f41058996123c003865108220c9c62c83c5079a15c4451886503b21414442837d0b4a0412282c00701ae076424c84cb1272206c49082fb08321ce439d873d13062e2c36084b908fa14146b48b7f00b2043c5a187b906ee0abc2db85b085bf0b7c45f465388aa165c6164575997233a425e45178bee153407644f78b4e2e5a265c74709ee001c49384cb11722534469895707be045428b88010f6d145e4de8bf889971d8427b8927099622e427b887f12ae234c3b783df1aa2185c4ac44cb89ee001c1e283cd0ae2132c43f44f793e213dc2d38b970c7a115c2f98517097e15d4321c1a1075d16e608a88048aeb001c09b84110a67123c68f8a648a2f27c461d44f79aa6001a1cbc1e1072e23c224dc333093513d64a6895711a61b1444e871b046a25cc5fc44cb929a217c44e88d305f6322225dc2471aa9127611786d2893717f419a843a8147028c0d141318a822b2a097c37d04ee07041348599025e04c451f8abc888b0404077801c831f04544d18247031d105e06a88048733073c39c841c8603076406a86b680eb01d425f42e583b20354535841c831f2fa436240ed9972311203ac4bd197203b421c4007831e001c45f807505bf258411a88a284b703ac6ad4075800e210c0c788bf0a06194420880df00ea20744e9825b040a01bc3d3819904ff0ebc0f3815b04dd096e003884300ea063c45f85030ca2104406f888504b6236418a83df03320ebc06281cf169e2872137c5a5144a2a0a12ec1e71849096e003884300ea063c45f85030ca2104406f89d3040a1e9c40e8199075e03d44e8815b029e09ac1b783ff079d090e135836e84770c043e5422d807e10e20c9c06f17720e24530812b08ad) (ReplayFast.packedGroup 6 0x2ba044c37d1871019644f8591193d011e0718289033100be0048839005e019442d402f801220e40178171008e22644a2887b000e243440389290c0219cc3288411011222d411a809b0f8e18cc31a858b128e01bc08b82290416233a08bc389150e355c12e8d028137261c4ef841b083a307c17b8d18811321ec00386010ce60e541e288e70c960224467806f04522ee439c8051022e1baa044c87b072a194420883270136288c08f8327038231d40928788808f001c0048945005e180433985910c661f1c4c38acf11310026004804710c220fc032c00302e1011e004889f001204ac46a8007005e05c43398047117615b44bd873d0451011e0048171005e20fc09588d5008e220440a893310260e541e288ed022e092a023c009025623544998919102620fc0038601005e05c4339828f159e257c39e87bf0c6618d42c484eb091e253c22a8cad08ce0194226400982ae0224017812b0012064c00381710366087c00386010ce61eec3e389a313ce261c0238b370836107405081530d56179c57684e68367055c044802f0256064c00381710366087e001862c8367001c33987bb1346279c0238b37000e180433987bb0f8e268c4f38987083a1aac6984157811200bc09580090326001c30081710ce6055c0d986330c6a16242c584eb043e123c03784671142115444d421f9106087c43e41b38f761f1c4d189e7130e06ca0abc089005e04ac0048193000e18040b8867302ae08ec24785a500de119c12782290e761cf44b987bf0c6a13ac14c829d846a0d5a14cc8bd08aa22da127c5a5091e01bc2338051000e1804339839519b6115412787390e7a268c4f387bf008e2cdc31a824b09d609e61e288e8849f1694247806f08ce014420f83ae8497001c30086730c960c742d4423b800e1804339858b047618ca0abc0070c0219cc43b87e710e6123c0ab858b1106087c43e84eb0c6a08ee3e389870451087e31184550d6a1daa0abc0070c0219cc31987bb0f8e1ef44f389870756106c20e8c1505ee073c0e9853b02ae087a0efc98b0e1a25ec4d189e70e7a06ca0a9c0a10cba2d6416b81528367001c3398b37008e180420d841d03b6074c370870682af178c53481058886154a044c02f025600240c9817110da0224001884c8113001c3008673020a229c65488c30c96022432e87d50f7e18d40d984eb02ae235a044c105114e0e543fa8007011216242c588d700de0aac3578bb08113041465488c30c96222c45388c70fe6232c00386010ce618cc3dd87c70f7a279c4c383ab182a106c20e82d703a61ab404486a90f061eac0d985bb08ea1a04192832316ad06ce1ca87f5022f157466d4009800e180433985910c661eec3e389a313ce261c00481df000e19cc30085910c661f1c4c38acf111500260b880070ce618042c886330f76279c59b87bd07561f1c4c389ab13462b3c33d888b008e08ec004865d0cc2179c2f1864906be0d7411881b3049e1ab43c1851b166216d2004c299000e19cc30085910c661eec4d180470f8e261c33d89e7166e1ef41d585e70bc6191c1af835d0462093c12585bb0f5a1eac34681d3022e108400482790862155a14cc0070ce618042c886331a161eea11dc0070c020a3c219828083bf011c0038673166e180417c841d0d562d920c9c0070ce61f7c41a882b0326077c4118827079a20a411a8bf90e1a25ec4d1873d16961eda0efc171104a001c3008673082206240ef87c704760a64414423b8822001c3398601104a06240ef87bd07561f1c4c387bb0e4a0f1441688270c960c743758c8b0cf1077e31986350b162c9c14e88408327001c30086730b2218cc17587c6825705c411d81930256000c430412b8822194400386730c0205c411d8193005e0b7c440812b0f8e277c4c387bb13ce24cc48c881303be22ec0718357067e106c20e85e703b6074c32e82d71a322fcc38341df8822194400386730c0205c411d8193005e0b7c440812b0f8e261c1c4881508360bd466d8327071234940e0815112d904ae1c488150c6618d42c484eb129e189c096809b03be04ac5298b7b086b00ec12242df800e1804339843505be1f1a21ac8150c6618d4600858909d6257c0ef894e85bf261c567889e832708ec0038601005e05c4339865108220b7c0c9435781c60d1208fc457023d0b7e3e38987052f001c3398229845210720c9c6330c6a16242c5859109d62a1c0c987e91106077c43e41938b120e246ab848f00de064c12e82971abd08ee0038601005e05c433987df106a20fc11d882905be1eec3e389e7130e277c14c8827046a34c420e833d0bce2d6214cca3d05310bae4c380070ce62b3c41342df8c6618d42c58b2710822a1c22a86b5106d08ee00386010ce6194420883c5105a209c325823b0c661eec3e389e7130e197420d8b770b660bd450b88248477162c2c88841104a08861be8b1a83bf189c54f8b9308aa17ec2538b9100222dba0a9c3030db6077a0a1c0070c0219cc2c88d4680bb004c00587a8805f0f6401788e700ba0f1c42d405d800e00bc1e883df119e20e41ec88e7078a22d419681710c0219cc0a181530c6621ec6a287c6805f0f7c0b88651005e20ac17584c300ba229c6a58105800e180433980e3020a1f1c31986350b16164427588d710da055e468806f08aa2ee2082c9df068a08d4445405d878a)) (q (ReplayFast.packedGroup 6 0x1484475895916b6255c4b9858b143d0cee09b8411098e037424c850309da18843378515178a042410b8a5f08ae19b419d84ed01ba0c4c48d8adb0e2a014c4dd89b90b961724650433b94be188419c837306f20e9c13088970322004400c833b046a1de418b858b0389085e310866f19e610c428482170fc910c6196862105111086276827907a2297c46b88d50b16222c11a841f8d0a07121d6cb290e910b5e105850301ba08a427682d70902120c08b420f84f20aac10580dd09da140c24c822907a22364310866f0a2a2f14084810f083e15c45ad83170e1a1c543898bbd048e26ec4c78bc908fa0c5c49089390a060f4452f896512c215043a8864d0c9e0eb44be8225041e158c2aa441f99e6085c3f2850904f50aae1e882ab09e2254c538895a8557107c4a9827907a21084155442382122a6c31b44218a0635644b987bd0c6e297c4a8858b129d107e1e883db94e2187c337852b19d50b5e06e8503008e18d45488c2b05ae108a192cd590e1a091c4d18315004627ba16bc7c7062e0b5434d81ab18522b52141c52b197509e613c8283117209e414182d7114e18841e88b290f150c0e1c589ea85f3188433782f906f10b5e13c828307a6184c08a88a905ae185430e88bf117a0bae27683c7109635a436187c50c6e162c45d42d784f20a0c1e988a907a20454276866f0a2a1ec43b6869b1ad23502141c2d706060f34310860509da126426383d1095e0a0c3c7866f0cda145452f85c305d604245e280d710bd0bae193837306f20df4175428387a2188430284ed093212bc33785150506032c3318415048e2f143dd80d70c590a0e310832707a22ca433684c702120dcc1bc837d05e20a0c52f827286070c0c1e2832394aa234a181c3230be6011c1e682d709da0f4419283d307b60f7408a841f09f21484286816d078a0c0c42788e30fee223428e81d901ae35a43c186bf132a1ab220fc3d3078a0cea192c4c70c3a115c2f984ed095e1fd446b83c50e92148428688d50ce2222c2e585c90b86010c29c886d0372060c04b806d001a3122191c3cd07a219bc5948515078a1d24181c4ed07a604543d8884f0eda1a6c6b4428988f60a2216bc4c707a212bc16b8323021218842768499098e297c50283cd0cde3354432851506050c8e193862106e60de41be831f94be19bc17cc2e905d709cc16fc017043217f428384ac85af0b5c175861505be2362175c3d1098e0be427684990cde0f3428a82eb0607076406b8bc485f3297c66142eb909a0b7e1e98c5485af045446c817711a50a0e10c801718b509e613c83d307a20a0c155c8d10c42253414ccb2919d90a0e13c83d114e20a0c45c428f879a1e3a141c3d107a60a0c1938047164a187c337852b051300643a0428394e2234a13cc3d104f2350c475427994e209e445b425d83561cd2127c227190e13243b2424b8906054a11dc50308661174073422989da131c6868501167d06d60da821e81831f940608cd6835706ac63f421f835606c45e240db925a036a105c0dd1ab213b40d9c11518f1064e24c8179822a2f120bbc137072d054e2408bc91259047e337866d0a52333204dca250135045e3028d2b1791036e488880b13e9032e3028d2c816b219c42f886316d22172016c02d0ec9011e00386730c0213c431a87bd13061f1c4ef89870f76279c39280b50196011c05783d90c962d6c5b38b370836107432e87ef115a222405082d7022e04ac64c40af91521d94446823511d9011e06580b5015e09dc00386730c0213c431a87c7130e1a9c02381531151032e06d80cb079a1f8a065c0070ce6180427886350f8e261c05a80db1afa106c3dd89e7083a02840ea8b7105ee2cdc3de89830e4a0484382811f019611b42398513123d032e0658d0502570c8c1598678823f2cdc5b5811681b702d40578277000e19cc30084f10c6a1ef44c187c70d36261c0ec80d70d4e35a420e842316ea05345b588e302120f441f183e10986027c6b5832706fa07040bc88ed11de23a40ab85410b160c7a05ac0b5078a001c339860109e218d43e389df191a35043b28235078e218205ac3c5075202bc13b80070ce6180427886350f7a260c3e386d50d36277c4c381d901ae35a4023841d08462dd40a6810907a20f7c1f183e1013e047c1968d83025602d40a988b10d52036c5188177096d055e04f8c4682a7001c339860109e218d43de898301ae2dac3e3869b03b22dd44c3841d0daa277c3dd89e712363604364412b81ae065c16287651176296445e411f87be35bc4534047800e19cc30084f10c6a1ef44c187c70d36277c4c381d901ae10742118b75029a0f8c1f0809f06061c1c38480471161045e3008d630eee197a057c0070ce6180427886350f8e261c25780af000e19cc09b8117023e21ba08bc0070ce6045c08fc3d91936107208bc88d1936348a057c0070ce6180427886350f8e277c1e280af10d621a45808764815f0f1400386730c0213c431a87c713be261c3dd89e713820be40578b370836107417d81d511121fac4488ab30d2102be00386010ce613c431a87c7078a02bc1e3885710a61f8c505884a815f0f1400386730c0213c431a87c70d36261c0ec80d7083a108c5ba814d013e02bc43588771ad902be00386730c0213c431a87c70d36035c0ec814d130e108c4ef82fb05061d94444409b80da) (ReplayFast.packedGroup 6 0xb431687c713be1d945ad884f191a05ee11a886082eb0c5c10f83b3076a0abc35686cb0efa05d44d389d482670f1c0bb802d003e02bc38687150e2625cc4dd898f0f7a04cc0bd83c704fa0c5c123872501ba140c5eb820b190612642768b0713da11f4125823a82f706d4538870f00a20662099c0dd0a0605ec099423b843e1d441d983b50b5e13f45b6421f8c9a193c52141338c42082c27689b90882087c290866b0b7e17242e5813308ae012c231421f84f6064400d8011003211ec31b843b087e162c5748778841718844068ced05322bfc29081f1136905ee31084c70a4a19ac0998013001600544c6847a815f0ce45ad80ae82ef00b419c801f008e104409b821f004605dc4268bcb041621720bbc411003e011c016821f004605dc1e3820f09ea00b4208833902f505de19c8176843f00b400f84110476087c19c801f082205ec4a68bcb11a505ee30f83c7066e3374253852b0a1a170c337817b081908ee42688651ab225d4316421f86720f1c11481770be6087c290850d033a0a1210fc749179633b20bbc3c702ee0cdc0f18521043e2ca2114c61f14e2149438781bd043f19ac179840c841f0c5418b88c2821b04344a94177878e0cdc29089db0cd500b601681771171082e27b83a30c8105de016884b02ee18843f8878b0a4204cc3354177805a212c00f88a7078e22a418e87f111761e2c29081330cd633742ff86150c3a22dc45f88bd09da1a7436241338b86172c4b88538805b00b458c410b8c26063a05ac1bd081900b61e6802d02ee2192016c0b50c420f3431687bd07561f1c381869b005a0314099884710c22dc4115810a82671884193837d06a2218410e810b96761d3c4bb8862805b260c27883cd10ae214c430802d078a211c4278b7f0b222ac466f885d093211f45b8822b05f6042c3a7402d891e188413b85a5005a337c42e8a2108821d3c594840b15fe2894587806d17ed02d602383cd109a18b43dd89ab026e082c42e80b5141e16cc430884d0c0e15042c5856b089e04ca105c3cd0c5a1eec4d1801f0d8a0f1418e884e839301b423141b586ca27fa0ccc1f115fd047e57f811e824304740908640821b22fc5e588d88197100c1b8402d864e314c1be87e8804313c44ad401f80420624208810d003e0ea41e7401f808e00b4065802103b20434460820b11b6035c24c84ed098e17140da8199114a087c209820f0196076410584ed008e00b4492893d103e093c0e482d90a1e1d3400f421f83b229b4107410d808e066401683c511e60f4c50288da804300b402388670332032c2768499098e249449e881f079a23042e280dd036a0f1c47988a507aa2d6c18b87150e261b0c4dd849f154e11f4086841515b62ef40108146821b011c01688f316b625ec39e83d311b612bc09b821f039e043210fc0471a46083e5eb88868333032c2768047005a0f4420889690332230410f818903b20b5c105841311b622941e78963013a0cb411a84f90eca072438a8713110e1b0c4c78d691676083a10fc02d008e25a4065849909da18140cc88c101ba06d4492893d103e219c1e388f3114a0f545ad83170e2a1c4c54886c31376127c20a8ad5028e2a9c23e8bbd0043043c0104199819600b402389690c0a13b41e8821f03b2035c1e288f3114a0f541e988db064e25744b18199082608a44438591008608ac31b89670de61f1c31282490d360de40848d6884530c9c30284ed098e2e944b384570b1618dc3e387bd0d36260c24785a5029a26e40298ca08333032c24c84ed0c0a035c0da81d9008e00b449e863517da06643e387bd0d36260c0a681571371087e0168047042f0f34433420f92ce04246c141c981ba011c0168925127a207c11380b7049e1d945ed82d90e2a016c361825c819700b402380cb12b906664b188a50b222b5a065c02d008e032c4aa41538a3e1e42065c047005a03066588790805b032c2638047005a008c1e884af026e054c0e7841503320304086cbd7021903063378d7b018202fc0e487e5026a005c1764199808e09e401680cb02a60c940ec802307a20ce4469884d16520f1c19b4153826e12bc13c80cb09da011c016802307a219bc28a849904760374281821f0452131c3158bc50212043c0cc80c10ae20f545ad83170e1a1c543898bbd15b6091c4dd849f02a626e423e8021041b2e1444e4021867210441e781890042083416582cd056608d42e9420d813e0bec34f40c18cde35ec1968a8919e60e2c16f82f905da15dc0604199819609e406e84990a0613b4023802d00460f443378515178a04541d688d2803f03741f887350e661cc4039893114621c5400f8c1c819700b4023802307a2032c3a3894c8243169c1d140cb94e20a62016c27901ba140c19c83d1095e04dc155849909da08a410781d9082a0cec0908a910c6a0c5c3e387bd0e2e277c4c180e7033211f4016877b0a2613ec0658109042e02ba090c33b0c42083c0ee81d904f2037415584ed0a0612640da822907a224e449088650cde14541e3857107aa2d6c18b81210d1a1c3438a89d50e0a1c9412389bb0cc611f42ef85130ea213f41dc820d168603944b0433b841e105413c80dd055613b419d8a91062a108219dc20f03b2219446c83d3078e15c2107c2ab04f20f44105820f0842037424c850309da18843378515178a042452f82170676))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4c36241778346061c29b412f866a2b42085c3311655039e2958b3c81a7115c299405981a606cc02c40d380b2042c44280d301ce256c31089851a01039e00f8949026e0c9c1be8621103a2ad43ca8c57097d034e0858059110a034c4c28a5f01cd034e40e8ccf011e0c9c09780e680b32d2408588a310ca007c4a488d91242206c328841112b601640bb827b12a6128c290850d02da034c2b883bd0ce2172c29a40d38c26076464483d3063a0d7c38d89a30d9a1b7c39c83b1083a0acc1618675032e1f740698be4824318443b687690e461b5c1b085eb0ae5042e090810b036718843b741998eaa1a62085c12112b6207408f827b011e1484085412183320f342088651004604dc0904199914606644ad41af846a2fe20ccc8d908220f1c1e682290ae222fc4a983d318d21c6c4b98bf9046a25820c4c4d909b613fc28e41538a82309a060c0230c8102be0d9898a811310744d287b680b3042408a895318ca270a023c239181d00b631b89b30d8900862e68534803f008402380af10ce076402c88db011200b4460850312ba03742788821127a007c4b188a5046a1d9438a897b12e61b0c4dd873d0f7a18dc2c58967033225540ea89b8815f00840238089005a2304281895d01ba13c4492893d03120f1c06088f3114a02bc4b18955062e1c544ef8235093226ec0e28aa7043e15442f74059808e008401688c112ba007c5e580c112a900b60238021011213c43158821003e00b4443895d079a219c1e281d901ae23cc45282fb08321ce439e89a30d821efc02c874302a6258c2c886370c0a2aac0cc895482a7249449e88db19f20c74489402d808e008404484f1003e10444ae83cd12c6219c0ec802d064e123c2d281af05ea106439e86c10f7e35a408481c112ce2aac0a941af878a0df419383cd035e31743128ba504d2317c20741af826e023c04a81fd171d00b6010802d0111054e2c58636805b011c3158cf911b625741e6886709e202741e288f3005a054c4aa41998b2e123c22a8b93195a119c5c88035087102260108047011225a20c9c5070a61055e60d8418821b113c650410b903a25c44da4089808e3312010c047198a0082016c01f063a04544fb4021805a02240858021021a1cec39e897307561b0437888111ad204240c9862102ae297c2df8409080623ac5ad88b9064e070443f87110b2e0bd444e8957112608ac1f3419381120084016810d0e7a1b046b4819911a616fc08a894d02f33374675410d805a0224010810b03b2007c20c82f5102204340ab8a5f08121c42086c10b005a0764044802101ae0434469861d0b7e181c335851519d633740c9894c82af055c39e87bf12b2180c0bc4157805a035c0ec801f083224bc4ac8603113a255c02182f70b1618dc3e387bd0d361b544c183ab1ad2053459d8b79058a055c0d78196833302240858021021a1cf43df8cc912b205e669a8636821b00b4044810b0042076400f841919922564469892f01ae076444e895700860bdc2c586370f8e1ef434d8983075635a40a68b790222055a085c08912b5039e310827b094e14ac286866f077a070c00b83310a9e24d2044c10b0c4200b40c48411011216fc33585210331022601681890216337c08684f10c42035c0ec801f095e104409b8cd508ae05e4045808d092a06642908b29136a19ac2e480a5130a118c1938441089a039c5a285fd0112125c25c87631306261c34d87bd0832053431b82871106162c44041998c420a24193832d079d05e6208811f012207f4142852108f5047e310811e821b042c310802d01ae062413d852113ca337c22b896512a6207431084af0a422ca414289610cd6102c57f85c90b9602944c288a308c6110422689b9168a1d7c044898f13522212085c10d036a2c440cc810b11a205e446b861d0b7e19ac290874882f3232c278802d01ae076400f88d50b16222c31b80430f8e1ef44c3869b130610646b4814d13720bdc0898156821700b40ec8b1109e2035c0bc84f1005a007c105831d11de23a408a8d690d7a1b0c4d1810b0f8a0d6c2b18636841713c401680d703b2007c4fb8111022a24b44748951129e162c44d863714061eec3e387bd1346261c34d898307560d7420c814d16f20b4c0ab4199805a076458884f101ae007c0cc88cb11a2126446a83c51116229c11a87650e2a25ec36189bb0e7a12e40eac4470a090666278802d01ae07640cc81798c3a16fc335852102f21264676419983320c541e288b7117a045417541798a2a14840bc8cec833313c4016801f13ee04544a8894f078a162c44d8199116d06d62088176833308d40e2417794e2149430f866b05e605d405a870e82eb149453884c717c6129c1de850c821b00b400f88d919be04344a983c509da04543098571063a27da099c2530c2217b42f48a93175615ca073c44d001e153a016c13310be05dc1e38133005a066413e874706062d6c61e870d048e140c1258d0d026e12bc5ad87151376039c361870d0e4a037400f889d10fe2dfc50c81d502e906660998021005a037428184af026e0f1c4758b5b062e1c3438a8973048e26ec3de80e70332092c4ad8637043e253424c8a21189a255a0ccc137095e04cc010802d078e23ac5ad87151376039c3868725062e037400f892f043e0ed4675816d050504ce09981770c4206643b788648333) (ReplayFast.packedGroup 6 0x3cc1e68959064e0f1465b86210a422ca4251842081e7240c0798431003e251c07784a5003e12fc4a3443181e6259c481884113a600ba079c967120603cc4a38381803e0022079c38112ca240c4b38673064e2064218810101e603ec3bc8863108210dc1be823d04c210d436384ef12a230e43138c5e886b1f1c4c38434886f240c1c08965086203ec42080f310c6220c0ec89670ce62aac450895f1a46164439f44318702259448189670ce62aac21b8841034e220c450895f0b2218cc3e3898716ee10c221bc38112ca240c4b386ff12a213bc22887c7130e10dc1e6886288a30e044b286c7120510de1c089650ce610d63538431878a23ba210c5fd08162cf42a7801703050e061c0862b16a62f7c4b380071205105e1c4832f04c235e453740ff895e007c275802f12a21c3c4b340f381fe03cc4a3801f10810ade37b82b6882b2e0c40c83bc87e320641f0c4ef12a22e0c1dec7910a3e0cd21ddc965000e008a1dcc3e509b50eb6315839f1206001c5a48966874f18ac02c8840804b19cc0ec80d50a061b1c61f8a91039a1f1c1f183e10632277c34d8345004a053211fc3df047d0e8e26b84d5021e114a1d0c0c91ae1045e2758116873301bc2cf82a6872f140c25384df0d6a14ac06f41878a12061a01cc03908990e363ac895886cb140c18b864b0ea10d0e2cc8cd30efd0cee254812709c90cde62081e485630e7c0f040fd81fa2102059c299005219e41da865d0b5a081c05982b0866b112c6734325822a105a181c8fd10e224144178903120213bc02142f98bee15d2018c0d3006213ca069c47b0036004400c8439087a12f2018c0c5091e14f41758535037e128c29084bd1042258c452844101a6236c17c88c1046a0c541a18713131e15642ad85410b12259c5e189690b22221c51285d90b8227244e8803085f3123c29a852101a6236c452851f12aa208429e82eb039e06fc07d83c9078a0d341a78845120e29944798ad3011e0bec609888681a7123c29a8521114a147c4aa89631042128c29e81bf01a6281407d834d069e03b44b48845187227cc27788870086259a069c4a3097a110424785350a4222944b188211972147c062853d05d6230411a80d3110e0be40f089690b220d144c88c0a85f310ac0ad88f1074d034e247853d0a6a06fc2d282ed07060e2401880d285db169451282c7187201bc122801702050b6e27982db097d0bae0d082df897e13cc26942db8be60a22165c2cd08fe156a161c33d068a0c5c06a88dd078e214215fc64b15150a363e386f50f7626ac1298281051a113c67242ab8c0e16444e28acc8327164431b415d8b4224040ae811d120e19141c688c515c622ac18a8503074221c42ce870d134626ac5cb89f111fa240c1298a930a820a043a5836109a219643a8415d82ba064c635876e832722cc0c942978a0615042c689ad0b35064e47d882f032613b43a388fc832723fc1cb88c5115623ec0c9882e83371764226800f007e0a941788274832703742478bb7172e119c22f88fd00a6110408a849913ad05760ae819b1155029e053808f092631720aec5a10c8a0a5c417815d0ede18542d5879f03250a5e3a388ff091e23f42d080c50ede2edc30d8467118a014c08a83150a7a073c570428387d22012110c70d048e2f220cdc8ff15c60e5a0c9cae305050516328802312dd03f6003802f107a19cc30086510fc220d441887df052e088431987c70336209407e88231a9a20a428b8145086e063413683270c4a0d3446641458dfe064c25f40fd8336001c0178221052e1894315841101fa1bfc16589f3079a0e9a07ec825000e19cc315802f0822031407e80ff065e20a41d38145104d066e003802f0ce6180411086330f8e277c41f82ab05ae03140c6819b10510aae41e859f052e001c3398601044218cc3e389df0c4a19445c88455156a20a415580c515b220b40c9833285570aac0174221805e20f414b8007082219442c4822110520afc1618b5d05950b0e3f085c112e20eba110c22105850afe003802f107a0b0c2c48411067220dc01884f284370afc10d42d9868a0cf406285eb197d0b2e07e82d6852f0b2c3e3883d130e20ac1ef829685a7188c25085fd065203b2165c82b000e19cc300863305960b4c41442d7897e131425084a5089620ca169c007107a0b0c13b83df0aba19cc30083c5105a0ebc32586eb07310b2e00386730c0218cc41e802f0ca20ce4165858905860b4c0c9c48f075e14d40df819285a7104425f83af034200c2165c62308aa00bc25086950dfd0b160d18623094203b428b83290bf900c6247803102060ebc5328533002e02ac05289790af633da0efc3df03bd0b0e1dd88248197188406542ad863a1cbc391835d0766092415642b3862e272a155c4f3106d04e6310813906e109fe1a782ab007623fc00b82b30ffa01bc13f42b38c86040a155c34f08690a661f583b305b61972143c5990c3a331a141c0df0a0622aa13cc5211369097657d8636849f18842cc8a2c84970c1c17482a0806b00d45e842138c3a084a11dc04d1ab9087e480888f045621c2109c5bf0b0d082e13385e083ab1de42c58772836b11a4230859708ad04d60dd81348367292c47641a39012256a0a0c21104260dc209dc1f703ca037a09ccaf115fd0226044813b02822012044c089083a04e45004197863a)) (q (ReplayFast.packedGroup 6 0x1e7413c80f30fea0144027804d10220f843c4801f0fc22e8c1c487f10fd20eec275817510190eee28183bb0c690f86018881087771f1c4ef849d1029002600a800b0026207400e80150016004c3b88009178509e600a800b0026007400a8013001609e43c487f5009e01341dd84150f3a007c3f08ba30fe20054009800b04f21e243fa83bb082a1e7400f87e10ee203cc1d4808b07c229bc3f4847b12de16fc40a8c8500050f861f080130bf611ec290896f0a1a070c2e581ef0a71105600a800b00261dc41fc83e1965211ea1ddc2790fea1dbc40e86730ffa0d9c1dd87e1070a07e41e58b2287771fd413c876f103a19cc3fe83670c0203cc027804b07761fa41c18560877b169415443bb802a004c005878909e21fc406e8317102a16441178a510c6d09e63fa80150016004c13c881d10222d4c31e879d000e1dc4004c00908f509e600a800b002609e400e43ad8b1e323a13cc0150016004c1d682790f390eb63fa804f009a0eb41b78429075d0eb621583ae8577012c02682ba86cf1fd4005892b06f6314a1b1c04b009a261c4ef841d17ba2b62178c3890fd105d62928b2081e71fd4049809101162bd40798175009a013c00a801300160cb41bc83f30f3a024c048808b00a20bc402e801f13d2159a0bac04d009e33cc41080150026002c196837907e61e74003867307a20bc402e8833078e05d43ba42f1809a013c6798821002a004c005832d06f20fcc3ce80070c0219cc652804b0ffe200c02080df17460e240a187f10fd205143e38d4d0eea07bc51a41458c02014402586330b121e7a079c7f5009a013c048808b01262bd467986250c36189c07983d107e60d9c00a8013001617fc0a283c70ee9051641080150026002c3ce881d0ce600540058013028a01744198175987e0f143f84145903a012c00a800b009a004c0b481cf083a1cf43df81d50c65050e00a800b002603fe1c0878881e71fd4048808b01262bd41e18627101a186c40e80f309de332c31280030be601340278cf31042024c048808b002a002c009879d003e159c07f837d0fd22f9c339858f0c721f1c4c380150016004c3ba81d9023f348c34c40ff802a004c005879d103a13bc3ff880300821fc41e380250ee903ce665861b103a189400185ff009a013c67988210ffe200c02080150016004c3f0838506fe0e243ce87f10fd219cc2c786330f8e35343ba8c67005d015e00a8d0e8007015c4ac800313c2240a010c503175d00260a285210041000e00180f312ce0bc41e3886312b2002445e8057126e247440c881712be32dc0a184a3110612f403783bd177503ce00189590ca200c2001c057000625941dd83ad0c81000e4ac894700ae04dc017896705e203cc0018863023e235c0ba80fe823f256408f805681ff002445e845712b2015c281856d12e61ef407f863685e3104400483cf0007015c0018958833714844b785c30b96274429c40ff882a257a079c05712b2206407f84eb13a225442e18a0e80af066c4a3805701e6240a02bc05708561142176c2f30919066e0cd8841001222f44af88a1046a1d920cdc009117a10d44b2884109e2140c4b987bd0c6e162438a86c312b2007c48184af00ae257c2c8888307060c342478451039e2b54029819b1761015e00488bd086a2594420850300ae220c176894709e20bc431b859112bd0bc63e389df10820bb44a38009117a015c44183630ec90bb602b8883001222f421a896510822564281881905da25cc3de895f0b220f8431b42ed9142002445e8841044e2a5c1a288ef01aa0f1c431405785da240c02b80f39082002445e82f10f8e277c07988ef078e218c06a88a104b2257a178c43512ca114c3398009117a10d44b28503086e18d2079c009117a03cc36942ed878623bc02b8841001222f44ac845103e6218c47284530c961c344f3881913920c140f48503091e169429a8c070a2a16cc1788665196e2b1c1f484f305da235a229c03112b111461d78958886f210421a896509de2544250895910320ef425e4057928e002445e884112be10d44b28437003e240c27889590a06206445082350eca1c544b986c30f7a18dc2c4830d091e301c02b842f0cce0bcc62e44379082007c481843512ca256400488bd10320c3424785a5086e159438a86c3075e015e0e789c915aa014c02b44379082007c4818959001222f440c8d5916b6235c47783f318c2272421744358c5621044ac84351206007c0038031128d10d64ac8a7f11e110c6037812d15fa28240f244218c422eca1f8c61f07fa291a1d3c3e90dd50cde249808f0b4a3172114c383061a2cd4310833681e7228411a895e80130f141e489030012001c4b38965077623bc07988d711422efc42083a705f625641e6822910c632244a840098792240c477895907e2251c00f800912ce32dc2908790882b164463b888287e3257c1e4890301e6235c1e9831d084203ec42083f10f76268c362841512a10fc61e4890300620fc436344218792240c07988d707a60c7437f89510842210436284ef13461eec3638030884303cc46b83c91206181c4e984bf098a17ec22084891106164421087bd0756156c11588a0884318cc13cc6730061074632589fc83131ab41f287830311044608881d1028d03ce1e489030842251c00f884101e6256408fc819023e07dc13c8cb68843) (ReplayFast.packedGroup 6 0x12e2ae86288013002440e805100961684233404d873a2672020c315139608d45fa40098016004c00a80570eea0104004860700ba208433987fd10220f243f880b1131625cc3de804d009e18da026c04100ba208433987fd102200540058013009a2784419404d80a20134270851f08f5013e40a8589009e012c00a800b0b2209140a287e880bb015c004835301260244009807b102201743f883c508f6060c2068521165217cc286405d8012205404587e90b2216741178713131e0172045c0ff102101ee00580150792091403d81750fd101ee00483c90fe20c5440a87ed13961c4c4c782350b220176004831500a2013c2af8555103214fc1094057802a002c009801d078e002400a800b00261b9c18e805d00ae0314020860706a6024c04883cb079a1e7420687f10ce60f4c56c87710e1a25cc5388a5f13461ef440681d50d8a18dc3f084eb19fd017602080930122022c00a800b002607bc0f9805d0f3a007c33980310acd015e020800906a6024c048804b002a002c02680130fda0f1c1e5879d081a19cc3b88a7114be0f3440a81d50fe208d45ce81631065010603d83c700ae002405987f101e60c5408f800b002600543ba8a91018a181c31a880300821ffc11f87710116024c04887c713be15b42b3814310aa11ea08fc07b0ffa002c009801500ae02cc3f8800901e60c5454880b107821dd2058c0c50096013406a8a290fc101ee004860701e602cc3f886350f8e277c00a800b002601ec3c480b10ffa047c2b687748163005400580130dce002430380f301661fc431a87c713be261c3dd89a30ffe200c02083d30da62b6405887b70352107208fc11f00ae07cc00a8013001601ec3c480090c0e03cc05987f10c6a1f1c4ef804b009a35643f0816107361fa45868814823f002430380f301661fc431a87c713be03144c5407b802a002c00986e70012181c07980b30fe218d43e389df00f6031456c407b80ae002c00980150dce047c3ba80090c0e03cc31a87bb1346022c37f880d030a017408a8197000a1ff43b881f30bb601ec0bb41858096013452e411f8012181c07980b30fe218d43e389df130e0c5402b804b002a002c026801311ca1f8454880c502c6073c0fc8c6d0f3902ce0458093012206142b382790fc203ec025804d02c6004c00a800b01661fa4004860701e608ec31a87c7130e073c08f41438122004c0a142798012181c079823b0c6a1eec4d182bb101a022c0498091032e09e215dc23b0116024c04881850ace1284668861f1042014402684e10a2a03cc004870b0c9609e61e28af4830b061411dc3c90ff9061600f87e10012181c07986350f8e261c027804b002a002c0268013078a1fb437383d31946107456782f5039e1fa41ca82a1069e05820bac04f009616940a2c30d0549050e2798184820f0c5401040f38012181c04980910116014402580150016013400980f30f76279c0a2878909d613c440688110fc2138428a85251042074457a81430ffa0ae40fc839102c60f1c083414580ae20540a280ff0b221fa20a2c0f30f7a0eac3e389df002a002c0098145106600240ba84bf018a03ec4c587f082eb128c23d4145809a12845c187590882000c2a0855281e7002430380f30c6503fe028804b177103ce2c4805100961e7c40840b381f60e5411d40098fea024c07983a90012188404880ff081e332c410861b103a0054009800b0f3a19cc31280030c4e02cc3638c0105e220ca059c7f5012603cc1d480090c42024407f840f1996208400a801300161e741ec861b103a19cc2f9808b0f8e261c05987f106fe017400f8ab90ace2f9c3ba40b38fea002431088210c4e203407980150026002c07f879d07b2186c40e86730bfe192c3dd89e70cbe14643128003189e1f1c4ef89870e4a200c020831701662b6465383b5083613bc0c58d1681ff0f2c0058013002a1dd407f83c90fe103fe07f82bb0fea002430d881d01e6189431385ff002a002c009805d106623944b987bd03aa18da07fc7f50012186c40e86250006189c2ff80f3002a002c009837b07060e143f887e900ba20cc1d6400981e600241b387f1062e09e43fa80150016004c07f8145103a0b041c2805d02ea0f2c3ba42c18fe20054005801307961dd40ba82bb0fc105d6028801500160134009813701aa2a444f48832828b00245a987f481ff03cc00483670fe20c5c13c87f5009e0054005804d00261e2407f83750bf60514668880d09d62d4c40e41458fea013413c800906ce1fc40798317002a004c005878901fe012c0a287e102ea207454880c501c605840f6877482eb013402580150016004c59c801c828b09e400483670fe203cc18b80150026002c3c480dd15221dbc40e40ff802a0e141c3805d103a03742788a90801309e407983a90fea024c048804f002a002c02680130f3a0024328840f06f20c4c2fd83270fe202cc07f80150026002c3ce80070ca2355c30080510ffe200c020804d13d220cc06f8389175a05143f487751a9a1f1a059c0070c020f6432587ff00822a4431a87bb0f8e1c944f3898713be19e420d86d3058202ca004c0150026002c3ce82790fea024c048808b009e0134004817506ea0d8c1f0856686c71fd419387f10a06002c079804d009e0dbc1e8801f0fc20d8c3e3863509d634e440641758012005400580130ee2))) (q (q (ReplayFast.packedGroup 6 0x8d4475841f0b160eb41c8840509ea115a0d8c9430a0611244ae801f107a06c419f8713131e2274675895719ba08d459d809083630c5418b88d311d6100c55441799286038c42f808110fe00ac47f835512b6255c688889d01e7250c281844912ba08d4159870d0e26091c4c78b3b02ea06a404883ad072219ac27a851507820bbc0598ceb19ba113c189899f179102064a1835512b60204071885f1a22250c13b831712ae224c117849d038a1c4c25980d1931e302a040cd1300560d544ad8c311286140c0408637133e034456c83570641034628188ff08922574040863709d6007c407892f0e1a1c4c4d1895701a213f446981b1075a0c4c07940d1931e20f4249806b01a22cec0a140d197d60c4c233408184ee224a015c08106aa256c015887f1286140c14089431126130a040c35512b600ac4a184f101ba140c186808111a60f2c1c1885f078623ac472871512e61b0c3de84c30b1234d40ea814508ba01441ba80531245020606e850301a225740bc84c319d6255c44e858b046a293438689a313ce140c1e188eb0c960fa4245800517960924084894d07c2129c2d98015010105e63e389df1315034618a80dd0a06262c4b980d10f7a25342618d35012205e2114cafb0985034608a84f10e1a25cc4d182470f7a27bc1b08af90986158c0d4402b86aa256c41e802b10fe0e6c18680d10452234c1de8a5b0d6210bc677809702aa169450343bd861a136c034833709290e361a1806909b50c4626d842e84530e6c18683cb10be03444ae89430ada1c344d183c311d6122c124806f077903464a183cb10be038c1cd822911a6034430f8c4103ca13fc1f883d100d22014084816881a3250c4cf895701a20a362c5837881a3038c28186370f8e277c6b0402b907a250c1aa895b0a0609dc01580d1133e224c31b8281871a1052068c9570c3e31040f283f106220a044698d1312860de43e6849300d600e4230844f01a10a061c28b3481a31644281828d05022ccc31b879b096631ba015c3cb0a0609dc41e8893005618dc4cf894309d6344c4ab895d101e24bc42f80e301a21c34389898f078623ac2a188d3070a04b429783131496150425883648a871c344d1848b000a06c41248109028609d20d8c713131e1a5c38689a31496111c0d8402b84ee20f444989571a26250c3e389df0056267c06880e3082b0f2c42f40d1949a0d0446983170c1623aa015c7bd07561f1c4ef8d13101e245449782230ab615545ff8ceb0056110c2a180d109f225f21c6c7c713be3452079c3150c3e140c1e8835d0f6e0924084838d082a17dc33480f28a7704a41b74533871207541cc451d8252025a1aaccc512ae14cc43f83550c56001c47f853310fe22741e1827d107a18ac00388ff073a27fc4a682b30e1a268c5eb851d11a514ce315800711fe0f0c13e83170abe0b0228ec1150009146607d86fe8363094c18a850306c22c540d88a8119220b5404f8c508a2f12840c285fc833708d452c40098012066a218c00908610fc600483f084530024114413b801204ea162c00905890b4e00482d2866b002419a4139801204e2116c0090459144e004874080eb002403a409b8012026a246c009091909be004826e8a17002460940ed801203b2282c009187114060048c5683d700240f540f1801203c2185c0090615079600481e488ab002422a44ff801229f227ec009199d10d6004843489f7002433b41ff801207fa1e0c00907810eee00483ba86f300241bc44f780122e821b3c00906cd13d60048a2489cf00245b744e580121f4221cc009087110fe004843e88f3002423c44e18012292221ec0090879136e0048b0289b3002451c44d380122bfa202c00908090ff600483fc8613002418444d18012271a265c0091391025e0048096899334e409683851865130e2788636808b011436744b7801212a423c80d3005d12a60048479095112b60cb811513f112a600f80d30f1107262d2849303910fee0ba814503aa024a00ac5150cc9004e00487a9087210f427884bd0f11002e2e183fb0ce10026009800b002a00742478008893f18040034003951a000a176c55d05d90cde2ae8336814f1574053420b8416000a162c2c500050b4e16980028607157418143998732000a1a1c3430005093e1278002850f0a1c00140358aba00d224dc49b000512566118002891b145c001447f8aba31720e0c1c1000511ee3bf800286670ccc001447599c6000a239cc3500050c2e185800288db27cc001445d99a6000a22bcb0f00051156681800288a7157467d445195d2000a21bcb91000510d63ad8002882b2c7400140818102000a1f3c57d00050f862c2800283ff07fc00143c18e22000a138c27100050eee5d38002875b297c0014391980a000a1bcca3300050d9e547800286c72e4c0014313971a000a178c3e700050b064f8800285772bdc001427995ce000a13ac693000509ce3ac800284cf099c001426d8af6000a131c263000509a61368002847f1154001423b8b82000a109c54d0005075613480028353187400141858c46000a0bbc617000505d62cf8002828b189400141438b2e000a08fc55d04e503fe2ae827481e7161c00140b38b02000a058c57f0005024e2c18002812316fc001408b8af2000a03dc55d0b8d01762ae854e80af157422b405192da000a027c5950005) (ReplayFast.packedGroup 6 0x68c49c81d30c8a2f0c00388f7073a21dc0db893283a7068c2d08938831f091c4d584d50bd2063a0dbc48509020a5a0d1c1a30a8224ca0d1c8951266162c281818f0f360eac11a8b3a80570c3401541978ce60f7c59b418f890212142b54189862e07120b9c017001e040a0b8c1e504ca2a8c5044051871a01420b7c185047e1a520b1c331192d057e193837d06a1049e1098263050d03fe0fa8cd881cf0e24037845481a307541c1830d15e2136c1a1402b87362baa00ec01d12b600ac45c889d078a281400e895b04fa034447f8007005622e40118bbf107a0f343c7895d016621fc4698a03058102ce13b8058803b00ac45c801d071d026611f833a803b227400e895680f7283431b401d80f621fc01588b90166234c073832110be03fc41e837f024e057c07b80e9003a0264301860508e604b44a64099907a0dfc193822b0b220bec04c828b0de61bc44cf873d155e0f44204840b08322f4c0e78afc8133250c41e86210456164417d880f125e09245d1812d129a267c0b180990c6d057e09389430166234c01588b901fe20f41bf80e70642217c310832700f621fc115859105f6203c4978d3f129a267c30281630c6e1bcc04cc5150f8e1ef44c386f507560a4431085910cde19ac04883d109a615041288419013208c40af41638c0a13ac31b86f30f7609241238d211745049e05988d3005622e407f883d06fe039c310832700f603ec1a889a119d6128c487813d045903fe05988d301ce0c84310807b10fe0bec09b878f01fe10641e883ad0cde010c675852b101103fe03d887f0456164439d873d07561bc44d4809102860bc2073c07b10fe164401588b912ba19cc30086330f8e261c69440df812219aa059c02b1172349c01588b9016620f414780b3107a007c4a1807b10fe16441aa84c705f60c7411583d30d4a0d4c01588b9058a0c4c4ae814304e102ce03d887f05f60c7411583d30d4a0ea430383530b22104401588b9101e245449780df075a0e444c0840d059e0f3442f80ff06be0424059805305221bb437786f10e4a1bf41d5873d01cd03fe11582fb0e36268c37e86df07561ce4073c2cb0f4610640e981db13ea193c0b983b481670f341008163069a05a203dc0d101ce01ec469860701be00ac45c83c501fe34dc1a78395064202cc037816702d63084093820100ae347a059c175075a02441c8840d09ea0bbc12f82a908b602ca03dc02b117203fc07383491a6e034409281c10c06037c310807b0bfa12ac00c40ff805622e40738137072a034447f832b01fe0d4451180fb003a05c44ae816f0c4229bc20b806903d505be073802b11720e5407f835101f6034447f813702e225741958a23003a0f1447588d30646181c18e89570b4a01bc13782a70722092410c858b06ba05bc4d1861f0f76267c31b416f805622e40738395065603fc511801d01a223fc1e288eb11a60d4407d8957026e05c44ae89430576162c226831d0c0e0c8c125816f0f76268c1ae8249043505be12586371626169428584690a5a2a0c2e8866a81ff00ac45c80e7072a0cac1e280d10bf217d4193832911a60074303806301be092c15d80ff05420a9c27a85cf1805039e4ab883d005622e40ff837d11a6039c4a681150c56068c30380d111fe203c497818f12ba0f141e688eb0646227442f878f032e32241aa872105fe0bdc2c586dd012206a40c4866b02de14540db418f822a181c33983df0d8e1eec4d1818f16be0d6c22785b3049215a40ba80b281cf00ac45c80d111fe20f400f894301ce111437f42c58c0e18ac33983df083a1cf43df86c70c66162c162432180560f3445c40e7805622e41e6802b117220f40ff837d11a6349c42f895701a223fc00f894304ee0ea407980e712b907fe06888ff107a09dc01588b903fe0ca411e83c5079a23ac42f832112ba19cc353873d0f7e0e9c1e088d301e6255a1e0c2610c4e317c28243a78c56068c3634321805622e40ff83cd078a034447f883d003e250c07383210c422ad2190c8ff12ae23ac46983550b16084c15d40e7802e187c67580e70a560c821aac607107a18ac4a681a30e32065a0ffc0d111fe20f400f8943005622e4222850103fd0aee0ba83ad07220aec20641ff81a223fc41e801f128600ac07688b881e7181c339864b0d4e1ce439e83a70f7e162c49d40d1948200ae1aa802b01e633ac44e88ff12b6034443f850307960f0c4ab88eb046a0c5c159870d0e26268c39289e7131e2cec1bc81ff12ba234c32583e909160ed433c816d055e0ad45c08b3d0dca14543d285bb0cc90ef65f8855a81a3128c44e88ff04ee0f0c4ab889311d62a5c25e871308820342190c1c30cdd0b662f8821906e10a061098145065e17f2079c02b06aa03cc43f895b19d622744ab88931906128c25e8a79088217ac6058991139903ce1aa895b005603cc44e89570a8208d42c58ceb0363128c53c41798a06162c53d825881e700ac1aa895b0822140c19c880f122a24bc67584a301e6217c0bc895d01be20f40128809197213cc670827282f3104419c83ad072213d41e78457080903ce44e8957046a33ac25183c711d61b4c386897313ce1ef403a81750822140c1318213050e257406f86730c961b1c1f388088103277c1d582d880570d544ad802b11fe020443f81790362267c4a185030892257444e895701e6)) (q (ReplayFast.packedGroup 6 0x155459d853f06750fc60f481fb012d0f860ff80de870f0f8442d83cd070e22d21f0c007005e06541f086c70f8e261c33983f10d4e22d41e288e687e3001c403890d00060f86277894104620e7e128827c870f001c4a28673078e239c44c82351a0e063e118818e8113001c33983df01110d861188466814f0f8428181e1073e0e1c1ce8839119e21ec18a82c104a60fc438689a306c204543a3894080e308c422f8467014e01c21f8c1e1073a21ec1c388cf07c216744a243e783f210ba1f0c5a1116a0e4c32243c18cd60ebe0ff8194875301b415243a789de25021c6c5ff0a0618141c688c112aa07dc193837f025a278a1c6c5030c0a23041c68954872304b41c281f902d2132403584db155d0e3e0b281290a610e3655d832706fe2a540968d3f186603a431d437984620ae21bbc231028609c415cc1fb03d20ae2056c4a1030a08fc26f814301590a16315858f050a18da032c35b1296013c0328867078e22944798227062e258c2c881c4809f13bc1188955009e09f2032c50300ca25cc3de83550c6d019606a8c9500c90d6e452801f120e0d6c1e488c086b70d54113850309e218dc0cb87bd0bd60eac4d7896286ab16444b1434980462efa19dc327028a17f206fc1a901bd0b4e24682d2804b001c3398381116a239c43d8cfd1131000e0018024866b000c4be433380061f6a0d6c00303590c8e0018b608643000c698431380060dda178c0031a310b3e0018bd48597000c5a140b7800602da162c00313e90aee00187b8855b000c343407f800601fa0edc0030ead074e00186a8836f000c3a941a380061a7a0cbc0dd14a2130a08fc211023d063e0e7827082df23e400c801b002212da050c24b08c1016e37a869b00b605240a6810901422b241ba413f8a0e17f2099c827003e223a090c637055a1f1a08ec1e9012d045e11f845e81b708c422f40ad8462094411f833508bd021e12583fc810b0a0c056827c8007036c47b8003006207d449e81db0006020e018804f84a212842ba4003800600c6118827c8007013c018893d01b623dc3398003034622c4238846f08d6021c0428083090612141e683c503b628dc47183d90cc21f643e989870756045c07d86a71069045e2628933088215042c5855281b7000c0d182ba809f00c449e8003034622c400383c911ed00c6001892d0c1e068c4588483090a120432880311272008c5028bef177e232c47b8835022a01641298121078a137447183d3026500c60ff8003125a00c406d81170f76013a08bc60f090612040c740db8006068c45884eb09de24a441a80fb0239013e001860f0c6d00c600180098b160642001c1b711ee05bc4588031095e007c01784710106021c042846b08de04fc0db88f7009e000c0b788b1001221dc018801f106a11c40418087010a11ac237811701b624f40cb88cb0b2208bc5394197847e2f34228416f832e050c0b74197836e23dc0278003090612042f9818503520514496893d1196065c1ef81170fb21f5c49487230dba2e7c41a80fb097d05be0e9816f125a0b3c0db88f7009e0b2c4948933058a20d400184bf0c02120c24085fb092e129424488770b2218cc3dd824713ce13740cb8b370212232c1e8837f06e50b163008483090213bc16286c6859f05bc49681d3059624a40278601036e23dc2418481020203bc07d84b7106a0ca410984ef0d8e1eec25d85fc82df06dc47b81d3059624a411f84a10a3220d425f810101de05bc21b84a8859706dc47b84af0701074e49e80910cd607fc0e941178906120408b42c58f76091c26a8497097d0afe07d82de823b0cd4262404f836e23dc49c8007009e047449e41b7836e0aee1e488b08573025c18482998476176214bc64b053105c61cd817080a30e6c028409b811a026a015c5a5005503fe1cd80fe851f183415f41d18c1a0742143c385086104ee047813a850b1824229401d8a720072141c537003909f629a801c84e314f400e41f783ee00720fdc1fb0039078e0f1801c83cf079c00e41e983d20072128c51f003907e60fc801c8497124400e4231891e007210dc52700390816294801c8403148c00e41ff8a4200720fac525003907be0f7801c83e307c400e41f383e600720dbc143036d000e00e8673127a000c0e941b7834600740db823b09960eba0dbc48f0bb20c240f481d30a460a12018c1b71272068c49481f5003a00c433988f702860ebc265842d0476301a0fac933036e24e4004887703d7140c2c886330f7a0eac1178c1883b70e0449441d3803600640088736801300740d181b71272120c24085030012074c0ed88f70ce61b1c3dd824713ce065c32d88cb0bca192c0a284d511c624b4196823f06c61ad428941db83b6068c06841db8012076c41a81d311960ebc18a81a302ea07a426581f309f6099c42b80d5039e10ac5e78ada83b7068c0ba806f03d5074e00481a302ea06dc49c81db00de074c0f5c435073607e446582b902d60f0c08480c50506238a0edc83509e213bc494892d030a08fc25086ff13d232e40b780b9086e1cda0e9c1b7127223dc00481a3026e00bc0e985f3028a12fc46580c5062a29d40cb41d3840a274c39b81a30672034c2518333175a0f3a049c185047e024a004c031125224f40d181a902ea074c47b801f106a01bc5d88009002211320e9c93d03460de20dbc2c10347) (ReplayFast.packedGroup 6 0x1a40aa878482e325ac200809681870cc44b58171012e030c20085f306e505fe32583d916f905c60bf896b012d05860d3802e82ab0cbc53740ff871203fc0d88171053e055417940ff82c20e2407f84fb03f20f9c26d81b3849609c20b0c17107120a4c0b0836d07cd05861c4826503ca05a207fc3f70a7500ee3e387bd13be0eac52581b3080e22ea015c02b0b4618fa015c03b02e203fc0158cf081ff00ec0f6805187122c7a01dc27702e20a6c51f88bf12c201442a0828712a601bc10e8865007615c407f8949160a12640718161080e1c341b2896907f20a5207fc171095e03fc015825a81ff0e240fc8b1e80770a6c0b88389061608b43d38311007603fc5f08c60862305c414d83f304ee28fc0378b05052a05861c48a0903ca0582185c17100570844015429b8712049450481e506410a561c4812909f60f9a0d8c17107120a5403484db06dd03e607580f90f0905c614d838902e206c40b4429b861605c41c4806905360c42190c06f02d106c6185826503610c2e1c4832109f6109c29d41b182520db452d809682e306c40b840ff83ca0e2407f851d02c9096e12d894880a30c2c028432187120a840b882f380d20c42040c7c701021ef2178c1f705d7079c04b40b58c3e0f6c33580850506134c20282f301690b76252844b0879098e1098263012507ce4c982f0835b0c5430384ef16161b12002c005109618b43e389df062a21844e58848800b06b441181150c5a1eec4d18005078a213a0d6c1f310960bac42886730c5a1eec3e389a313ce261c1ef81370fc60f14427848b03a20a3c16e81ac860b04dc07d802e85d707cc11dc3c9109507ce31687c713be04dc0f9862d0f8e261c3dd89a310a219cc1ef8bb502361f8c190884883e7218442482b30786213a0d8c30503c903de1e283c911b9022e118808a81d308c40458845085a07cc483801f05d6252a045c1ef04e1013e11f8954806b01bc1dd400f806a003c5028968801f00a40078845003e252c01a83cd10ce07641be83c5064e013c04e84a30116312c0af80c5020212a413080e905ea2afc6498a9881d300d4014800f108a007c4a5809d0946022c625815f020212a4130837d0b4a0a8a045c01701d900fe55d8632806b0f2401a803f12960d341a382da807f241c0d88969001e21141e288f3079a219c0ec803f11b6003c4228035129612842808955018a13bc256403f806a252c1e6800f097e0d3c2ba823104fa09c410081fd011e142a01ac00f108a007c014c3c9120d003e014808b129606c44b484eb12aa01bc1ca85a5065608c42268467001e00fc07b823f02be00d2014c02913061ef411d81b112d203a431b402980de00a4220832b8b4a099e1188468842f2bf4096813b13c500a601480e9872a01bc2c48963036225a42c580cf047603a413188c9184205ac09d809681d306c44b489630b161624037839507320aa462584f501d23082067c26706b100a610b89630116252c492881f019e154c0148b78819f08ec0d88bfb12d100a62ad8b890bd2151401480cf096a1a2c287851103b508ee0d88969072a180c3028abb03aa25541938a948363008c4d8408b8116274c625408b81f60e54280832b06a20ca446f877080cb258c0d88065110e1044045894b003e21144a582310b4a01bc23488a5088208d4138850303ce04ec0f784f5012e219c2ec80e30476162c347408b8672229404e82350946107c2c4858b046209f413884f3197212f410080c50342110427a8345079e1764389823b131e025c2ac8d1f0a7e022c24d41b192c6151c3178065110e140c0d8894b003e13ac422895504621694037846908ce1104227823f149615043c68875154a26ac46d88f30ade0e2419684148363027425184f3077a031453b406586aa0ccc26689630a8201944a581b1013901961998963099a01944228b8f03de219c5fa835686670d5419b88db00ca2114208814512c608bc199897307561274479832d07420d5c1c3894a87430f1c4334387939e274c2518512866705141aa8065108a140c3de8637070e252c4e9809d094632e4140833309cd0cde1a98963045e236c5fc870d0e26268c34b83370742094c2c78b1508260a2a1d0c8db17f21c4c4c7841100ca21144b18591161a0e1c4a58cc107790e1e2758955030a08fc1cb809c866f236c266835514e50cce19783310ee1036e06d8336840f0c5c3dd87c70e4a261c4ef83b3083610743698ad907420b4410383330052264a19bc337070e252a06dc0a7116a239c281840f11320ebc2d989450b16150415982350e1a2a944d584410ad6113c2d280da875f10dc1d786730782252a21bc899075e19cc4a580a7116a188446780411289103e473840f10f5105e1188460881f029c45a8c8512890ebe47380a7116a2514281858b0c661f1c4ef82b3113107c60f88096814f029c19b894b07920e1c47d4337875e037a053c0a7046206540ff827c814f252c053841684bf0c3c19b40a784be20e40538949128a162c30186730c661f1c4c3840e886b0c9c531425f826e226411883c911f600bc4a5842d039e079c0fb80970b86097c43d83c511ce280c46786210863134c336425f8b4a097a216c23104e1105e1e488fa882b092454a440f879a0f1442d86a711cd029e31580a711f610360038cc4881708ec048840e87fb102c102866e8677)))) (q (q (q (ReplayFast.packedGroup 6 0x209c07781010952098405c80bb809a19cc09c88a48173209c5b881d9078a2234026889f01720514310858b114a0f6406540b984c20df4193893f06e20b4c1e8858b019501a644481a7009a21a41e280691119019e4448133111e12bc1c088a500ce102426982f10365019e193888f095e0e04452862102660dfc1b88067063e0c9c1bf8373024a288c0cc40b389e213ac4138391113501d614080751092013444887eb097e03b465c88890d32140c07580b90176227c41380b308ea0af43f2812f114a0f441f9888f0ce6076400182e5019613bc64185891136075413a40b3809a22242818849111a23944b987bd06c6226c27786370b2221a406883ce809b228c0f088a301660e4c4448155026e0132059c8a3111e001c0118155026e04cc44c8641016621a4073888902c70d340b0c4f3112d055641388a302aa001c158888e82ab3314451404d81ce21a445188270166223c1e183cb073a2234424804d13d62292026c0d5009a186c30c888b11360fa42dc40b3800e02cc45240e791460b0444f859b0f2e277c0738c8d190a2232073c89f0b3a222c58b88a3068a03545ec882680d30c9c1bf80fb1a7e226c03488a50c960f64073811f8b22227a073c6730c0a18cc06587bb039e279c32f8515050501660f78282805722140158059023e039c1c183f902a3099408e40e7910a039c08f8059005609941c1811d0277097c26d41238bf617cc25284a1026a0dca08ec13b023a10ba015c059023e00ac442812302a2055426d838315e105561c183710c4e00320a8c88500b20e0c08f8c630b4a2b1a09dc1fb085d005e65c8ce1097d00361c1836f085e04d40dd800d002e091428241238792016208fc885061a0166015884300b2241207cc38307ee136c27d8aee81cf2214015884301ce0166003805912d1039e06889048057221407381d502ea00aa073c0e7110903c62d284f50a16025c05482c681cf00d4263805700c500ae0158905000e25a41c489bf14de134c631836f158e04a427a40638b4a018a054c493168901a6193837f01f60d4431080690282134c0fb816b015209c2034c32706fe03ec034835080a3014415f894a80d3274c034405192c6039c4438a0501e225a42c8837f064e0e3408f895509d618dc3dd87bd048e03e422080a100a2048c1b7826b0275048e4b484eb071a042457c844f06fe0c9c1a88151082d01461c6811f06fe0c9c028812302aa0dd40a8835082ab17c4606813b91920d42091c2310369028604b8bd303ee02840b4844f1ac901461b682ef012e2f4c028411f86fe0c9c3138067152a085c1778bd281f3260c1bf8327144203141a840f1910e281410e89690b2212bc1c680f1021204b44aa84eb0c6e1eec3e387bd048e1bd41d58af9195e113c02985930286292c220841681e3221c50289690b220dfc193834f1a7e03c40b38955028a014c27582850f8e1bd465740f186fe0c9c69e40e786fe10d40738007069225a2073c129012a0dfc19380e701f203c4182835081f3039c18281bd02520dfc0b240e786fe10d40948095064e039c4a580fb06a203c40de816481e30dbc1b9811f0289039e1bf8435110e04a419380e700ce0dbc1b9895504920514275858f050a1f1c37a88a505f60a2c115896281cf072c0de828281971cfc20e40c383aa051401a84c7071229bc26985f906de082c28e40798712023422a4069845a1312031c06f06c100f616883b10bce0eda01ac0350c4e04b41c4803d1a72018c4f1832080c701a4028c1f702d100f601a803d0c4e04b41c48c33196607dc1b489e2807b00d4313812d07122abc2fd8d3909c630cc10d81f719dd00d601a86210712253c0288441007a005c197826102aa032c62f88e900c6150407889530b1601e410e8d2f154a22da031c03d065e098401a83890c42317c073403d80a200d43108389007a058c0aa822d054e0a84310830f0b9e10c201ec051006a0e240318155087200f4061836b02cd030e01a8a6f011a0144031822d07121412031c051071200d41988a6f00d200343fc844c80a3169401a838900a229bc09c81c900ae0752028c06f006a17e4127805708c900d64a7805110ba03fc47e8955026e00bc07a800700c6162c01a406381fe23f44aa800700c622dc339849f0c661f1c3de89df075630bc44d406380a20f3442e405181fe23f44aa813700a2058445b4051929e03fc47e89550362001c339838900a201bc062806311d20c5c3938021039e162c612845480a303fc47e8955000e01bc1dd858b00a1018e0318129065a0e2406280fb01f2054445b82610196226c22a80ff11fa2554003867302f2253a031c0ff11fa0e24544896b12aa127c03180f91476100404b8069027605a2031c38912d6059c0b2806905d501464aa86730a0618cc0bf88e903620e24028812501d6048c0b380a5018501464aa86730a0618cc0bf88e90f8e277c4c381b1071205c409480510f0a03e4031816b039e04ec515809705ea099463082a1045a2f82028c6730a0618cc3e389df130e1eec4f389111016226c0288a2b083a0bfc17b83e30646253a028c2030ce6073c02880c5067e0d142f3831b0466313c0f9417f8f8e277c4c387bb0e4a19cc653817f03162b620b8c38903ca28ec1e8841d039e05a40b28069018a2b640b888e883cb1e1407c879283630e044a0415580c6) (ReplayFast.packedGroup 6 0x13c40464015802a222c0268045111e181c44f80a9012225cc3de86370b16027a048c045111e024444480151116016c051889881530244444804d002a222c44f8b0d0b4a21a2051c56d07962122050c31d07d2192c1da890903a1016e02d8889012301141e4888e80b7016c2c48045111e024404fc37908590246050804c80b7016c3e389df0121016e00a888b009a011444786070c6e10b411881f904fa225c02d882681230054445898b018a0582033c3dd06bd011600a888b01460c5402284af003e00bc452889f013e019c446804d191a038c0838a910b1613ac048889b19ba225a051c0671aee2232022c89900ce22341e38849013e0054445804d008a229444f88971aee07ac0d281de813f02a402640678146013400a888b013e0f4c18e86070e72268c1ae89e70e4a02cc033831d051e0a5c33c85ad04120ada059c04d0ce6019e452806701bd028e02680a3015319cc02288a481470054445804d013e181c39e87bf0c6602862c5889e813f013402288a50ce6005444583d300eb063c20e4045912e00ce0ff80308043162c5fd8a4a802b008400a842500ea0dec4448385104e140c1c180a3078622345ad89730f7a09040224015813e028c00a80a10c4e05040858699006608b410e802107920f0c444888d0192162413340a18166209c0518015043a013403a889b0c0a126405087bd01721d9431b80c30e1a1c5444689bb154e02a41b28551113d02a605087bd013e028c026889b0c0a01d401086370b121d9c24c8015114a188421081410a2a081426b8bc90212113c0cf836f06620ba434c80a9012d028605988270146005410e897300ea1d9405c406b8932023c03580a10f6605aa059c02103f206cc0518015043a0084061888d016602ec064c0a303120132059c02109b610bc07f88690146005403a84af009a163c1b38309064e0cc409480cd160a0592051c075004202cc02640158042028c1e883f907e6136c452888d084e10a405d864b009a180403a8021062e0f2c424824b01c60cfc386897313ce1ef431b85890bb216cc00a801c814701d40518889019a212407180c8819b0f2c01040c98146222428180c3111a0c5c19f89730f7a011602686370b12011408f886881870f0c01040bb8792222203ac07501732224051c3c9004101d603a809f80420fd401083f10859024e09d81d502ea03e203ac02106722264208807501fe284c1c183cb085e048c08e8017141101d60108075011b209c03cc1f9085901d6434804d113e320c2c8804d046209f444b841f00b70944277889a808b00842088a1307060544151400b80160fc400e4021809a223c02d8021008a19cc032808d111a227c44b8c8507c1011644f805b004207ac026403d8f8e277c3de83ab045e2cb2010c05b007a00841a9888f104e227c03a804d011a01e41e3804d0a0618d43e3869b13be224442480d503b2033461f8a91068a051c0a681ab039a0c6411c8045013e0b2a046c67300ca1884201820c80f3140c03c804d05aa30fc6464079809a07340ec8c8c80eb00f40998899104e0084026805b067213bc44d84a10c4e225c128817d002e138a01ec89f10d20e24010803d028a07540ba89bf090d00f6434806f006a131c1c48137111e013402d85030b16015c01e88a5005e19cc31987c70f7a277c1d580750b4a0a9c232821d0882304203ac06f07121fe401a84c700ae098434c85a514cd00f64348035098e015c037838900420cb402d833914de1f2404680f0804321a4447888d004222641c088a5113e0134099803509d6016c18b849901ca140c44887eb00de00f431b81c50f761f1c3de821d044a277c1d585331ae6150434587510c9e193408281da80b30874282403d809a162c03c80c2804321a4010805b0672209c01a84c7071200f41e780f500b207bc279838e807b274c1c483cf01ea2eb402c81ef0bf6061c0b580a314dd008602d8339111e0134010867300ca18841e7889703fe19ac59e85cb033a0072010c05b111a223c026850311221fac44f80210c6a1f1c4ef86d3044a00f41e883d9170d019e0ff8896807b140c31a87c7130e2d9c4ef87bb0e4a0c5c54880c901b230fc103864f083a106c0ee82cf0d0600f2010c05b111a0c5c02684ef1136128425f8075018a162c010405b80ce2264026805b0c06181444d84a100e901a607682dd0989016e44480671132223c0348163113202e4434804d104e0c9c1e6884903b202ec0498351078a0314080888d095203ac092889b08da016c31088a50ce60f644cd405b809a163c0ec8203078a22341938891113e150431b87bb0f8e26ac4c3869b00b62ea40a382cb07aa055a092c3270942189c2fe8327042608642c7842306e903ae02684ef1136128431385fd05b20be40e182511679024e4138899064e013404984ef11361284313813d01d9024e0268899017221a444f85910c6e1ef41d58327017202ec07582150422227c10e804d069e024c65e8a4a8127050c049846c81d708b434c8101121e225a05dc0ef13420d4205cc04d104e0c9c13b837d16e202e40af8501043a08f444f874501d602ec16b804d0b1618dc3de83ab1496110426040bb81d6013423d81d507a216f405d889b09de266a075c04d0c0618140ea8d6681730df4413804d020203bc25480b90bfe180c49f80e782ea098a05cc32706fa)) (q (ReplayFast.packedGroup 6 0x162c2a08a44809f12bc1c0803f09d623f407182350b220964389898f015100fe071803f007a25d412c403f895e0e04071850310e201bc12c871512e626ec3de86370b1600ac195805511f900f628181928057061411f802b072e0042011c08b0009003e03b809d002a258c00788c1007a221c1138023062a0cf44b987bd06a6164401f8065120e07e45c7403d8046003c460831512c600f448381f907360c34217801507a2272c38689a30f6e0424190403d92c6008c00788c106a6019402789730f7a00fc2c4858b046209f413881bf05e213d414c402b830a0262011c96300a225cc3de809d001e2304015803d110e236c2818389004625a431985890b1601bc1188495085a09f406784d08047008c4db405192c6013e00a800f11820acc4798259018a003c46082df1296038c1e38004805700f444388db0056241c07f809c805700f444388db001e2304032802b0716030201ec04f00a2241c01e80791089014600788c100ca01da027c07711b601a44b1402983b20012007c029002a01dc007896301ce252c00f884500a22aec46d88870b2208ac17d823101d21e5c1d586f50f7a2a0414886370286014c275804f08cd03a64b180e7129601dc00f8845001e221c17d822b00a22aec46d859101d21a5c3e1863709d602a44aa40e984622a04148814300a611a4220855a81cf01fc04ec03d108901fe04180f880ef01c44b44069807a211413b806903d62302034c05100510016034884f07860012034c86100e2219431687c713be01fc002c18f10a221844858867002a01c4432867300d21ef41d587c713be00142c5860301960f6442783c5185e212a034c0710c5a2192002c005109600540bd884b00e2219431687bd07561f1c4ef833d068a17ac062886100ee216c2ac874f0882243a002c07710b601c4432809d00d2084c19480e7108e0df4093884d10ce001428b885c81cf039c00a406990a201dc42d80c700d1039e42880e907a20f141d6884f07b2219a04ecb71013a211c42883c5109e03a41e883d907a6219c42681a9064e039c1b840e985f601c4432862d0f8e261c20d867310ce1d7406f40e7864e214404e884705f601c4432862d0f8e1bd403b885b049209a40638351043a0a2c2c88860818f03ec07781010952063204ec3c510a201dc42d8175109e02744268145064e11ec0ea81c1038e102c24680b0813b01dc42d809d01f6140425f409d80e2219430383d3063a18b43dd89a306be042403b885b02161284139409982ea01bc073809909c1024632687c080ef01dc42884af0702242c433406b89d602743de89830f76091c310806b0122134c174866f06de1454690409d8c420ff2048c7bd13061eec123806b012d01de1e1884f00ee218203fc015056608ea03bc07110ca0f24425862d0f8e277c048403d831e00f2023c10f018e051a01ec01501d2219c01e88c1008e01c44b4800f110e249440f83c506aa23cc1e48963120e08ac04e82fb09f2128c03b879713520cec16988db1912255203bc2fb130e1c0c20c8b51059a0b241eb83d503a601dc15a807e808f01c44b4803d1182003c0788886807b00f44a5801f120e046c03889690a06258c02389730f7a18dc08fc58b06ed011e4b1811f0ec900f608d807112d2140c4b1803d008e02b42c586370f8e1ef44ef83ab165a047e11a8014807b01c44b485030b12169431b803d110d011e4aa89630462046c03889690a06027427c80470882005411a80210102027c31a8065120d011e2818925103e117c234812f089e014c56d814d158a17b418d86bd008e047c1238781173104be06284c4823701c44b484ef12aa13c4041894a80e3046c16085a100e1046e0f0862b0b460e7408d4071972e015c0978b4900e104be31582b10b42046e0ae80071785019e08d806682530954126886c80c3119c22f80610899048e00d8122805b181c0164125918a233c00f882a8247006400884a90f51047e5e0814a818318ac00380c0823b140c472811792ea130a01ac8c5006a21c2064c0c91051042e411811510b903f61e9879881f308c407d842d04fa13cc0f3853081cb094414140b381fa211407c882f016603f442280f9105e0f2441483c3105a0054421883f046a03944128a970e26263c11882711676041611881430571039607e884501f220bc1e48829002a20fc11a8843078620b428182b30e1a1c4c4f3898f01f220bc186864b046216942ec85b316760ae4068801d01ca20aa07ec033106d03e641f802f002a041441483c5105a192c208816f094603f400380f9046203b413e82810a2a1c2c4154105800e03e4017823501021b1a07ec0f9093e001c339858b0c621ef41d58541005e10442a9816f08822a1207cc0070ce603f407c8829107e066c00a40f981fa001c339849f078a20b441f83d90b1610b40e780ca816b07d405a40f5870231ea078c35b129503ae08a84ed0291039628a83e90cc903664f381b708ee0ab42a586650f060d94267851a819b20ec00f8940819302ec45f84ef116e13c404188b481872e0c30f81f513ba116413e40bb8c5602cc20688aa8173134c1b840b38ede29fc15885a102ee18542d58070814708c405140a98462156c59d84410147050c08b409185660052046c8e51a39016e0f181f0809b010c43540458a2a007200ac05b1132013400a8045111e) (ReplayFast.packedGroup 6 0x2c0078071000e08c413882f1002a010c4e983cf09e632e41ff814f02b6090c23c404380e6003a016c00904a2129c313802d016604b4271402d8026002412884a70a1a06741414013826e002412884a70a1a00041e7818100260a0a000c0090086000412884a70a1a0f3407281370372004e04281fc8003010c09b8009079a0014005800f00e2001c30084f900aa00cc053838109e2035c07b88fd0c9600b428a8283039e000402b80650249000624c87fb01ae13c4000821f0b22130c03d86850f761f1c048869b008e004a02bc009008604dc01685150506016400583cd004a08c402b4059826a02fc255850c805b01c4021813700aa0024005800f014e0e0400380f711fa019c462802d0506073c24c864b0ff60f3400280d709e200cc012860109f22f14084810f0462015c000821f0b221a3c2618443088e1eec18986850ea1015e19385a5038211fc12f8068805b002c0048071001e001c02180550066029c1c080f711fa141c0168201078a00941be80570b12162c1a1840b0462176202bc00b001201c400780070086015401980a7070203dc47e8507005a0df4193820109e2009430080570ece198c08481c10462169412f85d905da33ba02bc37d0756016419d402d89e2003c3008001043e1644261802d0f7a23141d5833a80ab010c09b8009079a00141e280150016003c0388007094608c421681cf04fa13cc076851504020d2c1a6834f03fa023c285800100ae240407b88fd06061644277848d0502015202bc6010ce60bec691873913ce2d545f688e88087002c059807f016600241e683c50016003c019802f014e010c02b8251094e2ab428682830372060a02bc33900862384012806300ae05d4118806300de176413682a88087002400a80250016003c0388007000208c4138827d05e2094447e84eb0086050c14c4025804a175c138406b98f60142011c023002900960558025079a175c03581fd037e09f2035c009004a17542eb800b001e01c409b82f1060e000413e851504a201ac07d84f280d7001c3008033005e029c2c888fd09d630b4227825d1791009626c8025026e0bc40f7801505c20b9c171806b079d01ce019802f1156008c47d406b8012002c0078073077e1424035407380e2001c2fc85f50bf613941968cb90baa00cc01780b11156010446240258012002c00780b3004a06fc035c5d704f900960388007015613d40fe83c7034213cc01288fb09e200f648088ab10e2087c01e8975058501a604a81fc805b03f418e802c80cf03f418e8b9480cb045407e831d13f50026004800b02de003a02ac00f0c96001c30088c501fa0482019c90107022512004c071001209ea00dc589013e00462c5858f1101002600880090022162404f4019846a0c5406e834113b203aa009c443088e0aea008c07104f600540c8801b00220064019801300aa01943a483c9169a1e2a032c0110036006421d843f032200541fd876b04560f2434281c50f150156008801b003200cc0098191002a019411a80548067006c0088019087210ec21e8191002a034c0ca803309d633b43d780a30462018c23087490a821dac02989af0456094c55b4033806601561e4878a8067006c0088019087210ec0c88015046a0194118814308bd002e0388033002a0f2400581f503fe33b413d81910f16015402880790165014611a84ef083d002e019800b010e014202ac28d032100ce0338055006623e2033c071006609ea02ac05500d2019c00a80430066006c008801902461dac21d806280d300c40fa81ff0036004400c8ced087a13ac2ba819480cf00cc0c840658c062ff202ac0df03fe006c0088019087e10ec22840518b9619c2027c94901b623ea00fc0bb117d001e00389048003014402a84e9000221ec0328015003e21b40278881007e18dc3de83ab064e020c16d80d301f60d340638a85026211b200fc00110f6019400a82df01f620941e9831d003e220401f80f3005a003c061887c80cb000443d806510fa13bc15f882480cb000443d804f002a007c28c882503b2030c00788810ce60f6401f80ca809f180c30282d310f9007e1e68004800312bc02a8381001e000443e84110169000600a83c510de01a4327864d0bce0f3400284af00aa0e04007849900a213ac302801f104a1f9c4398881007e18dc3dd87bd0f8601944d1898310da0f4c033835f06ba04640278257025231cc162833500e600040708447046e1a22034c3c510de12bc02a8381001e126402884eb0c0a007c4128881007e18dc3dd806510da0c743a88541009d0196302832706fe188403582f103ee0ba405c4055879221c2028c071110900fe02882310b161044315803f00ca21ac07a8235015a09f443e816f0a0e0204542828119721b1c21c84ef13a62092028c58b10da0154028886b035e25ec39e80650ce601d2032c997001d01561e883df075a003a028c58b009e029c3b5886d00e222141e684a3000a0f241e2887110de13cc07680fb069609e441280f3001d013e3b584af079221c41c083e1001d00fe438803f014e05141938231091a09f409f80d2807f051419384af0702003c06f81ff051100d62f48551097100ae11a84af005621c41c0841f1422003a015c235023e107a011c235001e12bc1c0802301c600fc275823111fa013c43880350b4a01bc015831508d2))) (q (q (ReplayFast.packedGroup 5 0x6e2788235003616443428196803721bc43e822116b5006605984f10c0222ec48c8c7d129e1264476864b062e2d6c580870d0e2a071439282471376004409586790cc611f415782b50226036200bc3cb0001004e03c8000800f000403c8083000200241e183cb000a0f2400a80710166001c4b0801f0ae208d406a84070e26263c2168a8502a60412003c071001200041e4800b001e180405983c3079600142518015150a13cc65c8017046210b422080c502e6040c13e81e903f610ac2148105017a017409f804b19de006c001808d16021c4c01d898f0c6e0ef4277894e800722ec064804c800301c4004800b001e001c00080210032128c01186730006229c1ef80130166032436387bb0f8e1c944f389870142107401488a88027008c005800f0042000400188a707be01c445d80070ce600943008231085a073c17880430195000e005800f00e2001c01186730012006400a84a30042000c05989d309e632e423c842d018a056c0ac81cf03ce29b4137888110da00fc08340038016003c0388007004619cc0048019002a008401688c70fe623540cd8031041e0f1c0028013005e000a018c9cb12e61ef405686c7005f13bc468402d8ce6128c18a83df01120c040d686c7152200143dd80c5078e1c944f386ff014223a2011c00900320054251802100e2002c00780070002009448088ab118a08d418a833d0e26263c1de859110e208c4216804304fa13cc178820104fe0e942854019804201c4004800b001e001c0008033005a22ac47d80230042002c007800900e2001c000802d118a23ec4558033004a02cc1d280dd09e20aac438802f11fa04542d28015046a00646218548805f0004005800f001201c40038021005a22ac462831511f6094425380130a1a32d40b688dd0c962d6c07e8b2e805b19cc017838101b604dc45a88cf07be0c040d68005019a094465a4029878e00a2010c02d00e20024005800f000e00040128601006204dc02384a3150a13cc65c8015046210b422084f704fa073c0d08515040214241e7817303fa091404780a5057a0efc1e880210ce6107406587390b12279c6a485d88043240445588fd046a13bc0288021007a16240ea82a4808f00540188137005a0004005800f00e2001c004823104fa09c428a8201008e00140fe804f11f622d4403890d128213bc001404f806618041c084f1115623f414e80510e1a16241238c0900c1011e005800f00e200cc018802d000e0004012823104e2016c1e3804f070223f402180511155010e2c4858b053100c6000800b001e01c40038009016600c42838047002a2eb40214047801200c428380b30002) (ReplayFast.packedGroup 4 0x241e480070016003c00980b3002e00140088601002a008c01288a711aa0a74028858b0e1a0414123801d0a2a080400d867c804b2cfc30081150222051c0e781d7003a14543d8876d0ece1c8c4c18b6b1442009c02f81a30d420fbc5cd40238b4a00041188565061a00241e48007002602cc00b80050022005445b88d1129e2d342b682350082010c38a8713020a26ec4c7801d006a08042ac80970882026c231807d04da00dc1d440218b4a00041188565061a00241e480070016003c00980b3002e00140088601002a05340a481cf003a14541008019003622dc468894f169a01040218097013601b401c807d08c600dc13682a48037169424c8115114e235414e80510e1a1c5402182471376025c5e48aa700da043200cc941022a233a008c0d701aa22d2001c00b001e180400980b3000e00041e4801500e2008400c8283020a000c0088b01022e1d9200cc00b001e004c05980710012000400a83c9000e00842788017000a180427c85150786006c45d8813123200644a7888111da02341f683eb016e047438682fd0022091c1f28bc8803713c400d80490866008c64085910055008e27880d709861eec3e387bd048e277c4c183ab053a2de445b886b0006111c24c82230745008645a894500d6250200dc4f1003622dc64082291791)) (q (ReplayFast.packedGroup 3 0x7c002857116b61c344b0823104e204142a0836509320e7c4a9400587860002001c00904620e7c00380130166004400180050462004c00083c900160c342d280d1012611fc132800c802313c41d3400580020f24003800b001e004c0598017000a0044300801500321af435f86c3048e25cc3e2863700360074453825911a9007611880010792001c00980b3002e0014008898b117622dc2c587b1020a011200dc8b51316233a00cc0010792001c005800f002602cc00b80050022180400a801b116a25144a088cf00320c540208259022202bc1928a910e1a075c32b83ef048e0ee200dc02100a6000418682770462) (ReplayFast.packedGroup 0 0x5800f002602cc00380710006252400480010792))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862802 : (runProg 6 (evenMask 217) (s1862802,get4 s1862802 0) p1862802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h100 h108 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u30 := (R u94 Z1500 94)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have good : Claims4 f s1862802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3914,(R u1 Z3 1),(R u1 Z3 1)⟩,Z808,Z1591,(R u57 Z3000 57)⟩,⟨⟨(R u7 Z305 7),(R Z3993 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,Z980,(R u37 (R u7 Z1971 7) 37),Z3320⟩,⟨⟨Z486,(R Z4073 u114 114),Z486,Z486⟩,Z1199,(R u37 Z2291 37),Z3531⟩,⟨Z641,Z1424,Z2643,Z3753⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3938,(R u1 Z36 1),(R u1 Z36 1)⟩,Z866,(R Z1631 u28 28),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z342 7),(R Z4012 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1017,(R u121 Z2093 121),Z3352⟩,⟨⟨Z519,Z4097,Z519,Z519⟩,(R u57 Z1251 57),Z2411,Z3578⟩,⟨(R u94 Z690 94),Z1440,(R u120 (R u100 Z2690 100) 120),Z3803⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R (R Z912 u86 86) u114 114),Z1712,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4033,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1077,(R (R Z2167 u108 108) u122 122),Z3434⟩,⟨⟨Z559,Z4132,Z559,Z559⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2490 57),Z3620⟩,⟨(R u71 Z742 71),(R u94 Z1529 94),(R u120 Z2839 120),Z3861⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3974 u114 114),(R u100 Z180 100),(R u100 Z180 100)⟩,Z945,(R (R u100 Z1866 100) u108 108),Z3235⟩,⟨⟨Z458,Z4052,Z458,Z458⟩,(R u71 Z1158 71),(R Z2218 u108 108),Z3488⟩,⟨⟨Z593,(R Z4155 u114 114),Z593,Z593⟩,(R Z1365 u28 28),Z2601,Z3713⟩,⟨Z785,Z1562,(R u57 Z2922 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3922,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),Z1597,(R u57 Z3010 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3999 u86 86),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z991 u28 28),(R u101 (R u71 Z1997 71) 101),Z3325⟩,⟨⟨Z493,Z4083,Z493,Z493⟩,(R u120 Z1217 120),(R u101 Z2317 101),Z3547⟩,⟨Z652,Z1428,Z2647,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,Z876,(R u94 Z1635 94),Z3050⟩,⟨⟨(R u71 Z367 71),Z4018,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1021,(R u121 Z2106 121),Z3384⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,(R u121 Z1270 121),Z2418,Z3593⟩,⟨(R u7 Z710 7),Z1447,(R u37 Z2712 37),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3961 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,(R Z1735 u36 36),(R u57 Z3117 57)⟩,⟨⟨Z443,Z4037,Z443,Z443⟩,(R (R Z1098 u30 30) u54 54),Z2174,Z3445⟩,⟨⟨(R Z570 u28 28),Z4137,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u94 Z1319 94),(R u57 Z2503 57),Z3645⟩,⟨(R u71 Z749 71),(R u126 (R u94 Z1539 94) 126),(R u120 (R u118 Z2886 118) 120),Z3866⟩⟩,⟨⟨⟨Z184,(R Z3980 u86 86),Z184,Z184⟩,Z952,(R (R u100 Z1870 100) u108 108),Z3257⟩,⟨⟨Z469,Z4057,Z469,Z469⟩,(R u71 Z1167 71),Z2222,Z3505⟩,⟨⟨(R Z597 u108 108),Z4166,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1378,Z2613,Z3721⟩,⟨Z794,Z1566,(R u57 Z2926 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3926 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),Z1606,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z327 71),(R Z4003 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z996 u28 28),(R u100 Z2055 100),Z3332⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,(R u120 Z1228 120),Z2347,Z3566⟩,⟨Z661,Z1432,Z2662,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z880,(R u37 (R u1 Z1666 1) 37),(R Z3073 u58 58)⟩,⟨⟨(R u1 Z389 1),Z4023,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1027,Z2119,Z3390⟩,⟨⟨Z538,(R Z4119 u48 48),Z538,Z538⟩,(R u121 Z1277 121),Z2434,Z3608⟩,⟨(R u7 Z722 7),(R Z1468 u30 30),(R Z2722 u54 54),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z924,(R Z1787 u36 36),Z3211⟩,⟨⟨Z450,Z4042,Z450,Z450⟩,(R u7 Z1132 7),Z2185,Z3455⟩,⟨⟨Z574,Z4142,Z574,Z574⟩,(R Z1338 u122 122),Z2544,Z3663⟩,⟨Z759,Z1553,(R u120 Z2895 120),Z3881⟩⟩,⟨⟨⟨Z188,Z3984,Z188,Z188⟩,Z964,(R u37 Z1880 37),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z477,Z4062,Z477,Z477⟩,(R u71 Z1174 71),Z2239,Z3510⟩,⟨Z605,Z1389,Z2619,Z3727⟩,⟨Z799,Z1579,(R u121 Z2936 121),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z853 65),(R (R Z1627 u28 28) u30 30),(R u121 Z3028 121)⟩,⟨⟨Z334,(R Z4008 u86 86),Z334,Z334⟩,Z1001,(R u57 Z2067 57),Z3337⟩,⟨⟨Z509,(R Z4091 u114 114),Z509,Z509⟩,(R u57 Z1244 57),Z2401,Z3572⟩,⟨(R Z677 u30 30),Z1436,(R u120 Z2680 120),Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,Z884,(R u101 (R u65 Z1692 65) 101),(R (R Z3078 u28 28) u58 58)⟩,⟨⟨(R u65 Z415 65),(R Z4027 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1049 u5 5),(R Z2141 u58 58),Z3425⟩,⟨⟨Z550,Z4126,Z550,Z550⟩,Z1288,(R (R Z2485 u110 110) u128 128),Z3614⟩,⟨(R u71 Z733 71),(R Z1472 u30 30),Z2824,Z3854⟩⟩,⟨⟨⟨Z155,Z3970,Z155,Z155⟩,Z938,(R u100 Z1845 100),Z3226⟩,⟨⟨Z454,Z4047,Z454,Z454⟩,(R u7 Z1143 7),Z2194,Z3469⟩,⟨⟨Z583,(R Z4148 u48 48),Z583,Z583⟩,Z1361,(R (R Z2566 u54 54) u58 58),Z3699⟩,⟨Z770,Z1557,(R (R u120 Z2910 120) u128 128),Z3886⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3989,(R Z269 u5 5),(R Z269 u5 5)⟩,Z971,(R u101 Z1898 101),(R (R (R Z3290 u48 48) u56 56) u62 62)⟩,⟨⟨Z481,Z4069,Z481,Z481⟩,Z1187,Z2276,Z3524⟩,⟨Z628,Z1393,Z2637,Z3743⟩,⟨Z803,Z1586,(R u121 Z2943 121),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3919,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,Z1592,(R u57 Z3001 57)⟩,⟨⟨(R u7 Z306 7),Z3994,(R u7 Z306 7),(R u7 Z306 7)⟩,Z982,(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨⟨Z487,Z4074,Z487,Z487⟩,(R Z1205 u56 56),(R u37 Z2294 37),Z3534⟩,⟨(R Z646 u69 69),Z1425,Z2644,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3939,(R u1 Z37 1),(R u1 Z37 1)⟩,Z868,(R (R Z1632 u28 28) u30 30),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z361 71),(R Z4014 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1018,(R u121 Z2096 121),Z3353⟩,⟨⟨Z520,Z4098,Z520,Z520⟩,(R u57 Z1253 57),Z2412,Z3579⟩,⟨(R Z700 u110 110),Z1441,(R u120 Z2691 120),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z913 u86 86) u114 114),Z1729,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z436,Z4034,Z436,Z436⟩,Z1079,(R (R Z2168 u110 110) u122 122),Z3437⟩,⟨⟨(R Z567 u28 28),(R Z4133 u48 48),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1313 u30 30) u58 58),(R u57 Z2493 57),Z3632⟩,⟨(R u71 Z745 71),(R u126 (R u94 Z1530 94) 126),(R u120 Z2841 120),Z3862⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,Z947,(R u100 Z1867 100),Z3236⟩,⟨⟨Z459,Z4054,Z459,Z459⟩,(R u71 Z1161 71),(R Z2219 u108 108),Z3500⟩,⟨⟨(R Z594 u108 108),(R Z4157 u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,(R Z1366 u28 28),Z2604,Z3715⟩,⟨Z788,Z1563,(R u57 Z2923 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3923,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z827 1),Z1598,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z319 71),(R Z4000 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z992 u28 28),(R u101 (R u71 Z1999 71) 101),Z3327⟩,⟨⟨Z494,Z4084,Z494,Z494⟩,Z1225,(R u101 Z2320 101),Z3548⟩,⟨Z653,Z1429,Z2649,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,Z877,(R u94 Z1644 94),Z3052⟩,⟨⟨(R u71 Z368 71),Z4019,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1022,(R u121 Z2109 121),Z3385⟩,⟨⟨Z526,Z4115,Z526,Z526⟩,(R u121 Z1271 121),Z2420,Z3594⟩,⟨(R u7 Z713 7),Z1461,(R u37 Z2714 37),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,(R u100 Z1753 100),(R u57 Z3118 57)⟩,⟨⟨Z444,Z4039,Z444,Z444⟩,(R (R Z1100 u30 30) u54 54),Z2177,Z3446⟩,⟨⟨(R Z571 u28 28),Z4139,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u94 Z1320 94),Z2511,Z3647⟩,⟨(R u71 Z751 71),(R u126 (R u94 Z1542 94) 126),(R u120 (R u118 Z2888 118) 120),Z3868⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3981,(R u100 Z185 100),(R u100 Z185 100)⟩,Z954,(R u37 Z1873 37),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z470,(R Z4058 u48 48),Z470,Z470⟩,(R u71 Z1169 71),Z2226,Z3506⟩,⟨(R Z598 u108 108),Z1381,Z2615,Z3722⟩,⟨Z795,Z1568,(R u57 Z2927 57),(R Z3901 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3927 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z845 65),Z1615,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z328 71),(R Z4004 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,Z997,(R u120 (R u100 Z2056 100) 120),Z3333⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,Z1235,(R (R Z2353 u48 48) u62 62),Z3568⟩,⟨Z663,Z1433,(R (R Z2673 u36 36) u56 56),Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,Z881,(R u37 (R u1 Z1672 1) 37),(R (R Z3074 u28 28) u58 58)⟩,⟨⟨(R u1 Z392 1),Z4024,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1028,Z2132,Z3408⟩,⟨⟨Z540,(R Z4120 u114 114),Z540,Z540⟩,(R u121 Z1279 121),Z2470,Z3609⟩,⟨(R u7 Z723 7),(R Z1469 u30 30),Z2806,Z3835⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,Z926,(R Z1788 u36 36),Z3215⟩,⟨⟨Z451,(R Z4043 u48 48),Z451,Z451⟩,(R u7 Z1135 7),Z2188,Z3456⟩,⟨⟨Z575,Z4144,Z575,Z575⟩,Z1341,(R (R Z2562 u54 54) u58 58),Z3665⟩,⟨Z761,Z1554,(R u120 (R u118 Z2897 118) 120),Z3882⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,Z966,(R u37 Z1882 37),Z3271⟩,⟨⟨Z478,Z4064,Z478,Z478⟩,(R u71 Z1175 71),(R (R Z2245 u36 36) u48 48),Z3512⟩,⟨Z609,Z1390,Z2620,Z3733⟩,⟨Z800,Z1580,(R u121 Z2937 121),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3933,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,(R (R Z1628 u28 28) u30 30),(R u121 Z3029 121)⟩,⟨⟨(R u7 Z335 7),(R Z4009 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1002,(R u57 Z2070 57),Z3339⟩,⟨⟨Z512,(R Z4092 u114 114),Z512,Z512⟩,(R u57 Z1245 57),(R Z2404 u48 48),Z3574⟩,⟨(R Z678 u30 30),Z1437,(R u100 Z2681 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3952,(R u65 Z69 65),(R u65 Z69 65)⟩,Z887,(R u101 (R u65 Z1698 65) 101),Z3087⟩,⟨⟨(R u65 Z418 65),(R Z4028 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1060,(R Z2142 u58 58),Z3427⟩,⟨⟨Z553,Z4127,Z553,Z553⟩,(R (R Z1309 u28 28) u30 30),(R (R Z2486 u108 108) u128 128),Z3615⟩,⟨(R u71 Z736 71),Z1473,(R Z2829 u56 56),Z3858⟩⟩,⟨⟨⟨Z158,Z3971,Z158,Z158⟩,Z940,(R u100 Z1851 100),Z3232⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,(R u7 Z1145 7),Z2195,Z3472⟩,⟨⟨Z584,(R Z4150 u48 48),Z584,Z584⟩,(R Z1362 u28 28),(R (R Z2567 u54 54) u58 58),Z3708⟩,⟨Z772,Z1558,(R u57 Z2919 57),Z3887⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3990,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z973,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3317⟩,⟨⟨Z482,Z4070,Z482,Z482⟩,Z1193,(R u37 Z2278 37),Z3527⟩,⟨Z629,Z1421,Z2639,Z3745⟩,⟨Z804,Z1588,(R u121 Z2944 121),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3920,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z814 1),Z1594,(R u57 Z3002 57)⟩,⟨⟨(R u7 Z315 7),Z3996,(R u7 Z315 7),(R u7 Z315 7)⟩,Z986,(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨⟨Z488,Z4076,Z488,Z488⟩,Z1213,Z2299,Z3536⟩,⟨(R Z647 u69 69),Z1426,Z2645,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,Z873,(R u94 Z1633 94),(R u121 Z3040 121)⟩,⟨⟨(R u71 Z365 71),(R Z4016 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1019,(R u121 Z2100 121),Z3372⟩,⟨⟨Z522,Z4101,Z522,Z522⟩,(R u57 Z1254 57),Z2414,Z3589⟩,⟨Z705,Z1443,(R u120 (R u100 Z2692 100) 120),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z915 u86 86) u114 114),Z1730,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z440,Z4035,Z440,Z440⟩,Z1088,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3439⟩,⟨⟨Z568,(R Z4134 u114 114),Z568,Z568⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2497 57),Z3635⟩,⟨(R u71 Z746 71),(R u126 (R u94 Z1533 94) 126),Z2850,Z3863⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3977,(R u100 Z182 100),(R u100 Z182 100)⟩,Z948,(R (R u100 Z1868 100) u108 108),Z3237⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R u71 Z1163 71),(R Z2220 u108 108),Z3501⟩,⟨⟨(R Z595 u108 108),Z4159,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1373,Z2607,Z3716⟩,⟨Z790,Z1564,(R u57 Z2924 57),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z830 1),Z1600,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z320 71),(R Z4001 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z994 u28 28),(R u101 (R u71 Z2000 71) 101),Z3328⟩,⟨⟨Z496,Z4085,Z496,Z496⟩,(R u120 Z1226 120),(R (R Z2325 u110 110) u125 125),Z3563⟩,⟨Z654,Z1430,Z2651,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z878,(R u94 Z1646 94),Z3060⟩,⟨⟨(R u71 Z369 71),Z4020,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1023,Z2112,Z3386⟩,⟨⟨Z529,Z4116,Z529,Z529⟩,(R u121 Z1274 121),Z2427,Z3595⟩,⟨(R u7 Z714 7),Z1462,(R u37 Z2716 37),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,(R (R Z1763 u102 102) u114 114),(R u57 Z3123 57)⟩,⟨⟨Z446,Z4040,Z446,Z446⟩,(R (R Z1102 u30 30) u54 54),Z2179,Z3452⟩,⟨⟨(R Z572 u28 28),(R Z4140 u48 48),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u94 Z1326 94),(R u121 Z2529 121),Z3651⟩,⟨Z754,(R u126 (R u94 Z1545 94) 126),(R u120 Z2891 120),Z3875⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3982,(R u100 Z186 100),(R u100 Z186 100)⟩,Z958,(R u37 Z1874 37),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z473,(R Z4059 u114 114),Z473,Z473⟩,(R u71 Z1171 71),Z2227,Z3508⟩,⟨Z599,Z1384,Z2616,Z3724⟩,⟨Z796,Z1569,(R u57 Z2928 57),(R Z3902 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3928 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z847 65),Z1616,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z330 71),(R Z4006 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,Z999,(R u120 Z2057 120),Z3334⟩,⟨⟨Z503,(R Z4089 u48 48),Z503,Z503⟩,(R u57 Z1239 57),Z2382,Z3569⟩,⟨Z667,Z1434,(R u120 Z2678 120),Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,Z882,(R u37 (R u1 Z1677 1) 37),(R (R Z3075 u28 28) u58 58)⟩,⟨⟨(R u1 Z398 1),Z4025,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1032,(R Z2138 u58 58),Z3422⟩,⟨⟨Z541,(R Z4121 u114 114),Z541,Z541⟩,(R u121 Z1280 121),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3610⟩,⟨(R u7 Z725 7),(R Z1470 u30 30),Z2817,Z3837⟩⟩,⟨⟨⟨Z152,Z3967,Z152,Z152⟩,Z932,(R u100 Z1799 100),Z3220⟩,⟨⟨Z452,(R Z4044 u114 114),Z452,Z452⟩,(R u7 Z1137 7),Z2191,Z3458⟩,⟨⟨Z577,Z4146,Z577,Z577⟩,Z1355,(R (R Z2563 u54 54) u58 58),Z3666⟩,⟨Z764,Z1555,(R u120 (R u118 Z2898 118) 120),Z3883⟩⟩,⟨⟨⟨Z264,Z3986,Z264,Z264⟩,Z969,(R u37 Z1885 37),(R (R (R Z3285 u48 48) u56 56) u62 62)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,Z1182,(R (R Z2248 u36 36) u48 48),Z3515⟩,⟨(R Z621 u5 5),Z1391,Z2630,Z3739⟩,⟨Z801,Z1584,(R u121 Z2938 121),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R (R Z1629 u28 28) u30 30),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4010 u48 48) u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1005,(R u57 Z2074 57),Z3341⟩,⟨⟨Z514,Z4093,Z514,Z514⟩,(R u57 Z1248 57),(R Z2406 u48 48),Z3575⟩,⟨(R u94 Z681 94),Z1438,Z2682,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3953 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z892,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4029,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3432⟩,⟨⟨Z555,Z4130,Z555,Z555⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3616⟩,⟨(R u71 Z739 71),(R u94 Z1476 94),(R Z2830 u56 56),Z3859⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3972,(R Z163 u36 36),(R Z163 u36 36)⟩,Z943,(R u100 Z1856 100),Z3233⟩,⟨⟨Z456,Z4050,Z456,Z456⟩,(R u7 Z1148 7),Z2196,Z3477⟩,⟨⟨Z586,(R Z4152 u48 48),Z586,Z586⟩,(R Z1363 u28 28),Z2594,Z3710⟩,⟨Z775,Z1559,(R u57 Z2920 57),Z3889⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z3991,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z976,(R u37 Z1910 37),Z3318⟩,⟨⟨Z484,Z4071,Z484,Z484⟩,Z1194,(R u37 Z2285 37),Z3528⟩,⟨Z635,Z1422,Z2641,Z3746⟩,⟨Z805,Z1589,(R (R (R u121 Z2945 121) u122 122) u125 125),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3921,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z817 1),Z1595,(R u57 Z3003 57)⟩,⟨⟨(R u7 Z316 7),Z3998,(R u7 Z316 7),(R u7 Z316 7)⟩,Z989,(R u101 (R u71 Z1988 71) 101),Z3324⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,(R u120 Z1215 120),(R u101 Z2313 101),Z3545⟩,⟨(R Z651 u69 69),Z1427,Z2646,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3941 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,Z875,(R u94 Z1634 94),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z366 71),Z4017,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1020,(R u121 Z2102 121),Z3382⟩,⟨⟨Z523,Z4102,Z523,Z523⟩,(R u121 Z1265 121),Z2415,Z3591⟩,⟨(R u7 Z707 7),Z1446,(R u100 Z2693 100),Z3822⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z916 u86 86) u114 114),Z1732,(R u57 Z3116 57)⟩,⟨⟨Z441,Z4036,Z441,Z441⟩,(R Z1097 u30 30),Z2170,Z3443⟩,⟨⟨(R Z569 u28 28),Z4135,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u94 Z1315 94),(R u57 Z2499 57),Z3641⟩,⟨(R u71 Z748 71),(R u126 (R u94 Z1536 94) 126),(R Z2858 u117 117),Z3864⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3979,(R u100 Z183 100),(R u100 Z183 100)⟩,Z950,(R (R u100 Z1869 100) u108 108),Z3255⟩,⟨⟨Z467,Z4056,Z467,Z467⟩,(R u71 Z1165 71),(R Z2221 u108 108),Z3503⟩,⟨⟨(R Z596 u108 108),Z4161,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1374,Z2610,Z3718⟩,⟨Z791,Z1565,(R u57 Z2925 57),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3925 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z833,Z1603,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z321 71),(R Z4002 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z995 u28 28),(R u120 (R u100 Z2054 100) 120),Z3331⟩,⟨⟨Z497,Z4086,Z497,Z497⟩,(R u120 Z1227 120),Z2336,Z3564⟩,⟨Z656,Z1431,Z2656,Z3776⟩⟩,⟨⟨⟨Z61,Z3945,Z61,Z61⟩,Z879,(R Z1657 u128 128),Z3069⟩,⟨⟨Z386,Z4021,Z386,Z386⟩,Z1025,Z2117,Z3388⟩,⟨⟨Z535,(R Z4118 u48 48),Z535,Z535⟩,(R u121 Z1276 121),Z2432,Z3596⟩,⟨(R u7 Z716 7),Z1467,(R u37 Z2719 37),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z922,Z1765,(R u57 Z3124 57)⟩,⟨⟨Z447,Z4041,Z447,Z447⟩,Z1129,Z2183,Z3454⟩,⟨⟨Z573,(R Z4141 u114 114),Z573,Z573⟩,(R u94 Z1331 94),(R (R Z2537 u114 114) u117 117),Z3661⟩,⟨Z758,(R u94 (R Z1547 u86 86) 94),(R u120 Z2892 120),Z3880⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3983,(R u100 Z187 100),(R u100 Z187 100)⟩,Z961,(R u37 Z1879 37),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z476,Z4060,Z476,Z476⟩,(R u71 Z1172 71),Z2233,Z3509⟩,⟨Z602,Z1388,Z2618,Z3725⟩,⟨Z797,Z1571,(R (R u57 Z2929 57) u58 58),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1626,(R u121 Z3027 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4007 u86 86),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1000,Z2064,Z3335⟩,⟨⟨Z505,(R Z4090 u48 48),Z505,Z505⟩,(R u57 Z1242 57),Z2394,Z3570⟩,⟨(R Z673 u30 30),Z1435,(R u120 (R u100 Z2679 100) 120),Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,(R u37 (R u1 Z1678 1) 37),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z410,Z4026,Z410,Z410⟩,(R Z1046 u5 5),(R Z2140 u58 58),Z3424⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,Z1282,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3613⟩,⟨Z728,(R Z1471 u30 30),Z2821,Z3841⟩⟩,⟨⟨⟨Z153,Z3969,Z153,Z153⟩,Z935,Z1817,Z3221⟩,⟨⟨Z453,Z4045,Z453,Z453⟩,(R u7 Z1139 7),Z2193,Z3465⟩,⟨⟨Z578,(R (R Z4147 u48 48) u114 114),Z578,Z578⟩,Z1358,(R Z2565 u58 58),Z3670⟩,⟨Z769,Z1556,(R u120 (R u118 Z2901 118) 120),Z3885⟩⟩,⟨⟨⟨Z267,Z3988,Z267,Z267⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨Z480,Z4068,Z480,Z480⟩,Z1184,(R (R Z2249 u36 36) u48 48),Z3519⟩,⟨(R Z625 u5 5),Z1392,Z2633,Z3742⟩,⟨Z802,Z1585,(R u121 Z2942 121),Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3937,Z35,Z35⟩,Z865,(R Z1630 u30 30),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4011 u86 86) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1008,Z2086,Z3351⟩,⟨⟨Z515,Z4094,Z515,Z515⟩,(R u57 Z1250 57),Z2409,Z3577⟩,⟨(R u94 Z684 94),Z1439,(R u100 Z2683 100),Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3954 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,(R u101 (R u65 Z1704 65) 101),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4031,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3433⟩,⟨⟨Z557,Z4131,Z557,Z557⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2488,Z3619⟩,⟨(R u71 Z740 71),(R Z1499 u125 125),(R u120 Z2837 120),Z3860⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3973 u48 48),(R Z164 u36 36),(R Z164 u36 36)⟩,Z944,(R (R u100 Z1865 100) u108 108),Z3234⟩,⟨⟨Z457,Z4051,Z457,Z457⟩,Z1151,(R Z2217 u108 108),Z3481⟩,⟨⟨Z589,(R Z4153 u114 114),Z589,Z589⟩,(R Z1364 u28 28),Z2598,Z3712⟩,⟨(R Z780 u48 48),Z1560,(R u57 Z2921 57),Z3895⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3992 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,Z977,(R u37 Z1912 37),Z3319⟩,⟨⟨Z485,(R Z4072 u48 48),Z485,Z485⟩,Z1196,(R u37 Z2287 37),Z3530⟩,⟨Z637,Z1423,Z2642,Z3749⟩,⟨Z806,Z1590,Z2999,Z3913⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862802 ok1862802)
