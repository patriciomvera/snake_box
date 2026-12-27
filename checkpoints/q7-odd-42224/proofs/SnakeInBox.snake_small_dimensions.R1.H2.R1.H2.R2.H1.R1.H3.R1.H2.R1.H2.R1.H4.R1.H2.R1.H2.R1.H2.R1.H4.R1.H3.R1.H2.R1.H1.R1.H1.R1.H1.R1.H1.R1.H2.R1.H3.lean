import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2467882 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132504104607913) (lf 57731273498665) (lf 3252619)) (node (lf 1482899) (lf 35738356211743) (lf 9298240007368016167116) (lf 13423149096)) (node (lf 106113677910169) (lf 128107132035269) (lf 16577781943) (lf 131956831289446)) (node (lf 8560118009301034123428) (lf 8389369947) (lf 3244303) (lf 8560118009301034123428))) (node (node (lf 1351813) (lf 12550824083) (lf 128108474212521) (lf 3539325)) (node (lf 118209782161559) (lf 140200686117039) (lf 140203773452463) (lf 1597620)) (node (lf 1351717) (lf 14832771277) (lf 17114816731) (lf 1351717)) (node (lf 26941055082509) (lf 8523603999) (lf 3178801) (lf 26941055082509))) (node (node (lf 110511187435657) (lf 106115288719541) (lf 68727060930667) (lf 1597575)) (node (lf 837756402579759250) (lf 1441187618913386528) (lf 9445818464106941382832) (lf 139650191573046)) (node (lf 99517413499013) (lf 114912724066449) (lf 69827243663455) (lf 99517413499013)) (node (lf 16040468655) (lf 7181492323) (lf 3227973) (lf 16040468655))) (node (node (lf 3288473613) (lf 1126004372998013082) (lf 110016824881924623630434348) (lf 1597592)) (node (lf 12819112095) (lf 1613893) (lf 2056371) (lf 17047249022)) (node (lf 127005875314855) (lf 1108003719927611542) (lf 141304359002305) (lf 127005875314855)) (node (lf 62125695672337) (lf 1062975421309026468) (lf 3375461) (lf 62125695672337)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 7584161893) (lf 3449251)) (node (lf 1253509) (lf 69823216705591) (lf 62129856929895) (lf 138549740404776)) (node (lf 1335331) (lf 1044945627757707400) (lf 8523849851) (lf 1335331)) (node (lf 32438747504683) (lf 6241755165) (lf 3277079) (lf 32438747504683))) (node (node (lf 188423) (lf 11437260579116744491030) (lf 1080992018976014504) (lf 1245191)) (node (lf 6715326495144419672198) (lf 140200551866551) (lf 1974385) (lf 1753268)) (node (lf 95119098552483) (lf 14832738445) (lf 2072701) (lf 95119098552483)) (node (lf 1062946280693907620) (lf 1004422578034032798) (lf 3522871) (lf 1062946280693907620))) (node (node (lf 24740957921293) (lf 106115288719513) (lf 68726792478765) (lf 15301927012)) (node (lf 10478020867438799962124) (lf 1153027620231119024) (lf 974899) (lf 125356808634426)) (node (lf 6641602578041397330052) (lf 1728595) (lf 14093884496544902398014) (lf 6641602578041397330052)) (node (lf 12819226791) (lf 15772475619) (lf 3342663) (lf 12819226791))) (node (node (lf 5436219409) (lf 33539064438813) (lf 139104127639781) (lf 1753240)) (node (lf 14966579355) (lf 15369576645) (lf 1126035161941164210) (lf 16913072252)) (node (lf 8486285992611741450374) (lf 6241869851) (lf 141304291786944) (lf 8486285992611741450374)) (node (lf 91880723694654925561987088) (lf 108203214782563847118798886) (lf 3359079) (lf 91880723694654925561987088)))) (node (node (node (lf 1597603) (lf 12282405043) (lf 132506789404901) (lf 3187075)) (node (lf 1482885) (lf 69823216672799) (lf 69826572574767) (lf 13892943916)) (node (lf 11476967587) (lf 1925325) (lf 8523833451) (lf 11476967587)) (node (lf 129204227498147) (lf 14832853149) (lf 3227943) (lf 129204227498147))) (node (node (lf 1237127) (lf 11437512784544503480342) (lf 15906726115) (lf 1474567)) (node (lf 12416393367) (lf 140200551833759) (lf 62129722499121) (lf 16912908412)) (node (lf 125905692565667) (lf 909391) (lf 1711436585126035516) (lf 125905692565667)) (node (lf 3288719399) (lf 761937) (lf 3375425) (lf 3288719399))) (node (node (lf 918828892453707908) (lf 101716973658265) (lf 68727060930637) (lf 10470227996)) (node (lf 2214846491) (lf 1153027619828400288) (lf 811059) (lf 138551351017536)) (node (lf 56628003282983) (lf 14698602707) (lf 141304358756543) (lf 56628003282983)) (node (lf 35737416622125) (lf 1876069) (lf 3342667) (lf 35737416622125))) (node (node (lf 11879587985) (lf 68723839311917) (lf 132507057823949) (lf 16912679036)) (node (lf 35736342749213) (lf 15369543813) (lf 974903) (lf 17047347326)) (node (lf 10920940892388331929636) (lf 14832853203) (lf 3482023) (lf 10920940892388331929636)) (node (lf 106114751783081) (lf 9076870068535266394278) (lf 3285391) (lf 106114751783081)))) (node (node (node (lf 4630618117) (lf 12550856883) (lf 132506789404841) (lf 3416479)) (node (lf 100615582834835) (lf 140200686117051) (lf 140203907735787) (lf 12215287862)) (node (lf 15235080355) (lf 1053962173398220994) (lf 16980599019) (lf 15235080355)) (node (lf 1053937981860438178) (lf 139103053652125) (lf 3522857) (lf 1053937981860438178))) (node (node (lf 92919001325701) (lf 9076653869361651925142) (lf 15772442795) (lf 12482723847)) (node (lf 32437539397651) (lf 35738356260913) (lf 9445818464107210014928) (lf 13423263798)) (node (lf 125905692598437) (lf 1958095) (lf 140754468946140) (lf 125905692598437)) (node (lf 7449468967) (lf 1859683) (lf 3522881) (lf 7449468967))) (node (node (lf 1302663) (lf 94905178124558541550665754) (lf 68726792429613) (lf 12215058486)) (node (lf 6375596059) (lf 1614019) (lf 2023635) (lf 1753283)) (node (lf 88859811084653856798556166) (lf 14765670596) (lf 9445881521099733975230) (lf 88859811084653856798556166)) (node (lf 26941055115281) (lf 13134568226422339960868) (lf 3318163) (lf 26941055115281))) (node (node (lf 1237139) (lf 35738356244535) (lf 139104127590605) (lf 12080971816)) (node (lf 2214830097) (lf 127008023060679) (lf 17114783975) (lf 17047404670)) (node (lf 92919941079177) (lf 16846151899) (lf 3326217) (lf 92919941079177)) (node (lf 132503030833321) (lf 9076870067985174806694) (lf 3441009) (lf 132503030833321))))) (node (node (node (node (lf 1106053) (lf 132503030800529) (lf 7584161895) (lf 3375481)) (node (lf 10537345157) (lf 69823350956087) (lf 8855504637150434525356) (lf 13892911144)) (node (lf 106113677893785) (lf 1044949476249747652) (lf 16577650871) (lf 139653412798566)) (node (lf 8560118005452542083208) (lf 6241869853) (lf 3260687) (lf 8560118005452542083208))) (node (node (lf 1613957) (lf 6863008549520194945170) (lf 132506789159081) (lf 3359103)) (node (lf 100615985488019) (lf 140200686117023) (lf 8855513644349823500462) (lf 1638580)) (node (lf 55528088969251) (lf 15906513101) (lf 17114816699) (lf 55528088969251)) (node (lf 59927477723173) (lf 12913288357382577569822) (lf 3326257) (lf 59927477723173))) (node (node (lf 110512261177481) (lf 101717107974313) (lf 62129722712109) (lf 1638535)) (node (lf 981871590655615122) (lf 141300197744817) (lf 9445818463007429755056) (lf 13087752250)) (node (lf 125906229502117) (lf 132505178579089) (lf 69826438225983) (lf 125906229502117)) (node (lf 11745452199) (lf 15504023779) (lf 3293509) (lf 11745452199))) (node (node (lf 5435957261) (lf 1126002723126591642) (lf 132507057873125) (lf 1638552)) (node (lf 14966595743) (lf 1459208065340948484) (lf 1859795) (lf 1753288)) (node (lf 127005875298467) (lf 1108007568553853078) (lf 141304358904001) (lf 127005875298467)) (node (lf 35737416572945) (lf 1062977070777794724) (lf 3391845) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 3691405347) (lf 62129454227497) (lf 3473785)) (node (lf 1482905) (lf 69823216705583) (lf 69826572574827) (lf 12081004588)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 8389615723) (lf 2617548835)) (node (lf 32438613270563) (lf 8389369885) (lf 3326235) (lf 32438613270563))) (node (node (lf 319495) (lf 11437512784544503578662) (lf 1925227) (lf 1245319)) (node (lf 7895918115861830975622) (lf 140200551866543) (lf 62129856946257) (lf 15302295652)) (node (lf 99517145063587) (lf 663631) (lf 1711436586065690716) (lf 99517145063587)) (node (lf 1062946280693858444) (lf 1144036915530023070) (lf 3359035) (lf 1062946280693858444))) (node (node (lf 24740957888517) (lf 101717107875993) (lf 68727060930661) (lf 16107233392)) (node (lf 10478164998020239958042) (lf 1153027620231119008) (lf 1007715) (lf 138550948364346)) (node (lf 8412526040113556504708) (lf 1761491) (lf 14093884496544365527102) (lf 8412526040113556504708)) (node (lf 16040452263) (lf 15504007331) (lf 3195211) (lf 16040452263))) (node (node (lf 9731940489) (lf 68723570860077) (lf 130307900350637) (lf 15302066276)) (node (lf 12819095703) (lf 13490495621) (lf 2023543) (lf 17047289982)) (node (lf 8486322024707295297670) (lf 6376087579) (lf 3195139) (lf 8486322024707295297670)) (node (lf 91882494582086001678942224) (lf 108203214755541699262988326) (lf 3424615) (lf 91882494582086001678942224)))) (node (node (node (lf 873787397950718084) (lf 12550840499) (lf 128108608659657) (lf 3219847)) (node (lf 810733705035399300) (lf 106115691405495) (lf 69826438291503) (lf 14362705964)) (node (lf 12013838499) (lf 1794243) (lf 8523833435) (lf 12013838499)) (node (lf 129205167038635) (lf 139103053766813) (lf 3309863) (lf 129205167038635))) (node (node (lf 1368199) (lf 100617327796375) (lf 16846266603) (lf 1474695)) (node (lf 88520954929289) (lf 7084410014100092207262) (lf 13577312605488510992464) (lf 17047126142)) (node (lf 125906229436579) (lf 1712335) (lf 141304224653533) (lf 125906229436579)) (node (lf 4228259887) (lf 761889) (lf 3408193) (lf 4228259887))) (node (node (lf 9961593105864873607174) (lf 106115288604825) (lf 68727060930605) (lf 11275534376)) (node (lf 6375612447) (lf 565315) (lf 13651140118577370775602) (lf 1638467)) (node (lf 56628540153895) (lf 14430134419) (lf 140203773386943) (lf 56628540153895)) (node (lf 35737416622121) (lf 13134568226422340206660) (lf 3359067) (lf 35737416622121))) (node (node (lf 14027202705) (lf 68723839311901) (lf 132507057823917) (lf 17046896766)) (node (lf 2214846493) (lf 8412634141899923931268) (lf 8523800679) (lf 15302574180)) (node (lf 10920940888539839889416) (lf 16846135515) (lf 3547567) (lf 10920940888539839889416)) (node (lf 132504104607919) (lf 8781695141208057757862) (lf 3309935) (lf 132504104607919)))) (node (node (node (lf 4630814725) (lf 12282388643) (lf 128108608430249) (lf 3441021)) (node (lf 118207768879251) (lf 106115691372719) (lf 140203907735783) (lf 12483723322)) (node (lf 12013887651) (lf 7315497029) (lf 16980599003) (lf 12013887651)) (node (lf 1417261) (lf 1135028616763637916) (lf 3391789) (lf 1417261))) (node (node (lf 110511187370117) (lf 9076626847213796245654) (lf 9224444023324234498218) (lf 12483354682)) (node (lf 50031738724379) (lf 1441187619047702576) (lf 9445818464107210014896) (lf 13893025846)) (node (lf 99517145063557) (lf 1712209) (lf 139105000063196) (lf 99517145063557)) (node (lf 11879702699) (lf 6913040483) (lf 3547567) (lf 11879702699))) (node (node (lf 1433759) (lf 855786745484361882) (lf 59930162339885) (lf 12483493946)) (node (lf 6375596055) (lf 1630403) (lf 2023603) (lf 15302418532)) (node (lf 100616656707747) (lf 1108007568553951430) (lf 9445881521099197104318) (lf 100616656707747)) (node (lf 62125695672361) (lf 1062977070778040516) (lf 3490145) (lf 62125695672361))) (node (node (lf 10403111059) (lf 35738356244511) (lf 139104127590573) (lf 102265856147496)) (node (lf 4362346525) (lf 7896134315035445444742) (lf 17114783959) (lf 126459138850916)) (node (lf 128104447402149) (lf 14967070875) (lf 3178765) (lf 128104447402149)) (node (lf 106114751766673) (lf 1908841) (lf 3457393) (lf 106114751766673))))) (node (node (node (node (lf 1335429) (lf 132504104607889) (lf 62129454243881) (lf 3408249)) (node (lf 1286297) (lf 69823350956079) (lf 9298240007368015970476) (lf 14362673192)) (node (lf 106113677893777) (lf 936859236700815496) (lf 25233899624) (lf 138554572243056)) (node (lf 8560118009301034123400) (lf 68725718605853) (lf 3326223) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 101167217918116) (lf 1080992019110461640) (lf 3383707)) (node (lf 118209782145171) (lf 105015911309487) (lf 9372026984762365821102) (lf 1474639)) (node (lf 55528357437477) (lf 14832738501) (lf 16846250171) (lf 55528357437477)) (node (lf 90673421238059478307602444) (lf 140202699612375) (lf 3359031) (lf 90673421238059478307602444))) (node (node (lf 110512261243017) (lf 101717107974297) (lf 68726792478821) (lf 1695879)) (node (lf 1286173) (lf 141300197630113) (lf 1007735) (lf 13893058618)) (node (lf 125905692565637) (lf 132505178546321) (lf 14093884496544902529118) (lf 125905692565637)) (node (lf 12819226795) (lf 15772459235) (lf 3227975) (lf 12819226795))) (node (node (lf 5435957257) (lf 35738222026781) (lf 139104396091627) (lf 1245263)) (node (lf 10671579287) (lf 13758963909) (lf 1859763) (lf 15302459492)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 141304224686273) (lf 127005875364007)) (node (lf 62126769446953) (lf 1892455) (lf 3424613) (lf 62126769446953)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 7047258153) (lf 3506553)) (node (lf 1286277) (lf 69823216705567) (lf 69826572574823) (lf 102266124582956)) (node (lf 2886000675) (lf 1679555) (lf 8389615707) (lf 2886000675)) (node (lf 102816082665643) (lf 68725718491165) (lf 3391773) (lf 102816082665643))) (node (node (lf 581639) (lf 11437512784544503578646) (lf 7315742763) (lf 11275395112)) (node (lf 7896026205551422750854) (lf 140200551866527) (lf 62129856946225) (lf 15436513382)) (node (lf 125905424130211) (lf 647239) (lf 1711436586065690684) (lf 125905424130211)) (node (lf 1433647) (lf 778321) (lf 3522875) (lf 1433647))) (node (node (lf 9887797112474236461060) (lf 106115288703145) (lf 62129722662989) (lf 16912539772)) (node (lf 85837127663781805736280076) (lf 1153027620231053472) (lf 1007667) (lf 13087801408)) (node (lf 1368103) (lf 1794259) (lf 14093884494345342271550) (lf 1368103)) (node (lf 8781505959783715651750) (lf 15772442787) (lf 3244363) (lf 8781505959783715651750))) (node (node (lf 11879456905) (lf 68723570860061) (lf 139104127639725) (lf 15436284006)) (node (lf 14966579351) (lf 125907571875973) (lf 1040503) (lf 15302516836)) (node (lf 1384489) (lf 104576584825608357357961242) (lf 3227907) (lf 1384489)) (node (lf 97318524526761) (lf 108203214782563847118569510) (lf 3195245) (lf 97318524526761)))) (node (node (node (lf 2483101701) (lf 12148170915) (lf 128108608659625) (lf 3375485)) (node (lf 1237015) (lf 106115691405487) (lf 110621361574202983892762670) (lf 131952938975276)) (node (lf 11476983971) (lf 1925315) (lf 8523833403) (lf 11476983971)) (node (lf 129205167022243) (lf 16980353229) (lf 3408169) (lf 129205167022243))) (node (node (lf 1630343) (lf 7010591510958326464662) (lf 16846282987) (lf 12214255623)) (node (lf 828750302635278472) (lf 9371810785588751483038) (lf 13577312605488510992432) (lf 102266795671606)) (node (lf 99517413531813) (lf 1695943) (lf 1153060609606910172) (lf 99517413531813)) (node (lf 7449485359) (lf 6241787937) (lf 3440961) (lf 7449485359))) (node (node (lf 1302673) (lf 864792845495894168) (lf 62129722466349) (lf 11543969836)) (node (lf 2080595991) (lf 581699) (lf 2056439) (lf 1638595)) (node (lf 56628540203047) (lf 14698569875) (lf 9445881521099734106334) (lf 56628540203047)) (node (lf 62126769446959) (lf 13134568226422340206628) (lf 3211615) (lf 62126769446959))) (node (node (lf 7674638256168252833928) (lf 68723570745373) (lf 139104396091597) (lf 94568469331996)) (node (lf 4362346527) (lf 1630279) (lf 8523800631) (lf 16107880560)) (node (lf 10920940892388331929608) (lf 14832853147) (lf 3383707) (lf 10920940892388331929608)) (node (lf 106114751766697) (lf 9076843046387410583718) (lf 3375473) (lf 106114751766697)))) (node (node (node (lf 1122437) (lf 12282388627) (lf 132506789388489) (lf 3473789)) (node (lf 100615985504407) (lf 106115691372703) (lf 140203907735727) (lf 12886376512)) (node (lf 15235113123) (lf 5167947789) (lf 16980598971) (lf 15235113123)) (node (lf 59926672416811) (lf 1826911) (lf 3457325) (lf 59926672416811))) (node (node (lf 110512261111941) (lf 9076653869361651826838) (lf 1941613) (lf 12886007872)) (node (lf 10404368998033204142098) (lf 1441187619047702560) (lf 8892402629997261095088) (lf 14362787894)) (node (lf 125906229469349) (lf 7583965261) (lf 140754468831452) (lf 125906229469349)) (node (lf 11879702695) (lf 7181475939) (lf 3178821) (lf 11879702695))) (node (node (lf 1695903) (lf 1126004372998078634) (lf 68726792233005) (lf 12886147136)) (node (lf 10805829787) (lf 1728707) (lf 2056419) (lf 16107724912)) (node (lf 127004935774371) (lf 999917328870719638) (lf 9445881518900173848766) (lf 127004935774371)) (node (lf 35737416605713) (lf 1062977070778040484) (lf 3514795) (lf 35737416605713))) (node (node (lf 12147957907) (lf 69823350956091) (lf 130307497500845) (lf 105564391079976)) (node (lf 4362346513) (lf 8486430125394151096454) (lf 17114783927) (lf 131956697071716)) (node (lf 128104984289445) (lf 9224371956933029675162) (lf 3162383) (lf 128104984289445)) (node (lf 132504104607917) (lf 62129454243941) (lf 3482023) (lf 132504104607917))))) (node (node (node (node (lf 1597573) (lf 8855234388183685070992) (lf 7047274537) (lf 3424633)) (node (lf 12147957893) (lf 69823350956063) (lf 1957999) (lf 131952670539816)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 2056315) (lf 106113677861009)) (node (lf 8560118009301034107016) (lf 8389369933) (lf 3211543) (lf 8560118009301034107016))) (node (node (lf 73735) (lf 1499191) (lf 1080992019110232232) (lf 3441023)) (node (lf 118209782210711) (lf 105015911309471) (lf 9372022478413690945710) (lf 1695924)) (node (lf 55528357404677) (lf 15906611405) (lf 16846119099) (lf 55528357404677)) (node (lf 97318390292645) (lf 140202699579551) (lf 3424567) (lf 97318390292645))) (node (node (lf 6198790635083801870468) (lf 106115288719529) (lf 59930565189677) (lf 1753223)) (node (lf 51129505521691) (lf 869299194036617376) (lf 974947) (lf 14362820666)) (node (lf 125906229436549) (lf 1080978823360118928) (lf 14093884496544902529086) (lf 125906229436549)) (node (lf 16040452267) (lf 15369789603) (lf 3293511) (lf 16040452267))) (node (node (lf 3288604689) (lf 68723839311931) (lf 132507057873069) (lf 1695896)) (node (lf 12819095707) (lf 125907840344261) (lf 1728691) (lf 16107765872)) (node (lf 6715398561535624495238) (lf 6376104027) (lf 141304291885296) (lf 6715398561535624495238)) (node (lf 62126769446929) (lf 108203214782563847118798918) (lf 3457381) (lf 62126769446929)))) (node (node (node (lf 1597587) (lf 3959840803) (lf 7584161833) (lf 3539321)) (node (lf 1482909) (lf 69823216672815) (lf 62129856897071) (lf 13087637548)) (node (lf 11208532131) (lf 1794253) (lf 8389615675) (lf 11208532131)) (node (lf 102815948431523) (lf 16980353243) (lf 3522845) (lf 102815948431523))) (node (node (lf 1122439) (lf 11437512780695877238806) (lf 16040960235) (lf 11543830572)) (node (lf 10268893321) (lf 140200551833775) (lf 62129856913489) (lf 16107602032)) (node (lf 99517413499043) (lf 778319) (lf 1711436586065559612) (lf 99517413499043)) (node (lf 3288719403) (lf 778273) (lf 3350935) (lf 3288719403))) (node (node (lf 95117487743109) (lf 106115288703129) (lf 62129722662957) (lf 17046757502)) (node (lf 10478164998020239958028) (lf 9445602264933327044768) (lf 811091) (lf 13893107776)) (node (lf 30239724216359) (lf 1728659) (lf 141304358953151) (lf 30239724216359)) (node (lf 1450033) (lf 8634112179769926238370) (lf 3293515) (lf 1450033))) (node (node (lf 14026940553) (lf 35738221912093) (lf 139104396091621) (lf 16107372656)) (node (lf 14966841503) (lf 15369609413) (lf 974951) (lf 16107823216)) (node (lf 57727649128487) (lf 14967087323) (lf 3350935) (lf 57727649128487)) (node (lf 106114751783085) (lf 9076870068535266394310) (lf 3309933) (lf 106114751783085)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 132506789404873) (lf 3391869)) (node (lf 1252017190627065862) (lf 106115691405471) (lf 132507192090855) (lf 138550008840236)) (node (lf 12013854883) (lf 1925339) (lf 17114833147) (lf 12013854883)) (node (lf 837765199746654370) (lf 16980353181) (lf 3424553) (lf 837765199746654370))) (node (node (lf 1188959098322862084) (lf 9076653869361651925158) (lf 16040943787) (lf 12214919222)) (node (lf 32437673631771) (lf 1581121) (lf 13577312604388730732592) (lf 13087719478)) (node (lf 95119098552453) (lf 1827023) (lf 140754468946156) (lf 95119098552453)) (node (lf 4228243495) (lf 1585318752055590944) (lf 3506497) (lf 4228243495))) (node (node (lf 1433745) (lf 94905178124558541550665770) (lf 68726792429645) (lf 1474712)) (node (lf 4228112411) (lf 811075) (lf 2023651) (lf 1753155)) (node (lf 88858040197222780681601030) (lf 1810629) (lf 9445881521099734106302) (lf 88858040197222780681601030)) (node (lf 35737416605737) (lf 13134550210374361710628) (lf 3244383) (lf 35737416605737))) (node (node (lf 1812127763) (lf 1564735) (lf 139104396091565) (lf 12080873500)) (node (lf 35736342732817) (lf 1468216364241534982) (lf 7986798647) (lf 16913186940)) (node (lf 10920940892388331913224) (lf 14967070931) (lf 3211529) (lf 10920940892388331913224)) (node (lf 97318390276241) (lf 9076870068535266164902) (lf 3408241) (lf 97318390276241)))) (node (node (node (lf 11074084997) (lf 12550824099) (lf 132506789388457) (lf 3506557)) (node (lf 118208171548823) (lf 140200686117047) (lf 140203773485287) (lf 1474627)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 17114816747) (lf 8338730055520019054755)) (node (lf 33538393350181) (lf 8523604059) (lf 3522861) (lf 33538393350181))) (node (node (lf 92919001391241) (lf 9076653868811560468630) (lf 62129722712165) (lf 548871)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 9445818464107209818288) (lf 138550679928886)) (node (lf 125905424130181) (lf 7583965201) (lf 2089087) (lf 125905424130181)) (node (lf 12819243183) (lf 6778806307) (lf 3195205) (lf 12819243183))) (node (node (lf 927837191354318982) (lf 1126004372998078618) (lf 110016382146554406048989228) (lf 1245251)) (node (lf 10805829783) (lf 1859779) (lf 2056403) (lf 16913031292)) (node (lf 100617059377319) (lf 1108007568553951382) (lf 141304359002353) (lf 100617059377319)) (node (lf 62126769446957) (lf 1044961022799544484) (lf 3539297) (lf 62126769446957))) (node (node (lf 1253523) (lf 35738356211759) (lf 139104127393965) (lf 13087604776)) (node (lf 106113677910173) (lf 8486466157489704943750) (lf 16577781975) (lf 139653278580836)) (node (lf 6789194545579406164104) (lf 1810525) (lf 3211535) (lf 6789194545579406164104)) (node (lf 106114751733905) (lf 7047274597) (lf 3359091) (lf 106114751733905))))))
set_option maxRecDepth 524288 in
private def p2467882 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14e30880528b3316ec2cc459f8b76167a2bec5fd0bf50db631285d306d90c2e2e7830a80a715f402945818b02014a3b9c24b0ee51c0e16c877881c313b4381405d80ba0382361c2df0d851e3627787488e9713bc3a5415589ee05523c5c4230fb11e0e1a687c88c330ffc3c6458f85b61e2a14bc219052d125610487828757091c2c741578056055a0acc02b02b10e8e198849486730cbc1d142e385a60b8a01bc027006d0bde01682f6812f00a404b41c1867207021a3c2150c31011e017804686670ccc1a340ab806202aa056c031015902a601880a882d300cc0b441678066059a0b5c03302d50cde19b83aa85e70b6417944a5867212921e7c2df079d0ea619b83a885ff0b6c17f42fb85b60bea253c339094d0bf616d82fc838f071c3ee454d866e1532405c29f0ac60b3a404c48d100f0eec1f4480589fe0be41f7426184c2014a2b5c4d707c100062b580009007103420786fc8b5b16ec2d645ab8c4a16aa400c3c7023d1ffe05282388aeb0e742ba44d38c4a134a3fec18f04b91fee39c86028ff3140c05382388fef13842ac42b1856215640af84e1046d1fd6207878e8fe708643f8c525032609723f7c5090f1e1c3429547ed88e60f8a1b1c119022f045c274435d86ba13641b145f18a1214ba2c1c4ff05f20d8a130c5f10b05096e13084e104b51fae21e852a8d8313b4360437586e60dd412f47e981360d7a3b9c239046e02743b9475982be08da1b8c37106de0d6a192c32506420c0a397c4870e5d128e14e829b00bd10d60ff8758856313f42ad85590672138421a823702c2128a157c2af0562017a2aec0a1016901d601f80748ab7157426a855a8fc719b43f186628fcf103c28247e5883a0f6a3f1c1610f5d1f561e187d48fc30e741af47df8a0613a23eec43703311f6e0c7811e8fb3080c02181848faf14242a445c18c021702304c0450309181e30386090bf11f5627c849b07dd1f4e23a85348e17091c38547d18a1e1f3e1c5852e8ba317441854595877610043d4859507a91f3621e853a8f9713641ac47c9871e0df23adc23b047207243ad47c78a5a1f1639e84b68f8707ec0f7805e8ed707a4384c70900a5179e3b585e68f83112c296457f8afe014a378c5170de21baa3dfc3bb07cd1ef60b082368b2f165c0bb47bb827a0934112471b88220f722cbc71b0b2d1ee6052823a8d8313c436045cd8b9a0c2a2cac7550b291dee05083608e27028411c40b3816605fa261c42309851bc628b86e10de21dec28c84df0e251c0e27784f10e061b043dbc0a10edd1ed60ad82368f23137c3c847b385da0f7a3cbc3c3082a1e5a3d8c0a104751ebe1e184ff05f2104c1fa47ad89ee054c115422f805200ac11747ab87aa132c29647a98802054c0b847798ef214dc192877a8f4f0864149825e8f4b041c0ff8253059d1e8e10982248f431c34296479f87860ba420983de8f3b04fc17883de8f37027402f4799869a0d623cbc12d07b91e562318793878a0f6a01dc03b05d60c22389c7130f230b941ac41f3840a07cc02f478f89da14120e0c0710382017a3c6c3bb07a91e2e17f841b05f51e26284852c8ef314f429c846508ea1de22a6c0e906f60eaa2a5c54d098a152a3c3c51504ad1e1626484cd0a911e0e27a828904591e06266852e852f063414b477f839206123bec2e907b5188e24684b28b97137429d43658ac21d02156c2f906c90a962e5830a852f0a9412e429585560ab402f41c5852a0a5a070c0dd04be098c07081c48aeb15d431185488ef714643bcc51b06310dae1b58369076d15c62b887648eef061408781868eeb0a4c11c477382be017a3b8c18f035107160e2805e8c3304bc112458d8c3216322b8c5e70a0a15c4305476f85f213fc1b0476d8a12116429645b98b720b022cec1a50b3a14b23b5c5fd0c391da617483de8ecf056c10d823a8ecb0eec1ff83d68ec7158428b8761853e13f42ab475f80260b6416d8308852f0a5c02f470b82be1c2c14d875d89b608f23adc0e100bd1c2e14d82348b1f07c40af81848ae715cc2c7459d8c3a17f42ce45e38e16178a3acc1f100bd1d5e2fb87558c32178a0a5c187030a043c0a54753825608923a8c21504491b0e1e386c28e531024282871d057d16e62dc87290a091d3e17c83f48b3718642cd474d88f614da3a5c3ff0a091d2620185048d8701fc00945e58c12179231dc6c30c76004a3a3c6810dca107c373467d849e094433e4745851215223a1c053061615fc30985ca8e431c8411647418a2e14da2eec7250581176e2ee85da8e7f0d2c1b0473d8c2e17da39dc7390be917ae30485ea8b5315cc2d447398c4a188a39bc5eb0c12189a39ac51d09d11cce30486068e6317a4301472f873a1512396c34b06bd169e31386090b4d1cae0a983e88bff0d2c1ad44d38bfe134a2c2c4f707d21344117456f80a615bc2c247298ae6183a393c2bd0e4b16cc30bc6190c2d1c8e2d2860286ab0d5427445e98c4a17a2390c5b10b4b18942d2471f857a1c76303871b8c1216d238cc00100a615ac309857e8e2f17f42f347158ae616e2389c38f072a0c622b6c001061615b430085cc8e2314b4387c5050e1b185c385c6190c091c262be86110b411c1e20c816103090c5618a8012891f054c1f484d1045505560aa848f07d11c0617483588df71c0437d84030df91c0620483ff0e01) (q (ReplayFast.packedGroup 6 0x128a397c2f9100a1cbc1ad487989e60a14249854690ef17b43a9c2150ea521d6225881a909f112c427886c90e7168c2e8487186b2020416c402f805e00cc0c2486f854212742ab486d889621aa3eec4f50fba15fc1d0854890d70eec1fe83d490d313cc40440a3843a128c051805e894f10bc25340a3814608e2072c045030d02ae07280aa8c3b18742be86150e720ff42468623075a1512433c21b02c608ea00ec01d0169219610d82da83070604036818290c714243e747b9843a1ee23aec3c3027e04b416d83f4846b1d7411a48158a4213ec40a475182661d42111c011001e001c18c82230f05218628584450a5908f612981ff03e2128c02f809d0479211e1c2884682cb14040b2485f8e1a1e222c0c24b013a02d2082c5910b0103fe08280fe90bb125c1e4880490b70804126818081ff03fc02f485987861ebc2c5880481c70a7c27e82cb0592038c0e047d588221f5242bc7f70a59215617c859490a7126c27c855501de155a428c4ef080e1412317c1f90975168613f82810ade014c2d0862f07020e1c41f85d103d6112628584490a5918be02985a10a5e14c4285850d0c5e1d0c22e81ea909f179c3c4462f88a218ba426c2e106b1212e10a82170c751b863708546903f112c40f48498702211e286852e908b0aec160882504fe03f43a1484383c603f416047f789960f4a071c0df01c61fda3e2c7c50a61210614282870e85122e220848a907f075431787430917142c29642b58922122c3a141c986be08ec0e480ef05691efe1fe84f3091a1efa404c3fd101120f618282e107a51fde3fb8238907709c415d4839843614040b1823e906f0d841ad80ed106b01e4054457b8d42132c1f3444d826a0892026c0530af6013221fc43f089919fe1a583588a231234350854b0a2219fa1aec09506b9144e2898544906703ec1db482f889e12d2416c51b071e14e2413c6c5105a119423a8827105e190a418c081012218ea417c51b0a7120b629b853d0a32209e362838f104d1c0e23785370e0613741ed482b87860fd2414c095073a18922cbc5970581209e1ca8642904b0a04411c0f5057920860e188208ffb087c3fe4821822a066240fc6d907a5207609a87a28eeb08643ba479b85ee17142e642f380460bca223c4cd0a8d059612484a3046e08e40b2879a8373111c0dc45958a06028439f420b824a076c22785948003082c10680008aef005c01b82e30b7615da2eec5dd0a61206e3c4873d096920663e384590e2f1c5c30e852c902f14b439e84b28f8f116436d458b8396059a05ec25704b210b405e858b0ba1169e22981db0f8d0ef605283530edd09ee10482890f5a169c36641b9877a1b6a068c27b01a20af20dac1b9036a05c2068c0d104b118d60e982850575180628083cb02c60fc22f7c1430449117e10487ac8617117c18585ee877f085c300422f845e18d2091c3bf024520561a884e8855b13fc1564813878e0f82408c21104820a7c11b46458a36146433380070c89203e26385048cc31bbc330480d88ee11fc37646ef88de11e4376c6ef0022001c00780128cc31bf437684750022001c33047f18a32146c32647e589e21a623eec291051e15fa091c12307a91f6610882410449191633385190a3619123e4c26501f60af200ac171002a05d23c1c2dd05be13a235bc4ff08261ada3bcc47b0a750a2e28a828b0922151a2e5c5cb07c11a0e3418778889b11342e64779800e004400785ce8eaf1234279854485cf0b9c3f2471985ce104c1ed46e18e7612d2367c51908d214ea2fec6cf0bf91b7e14282870b011b7623c84690c9b1a9c32646db824a0f5235dc6bb0022001c00786008db31d5c25a46d5839205a2366c5150d411ade17c83c30f5e0fbc0e584a502ce10bc08783dc8d4313cc24685468d2313dc0a9840107760faa321c0070c850df607380ef06f91a3e23b853c8cff0e7c1d087428c931a4434a8475000e1922330c00f0bb1193e353853d0a72119423a851b0c9b004400780070bf517f6008800f000e17f2325c39d05ea0d72324c00f002216ba323c4e306b51916008800f0c21190e008800f0c7506260c487188c83076c25b420780aa081a31ec4f50455032e1c580fb019518be0ea84410e8507be14982490c6e0b1c0f787c3013a18ba31bc1f504a60b1a317c219046a08e426a850104ba063c0b4462d84421fc4007462586ba0d7c27f82fc87ef088410f831287e714c42968385071a142c2e6405d87e6135c1fb405980b20172009c64b0025184e32686248c2318ac30946018c6e18422fec63d0c0117ee31985fc8bdb191c2fd45d98c9217b22e9c64f0bb1173e31685d28b5f18bc2e7458f8c8616ba19ac51b0f050cb619a858e8633191418c42db806a0b6a17fc33505fd0bee19a82fa85fb0cd417e42f7865a0b5417b43198c820c62008c0110631001e0038318801f003c18c40138dba004a312c6df0025184e33080128c231adc00946018d9a004a2fec6a1002517ee36c80128bdb1b6c00945d98dc2004a2e9c67f0025173e34780128b5f1b5400943138626004a16dc2db00250b7616e8012861b0c3400942d985b2004a16fc2df0025168e2d785a28b1716bc2c545798b5e15e2185c5d90615170e2ec85c28b8f17642e345918c0216422e2c6010b890a9630982a48003184c00045bf8c2617b22ddc6130b7d) (ReplayFast.packedGroup 6 0x1adc10688ee84c309cc39385f0841b0fd41f7810f0b15025e2d287390fb500062038283000100a60a381330b9d0056141827d0d69000630785990c061ce42f485a502a61eb4455848f11460fac106878500520cc424982d50742025c2c38589000209840f180148163022c359808b01611d9e12585030ecd02c605885030d5102c635480b104961d9e05087670f8f01fc47345758fc21d5a058c08b016205a2153c0850ced08ee30786770e2a208a0b4c6ad0d521404050873f05f21a8a08cc08b0d3902c608c80b1011602240b486a88393099434d41698a0602841a586d5039208e208cc08b01620f9435482190a0602841a5823b047205a41af8119054e0cdc29384e88a9b0eec20087c68163091434e82450a9a02c434d80850a2a09f433b86a91046140c1a585b10aea0d7a2a6c2450cf202c4042808900fe19dc2fd854d0d62214413986050c2e218a2a6c54d0d511dee13785390a7623ac345454d8a3a0864281834b09d20d7c08e854c8ceb09bc33a454d8a9a098a08ac51d0432045236ac4e703ef21943bd41ed825205fc0f681f700bd1506265854107d105a610c823b0daa08e208ac11502d123c623a864c91df11bc20e83dc847f11ec4094115847e045412e48238f921a6a2e3c5c70d1609bc33b4169847e09740e181688ba309cc42384490cea174407880f70add19d60eb82c08b8f0aec15e81d701f619d22c9c5c70b250a1e143882291db09f43e448eb88ee15a2433c50110cd1dce28e8536860f0f2c3b9401f803e009418348e9810202443c148e78b2a022416d48e5872a236e003801111b511ae23583e0847b058411e48e382c208f40c24145828a0f82470c07f05b5237e083810100bd1dd605087748c5f106431748dd8a420e942aa48db801e18422ecc27f03aa0aea25cc007001e00442ec4073897201cc25d477382c60fd2019c033055e1dca01ac3f9006a0fc202ec4190936017246cc49f07920fe2071c5610a2e038a325c0950c95235e23483e090f713940b083f510f62192415c41507861e7441584e891ab157c29c46e58dce1024372482b82c2219441543df85de0f7a469c35309d1219610e886491a3001c00780110bd9233e003814885df0bc41778319119b003c00882d891970f1c27448c98022163a463c4c50f81038e0718760918b043c0b347cf898a1f3a333c34b0e0100be333802e886b199c21a489d8cce227223ec66708f9172e33385ca847b199c11e42238cce088a051c66701451fe633387f881ff199c07f47038cce1c0a0b2c66702c9001e3338006801f199c007462d8cce18b23e1c6670f850046333801083df199c0f744a38cce128a157c667055d0a5633382948ee7199c3b9475b8cce1d6a0f9c66703e5071633381c480bf199c02f48c3878611cc3be402380460d62037c06f00e606123e6c7cd07a523061bc84e8917b131c45e48bf88160f5245ec44f08161b6a233c3c908cd08ee10c823a8dbf09e415d45918b221b7a45dc5ab0e2a185c12c82bb01a214bc1b485a09173102442e48b783be114c40d48b588a20e3429848b388a614b2458c153101101ee11b807b046922be1248103058d22b608a81668e27140c38946a784f21f22333c6670d4d191e32383f88ccf022c33348ab82a608a231ec2090c79227e277889e915307743a1489f87fe227a453c41d0ed122962e082e28e471c8c282486b89de1c423d0c7a110a1200e12687528db3200c34346078d56103433c44c98c0e12d2118c6d910d508a611884c90451228e26884c70455228622587ee892f057424b485f90be1e3a44fc5050bc6186223ec46b08f9227623f846d002111f623e8010913702140478656913314dc19385388c7b0a2431e46bb871e0e5435d4897881e179439983d5098e1f9a36cc48d0db1212e270884a8647130419184ba907f107441f489584ee1f5a2cec459024a1672449c4650a790efe10a83be9123118c1ee488188ca14da3f4c3530fd115e622b83870a6100de01b85790b91184e1248238828304bc0a086128fb71e143d64497843e0f2c09487da88cf064c2338497087520fe27183da8f370e3c29a461d89e61872197c2d5065d16860f3883e85730ae42d0472f89fe1cba15ac3310569123e27b848e805f091c017432f865e1e6a437c4e31101028e00480a28eb700cc3ad475d882a1d723e8c26d0fa12176278850490b3104c42c40cb84e6032a425c56310dd1dee281877a8e370f0c38d471987861c62173c47105cd1926377864880b3015402c47b98a061ee2406c41710b91bbe236880c8d8b11a437746438d8a190a196c213109500d601a832c85ff00d417f42fd806a0bf2202c40503ca05c2447c46d0a6d02b602a803f015a02d2446c4d707b9222e0b085011055220e23d81aa8e9f0a4c10c823680f7140c03d402f883614040b082f9005e0fd40ff81f1110500be0b0841b005e1d3a3cdc39f0f3500be27284d702c2106c017488988420f6a3c9c2e908421e4a2e5c2f107c2172c1e2838f072a001a415c4151055221e2348536910b17ac31386cc910713943fc42fb806a0bea3fcc4a30ff2017a440c359004601e416f487f846e139c1ad487d879605741f845e78bce14c2019c031006608ea38bc44b0e2e21b243dc181003e06123dac21b0f6902ae358826b0d1501ee03d80aa805f00bc11b81850086))) (q (ReplayFast.packedGroup 6 0x13ec2ab4199834e06ec0cc422b85a20b2c14e843483631164388410584e2116442b40c78a1e099c13c820909e2180c30786050b4a16ac38a81050c2e08b412c80d1057a1c44297807706d2031c21c416f8a1e099c2788505020a1884296852f063e09e4104822d021a16c42d5825901aa01dc1b487250179043613c850f04ce14bc1d982bc820b09e410484f10e2a16a42d686df057a08ac12b80d10362019c0b78105021911c628283b58c1615f4302861708a614c41da84b688c7118c238800688fb11f4409470d8c2e1d5409287aa8cdb022c336462b8e1a14c22ecc41910f61ef21a9c35301360d822d0c38b1201062616882c9020e071205bc51504b21e1c05b80b90311122e08382d088b718ac336401b8036229207bc5d9116a03dc14088fa81ef122c42388b50e86168407b431d85d60b94466431986320044003800f05b20b741ac41a588b6069418e83d88e07107438146978a4a1a5a480c45304ea14c247fc50b088a14aa47ec3450981239627f834b09d20854438462b8cae198c29f862b0cd213fc1a582f90ede17fc076833706f20dbc43888b7042a13a22a4c4890a710a363a8849081b30a3412c80d90a9112261c788e4878312241e048fb908e0aec15e80f10b4115c61ff8570913b04bc44e81aa91f3113c44f48f78812141247ac8f50d391a361ca868c91eb022c32e48f3861e0c5c24148ef8816179439988bd0a0908c6227823090ff17a439c88690f7e1a843ab814d05ea09dc1ce887e83db056c0f64841881a13b428286050c2e183c38a850904e6207442388410e211eae22c87aa88bf09e422f48bb828e22ea475c2e90cc522ee09982dc91631e7c099814705b521ce133850f0a0a180c30788bb0c09067628785050e22180c30785ab0e2a095c06882bb035e06743844113821e044c11b483b8422090411b482f84fe074441d46ef8ee614e41c786ee8fff08743ff472584f21f4439285c68d2b0bbc458405d82c20172324c6ef0c92119434a44c3868a130a330c6c50cc2119437e463f8bf220ba223c8990a6e10bc117c319001e111a074c0e906f60ea2107c22f0d4a1a7c3a141eb8e1207ac31f88728317083c0c5878691c711bc29b48dd8ce2236613988d79136194246ac6ad05f21aa2279c4f30a79232610882450e25230e2818734916f138c1e588708f8314243e0468d89be146428d868c915b049445648b188e20f6a34bc52705dd0f061e083e68c8f1ce42d285150c8e12520a0c08102821a5a456c1d70b2d21c6011887084c30a0c130484188ae2102448c3c511210a9e21082a70ed122ae28e853a903b078c07b47838786104438d83db060e009601282d88d1b0bbc1ac467b8112004a2d7c53909e711d4322410b89e6042a248c0910102184221cc31f017900b6016802b07d50f3e12187bc823b10e408e83ce888f001c0088782865b099413781c90cb619ec3468251089a021c196414f8e721694248814f088d164e1288087103a01f43a985ae89ef164c17b435d89ee0d72200c1db080122a628088a8912f112c44b458989ee1622019c4fd0065211610985ee847f04c411f47758a061dd2224c271089108c61fe82308803100442248a9848e238a114c4f3045120ae280882a8a8313142a04589880216220f6c00b03d900ce1258032847b140411e487b89b621ea43ac4f3116121be28b88d48f9f09cc3e7477584921dd2427c411118500c6018886e8fc3140c3f0481789f62372404c4f911b10c1e28083068f63070c45643bf84220efa2c8c40f0ca50cae2078174814f00c4053805e81ef03dc16041e78a061ec20eac4770ee5042e1fe848d089614243c4884f10ea205c30a81e703aa0cac2f487391012151c015810b050616420acc00f000e2322086c10d02b10b5e16982d707a5228e13888b68b2316440ab488d82b60602417c1df105d2226099814700250b5616a82d707cd21d624683fd10e92116092844f046100a609e802890530eec20086da8f7b14043de482382421e8a3f0c353014a0d7a3edc211048611323c2c46d032606a2384c70903d50e661cc839311b51dee23f853a800300043b84449904a112445488448ee3022c359457b881a2172153c0890d8508a624685e90e7215ea058c3c511ad0006045869d011602c400086990d620a0c13082a68003022c05880010ee21a643198283010a19dc07d82bd0d5216c42da834b0b4a1ce439986a3011208a4356874b0d560ba438086c311120e3c36e4771811618cc0428677039209bc28e868b0ef60e3c1ca864d08da064c3b9856903f206a4094813700fe0c52179c2f30cfd1c9e09c888c8d6f03ec13782bc8003000408c4647905215222c5c25d0b16098a2e3c0fb04e60af2000c00108cf022c3544001800202c432382830d6a0984198c08b0d61098607d838b04c108a63b782f904510006000823b811619e2000c0b10c8e0a0c00086b5066208ec282808b0c0d08ee042808b01f6183c38a82bf03ca0af4356823b0d5e171c28e877b071e0e54233864c8663191c000808b0d5a0cc435146b5810a022c33b464781161a622e7c40d0a09162e07380c286ab08841aa435d82a6101c1f6858505ea0d722c4c153100d111e223822a8b0f04bc3b84229812a08a2000c00110a108a627f8229045a053426687850a8e0e74243864686630be427f84130786) (q (ReplayFast.packedGroup 6 0x211a240c4f10e2110a617c8428861f0c3c18b8480818f099c06345c189fe0be41b845bf84e616a638f8504898b112c44b861b0a56131426588f70bc622fa07bc0f71171160e22c889e833b1a3447140c7841213c428282790c06183c06385a50e2a1eb42df82bd00ce0672122c70f0fa1043e2d486a081df09cc430884081c319cc07086eb0df2214428284ff0e360be41fd840d00761bfc2e98707021e1bea070c6730d821acc37c8211048a1c4c37586c1014213bc070858306a203bc19b43df91220f7a1b3c2110a0213a215dc4ff06961a920f1c2e30b821732004c5170011034e3eb82bb057a0d9c06981e30e85130641584c0876b09c41da82c087af16d439985b30eaa203c1eb401b8cca006a07bc66501ed05be332816e818f1994063443f8cca10fa05bc665016d0676332819c9083199442048738cca21ca2b6c6650ad907ae33281ea8e13199438444498cca11222e8c6650ba11dae332876a8fbb19943ee45118cca1442026c66500990ae633282b8817b199405e47438cca1d0a185c66506150a9633282a48adf19942b7457f8cca15fa029c66500a5173633285cc8c27128c309420780b6081a3c8c13301020c32346c68d0a361464326808b0c8917f62fe800f0022001c0004093818a024a2ebc64509121e4214dc011119d068e14d81a286ef0ddc46043c1867219942eb85d50b8a0a9417b83c08f7708443dd487d86de0ddc1ac477d88260f0c3be46a585f20d6a332c6a5011619920cec2670339006e225801a8c8f13d432341b18a1206c206cc51501b1053e27a814e8d2b0c3c34a40b384a602ca235c25308d50a6e124829a8c13108c3044075820e01d21d9c4f507650a5e12482968007091c001487b88d21df238cc4790e31129e2b28201094d21c627f82f907e91826100860890b71074361877c8e17180c2f485888b7f099c36f40b3909e057c059870a88d716fc235483789fe0be441b40e5884603923a7c5010e9d2046095815d0832216a1f9c4f902c620421eac48707f1006e20485050e22181426587550c2e0f4c1ea88b500360fca3dbc4210f651e2e20d80450f6d17660b0824704021e2c25185d8854f0114153812d027e01fc3af4867878e0b7a304c2530c111fee1e184e885370a6c3e9c10103e51c6e17c8352859b11bc38d42b391de16d214ac4690f2506fe09680b081d715943e940df8796140410d84e880e7155c2aa84bb00e603bc14a81bf055e0aca054c0a901d6037c16647c3838a097a14dc1a305920a6c42745bf8bb200fc2514033853e00ca0d1c24905960b4410284a2833f068c0cf84b48587094c1618435013a08d22d4c7fb0e9106f6163825f017e10d2038c2cb037a037c038805e88c316fc230458b8b52062408087c280eb07fc03a400d801a063c44d858a90b3137c1ac4857869613fc274422b872a0e3c3764003800608aa14bc003052d07be00181ee8b53000c2d444a78006129a019c0030065215600188ba8983000c260431d80060c72012c0030049062600181888c8f000c323482b800620aa153c003054d1e0e001878290a7000c43840e38006038a11ec0030479213e00188de8f6f000c3db484b800623a2017c003005d10d600184348ff3000c3fc40ff800603fa0b2c00302c90fde00183f68f87000c3e142d980060b6216fc00305bd0c4e00183128ebf000c3af431580060c5216ec00305b90c36001830c8c4b000c31244a38006128a157c003055d0a5600182948383000c0e041f3800607ca0e2c00303891b0e00186c280bf000c02f40b784d202da00ec6d50142092400e40018c220adc29f800087cb076c25a434587ca0d1208ec3e50239130647284c08bb3176426048399162130202ec05d098120ae45b84c08f071e0c260480d90fa13021e7c3cf0981202e44584c0822b0f9408a420d841a1302404c8550981201643384c0847b08f4260462f8c5e13023eac80909811ef641584c0860f0c1c26047b79152130201ac0350981160e2c184c08f5f213c260402f805e1302156c2ad0981125e24b84c08e5f1cbc26047ab8f6e13023aec75d09811e9640284c08f3f20e4260479790b213023c3c80d09811c6e38d84c08edf214c26047618faa13020b2c16509810ef61de84c08e331c6426046018c0213023a2c79709811c1e3cf84c08df71ebc26046ad8ede13020aec15d0981058e0b184c085f30be426044a18942130224fc49f09810f2e1e584c082c3058426044f989f2130227fc4ff0981106620c84c0882b1054260441b88361302280c5010981104e20984c0882f105c260416b87ca05aa1fcc3f909810fc61f884c087eb0fd426043ef87de1302319c3e50df5126e24d84c087930f2426043c38786130217fc3e505fd10961f2842485fb0f9417e446b8e0e1302208c4110981109e1f284268017050c1e2846a8013158429c40038016000c0048611011618ca000c4ed000106ee28781ba852f0114050855d0e16237a0f7c51d03de0a5c46f464188961902336c29304320972320c5310c361ccc47b45ad808a094c0c345a985a20b2c0fd81c4898715843b044c18cda1ab2253c25303110d161a280570846130425384c28067091c1008563101613f43d288df109600ca07bc6050c2e183c38a827301ed10e620e877c851f114c320414f851e053a1d9c5150e8906ee13588b2834f) (ReplayFast.packedGroup 6 0x9434c4285883e1c9a135c3c909fe119421783f908520fc212cc7af010904c6098808484970044003800f05b508f604d8852846f0f2c16f422d8d1a1d320b5c77702d5057620789010e7a04fe22984b482471a7434f8631027e183c30287150c2e20bc091882f04e214a434f86310a6208b422e850d089104fe35184f10cae14141fd813f07fe214435582a70cf104fe27886a90a0a195c11b813f0d5e0fec38d88d5047a181c0ae803b0bf508f63c383c305ce19341b88666827f195c28283fb11ee1d243f386ab0cf21a8c1e1813f02ba1c6c2fd423787f613fc1ff88510d5619e415386a2846b17a4119c60310b908b629786b084531fb40424145828a021210dc5230532155a0fec1fd010907ee23288f081d70e5407541f7871620ca0e6c38b0399079e1578236839b03ec2ee41c3875e033a0cbc1c7032e070c1f840dd8116194203dc24700060864149851d0cda1e9c03d81cd01ba208423487930cc50736001851d0cda07ec08e80e1843219a41a588c281bb1de40fa813911060ca43a6824704320a4c3d380e10f0a0dd416380dd001e030a0dec6b107461a6a0d6c39f0a2501ce3b784f9093612ec0f9807282a3084427184d906960d3c1a6885507ba0f8417782e905e20c5417d842702c60544400412d825a02620c5c6670cd105f624682f70b9217140be8623096a01a419e856f052214420bec44308aa0cbc28985cc81c3091c0708293043206f20bdc50301a505e626e83c90a6e2264241416f88061ce42d2848d09e2043c2668229045a192c2a54165869620da02dc05b0542069c09d855a81e703e4079876a81ab23dc22584090c0a1c443aa87f6817b1664195407789e209e410485b10b4a08b42da87330b66185c2d5850f04ce05bc12c852d0a5e035403b830b06d20c7c05e41578a1e09e410484f1018e1c44228887282a310dc1fc4111878e087c274410989e2101c39540ff8d1a14e2077c68d0ff501c603882c881c319b410c82c501fe070c1c040d38436232a05bc14d100e0582059c1630796105c43840af8926054414288790a82152a04ec41b02b902661e3836c810b1954045868a80eb17c4077863501a501461a582f90d5a17fc0768336809b0e3c3cc404b8fea038200cc26b0f821854310861b0b3e179400c4039809601241048038806b0f2421d4033811217ea012c76708cd000e00180af0131000e00187670dc600d43b382ff00fe0eac427824b007616043af84350eed000e01a800304960fec0be817b01660a5c211842105fe008403f8025060a0cec01980510bda000c0908035025201d413b8293010a013437982eb089e1a4a026c6190dfe1bf402686c8810b178439c816480eb041c25b405189460ccc18683210f961ed2019c24b053e13f411a87b5013a0c54189830d00660c642b080850735009603f8421000605ec0be83fb05c2009418082e5021204440948297006a000c090822702da0144083884f094606b40e684870de613bc1dd87650bc217a41f383e909ee055a028c24b010a014403a84a3058d00ce27e829f0066092c1d482b0816700d417e85950dc50266001824b02f200fc25182348073062c05b40038072000c21680b28073079c0af884f02b600e412581f7016a026405080890bd907de1258045007e0ad437141e78072092c16181e702fe011437141658dea1be436686c682770dbc1d44039849600e409d817f016608cc05a413b807210d408085808073087410d8039008a163a01ac24b0f16058411e803502fe00e401f8165043a086c2c74035847a11ac0b08501049612ac02b81f704220f3c03e812b0276079c14f803483ef058412581f703ce1aa201ac31505be129401a41f789ce133c01081f6899f086c10e84e50956015c11e846b02c2140401a84cf053e12940108314899f12ac083823d096f092c16344ab8f16059410e821b0042163a175c6e7052e1bd204dc34f05b900c637a834b07f618cc36c86e502ba0be427f86ad06b603b401888710f4a072c02f804306120bac009809b0cdd00c61e484ab006105761e5815d10e112ae2e082f9064a1bb2253c07f0cf511c60478650885b07c4427440b8cfa19741268652827f04fc3db43d988ca12221d1c6570cf20e8c34e419d8aca06721d1c4a70d5d0e16237853a842f0204048830c83f7091c0b0874e8357085c469404f83f6013c0d5438185261e9c457807a86db10843b44345811619ca15ac50309461d643fc428b8d821412105c33b095620f2101c3810e8505c60b8814d07e106661388198836b09bc07d85b883631a34443419988e216e2091c3870702112206cc4ed036102e6101834480c704942c1404d8c461cec36640198e7216ac1358509089e04940ed840b0b4e20642ce88bd0372048c0d283d91036134426780630516006406c82b5009a02dc05c83850a860db202cc24d04260b24165843500b20374292825b0f461d4c0cc41778176053e10581db024a1024227885d11de183c30285f90b321d5425b84b502ee06d40dc83d9067a005c1d182e30b8617ca05dc1db024a1024227878f11de180c30786050bf2189c0a785990eaa12dc0bb86db07b20cf419f801709960b8c2dd87dc817302e405d856c85670acc33a430b84f213c4104850f0b6216cc2da85ab0c2e1ccc12b85d30a5e1d2442e842d063e0ffc18545d384da)))) (q (q (ReplayFast.packedGroup 6 0x1543294075807a01d4337806d8aca01b41ec853680eb00bc32c862902ee01ce329865700ab200c24840518b4a1ce431e8547029a0f52027c88f0a91012e005865c805f00bc33580730cba195c120828c805f0144017853b007b012c331402f80a201cc32e802f0cde15942d7402f887a0f4401e8005095223cc47b803d010a00bc32981db081a01cc331865d0c0a182c3aa857d105212d4243804f0ec619ca027c53f009d014601e8085005e194c09280730cc61974244838f0a320144232842f0cde130c0ed86730462013a028c4890a320e3c1b285370ce615943378401009f0144334403d80e6197432b8241068e1242017c02f0cc60a54244818a805f01cc32e807b0cb6091c33580750ce61454331804f09461ed40178055029a057c0518611007a01dc3378201084600840c3407790d219a42f5834b014e189c2ba4055894620ec32b402f805e19a2027c66300e6197412381ff0086013c0b0841b0309013e039865d00ea198c03b866f008607fc02a807b0cb619cc28a866b048e0014334887f009617842fa80b7087a113c04281ed0a760e3c19b87e10c2204dc02740b7891a102430c84b302420eb40bf85450e6e02da03bc5650172176203ac0730cba091c07140738cae0014063865300ba19bc2c881e508e203ec03982650b7101ce23880c70ca6002c33985170cb60aa403980850fe61ff40488489047901ce07d800500ba19bc159866b01c20f1c248405d801619cc2af80730ca2017404284770e81017607d81d704de0172039c51700e9017600586730b72101c02e866880df077c20485b880db13cc29c4067841209e4133850f00ee0af436f806700da095c06881af0e1101b62d58615021901ae133815680bb198c24d855f102e145c20b878700e611d446d400589de195c00283cb0921001627784ed0ce60014337849b0cd2198c20b87a4800b001433140478286021200fc14708261eca002c01f000a01ba00fc4eb09de195c27686730cd2007c32982f9042201741de8611046e0fcc183816307f21974209848703ca19ac03584b5008e17da035c2370896043a023c05d09d613bc32b84ed0ce619a400f8653077a18441f9865d05f2058c11b83f9090e0c1c209866b01ea0214108812f023e063c32d81e5098e185c09a810b008e01ac03681390ce2205444e413984ce231a09ac66b05c2207c087c6710a2e215a085c4ed0ce613bc275866905f2058c1fc84a10faa195c108830502161e7c0538341102a236a085c553057503d6477863e80df03d4037861081eb13bc1de866880df024432b401f85f208441218161013a106c0f3806f0f72060c00f861080bb19a4277805d0cde10242c887e30cd5017633484ef01ea13b433984ef0ec20174335840d0ca503d617c866280eb21bc2af88810731012e28c85d68017195c0058075009619bc22d84ed01ea0b84334808f0cfe19441ca84890922191423281bf0cd60ffc282871d021503d622d800b009619bc03a80f50912119433187930cd60ffc33483970ca20e5432284ed0a0a183c38a849102170d2c07d8215079a13a4281865905061a9c35b82bf0cb602140e7858681eb01d422d84ed0cd219fc33182e905ca19ac32283bb07fe141430287550f99002e03a804b0cde116c27682b70ca6195c00580f50cd219fc33182e905ca19ac3228571024a021423b853a81eb0e5424486450cd2198c248834b08ca194c10a83cd087213a433585030ae2095409280af868e0212005c657011e194432982b10c1e1c5400588ed0cb5026634780848017194c158860f0e2a01d4170804d0cae012c337851d013219ac3308385032a122435b800b0109026632b821300ea147432982b10c0a1d54170804d08b603d404c826f015d03d61098829015f021400684908133183c38a8653103a01d422d84070c0617a439c80af0a52012c314843d063622ac2bb8489050e03ec215857f115a118203ac67108b60264329840709da141430286170a1201d446c852c80eb116c338809901ea194c335840709da141430286170c1e1c5430187390c52197c32b8471088a115c276827300e903d6338845b0132194c20384ed0a0a181430b8509009619bc46e87a10be210f41bf88eb06b220fc3314099813219c2063c49104861d4a04cc0c70cd6195c09e866301321242063c04b0cde116c314865f07fe03d421e8459010a07e40858659018e196c32b85870921042e025866f01ea116404281f90cc6108c32b8135048606040ad849081eb116c1ff850909da2364388404b88b61234201810f0ce203d4335844b009605b446c810a809714fc32981e50992012a087c20308b604e432d827d09da043a09cc2030952116c29f82b70a3a04e415a865881eb12a407a42038406196428486710a2a196c28384a90a7e0adc15ac56901c21dcc29c84310911080e22d84030f1e180c141816f0cd104e62768283021d03f61a5834f01360bec3ae809881eb04e429f82b70ad219bc07f865303ca164427686290cbe19c446e87e710be16e4307860508a2110407e80f50e2a185c31a82030be104e633782b50ce2237422d848d0806198c45182e90842021409c83e3087a217a15ac53f056e15a407fc0ff036212220cac68d04ee0a0c13e86590cb60864455825d0912065424842b190a2116a157c47301090a5e13a870c8527) (q (ReplayFast.packedGroup 6 0x1d40b382010bda07bc01d80a880eb15940d18074861320b44498539063a21620acc565105a0c2423a846502b10c262b285370a7a14641ca815883f7193c1ca838f0fe207ec29b4303882e23f2156c39d012a0ab2021c3090606010c199430d86f60c12076c34b0e5d03761b080c581da0c12061c0c50185030606280c08107020c06e408d811a0372081c10301b90c2e1cb80dc817f02fc06e43078a7e159a182c53f066d08b62aa822c8603156411642ff8aae08b2178c55b04590bb624f822c85570aac11642a3854608b2150c2a104590bae1d2822c85cf0e9c11642e5894208b214cc29904590b7e2a7822c853f0a7c11642dd8aa208b216dc49d04590b1624c822c8587126c11642a9855208b215fc56304590af62af822c856b158411642b389f208b2158c52104590a9e28f822c853713ec116428d89fa08b2134c5230459082e257820a807309a401c41cd84e607320aec1db02b909ae234826a8517103c1f241e385a6078a143c4ef0ae10a162938354806b149401a400d843e003200fc3c3003d09ee1e2887a838b084c0e2419b855e066a13cc4ff0e35099e28187fe84730de415d41c1872a0702038c241042220ec038823884cb0c4434a425989de101c0eb85b88333075c207819884af183c31087cf0a0902d607680b4806b058c01a4255878e04cc3b441398f6210ea069c70705d20f0c12c82e70f2a0954069865702661242069c34d0e0e022c38080890d320dcc09c850101a50956326808b11b5091e045866a847f0e4c06e423d87220372059c50105f202cc38d87ab05ba0d44231878280a31364271851500a108d635c86e30467092405088050f8d08c6062839a83e30a243234161810202442f6414585da0512091c25303e20b1a056c69902461ac2047c08f01b901e60458652807f00fc03c80ac81fb202c20a8161078614043de879d01f908b61a286b2845309540dfc0af032902660df809884370adc129867d0cf1081e2b28536838b0d340e241098212065206ec0dd0ced051e0a38790840710f442683d283f3069c0ca41f58c1e1c540eb840f076907be1a586ac83db09c43864099825e14dc28c851b0de2135407a8099104e0e542fe84b9011601d205cc1310171036e06d833883d30abc11483db00421b0a0c2c0250d7905ae0b5818483cf004c343415f879a057c21d41d5808e04a41f041c784220efc0438658838b137c048800d013506560458490810b14640ca404f809e02120cdc2850109065e0cd819682f3066c0bc40ab833602aa0e0c77b010906fe0ea8084835f066c10341ad8b160212006c00d010906a60cd829a834f125c0424195911e02120c9c1ef010906463178084831f1bbc042418d8fb602120c5c23f010906263fe8084830f113404241838bde02120c0c62d010905fe31b808482fb066c0e341778fe602120a5c19b0295058e0c9808482bf0644042415b833612120abc46d010905260cd8482828707d404241398336052209bc47f010904d60d48084825f11dc042412988f6021208fc1370109043e0948084821b07e4042410b8a3a097202cc251031201640ff81c4802719bc00986ae8213161c042401384a2021c3a9807d002503d6116808481c7221443440e1831a0212068c34b0cfe01fc01182d8818f05fc0c080450849029e21082a6807713fc38d82f9008a106c04e803b0ebd028e246805a8013101c278850501461ad430180a3018e169422f8119014e145c0518603041216943d6827700b6121c0048561034e1aa2063c4f1080e091419840a78146180c0a985a50c7a1dc2051c8d70c06169422f865d09e2101c12286710146082430185a50f5a09dc02d84870a2e15840d386688147180c2d281530c7a19ca03cc0790169017604486c280b7017404580a30bd2042426584f10e72016c053835d073a15140a984070b0a0fb404a82f50e7e13ec35940b988fa0212053c46700b9028e203823280b7101c27887228013145c2b08009049e0b2c164884f0202070402d406b878a10e4351405d8cae101c0b684f1044e028c32e825500d619c402e866f10ba054c301860f0b4a166422f84051046196a035c16d044e028c12a865d0c52197c20384f10a5201ac282865b0c06183c30285a50bd21c5430b81090b12123c265866b04fe2374422852f0902021418f85d111ad028e053866b014619c420384f10cd21414331834b0c06181438082e90bd2185c1bf8491021204cc26587eb1025029e20382350b11028e203822700aa19a427d80a30cd61c2c14540a38cc6136438080ff05d2124429981330ad501560518395014e015401e88db08d20f1433481ab069613a410a8611028e172a053c38f0147028c33586690cce198a051c03d001214e43398565014501563358055017215942b080a68173084c01e88990a6e111c46d821b08ca029e33980a38cde028c33140558cd6196c02a856100ea19ca02ac03d1132236c44780850a6e1194337802f0cb218a402a81770ca5028e005865d014e028c01785030cd1029e05380b78a0200ba053c1650cd1028e20486590146217439888748147102432c84f5056e18a432f88f700f70eec24684f50c06182c2f487390afa1efc0aa81ad05ee05f42e485c50b4610fc25984b5067e07a203ac03d00ea021402785650cde198c01786590cd2059432b827b00ef) (ReplayFast.packedGroup 6 0x15cc067409985ce0c02033c77f02d50016032800d0092091c0028067006a195a002c26f01f610240ef806f058a00143f240678092004c15e81fa80c313bc1ff827108b2160c3a5886b0636049c302850d0a160e1c0f18104806b0094056400d8092091c03086f111ea00340098099025e0af40c880350e96063c307869b0e2a1a9c1498656806b004c15e86f103d90036024800d034a0a4c12881c7030d003647a806500c21bc402482471172183c38a86a7006a070432b800d11b620b432d834d071e089c378826306fa0b7c16e88350e5a19a2006c65b062e0244040800d062900d645c860f0e2a1a9c302875508121bc40e0808b0d3600d41dd80cd00ce193429d834d0405033604586f1062e055c0b1800d0a6e0b4414d808904320c5408582dd0fd100d604586f1038222e430787150d4e00d445c80670c1e1c54353869b034e03441684067871e022c32640358de2055c176803502be20c434d40658d6a235a01ac1570069018647a8049048e018433882790ce20194033874b0c1e1c5435386cb0b261ac2033c6e900761bda032c6b50ce1018647a8049048e033403283ff00c2195c314865f02da06340fc865900ce196a030c3ff07f61ad40c0827301f6004c161810d02da1c940dc8137087a111422b84bd067605dc03086210e2a15cc2e38825030a0b02030c38b09e209cc4248781054a175403085df03ee0ce406d882505021c82030c27301f60e2c38a85730b8e0b0403082b8826f09cc0e681370c421c542b985c7104a06160d981850e1106e631881f90c71061613980fb071601820bbc6d300761b5a032c16d00ca111422b818511ae05dc0d2c659031a195a0c2c06508ae11140b686b502ee0606045829282ef09cc07d82570e2a0b042e381b30ae60e2c42e88250c0a185c42481eb00c30184067406580ca195c047818d071609cc32c84f10631019635a838b04e6019418c4137871609cc29840cd91ea012412380cd0c52197c32b808f04e603dc00d80f1800a1962066c6b5071609cc320806589de13c4012818500761ae2024c0490476194a024c24711ea03c40eb8125026e03ec137840d0cea165c2d985b707ae16342cd87550bb6005c0d281b90aee078c024806507060dac0664137811e23d407881d7048e08fc137840d058a195a078c0f1026e022c114802f851a00ba09bc0f111ea1bc432b823f026e1abc09782bd055614d41ca806b0c9904de123840d01f61bc40f28137058a07240e0853b071e003432681770fca1ca413b818100650b1607d85b909de083e354820f0fc904de123813702ae19341c782c509de1aa43f2880905e50b160f2840d01f61ca42dc82770392062406886a8847f1ad432b41ed8a6e14e411f8648806b0bb401a40f181e2194c045867901e303c40e9c3310ce103c647a824701e207b4162865f0c52103400285050c1e181438a85730c2e074c04741ed81e223d412382c50cb2103442e81ed04510b1604580f191ea091c0788657048e1a7c318827f0c1e181438a85730c2e1ad40e9c38b01f609cc2e3884711fe0b04421857903a61d0c06b80ca84ff21440b4420f90121a8a078c6570d6a10343f285050c0a185c30787150c0616941c582730d32171c47f82c51086211c3c080f104fe083a0bac06502e90ac617282b081ab14dc44c842f029100c61238409006100fe129803e80370354169801a8487090c18f42d18d520944043807d10ed0646161819083db07b430240f189e203c414085be858b0e3422b8318820b1d5430b810485530afc20b8303064609f20bbc2a902ed091e12386aa811b0d2c054808d0a36037c18942ab8a361e6a153c1f30915093e15f824f02060b2c16882a303e503a613482f105fe0a6c07440bf8f8602fc02f4071853e0a3403840e784d20aac0734099857a0262103c07f0bf501ae18b8311046201ac2328519040d0a0e14f828d05fd01ae18b831104621194035869d062e0c4411884650a3214a400082bd0a6d09f615982c302b2003c08a4279804a1afa131c269064108de16288da8433088410f85fa82730acc17682a702720fe208ec29f11921bda08ac2c3057e0bfa073c0e104b9005635f80030ce1000619486b106520004351400b861614e2000c00b0652005413e86a90a3a0d2c0b780010432009428180a10e5a1cd408e811504c6039c186416f811202a415d827909fe0fdc11b837680031a6414180890d6a03ec28e84ed07fe1d2c2d4860304de05bc357812f11560e3c006807f000109f619486aa802b0ca435584ed002a09f4303850484fb1a6c13e860f0e2a1f2435a432d8e96173c4048684802b009435a801502da13b419680fb0b520ffc19ec03b0d510cde01d816486671304195c5c101510ca6045800a864306240ca431f8ea60652095c12b11190c760458670863709c418cc62b0a090c2610887de85630acc17f41cb80b61a0a0acc2a30542017a08bc3c306cd01d6146829f0601003e15984dd05620a9c12583ee800f159403a82b30de20b0c17f822d05460a8414f81f300be045c29c853706de1194003824b001e004411b83ef07f210640b3411788ea0d0c25f40c58796045a03ac1590aca20b4184839500ea14dc23288d1015307bc06282ba80eb15940ac8309072a20b4381841709ba135428e8519104e12e4125800f000e00441fa83ef0396))) (q (q (ReplayFast.packedGroup 6 0xc42768247089e145414480e30dc205340e780c6809f001c47c824680930014000869c808b091c00383fd000a123422785e10bea1854436819f0f1100e61de808c806f0014123827101b1001e00380510cdd001e0038045006e00e4027824704ea0014431861b0e66185439c84ed0a1201240308079081a20641dc8063046a198a031c417011603b43344061848e15ec03c4049809201e201cc04f0072014e408819480730804126824704ea0014431861b0bca18842b986150e7217a42d5838b09da11641dd83ff0c3200b416b81210f46022c32d8663032a108c095865905120ecc01c81c2806f00dc028803d8ce200f403640518116001a027c017000900fe17c803e808b023c003403f8e72169414483b3092a01441564037800a001c00bc08b0095004e17c820c800f08fc35780070cae091c00282750eda186c39984ed0d46004c06c85cf07f6181c10d803e800f195c123800500021a7435786b1000e0ffc27685050c0a1d542b2823f002e1a640018679024a20a4143843d05c21aa41a582ab06b2006c03583950021005e123800500021a7435786b1000e0ffc27685050c1e166430185e9008a19e409281530d221ea4143817305ee076400b8036808b0014354824700021a7435786b1000e0ffc27685050c061ce42d283bb02da06f428a8495041218f41d9809509a605341ce83490c12189201fc201008a16b4010814a80670cb43404013800a142412384590a5213b434e80ad04e21c4432b80250c0d00362b281fa8017012c002c0050016004c123800d006600fc045804f081a091432d826905320c82027c4f101e100fe00282b70026102c01f831f0ca500fe04580128067023c009c00d001600141238013007e195c02786af0d6a1034019844b04da143c122886b041d013e35a840d057e07f40d6869b0fa2186c399885d0d321aa414f8713059e138442782db050500fe32b8013048e1034006800b000a09243f286b5048a00ce34d82690532062400dc07f0065004e11f80130cae0034294800b000a19e40a1801b007e1a6c14c817f109e040407380e10432088412d811f01860c3c09a403f801a091c002800b0cf2006c0f3844b0062000c3f28699028618c41c582b704da143c3e886150c36187c35185e90bca176c3548045053600ec1dd871702aa0484063814d07d60fa417a820b0bfe1f141ce80f3076d004e002821b0cad0036006831d0de2001415a800b0116013a006c6b10016001415a8085105a1bc40e0864c8017091c01f800d00c6003401f8247001600140a780130d7e0474338400d801a014c337400d80160034002806f0cc6091c002800d001600fc033806f081a093c14b860510ba1ae403086e280df0afc16182a903e60a8c17882e7011619a2033c03f02da002c00682b3000a019c38282b50de214dc29c882d01aa08ac03882ff045a0a8c15083a9069609ac062816680cf0034002800700a619c201fc03f00a6194a030c29f119100fe009803f001a002c0298663083619a415d809d05f20d2c1758853064a08c2029c08b001500fe047800a8027002c00682b3000a0ad437885370a72001c193817901aa052417f822d054604ec0d58857042a024418a400b8016091c0068005007e103402986b108b209d41c5806306321abc32b80130fc9014e15a86f1000e1abc22788ef0bf20a2c2438283029e1a6201fc00b001a00141238679007e1ac422c8275071614c430d873300a61f9402fc0030cad014e123800511ee014c357403f801a001432b8679043600fc351400b801a0acc002824700161ac402f80610d3609a414c81150d5e018e206812511de13142fc83b1051d018620686b108b202ac2878819098e1c4202fc00b0d62091c002867900be1abc32b86790206086c00187e511ee181430b81bb0d3609a414c8123058e07fc05f80830431017e006800500a70b0c10082a90d45002e005800480370afc00d403f8de20ad41598045007600fc0ac82b10602213c05a805e801b091c006806100a604942c1867080c300340028247056a1bc429b843d09de018402988290eaa181447b866e80a70014029800d00ed018615a86f10a6e119415a86f10a91014e32b800d8116003200dc01b05921f4c165400d801a1a8a024c45904ea0e2c2f3854c801b022c006401b85460a9c0ac4013857e068a006c00d048e004c2278679024a227a009c0130d5d002e15a86f10015004e0068247002619e403186b08027001415f81fa801b022c123816d001a079c27786b500261ac413a801a80270034009812100921aa201fc003020e00fa024c6f1000a094c14d834b011201240638363040d012614d86f1056a07fc21a81590131004e123816d001a23e40f3400d800a0114129800304020afc211806705910016002865d01161a74002c0cd0cc6091c0028065001a09bc07d80490026033432f862900a619c407b82430cb1014e017865909e201ba009c247000a019400680490026014c06684230192018433840cd81160012029c013084609bc07d86f1057a022c06683ff09de014c2dc843d039e0aac29a84bb072a08da066c42301930acc161880d0329014e13780fb07760ffc277874b113e16e42d486030c1e181409381a103a2077406685e90ae61d541c4802d07a60b8c2de805301ae0322066c26f01f61d2c44f860f0342) (ReplayFast.packedGroup 6 0x6405d80a90d4500361a68285001a01260448312805f022c00bc01708b600bc0034047809201441174025813a0314067834f014a01ac041401f856a02e200cc0bf017602741ab853a802f19a40b28662801f0cac02f400d8a4e02ba003c007001a00640458211002e003c33180a900da01bc063801f008e026c06782170866056a00cc00d063a001c006808b004a084412080b3011e006403c838b0cde057433184870cd201bc3d2400190ce0002067c117000103360bd80008193051400040c784aa0002062c0fd0001030e0f48000817f075400040bd852a000202ec05d000102ee0948000808f011c00040b981ea000205bc19b000102d609880008167060c00040b181fe000200fc01f000102be0888000815b04b400040ab81de0002054c77d0001029e0d88000814b0544000409d8d1a000204cc19d0001025e1b68000812b09ec0004093814e0002046c85b0001021e4538000810b1c640004083859a000203ec147000101ee20a800080f30f0c000407791120002039c745000101be209800080db1c1c000406b90aa0002034c8130001019e058800080c7062c000406185de000202fc667000101663a8800080af1b3c00040558dba0002029c6c500010016002874680a311a4000404f82660002025c41d0001012623c8000808b0f6c000403f87ba000201ec3e1000100ee1e38000806f0f140004033855e0002016c46f000100ae09e800080530ba4000402788420002012c0010f76089c000841101a6198a00cc7d900020204014400d800e1ac4006869d0cae009433c8019004e00ac35781f504fd00ae00084110586180400d40278d3a009433c84ed03321abc00086a301661aa200cc0190cad003600380270cad001e0e98007011619a4016800d0cc5002e0008213038a13a40ca86970a4e02e2003c657000e02b400c40078032001c00082b30fca0f0c011867900161abc0ed87e7081e183c30586a30b3215f43838413027e04842438170800f00643f280010a120f0c354834b000e09d443186150d461ce4209872e800f1aa400386a28047000405386a280331a8c00087070262006a007c00105660f0c20882c304ca003c1f7885709d20bec1a78838801b000420982550f2d002e00083c30822099415982c3057e09f400783f107de08b402b82050606231417d82eb07bd001e00080a9047a199a002c3d100030004003865f01161a7a000c00509da091c03282b7000209cc02588630c361ccc00580250b9e00ca005c00b0d320ca4002400b800a00041308064800f002c08c80190016001c0458249000a008c01e8193001a00dc357851500921aa400282470696140c050859506be0bd41ce87bf0e6e1d5a013c2330d51008e04586a90116092400284ed00ca0d2c28180a100460d7c3e8839d0112185436a8739112a1c4a00cc00b0232002c00284ed048e009c00c85cf0c0617a4015808b000a091c34c800d10ea1aba015c08b000a13b412385cf0c061a6435486a3000a13b40b7803f0d350066013800b000a13b4123808b0c621a64006867900321abc28282d10c0601ec1a58007000a00ec0f8869b034e006a013c00b000a13b4032824706620e2c04586a30d5218c434c802b081a173c12287ef0c06183c306869b088a115c2f485990bb6009c348858902a60cbc17b8493012e1724148856f01f20edc03481748057001c032838b008a022c35781fd0d46086c33c80e5021e006a013c16f0009006612383ff0055002e0058027000e006432b403d800e1ac40a087d8804f0014025804f0a520014276824700e6173c30185e9004e00f4337404f8ce2001402580650716011400284ed048e001c02783ff048a1fbc21e866f0cae196c0fe8108809f019400284ed048e013c20682450cae196c3348663000a0ccc29380a8809f01941c5804503ce194c02986568093022c0b44045800a091c20488a0806f001c34d8087015e01f431d4031820e1d6a015c6790d5200ec3514027800a091c32c865710ea015427f866880471aa43ba869a803309040df401586e203741ad4007802a091c00380050046100400c86690cc602a411c83328033022c00ac007095200c400a8023006e091c002869d0c621a7c32b80190d3602ec34c87750d51008e0118653004e008c015802d8cd2198c04e81948057009c00280150a12001c254803109da091c227848d077601142f487390f7e21a401687570d420bdc0db83a10b9215bc0f0881b04ea023a013c6570047022c33c8005002a14241238007089e1a8c35a85a10c3a0cf200ac023000e001412380150802009c01586e90d7e1bdc17c85010bfe02a41bc83328057091c00380050802022c05b8027048e001c00284010d72059435e4027800e076c123857b00be183c013802b0179005600280010092018436880150d11012602480610d121ba43388023049a001437b800709520c1c01d8059009e1b2c090805080c3018432980610092008c4018161049a018c090822509b60152031c04f09fe0152030c08b00450126002800111e900e60d782ce8047001c00282470092100431886b10d46017c34c86a9007220241a581ef015202941c780230125017e123800701760012024c061009219e402f869880c31a8c00282270002001c2548031048e18c434f86790d520cdc03d878e80a30014003848d0952)) (q (ReplayFast.packedGroup 5 0xd4c16c40098006000401a86788003198c00386570012235c000826f01f6096401286528003001c00488d701f613bc32b80010ce223741c5800d0ca6101c12283190b72196c21e81cf0211003633180250cad002632e80038012022c001400b807602d401f40038006198a004c6a300070024045800900160274007800304920044254800d056a007c14f8075002a002c014887d00260ea200ac1010071004e124809d0696007406688e6801b003c005800d0d510046004800f0492002c014805d00260134029803d00220a7c1468113094d0046009800b001a1bd2007c009001600a4049804d00220ad402a8773001d004600480130126006a004c0150032001c00582b5014e027444c80710a72007c012882d0d761a0c00880090056190a00cc015001602640128019048201640ca4019800e006424686690052017c048802d0102019c0278314803300a437a805f0456020403b8066800300640408091000100560058015056a02c200ac00b004e19a4006c029013a0d2c02f8503071e0e5400a800d049613a4033802110c9009e00980270037006c357402d800e0e541c781cb0d75006e00d8006802700a4005804b0025009e014800b004e004c33480bd004e00a402f838f072a092c0214013813a159401680eb008a0aac009401b8cf2028c34c40178052006a005c00b01161aa400580170661006e02580c2802f002c032808b0112006c12480170a06028436a803080370d2c0498029005e0a6c00d800f04d202ba017c0070716142433c88510c0a185c2f8852b003609d421e80b500d100ae10982690532097412f817d01d10096056802509ae1374272884a801719a433880650cae002c014834b00be0244040800106120dcc1188217064e01f4034400b8cae0194003809101020004012838b0cb20654329805b009e214400480870c0a196c33786171202123414d800a804b00ac04b401d84ce1f8414e829f10fa0c1200bc2490a0602842ae8041003a184a009c4d70019003e00386990cf2002434d400d89ba139401b822e800f003400780070026140410880170049003e0078082802f027402340138a02027400b834d01be02ac10e8048801b00bc007800d0dc5003e00b809300d9003600b808b002e001c03c800f056600340098089013a215c035806f00ae0e54111805105da10ec030813902362382030c07900f601cc0cb40578cfe015c030406f843e08842c7400d86960bac00686b500fe01bc19a4013802e024c009406f86be027c060406d80d6001c014806f00da021404a804d0351004e03c806f002601b2007c01708ce003c041c01701161a8a035c00700f2) (ReplayFast.packedGroup 3 0x2022c00384ef0012101c0058065000a076c0da8002800b001435886a3000202ec014805d0192018c103400b800e0024001800b00ca03ec13782588017000435780170d45002600080230cf10016000808b0002001c00284ef08061ad41c5800301f609cc12b878d0b5216e418c85730c06181430684b108a212b406585e90c2e176c0fb82d506d6035c43183c08007000c34e4005800e000400180890d6a0e2c27786af000a101c351808d002e10f418d88f4800b000404485290012001c00081e7002e0bf401980050dc61a04061800b016e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467882 : (runProg 6 (evenMask 217) (s2467882,get4 s2467882 0) p2467882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h28 h44 h48 h58 h60 h64 h74 h94 h106 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467882 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1226,Z2651,Z3854⟩,⟨(R u106 (R u74 Z476 74) 106),Z1559,Z2800,(R Z3987 u36 36)⟩,⟨Z790,Z1856,(R u121 Z3040 121),Z4158⟩,⟨Z1018,(R u48 Z2332 48),Z3385,Z1018⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u121 Z1280 121),Z2689,Z3879⟩,⟨Z529,Z1588,Z2850,(R Z4021 u26 26)⟩,⟨Z864,(R u101 Z1933 101),(R u121 Z3143 121),Z864⟩,⟨Z1088,(R u48 Z2392 48),Z3545,Z1088⟩⟩,⟨⟨Z185,Z1421,Z2755,Z3914⟩,⟨(R Z646 u69 69),(R (R Z1632 u28 28) u64 64),Z2910,Z4049⟩,⟨Z907,Z2050,Z3225,Z907⟩,⟨(R u71 Z1165 71),(R u57 Z2499 57),Z3635,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1497 u94 94),Z2777,(R Z3947 u12 12)⟩,⟨(R u71 Z739 71),Z1712,(R u121 Z2941 121),Z4102⟩,⟨Z952,(R Z2220 u108 108),Z3294,Z952⟩,⟨Z1198,(R Z2592 u122 122),Z3775,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),(R u60 Z2658 60),Z3861⟩,⟨(R u106 (R u74 Z481 74) 106),Z1566,Z2807,Z3997⟩,⟨Z811,(R Z1868 u108 108),(R u57 Z3106 57),Z811⟩,⟨Z1025,(R u48 Z2344 48),Z3427,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1362 u28 28),(R Z2699 u124 124),(R Z3895 u12 12)⟩,⟨Z540,Z1592,Z2859,(R (R Z4026 u26 26) u43 43)⟩,⟨Z891,(R u101 Z1940 101),Z3158,Z891⟩,⟨(R Z1124 u94 94),(R Z2430 u112 112),Z3579,(R Z1124 u94 94)⟩⟩,⟨⟨Z261,Z1426,Z2762,Z3928⟩,⟨(R Z673 u10 10),(R Z1654 u94 94),(R u57 Z2922 57),Z4059⟩,⟨Z911,Z2064,(R Z3234 u64 64),Z911⟩,⟨(R u71 Z1172 71),(R u121 Z2525 121),Z3651,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1508,Z2784,(R (R Z3952 u12 12) u43 43)⟩,⟨(R u71 Z746 71),(R u106 Z1752 106),(R (R u121 Z2945 121) u122 122),(R Z4112 u36 36)⟩,⟨Z966,(R u37 Z2285 37),(R (R Z3315 u112 112) u124 124),Z966⟩,⟨Z1203,Z2616,Z3784,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1265 121),Z2674,Z3866⟩,⟨(R u106 (R u74 Z486 74) 106),Z1572,Z2815,Z4007⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),(R u57 Z3116 57),(R u65 Z843 65)⟩,⟨Z1056,(R u106 Z2362 106),Z3501,Z1056⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1366 u28 28),(R u101 Z2732 101),(R Z3903 u26 26)⟩,⟨(R u74 Z575 74),Z1598,Z2875,(R Z4032 u26 26)⟩,⟨Z897,(R u37 (R u7 Z1974 7) 37),(R (R Z3184 u58 58) u64 64),Z897⟩,⟨(R u7 Z1135 7),(R u48 (R u44 Z2446 44) 48),Z3614,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z298 u69 69),Z1434,Z2767,(R Z3939 u12 12)⟩,⟨(R u7 Z707 7),(R Z1658 u94 94),(R u57 Z2927 57),Z4077⟩,⟨Z924,(R u121 Z2102 121),Z3247,Z924⟩,⟨Z1184,Z2541,Z3670,Z1184⟩⟩,⟨⟨(R u71 Z368 71),Z1515,Z2791,(R Z3958 u12 12)⟩,⟨Z761,(R u106 Z1758 106),(R u60 (R u57 Z3003 57) 60),Z4131⟩,⟨(R Z992 u28 28),(R u101 Z2307 101),Z3335,(R Z992 u28 28)⟩,⟨Z1213,Z2642,Z3823,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1274 121),Z2680,Z3875⟩,⟨Z522,Z1583,Z2834,(R Z4017 u26 26)⟩,⟨(R u65 Z853 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z3136 121),(R u65 Z853 65)⟩,⟨(R Z1072 u69 69),Z2375,Z3515,(R Z1072 u69 69)⟩⟩,⟨⟨Z181,Z1390,(R u101 Z2745 101),Z3907⟩,⟨Z605,Z1608,Z2906,(R Z4038 u36 36)⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),(R (R Z3207 u94 94) u122 122),Z903⟩,⟨(R u7 Z1148 7),Z2488,Z3619,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1470,Z2771,(R Z3943 u12 12)⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R u121 Z2937 121),(R Z4088 u43 43)⟩,⟨Z940,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3260,Z940⟩,⟨Z1194,(R Z2567 u58 58),Z3756,Z1194⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1554,Z2796,(R Z3981 u26 26)⟩,⟨(R u48 Z773 48),Z1799,(R u121 Z3036 121),(R Z4146 u43 43)⟩,⟨Z999,(R u101 Z2316 101),Z3359,Z999⟩,⟨Z1221,Z2646,Z3828,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1227,(R u60 Z2652 60),Z3858⟩,⟨(R u74 Z477 74),Z1560,Z2802,Z3989⟩,⟨Z796,(R Z1865 u108 108),(R u121 Z3041 121),Z4161⟩,⟨Z1020,(R u48 Z2333 48),Z3386,Z1020⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1282,Z2692,Z3880⟩,⟨Z531,Z1589,Z2855,(R (R Z4022 u26 26) u36 36)⟩,⟨Z868,(R u101 Z1934 101),(R u121 Z3144 121),Z868⟩,⟨Z1094,(R Z2408 u43 43),Z3551,Z1094⟩⟩,⟨⟨Z186,Z1422,Z2757,(R Z3916 u36 36)⟩,⟨(R Z647 u69 69),Z1641,Z2911,Z4052⟩,⟨Z908,Z2053,Z3231,Z908⟩,⟨(R u71 Z1167 71),(R u121 Z2516 121),Z3639,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1498 u94 94),Z2780,(R (R Z3948 u12 12) u36 36)⟩,⟨(R u71 Z740 71),(R (R Z1734 u36 36) u42 42),(R u121 Z2942 121),(R (R Z4106 u36 36) u43 43)⟩,⟨Z958,(R Z2221 u108 108),Z3299,Z958⟩,⟨Z1199,(R Z2593 u122 122),Z3776,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1250 57),Z2660,Z3862⟩,⟨(R u106 (R u74 Z482 74) 106),Z1568,Z2808,(R Z3999 u26 26)⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),(R u57 Z3110 57),(R u1 Z814 1)⟩,⟨Z1028,(R u48 Z2345 48),Z3449,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1363 u28 28),Z2700,(R Z3896 u12 12)⟩,⟨Z541,Z1594,Z2862,(R Z4028 u26 26)⟩,⟨Z892,(R u37 (R u7 Z1962 7) 37),(R (R Z3179 u58 58) u64 64),Z892⟩,⟨(R Z1128 u94 94),(R Z2432 u112 112),Z3589,(R Z1128 u94 94)⟩⟩,⟨⟨Z264,Z1428,Z2764,Z3932⟩,⟨(R Z675 u10 10),(R Z1655 u94 94),(R u57 Z2923 57),Z4063⟩,⟨Z915,(R u121 (R u106 Z2093 106) 121),(R Z3235 u64 64),Z915⟩,⟨(R u71 Z1174 71),(R u121 Z2529 121),Z3663,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1509,Z2786,(R Z3954 u12 12)⟩,⟨(R u71 Z748 71),(R u106 Z1753 106),Z2999,(R Z4113 u36 36)⟩,⟨Z969,(R u37 Z2291 37),Z3319,Z969⟩,⟨Z1205,Z2618,Z3787,Z1205⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),Z2676,Z3868⟩,⟨(R u74 Z487 74),Z1580,Z2824,(R Z4009 u43 43)⟩,⟨(R u65 Z845 65),(R u101 Z1898 101),(R u57 Z3117 57),(R u65 Z845 65)⟩,⟨Z1058,Z2365,Z3505,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1381,(R u101 Z2734 101),(R Z3904 u26 26)⟩,⟨Z577,Z1600,(R Z2880 u64 64),(R Z4033 u26 26)⟩,⟨Z899,(R u101 (R u71 Z1988 71) 101),Z3198,Z899⟩,⟨(R u7 Z1137 7),(R u48 (R u44 Z2448 44) 48),Z3615,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1437,Z2768,(R Z3940 u12 12)⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R (R u57 Z2929 57) u58 58),(R Z4079 u36 36)⟩,⟨Z926,(R u121 Z2106 121),Z3257,Z926⟩,⟨Z1187,(R Z2562 u58 58),Z3733,Z1187⟩⟩,⟨⟨(R u71 Z370 71),Z1516,Z2792,(R Z3959 u12 12)⟩,⟨(R u48 Z762 48),Z1761,(R u57 Z3010 57),(R Z4141 u43 43)⟩,⟨(R Z994 u28 28),(R u101 Z2310 101),Z3339,(R Z994 u28 28)⟩,⟨Z1217,Z2643,Z3824,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1276 121),Z2683,Z3876⟩,⟨Z523,Z1584,Z2837,(R Z4018 u26 26)⟩,⟨(R u65 Z854 65),(R u37 Z1911 37),(R u121 Z3137 121),(R u65 Z854 65)⟩,⟨Z1076,(R Z2379 u112 112),Z3528,Z1076⟩⟩,⟨⟨Z182,Z1391,Z2748,Z3908⟩,⟨Z609,(R (R Z1628 u28 28) u64 64),Z2907,Z4040⟩,⟨Z904,Z2011,(R (R Z3209 u94 94) u122 122),Z904⟩,⟨(R u71 Z1158 71),(R u57 Z2490 57),Z3620,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1494 u94 94),Z2772,(R Z3944 u12 12)⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),(R u121 Z2938 121),Z4092⟩,⟨Z945,(R Z2217 u108 108),Z3261,Z945⟩,⟨Z1195,(R Z2588 u122 122),Z3762,Z1195⟩⟩,⟨⟨(R u65 Z424 65),Z1556,Z2797,Z3983⟩,⟨(R u48 Z774 48),Z1813,(R u121 Z3037 121),Z4153⟩,⟨Z1000,(R u101 Z2317 101),Z3372,Z1000⟩,⟨Z1222,Z2647,Z3829,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1228,Z2654,Z3859⟩,⟨(R u106 (R u74 Z479 74) 106),Z1562,Z2803,(R Z3991 u43 43)⟩,⟨Z798,(R Z1866 u108 108),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4163⟩,⟨Z1021,Z2339,Z3390,Z1021⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1336 u94 94) u122 122),(R Z2694 u124 124),Z3881⟩,⟨Z535,Z1590,Z2856,(R Z4023 u26 26)⟩,⟨Z877,(R u101 Z1936 101),(R u121 Z3149 121),Z877⟩,⟨Z1102,Z2420,Z3572,Z1102⟩⟩,⟨⟨Z187,Z1423,Z2758,Z3920⟩,⟨Z652,Z1652,(R u57 Z2919 57),Z4055⟩,⟨Z909,Z2056,(R Z3232 u64 64),Z909⟩,⟨(R u71 Z1169 71),(R u121 Z2519 121),Z3645,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1503,Z2781,(R Z3949 u12 12)⟩,⟨(R u71 Z742 71),(R u106 Z1749 106),(R u121 Z2943 121),(R Z4108 u36 36)⟩,⟨Z961,Z2222,Z3305,Z961⟩,⟨Z1200,Z2594,Z3778,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),(R u60 Z2662 60),Z3863⟩,⟨(R u106 (R u74 Z484 74) 106),Z1569,Z2811,Z4001⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),(R u57 Z3111 57),(R u1 Z823 1)⟩,⟨Z1051,Z2349,Z3452,Z1051⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1364 u28 28),(R u37 Z2710 37),Z3900⟩,⟨Z545,Z1595,Z2863,(R Z4029 u26 26)⟩,⟨Z894,(R u37 (R u7 Z1971 7) 37),(R (R Z3180 u58 58) u64 64),Z894⟩,⟨Z1129,(R u48 (R u44 Z2440 44) 48),Z3596,Z1129⟩⟩,⟨⟨(R Z269 u5 5),Z1431,Z2765,Z3936⟩,⟨Z676,(R Z1656 u94 94),(R u57 Z2925 57),Z4066⟩,⟨Z917,(R u121 (R u106 Z2096 106) 121),(R Z3236 u64 64),Z917⟩,⟨Z1177,(R u121 Z2532 121),Z3665,Z1177⟩⟩,⟨⟨(R u71 Z366 71),Z1510,Z2788,(R Z3955 u12 12)⟩,⟨(R u71 Z749 71),Z1754,(R u60 (R u57 Z3000 57) 60),Z4121⟩,⟨Z970,Z2299,Z3321,Z970⟩,⟨Z1209,Z2619,Z3811,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1270 121),Z2677,Z3873⟩,⟨Z493,Z1581,Z2832,Z4013⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u57 Z3118 57),(R u65 Z849 65)⟩,⟨Z1067,(R u106 Z2372 106),Z3509,Z1067⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1388,(R u101 Z2740 101),Z3905⟩,⟨(R Z597 u108 108),Z1603,(R Z2881 u64 64),Z4034⟩,⟨Z901,(R u101 (R u71 Z1997 71) 101),(R Z3205 u122 122),Z901⟩,⟨(R u7 Z1139 7),(R u48 Z2450 48),Z3616,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1445 u124 124),Z2769,(R Z3941 u12 12)⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u121 Z2935 121),(R Z4080 u36 36)⟩,⟨Z935,(R u121 Z2109 121),Z3258,Z935⟩,⟨Z1191,(R Z2563 u58 58),Z3752,Z1191⟩⟩,⟨⟨Z386,Z1520,Z2793,Z3961⟩,⟨(R u48 Z768 48),Z1765,(R u57 Z3012 57),(R Z4143 u43 43)⟩,⟨(R Z995 u28 28),(R u101 Z2311 101),Z3341,(R Z995 u28 28)⟩,⟨Z1219,Z2644,Z3826,Z1219⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u121 Z1277 121),Z2685,Z3877⟩,⟨Z525,Z1585,Z2841,(R Z4019 u26 26)⟩,⟨(R u65 Z856 65),(R u37 Z1912 37),(R u121 Z3138 121),(R u65 Z856 65)⟩,⟨Z1080,Z2382,Z3531,Z1080⟩⟩,⟨⟨Z183,Z1392,Z2753,Z3910⟩,⟨(R Z621 u5 5),(R (R Z1629 u28 28) u64 64),Z2908,(R Z4042 u43 43)⟩,⟨Z905,(R u48 Z2025 48),(R (R Z3210 u94 94) u122 122),Z905⟩,⟨(R u71 Z1161 71),(R u57 Z2493 57),Z3632,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1495 u94 94),Z2773,(R Z3945 u12 12)⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z4096⟩,⟨Z947,(R Z2218 u108 108),Z3262,Z947⟩,⟨Z1196,(R Z2589 u122 122),Z3763,Z1196⟩⟩,⟨⟨(R u74 Z469 74),Z1557,Z2798,Z3984⟩,⟨(R u48 Z778 48),Z1814,(R u121 Z3038 121),Z4154⟩,⟨Z1009,Z2325,Z3382,Z1009⟩,⟨Z1223,Z2648,Z3830,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1231,(R u60 Z2656 60),Z3860⟩,⟨(R u74 Z480 74),Z1563,Z2806,Z3995⟩,⟨Z801,Z1867,Z3105,Z801⟩,⟨Z1022,(R u48 Z2343 48),Z3424,Z1022⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1341,(R Z2698 u124 124),Z3883⟩,⟨Z538,Z1591,Z2858,(R Z4024 u26 26)⟩,⟨Z883,(R u101 Z1939 101),(R u121 Z3150 121),Z883⟩,⟨Z1103,Z2427,Z3575,Z1103⟩⟩,⟨⟨Z188,Z1425,Z2760,(R Z3924 u43 43)⟩,⟨Z656,(R Z1653 u94 94),(R u57 Z2920 57),(R Z4057 u43 43)⟩,⟨Z910,(R Z2061 u112 112),(R Z3233 u64 64),Z910⟩,⟨(R u71 Z1171 71),(R u121 Z2523 121),Z3649,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1504,Z2783,(R Z3950 u12 12)⟩,⟨(R u71 Z745 71),Z1750,(R u121 Z2944 121),(R Z4110 u36 36)⟩,⟨Z964,(R u37 Z2278 37),(R (R Z3311 u112 112) u124 124),Z964⟩,⟨Z1202,Z2615,Z3780,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1253 57),(R u60 Z2665 60),Z3864⟩,⟨(R u106 (R u74 Z485 74) 106),Z1571,Z2813,Z4004⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),(R u57 Z3112 57),(R u65 Z840 65)⟩,⟨Z1054,(R u106 Z2361 106),Z3458,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1365 u28 28),(R u101 Z2729 101),Z3902⟩,⟨(R u74 Z574 74),Z1597,Z2865,(R Z4030 u26 26)⟩,⟨Z895,(R u37 (R u7 Z1973 7) 37),(R (R Z3181 u58 58) u64 64),Z895⟩,⟨(R u7 Z1132 7),(R u48 (R u44 Z2442 44) 48),Z3613,(R u7 Z1132 7)⟩⟩,⟨⟨Z285,Z1432,Z2766,Z3938⟩,⟨(R Z678 u10 10),Z1657,(R u57 Z2926 57),Z4069⟩,⟨Z922,(R u121 (R u106 Z2100 106) 121),Z3244,Z922⟩,⟨Z1182,Z2537,Z3668,Z1182⟩⟩,⟨⟨(R u71 Z367 71),Z1514,Z2790,(R Z3956 u12 12)⟩,⟨(R u71 Z751 71),(R u106 Z1755 106),(R u60 (R u57 Z3001 57) 60),Z4125⟩,⟨Z977,(R u101 Z2304 101),Z3328,Z977⟩,⟨Z1210,Z2641,Z3816,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2679,Z3874⟩,⟨(R (R Z515 u12 12) u43 43),Z1582,Z2833,Z4015⟩,⟨(R u65 Z851 65),(R u101 Z1901 101),(R u121 Z3132 121),(R u65 Z851 65)⟩,⟨(R Z1070 u69 69),(R u106 Z2374 106),Z3510,(R Z1070 u69 69)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1389,(R u101 Z2742 101),Z3906⟩,⟨Z602,Z1606,(R Z2885 u64 64),Z4037⟩,⟨Z902,(R u101 (R u71 Z1999 71) 101),(R (R Z3206 u94 94) u122 122),Z902⟩,⟨(R u7 Z1146 7),(R (R u48 Z2459 48) u64 64),Z3618,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1469,Z2770,(R (R Z3942 u12 12) u26 26)⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1678 1) 37),(R u121 Z2936 121),(R Z4087 u43 43)⟩,⟨Z938,(R u106 (R u74 Z2161 74) 106),Z3259,Z938⟩,⟨Z1193,(R Z2565 u58 58),Z3753,Z1193⟩⟩,⟨⟨(R u1 Z398 1),Z1553,Z2794,(R Z3962 u26 26)⟩,⟨Z772,(R (R Z1787 u36 36) u43 43),(R u57 Z3014 57),(R Z4145 u43 43)⟩,⟨(R Z996 u28 28),(R u101 Z2313 101),Z3352,(R Z996 u28 28)⟩,⟨Z1220,Z2645,Z3827,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1279 121),Z2686,Z3878⟩,⟨Z526,Z1586,Z2843,(R Z4020 u26 26)⟩,⟨Z859,(R u37 Z1913 37),(R u121 Z3142 121),Z859⟩,⟨Z1087,(R u48 Z2385 48),Z3534,Z1087⟩⟩,⟨⟨Z184,Z1393,Z2754,Z3911⟩,⟨Z628,(R (R Z1631 u28 28) u64 64),Z2909,Z4048⟩,⟨Z906,(R u48 Z2031 48),Z3211,Z906⟩,⟨(R u71 Z1163 71),(R u57 Z2497 57),Z3633,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1496 u94 94),Z2776,(R Z3946 u12 12)⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),Z4100⟩,⟨Z948,(R Z2219 u108 108),Z3292,Z948⟩,⟨Z1197,(R Z2591 u122 122),Z3764,Z1197⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z1558,Z2799,Z3986⟩,⟨Z787,Z1817,(R u121 Z3039 121),Z4157⟩,⟨Z1017,Z2329,Z3384,Z1017⟩,⟨Z1225,(R u60 Z2649 60),Z3833,Z1225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467882 ok2467882)
