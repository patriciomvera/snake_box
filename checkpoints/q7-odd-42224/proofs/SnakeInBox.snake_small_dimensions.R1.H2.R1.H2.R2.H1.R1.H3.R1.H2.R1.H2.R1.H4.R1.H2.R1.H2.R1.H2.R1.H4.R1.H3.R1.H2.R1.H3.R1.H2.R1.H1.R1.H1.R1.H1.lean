import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 3506535) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 130303739125925) (lf 121510599237781) (lf 9298226494919463764140)) (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 1556646) (lf 14698569883) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 13893107776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592289) (lf 123709890961569) (lf 3187075)) (node (node (lf 10773348923201055662114) (lf 125359358771296) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 128657491869900) (lf 128108608659657) (lf 3506479))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 999917878962176198) (lf 140203907735783)) (node (node (lf 10671562903) (lf 138548935098396) (lf 10671562903) (lf 10671562903)) (lf 1126004372998013082) (lf 139103322218715) (lf 8389615675)) (node (node (lf 10671579287) (lf 16107044931) (lf 10671579287) (lf 10671579287)) (lf 46734412161093) (lf 15772475619) (lf 3178765)) (node (node (lf 15503581351) (lf 138554572243056) (lf 15503581351) (lf 15503581351)) (lf 8707854109071898083468) (lf 132506789159081) (lf 3227975))) (node (node (node (lf 11611021453) (lf 3244417) (lf 11611021453) (lf 11611021453)) (lf 35737416605713) (lf 119311441764553) (lf 132507192107241)) (node (node (lf 119307280507017) (lf 138549740404776) (lf 119307280507017) (lf 119307280507017)) (lf 103916399599773) (lf 9298154428528259072156) (lf 139105067049149)) (node (node (lf 53330676293661) (lf 14228774996) (lf 53330676293661) (lf 53330676293661)) (lf 56630687899719) (lf 1062977070778040516) (lf 3408153)) (node (lf 128104984289447) (lf 123709085556937) (lf 9224444023324234498218) (lf 3375445))) (node (node (node (lf 1140957193) (lf 92369177608216) (lf 1140957193) (lf 1140957193)) (lf 132504104607913) (lf 136904298930329) (lf 958563)) (node (node (lf 1286173) (lf 12482797626) (lf 1286173) (lf 1286173)) (lf 106115691405487) (lf 140202833862815) (lf 140204511707358)) (node (node (lf 123705863905425) (lf 17047347326) (lf 123705863905425) (lf 123705863905425)) (lf 128106595147913) (lf 1071984270166999206) (lf 3506467)) (node (lf 102816082665643) (lf 14430150867) (lf 139104396091627) (lf 3318163)))) (node (node (node (node (lf 1220749) (lf 3441003) (lf 1220749) (lf 1220749)) (lf 130304812884109) (lf 990909030104334484) (lf 62129856929839)) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (lf 35737953443865) (lf 68725718605909) (lf 7852564565)) (node (node (lf 1302559) (lf 125357211287616) (lf 1302559) (lf 1302559)) (lf 106115691421873) (lf 1013431976714764448) (lf 3285391)) (node (node (lf 15369314469) (lf 138553498501216) (lf 15369314469) (lf 15369314469)) (lf 5167947789) (lf 132506789404841) (lf 3440955))) (node (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (lf 12819226795) (lf 1777753) (lf 140203773485231)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (lf 68723839311931) (lf 139103053766813) (lf 17114833147)) (node (node (lf 14966579351) (lf 13422420040) (lf 14966579351) (lf 14966579351)) (lf 11953868503918762827842) (lf 59930162274341) (lf 3211535)) (node (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (lf 909391) (lf 9150634525732254580904) (lf 3457353))) (node (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (lf 106114751783085) (lf 136904298930391) (lf 132507192074417)) (node (node (lf 972861642219094152) (lf 109962706092076) (lf 972861642219094152) (lf 972861642219094152)) (lf 16980123837) (lf 53332690001951) (lf 139104999932092)) (node (node (lf 106113677910173) (lf 15034081376) (lf 106113677910173) (lf 106113677910173)) (lf 117661570236615) (lf 1062977070777794724) (lf 3522841)) (node (lf 1044931881915957412) (lf 132505178579089) (lf 68726792478821) (lf 3490133))) (node (node (node (lf 10805715085) (lf 10201096216) (lf 10805715085) (lf 10805715085)) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 974947)) (node (node (lf 51129237020685) (lf 116560715481146) (lf 51129237020685) (lf 51129237020685)) (lf 12953575583) (lf 9371950412022486253726) (lf 8523849841)) (node (node (lf 8264866511433774596240) (lf 126458065109076) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8560262142083443769480) (lf 62129454243941) (lf 3375401)) (node (lf 128655344124075) (lf 1744981) (lf 139104396091621) (lf 3440993)))) (node (node (node (node (lf 1613973) (lf 3244399) (lf 1613973) (lf 1613973)) (lf 8707709976289488437388) (lf 103366625961301253300994070) (lf 69826438324271)) (node (node (lf 14295441557) (lf 13892812828) (lf 14295441557) (lf 14295441557)) (lf 94905178124558541550665770) (lf 53332555767837) (lf 16712007896)) (node (node (lf 4228112407) (lf 138551351017536) (lf 4228112407) (lf 4228112407)) (lf 869299194305052832) (lf 1859683) (lf 3416479)) (node (node (lf 1876133) (lf 16644866148) (lf 1876133) (lf 1876133)) (lf 14027432133) (lf 136905372803301) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 53332287348809) (lf 9372022478413690945710)) (node (node (lf 18143619768329) (lf 13892911144) (lf 18143619768329) (lf 18143619768329)) (lf 35738221912093) (lf 139103322218701) (lf 17114816747)) (node (node (lf 18144022470681) (lf 123158724870216) (lf 18144022470681) (lf 18144022470681)) (lf 13758963909) (lf 107598678058756990325784612) (lf 3326223)) (node (lf 89464347826477860678582308) (lf 1958095) (lf 109412288176133265261609002) (lf 3195211))) (node (node (node (lf 1302673) (lf 14362001415) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 123709622493385) (lf 132506789224625)) (node (node (lf 32437673631771) (lf 123156845821996) (lf 32437673631771) (lf 32437673631771)) (lf 16980091053) (lf 105784551419033653416149022) (lf 8523735135)) (node (node (lf 123708011454623) (lf 15436734566) (lf 123708011454623) (lf 123708011454623)) (lf 44535120453701) (lf 108202919607636519910162470) (lf 3391773)) (node (lf 1044931881915941000) (lf 132506252353681) (lf 62129722662989) (lf 3424599))) (node (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 12684927125) (lf 6376104027) (lf 1007699)) (node (node (lf 85837127663781805736230924) (lf 126456320278586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 17114325179) (lf 6510321697) (lf 8523751489)) (node (node (lf 2885984291) (lf 139652204838996) (lf 2885984291) (lf 2885984291)) (lf 876623) (lf 62129454243881) (lf 3506473)) (node (lf 59926403964941) (lf 102762974726248130400632852) (lf 139104396091565) (lf 3391845)))) (node (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (lf 7449485359) (lf 122610110882003) (lf 110621361574202983892762670)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (lf 105016045559963) (lf 51132995575837) (lf 16712007896)) (node (node (lf 10805829787) (lf 14362001475) (lf 10805829787) (lf 10805829787)) (lf 581699) (lf 7181492323) (lf 3547567)) (node (node (lf 56628003266595) (lf 16644882534) (lf 56628003266595) (lf 56628003266595)) (lf 15906480325) (lf 136904835899561) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622121) (lf 53332287332377) (lf 7584211025)) (node (node (lf 84628054252200188107210760) (lf 125355600674856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953559227) (lf 121510330736797) (lf 16846119099)) (node (node (lf 18143888220177) (lf 16644636744) (lf 18143888220177) (lf 18143888220177)) (lf 125908377247941) (lf 130307497681093) (lf 3211543)) (node (lf 89464347826477860678565896) (lf 53331750363153) (lf 15906726059) (lf 3457357))) (node (node (node (lf 1695903) (lf 2031623) (lf 1695903) (lf 1695903)) (lf 106114751766673) (lf 119311307448473) (lf 1085498367650955440)) (node (node (lf 120409073885339) (lf 16644407340) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244527) (lf 140202833862875) (lf 140204578824415)) (node (node (lf 106113677893777) (lf 2031823) (lf 106113677893777) (lf 106113677893777)) (lf 99135754527527676485861384) (lf 131407277777123) (lf 3473695)) (node (lf 58827831877675) (lf 6107603027) (lf 68726792429613) (lf 3359067))) (node (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1343636) (lf 16846135515) (lf 679987)) (node (node (lf 121508719763613) (lf 139650460008506) (lf 121508719763613) (lf 121508719763613)) (lf 1581121) (lf 123710025212065) (lf 8389402689)) (node (node (lf 24741763391523) (lf 131955757547606) (lf 24741763391523) (lf 24741763391523)) (lf 1925325) (lf 57731139051561) (lf 3440941)) (node (lf 90673421238059478307651596) (lf 121510599237843) (lf 139104127393965) (lf 3539301))))) (node (node (node (node (node (lf 1220745) (lf 3539303) (lf 1220745) (lf 1220745)) (lf 130304812884139) (lf 990910679573217476) (lf 9298240007367613317292)) (node (node (lf 15944596496403) (lf 92369446043676) (lf 15944596496403) (lf 15944596496403)) (lf 1556630) (lf 9224371956933029675162) (lf 16779067602)) (node (node (lf 8117414157133615939724) (lf 116561118134336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362575929) (lf 123709890896033) (lf 3195139)) (node (node (lf 11611218085) (lf 126458870415456) (lf 11611218085) (lf 11611218085)) (lf 1679437) (lf 128108608659625) (lf 3309881))) (node (node (node (lf 40134926082057) (lf 3424627) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 999917878962176150) (lf 132507192058031)) (node (node (lf 14429659287) (lf 139648446742556) (lf 14429659287) (lf 14429659287)) (lf 1548349) (lf 123709890977949) (lf 8523833403)) (node (node (lf 12819095707) (lf 2031683) (lf 12819095707) (lf 12819095707)) (lf 55530505183301) (lf 128658297356515) (lf 3195149)) (node (node (lf 126455515512999) (lf 139654083887216) (lf 126455515512999) (lf 126455515512999)) (lf 663631) (lf 136904835670185) (lf 3375433))) (node (node (node (lf 13758505101) (lf 10200743943) (lf 13758505101) (lf 13758505101)) (lf 62126769446957) (lf 136903762043093) (lf 132507192107217)) (node (node (lf 119307817394325) (lf 139649252048936) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021021) (lf 1826911) (lf 139104127525053)) (node (node (lf 35736342700049) (lf 14362001487) (lf 35736342700049) (lf 35736342700049)) (lf 98530627489893313900199942) (lf 1062977070778040484) (lf 3424537)) (node (lf 128104447402121) (lf 132505178579145) (lf 1941613) (lf 3391829))) (node (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (lf 132503030800529) (lf 136903761928345) (lf 958547)) (node (node (lf 15944730714125) (lf 109963645616186) (lf 15944730714125) (lf 15944730714125)) (lf 106115691405471) (lf 140202699612375) (lf 140204511707326)) (node (node (lf 123708011454617) (lf 117661971955796) (lf 123708011454617) (lf 123708011454617)) (lf 8560262142083443769540) (lf 1044962122311188646) (lf 3522851)) (node (lf 129205167038635) (lf 14698586323) (lf 132507057873069) (lf 3342687)))) (node (node (node (node (lf 1351821) (lf 3506539) (lf 1351821) (lf 1351821)) (lf 8707709976289488486564) (lf 990910679573102740) (lf 69826572574823)) (node (node (lf 10537345173) (lf 10469531676) (lf 10537345173) (lf 10537345173)) (lf 171528109367320) (lf 51133398294557) (lf 8523800679)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (lf 106115691421857) (lf 1013431976714698912) (lf 3293443)) (node (node (lf 15369314469) (lf 139653010145376) (lf 15369314469) (lf 15369314469)) (lf 6241755149) (lf 136904835915977) (lf 3506491))) (node (node (node (lf 11342651529) (lf 3219847) (lf 11342651529) (lf 11342651529)) (lf 16040452267) (lf 53332287348821) (lf 140203773452463)) (node (node (lf 18143619768341) (lf 11274838056) (lf 18143619768341) (lf 18143619768341)) (lf 33539064438813) (lf 123709890928845) (lf 16980599019)) (node (node (lf 14966841503) (lf 13893173320) (lf 14966841503) (lf 14966841503)) (lf 11953940561512800755778) (lf 107598678076773038304280644) (lf 3244303)) (node (lf 57727649128487) (lf 1712335) (lf 1925227) (lf 3490121))) (node (node (node (lf 647199) (lf 12885426183) (lf 647199) (lf 647199)) (lf 132503030849709) (lf 123709622509721) (lf 132507057856721)) (node (node (lf 972865490711134344) (lf 13892943916) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472877) (lf 69825364451415) (lf 1139548160517701820)) (node (node (lf 123705863954589) (lf 15301640271) (lf 123705863954589) (lf 123705863954589)) (lf 126457663258823) (lf 1892455) (lf 3244315)) (node (lf 8560081976655523119240) (lf 132506252353737) (lf 59930565189677) (lf 3539285))) (node (node (node (lf 11879456909) (lf 109961363914776) (lf 11879456909) (lf 11879456909)) (lf 8855301943827497320592) (lf 9150593986187843141784) (lf 974931)) (node (node (lf 85835946946058649289785356) (lf 117660227125306) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 17114341567) (lf 1843297) (lf 8523849825)) (node (node (lf 8265006124671624773784) (lf 131955623329876) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8560262142083443753096) (lf 57731273498697) (lf 3408169)) (node (lf 1417261) (lf 46734814781461) (lf 132507057823949) (lf 3514795)))) (node (node (node (node (lf 1613989) (lf 3285391) (lf 1613989) (lf 1613989)) (lf 1433647) (lf 103367511432038939215151126) (lf 69826438291503)) (node (node (lf 1286293) (lf 116558702215196) (lf 1286293) (lf 1286293)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 2040040)) (node (node (lf 6375596055) (lf 139650862661696) (lf 6375596055) (lf 6375596055)) (lf 106115624206496) (lf 6913040483) (lf 3449251)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 14832771277) (lf 132506789388489) (lf 3440961))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 53332287348761) (lf 1974385)) (node (node (lf 84628054144109948558278664) (lf 116559507521576) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723839311917) (lf 123709890863261) (lf 17114816731)) (node (node (lf 35736342749213) (lf 125357748158536) (lf 35736342749213) (lf 35736342749213)) (lf 125908377215173) (lf 107598678076771388835266596) (lf 3391763)) (node (lf 89464347790445215167578120) (lf 1712209) (lf 16040960235) (lf 3244363))) (node (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 136904298930389) (lf 1085498367919587536)) (node (node (lf 32437539397651) (lf 125355869110316) (lf 32437539397651) (lf 32437539397651)) (lf 16980091037) (lf 105785658228184424664121374) (lf 8523735103)) (node (node (lf 88521223381137) (lf 16107044943) (lf 88521223381137) (lf 88521223381137)) (lf 99135754527527676485877828) (lf 108203214755541699262988326) (lf 3440925)) (node (lf 1400875) (lf 8855378520966094717072) (lf 62129722662957) (lf 3473751))) (node (node (node (lf 11879587985) (lf 117657945423896) (lf 11879587985) (lf 11879587985)) (lf 12617810068) (lf 104576584825608357357961242) (lf 1007667)) (node (node (lf 121506572230805) (lf 131953878499386) (lf 121506572230805) (lf 121506572230805)) (lf 17114325167) (lf 106389051217826615441096736) (lf 8523620417)) (node (node (lf 6644080675) (lf 123159664394326) (lf 6644080675) (lf 6644080675)) (lf 12175328519692063703106) (lf 57731273269289) (lf 3522857)) (node (lf 59926672416781) (lf 102762974708232082422267924) (lf 132507057627309) (lf 3424613)))) (node (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (lf 3154468903) (lf 119311441748119) (lf 132507192090855)) (node (node (lf 47830433718291) (lf 126454307012636) (lf 47830433718291) (lf 47830433718291)) (lf 1126004373065261226) (lf 68725718556701) (lf 2056315)) (node (node (lf 10805829783) (lf 15033172035) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 6913024035) (lf 3383707)) (node (node (lf 10847144907794593103878) (lf 138553901154406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15906611405) (lf 128108474212521) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605737) (lf 48933972287513) (lf 7584194641)) (node (node (lf 84628054252200188107194376) (lf 126455112319016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12685107373) (lf 139103053717661) (lf 2072701)) (node (node (lf 35736342732825) (lf 138551887888456) (lf 35736342732825) (lf 35736342732825)) (lf 15369609413) (lf 130307766132901) (lf 3227927)) (node (lf 97318121824421) (lf 62127843385361) (lf 16040943843) (lf 3178833))) (node (node (node (lf 1695919) (lf 16912449543) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 136903762026649) (lf 1085497268139327664)) (node (node (lf 102265185861787) (lf 138550008840236) (lf 102265185861787) (lf 102265185861787)) (lf 35738356244511) (lf 123710025195679) (lf 140204578824383)) (node (node (lf 123705863938193) (lf 16912449615) (lf 123705863938193) (lf 123705863938193)) (lf 114912455614661) (lf 128108608643239) (lf 3522847)) (node (lf 32438747488291) (lf 5704933395) (lf 59930162339885) (lf 3490139))) (node (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 12617810068) (lf 14832853147) (lf 111830139851395718072385586)) (node (node (lf 121508719730829) (lf 12885450816) (lf 121508719730829) (lf 121508719730829)) (lf 4362592317) (lf 123710025179345) (lf 7584096321)) (node (node (lf 55528088969251) (lf 16644751446) (lf 55528088969251) (lf 55528088969251)) (lf 1794255) (lf 62129453998121) (lf 3522861)) (node (lf 90673421238057828838834188) (lf 121510330785989) (lf 9298240007368016167084) (lf 3359079))))) (node (node (node (node (node (lf 1351817) (lf 3359083) (lf 1351817) (lf 1351817)) (lf 103915728511141) (lf 990910679573217428) (lf 1957999)) (node (node (lf 46730922074131) (lf 94568469331996) (lf 46730922074131) (lf 46730922074131)) (lf 1360022) (lf 1810525) (lf 8389566565)) (node (node (lf 8117414155484147122316) (lf 117660629778496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362543153) (lf 123709622460577) (lf 3227907)) (node (node (lf 11611218085) (lf 131956428636256) (lf 11611218085) (lf 11611218085)) (lf 7315529805) (lf 136905372803303) (lf 3359035))) (node (node (node (lf 9740205152083120300038) (lf 3252619) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16040468655) (lf 999917878962077846) (lf 140203907735727)) (node (node (lf 14429708439) (lf 94569274638376) (lf 14429708439) (lf 14429708439)) (lf 35738222026797) (lf 139103053766869) (lf 8255266875)) (node (node (lf 14966579355) (lf 16912449603) (lf 14966579355) (lf 14966579355)) (lf 55531042054213) (lf 1876069) (lf 3244301)) (node (node (lf 1384489) (lf 16913465468) (lf 1384489) (lf 1384489)) (lf 647239) (lf 9150666052579048063144) (lf 3408201))) (node (node (node (lf 112710479126669) (lf 10469212167) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 119311441764505) (lf 132507192107185)) (node (node (lf 720660063086346376) (lf 102266124582956) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953559213) (lf 53332690034775) (lf 139105000063196)) (node (node (lf 53330676293657) (lf 14362992726) (lf 53330676293657) (lf 53330676293657)) (lf 98531217785703672605851654) (lf 1044961022799544484) (lf 3473689)) (node (lf 128104447385737) (lf 132506252353741) (lf 62129722712165) (lf 3424597))) (node (node (node (lf 3288473609) (lf 102264782405656) (lf 3288473609) (lf 3288473609)) (lf 132504104607889) (lf 8265118743802991411352) (lf 958515)) (node (node (lf 51129237069837) (lf 12482895930) (lf 51129237069837) (lf 51129237069837)) (lf 140200686117051) (lf 140202699579551) (lf 140204511576254)) (node (node (lf 123708011454609) (lf 123159530176596) (lf 123708011454609) (lf 123708011454609)) (lf 7969930299079227113608) (lf 1071983720075411622) (lf 3178789)) (node (lf 102266259734699) (lf 14698602707) (lf 139104127639781) (lf 3375457)))) (node (node (node (node (lf 1613965) (lf 3539307) (lf 1613965) (lf 1613965)) (lf 8707655931444491223180) (lf 1761367) (lf 62129856897071)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (lf 34638576115739) (lf 68725718605853) (lf 8523800663)) (node (node (lf 2080595991) (lf 131954281152576) (lf 2080595991) (lf 2080595991)) (lf 106115624304816) (lf 1013431976446263456) (lf 3326211)) (node (node (lf 1417381) (lf 126459138850916) (lf 1417381) (lf 1417381)) (lf 7315496973) (lf 136904835915945) (lf 3350935))) (node (node (node (lf 13490266249) (lf 3375485) (lf 13490266249) (lf 13490266249)) (lf 12819226791) (lf 48934106603593) (lf 8855513644349823500462)) (node (node (lf 13745439023113) (lf 109962437656616) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860077) (lf 139103322218709) (lf 16980599003)) (node (node (lf 8191210140627843104918) (lf 116561655005256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 117111747322053) (lf 107598678076773038304280612) (lf 3260687)) (node (lf 31338833174537) (lf 1695943) (lf 7449976939) (lf 3539273))) (node (node (node (lf 647215) (lf 13422362631) (lf 647215) (lf 647215)) (lf 106114751783081) (lf 136903762043081) (lf 132507057856689)) (node (node (lf 972865490711117960) (lf 116559775957036) (lf 972865490711117960) (lf 972865490711117960)) (lf 139101174472861) (lf 52232909938719) (lf 139104060407996)) (node (node (lf 106113677910169) (lf 15302516836) (lf 106113677910169) (lf 106113677910169)) (lf 126458200178887) (lf 108203214782563847118798918) (lf 3277083)) (node (lf 1044928033423917192) (lf 123709085524113) (lf 68726792478765) (lf 3359063))) (node (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 9150593986187708924056) (lf 974899)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117039) (lf 53332690051153) (lf 8523849793)) (node (node (lf 8265006124671624741008) (lf 16644735060) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 647245) (lf 57731273498665) (lf 3424553)) (node (lf 26941055131661) (lf 102762974726248130400632900) (lf 132507057823917) (lf 3539297)))) (node (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (lf 3288719403) (lf 103367511405016791359471638) (lf 110621361578709332567638062)) (node (node (lf 14295474325) (lf 117658213859356) (lf 14295474325) (lf 14295474325)) (lf 94905178124558541550600218) (lf 68725987057693) (lf 2040024)) (node (node (lf 6375858207) (lf 13422362691) (lf 6375858207) (lf 6375858207)) (lf 106115489988768) (lf 7181475939) (lf 3482023)) (node (node (lf 56627600613411) (lf 139653278580836) (lf 56627600613411) (lf 56627600613411)) (lf 15906513101) (lf 132506789388457) (lf 3473729))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (lf 26941189365801) (lf 48934106505241) (lf 7584211053)) (node (node (lf 84628054252200188107210772) (lf 117659019165736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723839311901) (lf 139103322218653) (lf 17114816699)) (node (node (lf 53328528793629) (lf 126457259802696) (lf 53328528793629) (lf 53328528793629)) (lf 14295834821) (lf 107598678076773038304034852) (lf 3490067)) (node (lf 89464347826474012186542088) (lf 53331750395977) (lf 15906726115) (lf 3260747))) (node (node (node (lf 1695889) (lf 15435874311) (lf 1695889) (lf 1695889)) (lf 97318390276241) (lf 123709622493337) (lf 1085498367919587504)) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (lf 9298023808194401632412) (lf 105785658228184424395685918) (lf 8523604031)) (node (node (lf 106113677893785) (lf 16107823216) (lf 106113677893785) (lf 106113677893785)) (lf 99135754527523827993837576) (lf 108203214782563847118569510) (lf 3522845)) (node (lf 32438747504683) (lf 1728595) (lf 68727060930605) (lf 3490135))) (node (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (lf 1540260) (lf 14967087323) (lf 811091)) (node (node (lf 121508719730843) (lf 16644522042) (lf 121508719730843) (lf 121508719730843)) (lf 17114325151) (lf 123710025212121) (lf 8389533793)) (node (node (lf 87650737709102135901454371) (lf 125358687682646) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1695949) (lf 62129454227529) (lf 3375405)) (node (lf 59926403915789) (lf 102762974726246480931749908) (lf 139104127590605) (lf 3457381)))) (node (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 122610110881943) (lf 140203907735787)) (node (node (lf 47830836387863) (lf 131951865233436) (lf 47830836387863) (lf 47830836387863)) (lf 1126004373065261210) (lf 68725718491165) (lf 8523849851)) (node (node (lf 12819112095) (lf 15301640259) (lf 12819112095) (lf 12819112095)) (lf 811075) (lf 15504023779) (lf 3178761)) (node (node (lf 11745435815) (lf 139653412798566) (lf 11745435815) (lf 11745435815)) (lf 14832738445) (lf 136905372803273) (lf 3227973))) (node (node (node (lf 1207006483456327693) (lf 3383707) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 26941055115281) (lf 53332287234073) (lf 62129722499121)) (node (node (lf 88520954929289) (lf 131952670539816) (lf 88520954929289) (lf 88520954929289)) (lf 12685107357) (lf 139103053652125) (lf 114852565098911132447113276)) (node (node (lf 53328528777241) (lf 139651399532616) (lf 53328528777241) (lf 53328528777241)) (lf 15369674949) (lf 128108474179749) (lf 3277079)) (node (lf 128104447402149) (lf 101553310987325458780586000) (lf 16846282987) (lf 3211601))) (node (node (node (lf 113261375897744) (lf 17046683655) (lf 113261375897744) (lf 113261375897744)) (lf 132503030833297) (lf 136904298930377) (lf 974965)) (node (node (lf 119857371906203) (lf 139649520484396) (lf 119857371906203) (lf 119857371906203)) (lf 69823350956091) (lf 140202833862871) (lf 140204578693311)) (node (node (lf 123708011454621) (lf 16913129596) (lf 123708011454621) (lf 123708011454621)) (lf 119311039013063) (lf 131407277777063) (lf 3277089)) (node (lf 58827831894059) (lf 6107619411) (lf 68726792233005) (lf 3211615))) (node (node (node (lf 1812127763) (lf 16644243480) (lf 1812127763) (lf 1812127763)) (lf 12819161239) (lf 14967070931) (lf 2056419)) (node (node (lf 6936696433977169445004) (lf 109964048269376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592313) (lf 123710025179297) (lf 1729451533659799616)) (node (node (lf 55528357404707) (lf 138552827412566) (lf 55528357404707) (lf 55528357404707)) (lf 1925327) (lf 132506789404901) (lf 3359023)) (node (lf 90673421238059478307602444) (lf 121510330785941) (lf 8855504637150434525356) (lf 3408231))))) (node (node (node (node (node (lf 1613961) (lf 3391851) (lf 1613961) (lf 1613961)) (lf 130304812884133) (lf 972894631594852500) (lf 62129856929895)) (node (node (lf 46731190509587) (lf 102265050841116) (lf 46731190509587) (lf 46731190509587)) (lf 12752044182) (lf 53332555817045) (lf 8389566549)) (node (node (lf 8117414157133615890572) (lf 123158187999296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 96716463925156082222497824) (lf 1013431976714764496) (lf 3252619)) (node (node (lf 1384613) (lf 16644833376) (lf 1384613) (lf 1384613)) (lf 6241755205) (lf 132506789404873) (lf 3391803))) (node (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (lf 11745452199) (lf 999917328870719638) (lf 140203773485287)) (node (node (lf 117658348617879) (lf 102265856147496) (lf 117658348617879) (lf 117658348617879)) (lf 35738222026781) (lf 121510733455517) (lf 8255135803)) (node (node (lf 12819095703) (lf 17046683715) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 64328745918501) (lf 3162383)) (node (node (lf 22542605918217) (lf 17047683198) (lf 22542605918217) (lf 22542605918217)) (lf 778319) (lf 8855486620552901755048) (lf 3424585))) (node (node (node (lf 112711552966797) (lf 11274616839) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446953) (lf 123709622509769) (lf 132507192074449)) (node (node (lf 972865490711134356) (lf 105564659515436) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953559197) (lf 69825498701911) (lf 139105000063164)) (node (node (lf 87046201075363972919787536) (lf 15033172047) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 127008023060679) (lf 1062975421309026468) (lf 3490073)) (node (lf 792726454291169416) (lf 123709085556881) (lf 62129722712109) (lf 3473749))) (node (node (node (lf 5435957257) (lf 105563317338136) (lf 5435957257) (lf 5435957257)) (lf 7084346957107568115856) (lf 9150593986187843240088) (lf 1007735)) (node (node (lf 51129505521677) (lf 13893058618) (lf 51129505521677) (lf 51129505521677)) (lf 12953575599) (lf 8265145767599913156766) (lf 140203706269886)) (node (node (lf 7084274890716363292816) (lf 125358553464916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8560226109437932765320) (lf 1908841) (lf 3227943)) (node (lf 128654538801323) (lf 119861130461395) (lf 139104127639725) (lf 3408225)))) (node (node (node (node (lf 1351829) (lf 3211631) (lf 1351829) (lf 1351829)) (lf 8707709976289488486540) (lf 103367511432038939215151174) (lf 69826438324327)) (node (node (lf 1253525) (lf 10469629980) (lf 1253525) (lf 1253525)) (lf 34638576050203) (lf 68725987057749) (lf 7986798679)) (node (node (lf 4228112411) (lf 16644571200) (lf 4228112411) (lf 4228112411)) (lf 106115624304800) (lf 1013430876934635680) (lf 3350935)) (node (node (lf 15369347237) (lf 131956697071716) (lf 15369347237) (lf 15369347237)) (lf 100344827939109294114897932) (lf 128108608430249) (lf 3375425))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 48934106603545) (lf 9372026984762365821102)) (node (node (lf 31337759301653) (lf 11274936360) (lf 31337759301653) (lf 31337759301653)) (lf 68723570860061) (lf 123709890928797) (lf 16980598971)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (lf 125907840344261) (lf 107598382910851810972958756) (lf 3293455)) (node (lf 89462576903014139050622984) (lf 1827023) (lf 7315742763) (lf 3162443))) (node (node (node (lf 9961593105864873607174) (lf 14227767303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 136903762043033) (lf 132507057660081)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (lf 12684992669) (lf 69825364418591) (lf 2089087)) (node (node (lf 123705863954585) (lf 15435874383) (lf 123705863954585) (lf 123705863954585)) (lf 1646665) (lf 108203214782563847118798886) (lf 3375389)) (node (lf 1044931881915957384) (lf 132505178546321) (lf 68727060930661) (lf 3408215))) (node (node (node (lf 11879456905) (lf 13892780056) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 1794139) (lf 1007715)) (node (node (lf 85837127663781805736280076) (lf 125356808634426) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 140200686117023) (lf 6510338129) (lf 8523751521)) (node (node (lf 8265006124671490523280) (lf 138552693194836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 745551) (lf 62129454243913) (lf 3457321)) (node (lf 59926403964965) (lf 102762089264516544363790356) (lf 139104396091597) (lf 3375461)))) (node (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (lf 3288719399) (lf 103367511432038939215052822) (lf 110621361578709332299202606)) (node (node (lf 1745045) (lf 123155772080156) (lf 1745045) (lf 1745045)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 16712007896)) (node (node (lf 86441664369572614550798358) (lf 14227767363) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 6778806307) (lf 3514795)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 14832738501) (lf 136904835899593) (lf 3522881))) (node (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (lf 35737416622125) (lf 53332287332425) (lf 62129856946257)) (node (node (lf 84628054252196339615170568) (lf 123156577386536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723570745373) (lf 139103053717709) (lf 16846250171)) (node (node (lf 35736342749209) (lf 131954818023496) (lf 35736342749209) (lf 35736342749209)) (lf 15369576645) (lf 130307766132963) (lf 3522835)) (node (lf 89464347826477860678582280) (lf 62128917192777) (lf 16846266603) (lf 3342667))) (node (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 136903762026697) (lf 1085498367919390896)) (node (node (lf 10404368998033204142098) (lf 131952938975276) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 123710025195735) (lf 115457101795695841518534718)) (node (node (lf 123705863938201) (lf 2031695) (lf 123705863938201) (lf 123705863938201)) (lf 99135754527527676485877768) (lf 108203214782563297027211302) (lf 3440927)) (node (lf 32438613270563) (lf 5839167571) (lf 68726792429645) (lf 3539287))) (node (node (node (lf 14027202705) (lf 125354526933016) (lf 14027202705) (lf 14027202705)) (lf 1540244) (lf 14832853203) (lf 811059)) (node (node (lf 103914654638221) (lf 138550948364346) (lf 103914654638221) (lf 103914654638221)) (lf 9371810785588751483038) (lf 123710025212113) (lf 8389533761)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 1794253) (lf 62129454227497) (lf 3391789)) (node (lf 90673421238059478307651620) (lf 102762974726248130400518164) (lf 139104127590573) (lf 3506533)))) (node (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (lf 91277957943850287122169894) (lf 122609976631495) (lf 132507192090799)) (node (node (lf 10256777031044682629126) (lf 16644276252) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1126003273486385306) (lf 123709890978005) (lf 8389615707)) (node (node (lf 14966595743) (lf 15435874371) (lf 14966595743) (lf 14966595743)) (lf 1613893) (lf 15772459235) (lf 3211529)) (node (node (lf 15503532199) (lf 16644964464) (lf 15503532199) (lf 15503532199)) (lf 15906480269) (lf 136905372803241) (lf 3211591))) (node (node (node (lf 1207006484530069517) (lf 3211649) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 62125695672361) (lf 123709622509781) (lf 111225344864161882050265136)) (node (node (lf 119307817394327) (lf 16644374568) (lf 119307817394327) (lf 119307817394327)) (lf 16980091067) (lf 8265136760400524181660) (lf 139105067180221)) (node (node (lf 35736342732817) (lf 14227767375) (lf 35736342732817) (lf 35736342732817)) (lf 1630279) (lf 130307497435301) (lf 3375385)) (node (lf 97318121824393) (lf 101553901350691461298487312) (lf 16040943787) (lf 3342673))) (node (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 123709622395033) (lf 1007733)) (node (node (lf 119859250970779) (lf 105565599039546) (lf 119859250970779) (lf 119859250970779)) (lf 12953575611) (lf 123710025162911) (lf 140203773386943)) (node (node (lf 106113677861009) (lf 17046683727) (lf 106113677861009) (lf 106113677861009)) (lf 128107668906183) (lf 1071984270166999238) (lf 3359011)) (node (lf 58827831861283) (lf 5839151123) (lf 132507057873125) (lf 3277151))) (node (node (node (lf 82814444134824463330082835) (lf 138548666662936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12752044182) (lf 14967070875) (lf 2056403)) (node (node (lf 8117288054694580748428) (lf 12885549120) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592305) (lf 123710025113761) (lf 3162371)) (node (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (lf 1925339) (lf 136904835916005) (lf 3457327)) (node (lf 97318390292645) (lf 121510599237829) (lf 9298240007368015970476) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2253ec26504a2017253dc5e114ed29e61e7805c94ef17bc1c047af80e6089402e47018e021ebc1b94a7590561c0a52ec34d0b1e0d2206dc12301b505be36686c90bc217bc52e416b82d601440b74a7387ae104a033c35500ce0d4a538c193033e2664289868b0a9d29be351829094db20cc3e2c8270f891ec63d8837294d70b4c1fb4a69921217a44864a6789ba1b92171c67f08450b8617082e285870b0c3644a6585e20a0a531c5a314b129862ce869094bf1aac52ec6ad0701296e17682ef00b92966231869894af14742a045f7831e17dc2a1475190621d4252ac5e90a85294e283850f023e059a528c2f50505293e1cc83970d892936168827494971aa43624a498c421b8a523c81d1069291617586e285c70b8c02e4a438fea20743e34a3d833a28f2520c223147f047402e4a3d85ce09fa3aac7190ea928ee126805c947320c43f84a3785ca0a7251ac2b7055623da510c5d903fa288429a4a338be21b1a518c3e3080928be36386cd0d562722516c3d707e51dde418877693ff27fc3e149e993d21fc2515ca2b04a6095c4864a2b918e098446b4a298bee1b1a513c46308b225b2512c94100b9288e0fe853314431de43f9c8270fe5287e330854c9433098432c49e78bca279a501c695140624b4343893b14320b2447e868912661a4c2c88937143e1aa4378893c943f280c49686871276287c3628689126628641698a2106f20dfc28f84bf0d0611241f34a21940624b4343893b143e1b1434489330d26164449b8a19059223f449589c10df624c250fca03125a1a2449986930b322804343893b125617942fa853b0a6e0e04426868307ca287650781a300ae08b450dc0a705052866501892d0d1227c44994a17824a037250ac09104ed284e2218694940727bc04b8a029423013c1b98729141720ac3d84a03940623f4164893b0d0a27cc4994a03854609e4349869513c605dc0c381911406282c2b3844310d622b449988c905121a1411d893b057e238c507819303621db43898793060e0b5c16e8283127a029c35481290dc9283e1408285141b049c0534a0b832224cc342893b05a6223409d89e310d528262c88690940f12ec3644a058d521b1a501c2d1031e24ec3428932940315fc34949ff90621f9a4fec09704f127ee16489f093f30cf420449f7812227d6164827693e7064413c49f1832209d241dc83d107527be13a800f04ed27b604c82828fa3209c3e849e78bea0e024f2c3e30d05274e1f08420938b20c43a0484d811e09e240fc16100b91cc640f867a8e3b013c012872710521c72387c04f0e1e1cc2280c9c507e10306060893b0dc224ac30e86250dca0b5c17582f105ea23f402e893913ca279c49d88fd11c61a8415489d3125a1a1c02f892b125221341e889ef10d627c428089d10a0e04bc03989b308521124446892f011227b43e187c50e221c4c3a087910ea620cc05a830701e21af404e81f3071a170c01f865b0e42167c38088ad0e4e08e4027450191fa0f444f7886b1276238c15489d3125a1a1c49589f30702128c446813b13ea223447e813b13e214023e4c7170f9127d64f7886b011200dc03480f10a1a1d544f687190f9527ce47e89f1073a12cc446813b0a0127c6144871b115927be0b084610a191406446893b0d0e022428087110f861a544f6c42908920fc41eb892e8a030f4447e893b11c60aa43a08791060e08cc34a84290a0202ec00e807893d707a410749d392561be449889d3093e12ac1c049e990621e42417c831105d279624289e5125a274c4f3c6f91261274e22989d293cb1214495848f093624c444689b313a1278e22d869493c306244d749d187a2142a060c9d10dc21b9406086c50c821a4c49c49df87ca277606d84828183187449589ad111a030415186c70be2232415882ab11fa0b9447140c19256187406085e90bde0e0423b86210c3a148c34149158fde1fee41e87fa81831b1c164892b0c3a27044d682d70c42189417a805d018224cc495805d0322245413c49af8b2a098c0e880710cb52456008808f0012000c2a4816b0c8e192403c40c1925626b444689c112620b2447e82bf11c60b4446489c9125a121449a85250182022443589390d2a113c29189af0d05030606088ad12721c6e2cf869281830504060893883e3209c3c940c1847605fc344851300be181434986950c8e192421480c1122a07c42a7866b0d1e0fc449787c3089e1c44435876b051206c20f8c6890ff61ff438d87110e9e1f043f7878701e20fc429681f10ce20a4248ac23b125224544268193032e065414289db0ea21d4c38887130f221f1418383f105120f5c43580a3125d276e07680d301a22766000804f0e0620ac39440c188521a24289866d0cf20fc43e087c30f8a1c6c38887130ff61e443a9854f060e03c40c98289006e0a1443580c1017e01e24ebc0f101da00fc06987250e0f0004382c7070e09275640e87f493a70f4428349d19272273e2b38692939b1f2c4e5c3070f2f1c643cb49c9894a12dc1c049c785ea01724e2c791138720c43e149c1894212c41c049bf8316150a4dec327137700041b98705104a1eca4dcc4ad0d8926de16486c6936b0f4413186589367056c0a5805c9363238c47788e9064a0fb24d7c477070212dc1f343f7830e09d21f7c3ef0cc60fda4d6c4a9097a0e024d5c3330805) (q (ReplayFast.packedGroup 6 0x1e1414844cf899e132c5084b69875e0eac2864b678c161552409c37506f61302396c8130e592d9623c847b05392d8e47688f9098e23aa5b0c5f30cad2d7e2c386210cb12d7607084c096b718742f1865685c7137422382e30dc90fae33a83eb0a612d661eb83f096af06741404b558cb2196c1cd85b307012d4e1cb839306c52d4617482e700b928ee12f8a3a969f1b9c37283b10b7a0a040cf862c938f0bcc4e34b4d87620eac32c4b4b87ae10525a4c5d90baa263a5a3c00501892d162c98540968718843704b418b7e079a59fc2630066073a37fc8290dfe00023cec8250f392cf604c841496770bc43714b398c42157a59bc56f06822cd61a9840f16671f343d14b318b3e1a623dbc7b706e52cbe0d18286965b12bc228840a87730ee41ab4a3f850a0a0c1168a3e9657026413f4b298d0a19cc33b86bd0ede14b2593c3d7085a0c941f98a430a552c8e28c851b13752c862ce845d0d312c6e33883f0961f064c1424af7864a2bda569c67907e129b634386bd14da0fc252fc4490d29291e2cf85991346173c4ca4a2f8682154a3fac259049201723b7ca470fe91db616282748e9310f45694743904e1d0a38cc7190e910236354808d13161c444b889a70e53114c34a408d8d52269c04688c3161e167c4d183f705921bec48943398e52013a046c6a912c21aac38889711392297c33f808d073210243548711012e25c2046cb230d522c6c440808d0e2225c44b08a5f145e0a8c590832d067224f44ca843d00460b24168891311ba08ec144871582fe1c4e0dc876d0ede1c4c38a87930e8a0c1c05c8b2585ae27b2590c6a912c21c444b88a2f1646269c58d88810d56272433f867d080610242148457010224f45928b2113292c9601182c905a60b4448988a311ba08ec1448ad302fe27140dc4b238ace2c3a590c2710a8d2c7e1a085130a992c6e35489610d561c444b889c90cfe0244202845b134d2c6604889ad830e09e2046c6a912c21aac38889711392297c09789ad11022c644c5808d114605044fb8912811b1aa44b08a5f0e2225c435589c9135a220433f808d163526b6354871112e226b4489813b11462c761698b17812a09da4d6c6a90d561ab4357896114be1c444b889c9135a262c58b82c9145d2c5e354896114be1c444b886ab139204bc58b843f0d5a1afc1ca830f0a1604ac27449ad825e258409e81451146244c4d682cd061e0e7c081812301bd2c6e1698409073228ba58bc67f162d2c6633f8455162f143c1c88402962b162c3484b1385a62c46049827695cf117434a47118d522bc44898711127a2c444c58b0f15ce269a588c6a90e2224f4588845d134d2c463548695134d2c3e3548693134d2c3638a876e9617168c3494b09833e0a02583c1d713752be6413876c8e231aa438889a695e715f42a1474781122b4a388c6a90e2226543a389fb12251d1e3548711132a1a4c34a859113461664461874705122bca3a3c6a90e222654349859113461a543a38af39102118457947478d521c444ca896114be1a4c2c889a30b32230c12386950852159c2fa802315f20a8c16988a30276022455f80bb03261c5e3a381b70e2e1dc257cc6a912c209d413b8ab502ee020457c898a960b269c4d1871b11851c4635489a70e221a4a581caf112252c06040827895ff12141f74afd830e2132388c6a90e22269a57dc17704f11ece3d9837295f3051457ac2470512008c0dc80bb138b1dbc40e87448f8727143e14ae394721daa388c5670d52258452f869515c61afc13b8275010205dc3884ae38d2a10a419286890d522bd43fa87150f8e2b8c040827705a6228c044888108c2113c4c5897f09220f5c1f64ae388521a241f78ae3090a262c366849105a6228a57ac567064a1a243548af502ee293446e817f11861c6c2c689a3133a174c57bc5130a552bd63548af11226159c192868912c214c429a8513133a16144d185d311ba0b4455a8af38df6262a578c2c913dd1fc600782748e2310a419286890b8617bc29a89a30fe21fd438887150f4a1f1c1f98ae307ae262c4bf83b7089e0d6444083f70046230a577c3250aea14d2576c49115bd2bae28985d30a592ba6298867507e52b8e2148ae295bf10dc56f4ae78b3a2b9637d89a295c71174224893d12fe2b861928a2c95bf0c941f749ad935a0b343664add81460a0a56dc44f0d292b4e09e8ad295b30c7c1f74ad78b2e1a4256ac43b15a7008c05d4ad188c21a52567c2cb0d992b360238106817b02f40e34acb8b42196a3dac3390a8d1c261b987090f692b260c98552958f089c0f44ac58242037a561c7eb0e8d270633e851f13821b12560c3370a892afe142828101320b5c05a8abd860e07c60f8874295771af4337852c800f062c0e680070a89207e0a7881e957315ec1db8356956f028c1424ab58d9a1b1c35589c0956716443494aa3894a2a8a558c4ad08a6102a3e6c83d0f992abe23d80dc955b057c12f831295570ae413a4aa9823e2a9e039805c954b0ce42014aa387c61022550c2c914092a7e28e83330b02151254ec33d0a892a6e26e86e095330cdc1b34a938c3a2a4a54bc363152b001c1b44a938bc2194a548c61b0a42157a547c4d707ca1082546c0a100b92a2e0b1850e9513093c02e4a878bbe147c2a04a858cfa1b8a541c5e9136d29263548a4895031aac1c04a7f8592) (ReplayFast.packedGroup 6 0xec5084c3390661f141f74c3190661f141f64c2f8a2a2e9a12cc30f062a096452d478184da145c3c0410b821602da616c6750aa530ae30e86b10dc130a60c8827a984f1ecc28b8706984b21144458a108657008c1954c2387b20fb2610c897059e234260fc2c513e1307616382c511092fb618d831707d92f8628b8bec95b32b642a34015802a2f845084c1b929624744298a1098330f943414c178d9a17bc2f086ad17b9305617586e698271f3420a4bd5862a2f541874c1182861c2a607c3430aa530361368730981700f40fc4c098326301e17582808b8b0bac14145298ba2171429487b70e1a0f6c04283f2980b09bc3834c0392ba0e025a0c18d168130063568bff92820e025fec6ad0d5621bc1c04bfb8bd21b1253bcbf514ed2fe61e2850a97ef0264587401f803e04e405d4bf38be217e45f94bf58bd217d45f9c955070129de4c7894d14ed2fc61e5850a97df08fc12388c697db05ec2964beb803e050c05d46098e061c1c19c86090f652fa60c688d097cf0b2416988888f1b0b4416988848e031edc380870d0f3609b43c6832a97cb09b4381438787e20e1c1f94be387b203542458bdf08e52f8618d831707e52f7e1ec847107e113461eb83db09a2027a1f5c26d02f6145c1f5873097bb22c41c04bdb831a09ca5ecc42907e60fbc1eb88b50892124445b4bd78102022413b82d311052f561748a7c97a7024c4504bd1831a09d25e7c17702fe09d416288da979b162c52e4b4588ba2b5a243c3d9090e0fc2197c32f168905be4ac816e97971a344bd46cb8d5617943654bc9802215125e3c0110a8d2f16578890297870b4c3644bc181a60a5a5dfc1fd03ee00f40ec87010e412ef618a830f05d21fd25ddc58b0a2623c2595c19316552ee64808380975f241c224890496fb10ec5be4015802e005405b47bf8e1a1efa3a3c08909222ebc3a34bb7864a2ed61aa8531176728e43d24bb18d121124226890711fa124456f83250f8e27542984baf8e82270c56f4bad8ee61c645d24bab948614b25d4c1a3157d2e9e0bf852c974b06e40db8177032609e41428081013202da5d1c5b30c592e860a2813b112d2e7e0c98abe973b1f3439f4b9b81322e461418b9105092e6621c808909220fc219bc3370a912e5e4ba817f119d150e28e857f0a852e560c98a0e972706445604b91845a068a5c7cb11112d18be2af8563045e18ba5c6c1ad06a90896112862c9717217c07481fc9713152c0d14b878322150a5c2c18d14992e0e38587a106312e06289855296fb15e41928ae891570b2c4554b558be21b325a6c0230af606e25a0c09304f52cfe0eb851b0e6d08f611e803903f92cde4658a7711ad2c9e1ed83f095d7075c14848ab91ce22aa55cc5d3155129762268690946f15e45be48ab8d921b3435586ad0bf20e0241ec0df020520c62c2869290572b8c0dc482992fa113449d4827804610f455c482582fe1a24575482390462214152888690470a9c15888c490430144134481d82fe06e240dc6270abd203645788ab13b1202e33f840490130f44287480787a2196a402c6270a4217023ffc031079e01e23f5c39b073210223f0c2f10fb71ad414d47b18d6a28da3c6c5170e611d9633f840683031bfc38387650f66175c0c0434d875a29721a5c3ad06990d261d68348868b0eb41a54319874a0c621a1c3a506850c6618c834486870c641a1470d8f1a1c32027c7e1009d00063f080008ecf20943b3473b904a1cea3d0c8250f411e6641587b08e0720ac381472390561c8a393c8290e4d05d63cc8174822f1e6408b407f8f3201fa3b9c7990ee51dee3cc877a8cf7209c33d47a7904e1e9a3c0c8310f011d8641887608e5720c4395478790621e1a3afc7eb0ebd1cbe3f5872e8fab1fac3ea47ab8fd61eaa1c7c81d071d1d6640e87588fb3207440d47b9903a1ffa3d4c81d0f511df641e877c88e720f4239475b907a1d6a39bc83d0e6d19ee411867a8f03208433d45b1901216c23bfc80b0b611df640285b08ec720342d84761900e16c2239c7d908e51d7e3ed8472871f1ee41c7421f8f02087a3adc77d043d1d663bf821e82eb1d8c0ba47578ec205d239bc75f02e9045e3ad81168e6b1d5c08b47338eb2045a03fc73700fd1cbe39a807e8e571ccc03f404f8e5e013a393c727009d1c2e395804e80031c2c000470d8e1a00024edc2ab13b52c8e5a68b5495eb1a3c59b4aef8af62bd2574c68915d128863428a20955f0c745914747886e1d1a38ec689164d198e00a871c87d7198c1f54aa98d122bba30bc5a1167d066e1d48616803300640cd461587521852195c317065518661d4861889a70e9c2694329862e0ca2012c01500490d1600d83448687006c1a143bd87460ef21dfc3a3077d13561d384d4813f005c04f47af87621eba53ac3af15510f4e1d583d28c5b0ec4316462f876218ba274c3af09d1139e1d784e68c630ec4318422b84562d02079c0f3155d282e17583128fbb0d1c2af472d8e5a013a268c00114ea1ce21b9c4d106e6282c3ee47038e0600025bfc029038d2df619283548f0b20f43c24a4180e629023a5c4dd0796111c2834731907a1cc2125c25d04960172382c0d700021c143a54b7b814a0a0a5bcc47908ea1b925bbcb57169d2dd6051842496e718743714b7187260e6c32b4b6f8bda15225b6c6b70b720a6a5b5c83d03a6))) (q (q (ReplayFast.packedGroup 6 0x1a54214846108ba21944718325178e2ad652f88eb07ae1c4c55a808907e526c61eb83e90e26238c21689b0956b159c38987cb0f8e1c644ea89fb11e2144c298832515ce238a4fdc58b0b1a1a5447188a708c2310443247b591ce2ad229ec8e7138214f447489fb114e16644df453d91ce270422984ad0d8a19fc3da84030a7a1a424fdc8e7138227ec4798591170d2d16009854093f7317446f89fb168a238a4fdcab1054627ec5e3c2d3110d27ee21d80230af60a241238089027631043a28b0d173e06da389c71318da23a4343868911ee23bc63b89fb179e2ac41388bc6979f27ec63688e90d0e23dc63888f311da2f3c1648a050dde23e25e7c8ed18e231d447949fb98da23a434488ef0d0e23dc5e78c6d11d21a1c47b868911de31544fd88de98ab31b4474846f0d1223bc3898093110e23d4639886518e223cc63088a70cc2197442488e111ca31f45a28c5b11c6159c2bf8c4111e2297c38c8c5498fb31c44798c7b8df623b263cc4770d0531de63688e90d1223bc47a8c770a6e1a4a63bcc6d11d21a24477867d0d0e23dc63888f311ce270436388ed059231d637d88de98e7023c3894c7191ea31b4474868918df2acc4774c6d812e1c4a635c6ad0d9131a636386cd0d5627225cec413173a02d2630cc6111e9319e1f086828f6b239c35686ab179e1ed41c04c618e261a4c2cc88ef0d1231824e4c8e713913196354868298c3025c4744c5f8faa2002389c71311d21a244f988ee98bb2b444324c5b8d2623d2564c793060d2ac64738ab10d5a1aac5e7838109621b32558c6c90d8e12845e749c58af2008c0dc89c501711c4e4f988ef11ea1a1447b8ac913ea237c13c827702ee0a8c16882d3118a221c0c388a70476316c0098ab1081623b4214845b08ae050443288e3051215e4011871298b70fe434a4ac9959226b44534ac991ea314c203845b10ca115c471802313e623bc2bc868511ee239c5518409096e0e04355844311d610a4330865d13ea1a0c13b88df0a420b4414488f1118a0d0411d8bad141e200c5644b4d8512091c5a64c53802609e2628cc530dc12f3e47389e696cf02345fd4a558b2a2952577c44313a52a26116822f0dc50d0e33583d707b6154c381879f068527fe34483250af22b7c521853490b7089c0f347ed84c62a2231ec05705de04a462845bd8ace02242de87ed134218f446085a30b1a166449d899b1326317c31bc3250d12144c21d868f06821c7451687c10f8e1fec3d4854d0c6e0d4a31ec1a50b7a18f44c9857f0b2e266c49d843b10b62b0c3ea8c411222297c4be868f06822d2c04c882887771d044e1873f0f9a1c6421d80890d1e0f5c1a08b59070e2d2c245809b155e0eea42dc7710c7a264c2cb893b004610ec3f689a10112159c42d8911051204ec1238aef036e05dc0c9827505462afa42dc8010c7a264c2cb893b087615fc4cd87ed134216f42b38a5f12fa1a3c1a089ff0e7e1f345a5809910b527fe400863d1326165c49d857f133625f41a083d70d1e008c21d87ed134216f4044856710b602640598415025e1f4c3d48357076627fc33085530a9a064c3058c5b050127fe34783d7013210543e789c3011202a45ac84850a16249609480a690b70a0c14282eb03262d9c4d4463d8fda26842de85670152256c492885b0d1231744cd858b127610ec011832518c21dc43fb89ff0f961f1c38c87a918820d644888a5f179e2aa431e8c63972a06ca4ffc32508761a2404483ef07e62df4245867513fd318604487c9145a317e52f897c98bb14940d287ed0b7a152c57385a6877b0ef431f410f81da03c4087803f0e460ce24ffc52b02f614a23f6c5bd0ace16142cf859d0b22266c460893b1326144c344832501121fb452f891112fa31043e18a2c8fdb1a2452f8bcf12fa14c45218a2c8fcf2c3c2a945bd8d2a262462f89a1092204f421c80890b7a23043f687e718b920a6141828505ce068a2dec9a10872168c2cc893b13260edc41489ff0b791fb662f89a1092204f421c80890ace0a2448887ed1276162c2cb899b1326144c3448829179e1f1c3e289d50fd214b431d85bc8fdb268421c8023076e16f43f687190166026414182eb0dde26a262fc4910112159c38d85850b3a1644460899b1276264c2898adf064a1a243a387c7051227544888bcf0a6131762de83b71276162c2cb899310521f2c38c8b9b01691f9e3f687e70e32270c56a88291276165c4c945bd934213cc26186fb0dde24444d482eb0dca1b9c2de82810aba08bc3164c5b85d626a2414c68916b22b7c4144c5987960daa62bc40300221012617c765072e202a546cb5105020a0c0d08a8c96e7172c61743dd87ba0f7c4dd44cd882a105c1ef87070f6613343854b61813a026c4ec425d84ba0f245b046b78d6e0bc45b946298c521b8a62ac3bb11d52cce599835687770d0421d80230f5a1f5c401835506ae2d2c2a9854d06420eec04d809d032a1822629c6050a99314637386e50d6218b2627c0b901760264040828504f2064c0bb81ae989b096c1628314989717645d34c49858e09da623c4490d212dbe0c78b6e988b0c942bc8c438a5619d41f64c2198422e3a620c289011204ec56a4259858a096261fc8cf14be234260ecc1d13dd30f6049889a945b10bc5164c3b8f521f1a61cc2cf13dd2d662178b58986f034409880ec986b) (ReplayFast.packedGroup 6 0x1f1a1ddc7130d261a54214863d0e3616745598585114e238c47788f1110e237c1dd886513c6113c2308bbb11d223ac1eb83410d1e23945a5840f013217145b143bb910e237c349863d0b0a23c455988ef0b3a238c38d88a70d2a10a42b38023077623b452f845311d623a41a0832519060d5461d8c888777221c46f863d156623bc349858511e2144c2ce88e30e36229c2b38695077623dc38988c511d6110c47483251906123c56f87c713aa312c6398530918b13ac054851311c61c4c20683410d1e314423285530ffa28e462588c4910f1a541dd88f7110e23a42298c1e98a3064c63a80990509221e1dd88f70d2a221c4328461183f1be44764b0189863142443c63d156623bc349859d11c60c942c288f10a26159c34a8713110e1f2c3fc8c89136314c40408afa910f18f438d88a705121a4c2ce88e300461a5421485670e322eb4620823b18f918f634a83bb11ee23cc31e88e308ba324a31ec8f3183e2c0443289b10d2a10a434983bb11ee0d3c31e88ef0b4e325446f8c9719360a8c16388870dea23b452f845311d623a41eb8c83093629b264dcc1f1602219434a827704ea02040bb809711d20c945548a431911231646282c51933025c13b4c978d361a7447c82eb148a1574140463d940223cc58083bb11ee325446f86f50dd223b447c8a5f05d60a0c31e80a6992b0eec37b88f6983f0eec47b8c1f0dee237a580c3bb11ee1a542308c9293631a4c2b38695077623dc38985a31562166447188f111de173c64a88e915ee1fdc3e48b0110ca113c23088eb11da123c4d84b018e262ac447886930b46238c2cc88ef077623dc2e78567192a23a457b87f70f920c9434a8b011911325634a83bb11ee114c649c6f511d9324622b8a608c930bac53e86490dce323e0948a50991b1b9c35984e69917046c14145998b321a4a644c429077623dc3898a2d07de23ac247844911d9321e3728c85883a0a0a3f3c7fb0fcd320e04080891892221a640c335081531fe22b8696983f0eec47b85d50b9e231460f88ee98fb221c61c88c49603061c5804c7b889a31de2d18696963f15bc1a083568c171a343058b1e97772acc47789e3177531d60c98c7511be23d41dd828111ee0bac37588f898eb008c2b9834108621a3c144814501721cfc3a287cd0f52105c277c4ef06ad31ce46281770ed92a163108a850ac931c662f841698df060c5264c6d833e0a125a2cb450a8531ae3938721007931a61f08c5697770c9447449c987ae103a473c3530a9a1fec3d148e187c2100a415c6750a991c56290868287770eec4768bbb10ca1c544748af111be27244798c690e261a4c38d88e70ace16442ce8585114e221c47788e311e2144c01182d318d6238413a88c50b8605dc11d882b0a59239e349871b0b22239a635c9c911e617c438a88e915e2237c5dd886518d20eec47682d111c2221c13a871b0d26063c473c8a70b3a23bc3a388e28e2b2bc446f89c911e62eec4328c690776239c15182d10e2a2312634c2890e36229a38ac8ed142623ac21981450d2a1c6c3498457114e159c2c888e3004608ec38a88ee98c30b5c18345338cea14ca62ec7fb0a992f3e11d830694bb167452e4bbb939223cc5dd88e3178f167452c4bbb939223cc5dd883111e12eee5dd89e311d12eee4e488f318de0c942b585130a4a0eec4768437069e272447987130d261a5438d844f114e23ac347834107ae239420784c316c61aa437086050c82153436287fb090a1f044d848e58ad6144c4724ab586821532558c58d0d25272657888df077631ea473c8e718d217842f789c918d60e02540c2ed0c5927ee047827291cb1f3c3e98a390f521ee42988355034e154a470c8e70d9a1b1c25484bd150122ae35586c68f6b0f5c1f8840f0a7b270c3e743bb8d260eec472853d118a2ac44778a5f11d61ca4474869508ba238c3da88e111e216342c288a711e605fc4fd87f714fe1f2424289b08f6b0eec2e182c90f6914f647388ab059612c4250853d0d8d2ac61dd82c91561239647386ad0d560e0425888e50d9a17bc4798ab111de170c1dd88ab118a1ca447487130d26297c34a88eb08c2117443288e3064a2384478858d114e05fc55487f704ee1f240408a2c91cb0b241ddc3bb0d2523862b588e087770eec4f748e18a260f5c389842d17760c9424288498a56133e52183ec87771ca447488df077623c42c5857f0b1a1a5447188ef114e10a4230832510ca0b4c1688887118a05fc55a43bb899e1b0c39488e914be23ac2b385c311be2b9c4718bbb11de17a42cc88f3114e3174389884911c223941dd8bc6977710b41a0868f07ae1c4c28983250e3a14ac3f787f70f9a1eac20a840f06a60d5426183b3015a141c230886487770eec62049fb8ace1c4c554852d1776238a29ec5e70701133e267872911d1133e29e88df179e133a2d6c11f09d1133e34987b511de1c4c4738a5f11d60f5c34a842908c2117443288e3064a318436286ad0e221aac1c08383099e2c041f944cf864a297c47583d70ace1c4c42488e111ca1f2c38c84cf11e227ec5e344cf8f8e27543d487c10ff61f343468513068214ac207854d00ce16b430984ce98c3238c52f88eb0ace23bc24284b51362221c3e580890e3227ec62088f1114e18dc2cf88f298b704ec1f88c558f8602d25e7c7b50a7a237c349817711de)) (q (ReplayFast.packedGroup 6 0x17ee3598a8089a30c6c26845298bf60de43014317862e1c02293c5270a5131d63448cde868719d41a143eb8d120faa304c3a90c11316e3438c5a983f1a1c60f4c4b8ade338a622c68f1a3102be21a80ae8c6b0c5c31a4c278d12309a540c37f15011c4e1d3871296c3005c5b04be38d123112353c6a717c520ae347882a984b1a0462b4beb8ad23392447c68718e90ca618b832887bb0c6c1ee46378ade18da268c01709a1211e4478c24901b211c406460b8ad2182a59fc68518952bde1448bea84ab09b459f418584aa061254cc56b15ed166e2cd8a988317166c0c54af38a3a2bca197c5eb065d2cde5f98b36993f161c64f4ca18bd232825f9c5e717e52fd62f28bf4900b1ac4402481b8a42206a691c8cb070134864ac83809a3f25841c04cd5858e335262dc49b18b5347624283ec9a3711d4274463d8a261a241eb8341085a0c942a9863d07e53466216834107ae1a24289856b064a14c43f787f70f9a1eac3e4841506aa0fcc04c801d0102032268bc773036134563f78530914f229c3d24d138666101a688c5e70d8d343e4d18591132934363b786bc9a1725b41f0897a96ff144c2b5852c90571f343fd882b082906160c28b7e86bf109c1af84229a1317943634d07813202ca682c1e90419340e5a88b7b00b933f616684bd0d9933c612f8b8180520742517c08915d9286e5218aa891db15ac5c047e78ad6144c5174635864626ea0e1c3250d1214c2057c341064a1a242b58513015e154a0e0c285024e0a02057c7fd1002270c3ea8a2d015e2d2a0dec71b038606f44d08ab103821a520dec1c3037a18d438d890d0df2261231ac71b143506f60e1859919d21a142cc8635038633a4585871b0d261a545588a5f126e159c2148453132e25e44b585130d1e0d0419281bd04f202046788a2d05ea1f0405387e6837b159c0bb81bd0a620a143f7809911d933a638d898e838716640e18ce919fa1bdc4844cfd99d2070c34a8cfd0892340259dc6b5167533f60e18ce919fa1a542298d018dea1bdc4834cfd838633a45858cfd0dee23f267ec63519d2070c67e86f7120533fe17a80a699fb33f437b890499fb173c34a84290d26159c5588cfd0dee242a67ecaf70d1e18dc1a087ef015e23b22d8c60703b216c267cc315061a0bb464e4ced87ae126c0448a6c838716646768cf91325070658581c10892110c0e18cf699db33e46764cfb8fd213ca67bc6a90dca1b841188cf699f31aa455886950c662c2c0e08ce10892110c0e186e119ef18b41bc837f0b661b1436382d3097d070e34a844308921aa455886930b3210742718419050a1a0c0de852304ea0de42da82d3097e1b120e0c9ad19c21aa46638ab10d2a1a4c67882f5014e0a140e181c1138e025c004846519e61b84316837f0b7633d61f3868299e713f427d807899e333841418cef924a2d3a676cce90d262ac434a8635161624ec4cd891119da25f422486fb131133b62b38cef04f206f40c1828511b602646764cef810218dc04b896e99db0d0434784290ba61bec4c4845312de2bdc5a58ceb8faa1fda674c63314353396044863694370bac6708b4f075e1a4c50d825f03820174094827e94370bac5a786950626322c6428a1a988705f44dd4c1f8d7a20cc3e287f3188518d6585886b19ca18d443f4af78d122bda31acab110f21a5438d887b0d26159c2cc887710de18d443a86fb10ce0b2460f8ca499cf1b8c370812b09cd18d6289842908a6297c4388873064a1a3c1a08ce30c6a18ec4734ce3864a1a242898ce315ed33962cc8877156221e4289869508521c6c43d86930ace2c2c43586850b9e1bd443a845314be21c4439832515ee1a3c1a08ce38fde238c3fd86390a9909ae0e481cd04d533860ce82f30501337e2b58513064a1f143f989b115bd3376347866f0ce2154c62f841499b716ec3414c2d985a105254cc02d1531062e016818b03a13366377888099ab024c66a4cd78d5e0afc14e4cd5830e09ca669c9050486233a668c90b04862352667c9090486234a666c2df0619332e17582810626067464e4c7d85da31f2664c5130ad214b2663c3b1075e1b82662c5130ad2153a661c439085e25ca660c03303a123d615f82c911ea0b744874cbf8242029a65ec56106be15920eec7b303ba1c2a65dc4d90d661b9265cc0c70006032a65bc49b16b132d64c589890dd22612659c9130dde2432658c6f90df626820e6c1c900de0732657c9c314722ba2448c89107012d1628e857f0c5e157c2d98b44995b0f84655c43f095a315a4f3c95913cd2a9e08c8aa694f7256453d4ca991f20abc4514c198d663062653c2ab05253296175830c984f0fcc3cdc6750a551bfe28a8c2686531bfc3cd8328994718ac17686e28397064c0e542198142032a10bc219042e153a650c57d14ad32760ac8c9c993f186c29087dc993b052402e4a7996be325c53c4c9b85d60c3c1868c8b0f5d2a0623a8b7915021b8264bc6210dc204ac3714c95877623d2649cc2d081d322632b86e707a2138402e4c838766196263ec6250dc531d641789c307da31ce33886bc98a3000c13c4c3b88861a5a60fc25f049a098452d830f14ea1b9437386b1156218b25ddc58b08c92ece2e4817b13752d8e042870291db1f345a548e38a562ecc1a948c58ffa229e4e183ec910f0c9459a471389921314508463d8f72) (ReplayFast.packedGroup 6 0x2c1e0ec8b069b3717e45fe4d9993461a344bc4d9793161a344b94d9591b217cc2f18d209b2717ac2ef8d209b2323446c7c5e70701363635486e29b1719fc14186dd0845077e1c481dd0e0e076c0ef8a109b130cd420340778ca601dc32a4d8780ba25045bd4d8590e61a3c43c4d8392820a0414181a1014201726c0c03100b91976335865d064a10dc1f64d7f91021a3443948138d9234bc36388a3102623725eacbd50d161a344bb4d7d91021a2c43c4d7b997634826bcc9b5128135de35486e0869b15941a685609aeb1bdc4cf4d738c4e34826b8c6270a4215926b7c6a9193535b625484bd1a4135ae2f285469ad325ec34789989acf12dc1c04d658bea0e026b1c4a90d91357e2588d5e9ac312dc6afc5f51495357630e8d209ab71b2469784a51a4135663108a9a9aaf0f2c6a84d558cb61ebc3294d53896212846904d518c42161c3294d4f8b0e2ce26a6c6b50d0513964a086e50dc613946a5c62500b934665ea81bd1519321e1758c869a072a240d14c9b99362912503c08d140d33ee4c08a99130533e64b284b51125332e4c584b51145327631986c70d9219042f08b3708ea1b82644c93b14662322623c48501fd2f564ce868f12fd2f4637b8984977b25a45dbc68f12c52d4e3108560904f2414347890a8f4f0edc21e88270f4e04f467d4b51912a1a3c44d4aef926a1a3c49743ff87fe150428f838095bf265c553c68f12f12a3645d868f116929f6347897294f325d4347898c947728ec4be4a5b919e1a3c46a4a3b8d1e266a02ac0551475290602a8cf8947f015468c49c780aa2a9a4e0c0551a0526ce02a8cca92c3015453c464980aa19224aec0551911256602a8c9c92ab01545de425980aa09624a8c05515191fb602a87ec929b01545ea438180aa0e023fac0550fe9252602a8b50928b0154520494180aa271a495c05514b5092e02a824a9203015451f48cb80aa29f2458c0551381207e02a881e85c30154170405d80aa0172437c0551365204e254858f8bce347a2c1c0fd020e11ec06f456380aa2d941c040078b06001a1d6c19f0b1e111c1a38a8f0ac614841d68d208edb129425b8d20800f147400341cf887210ec498407180e201dc0e7473b8b1a15fc45c44f1993e161c1a389d316a611d469043c18cd219742e983b18aee2e9a1d7c591188d0eb619883c106c50eae4d28989089225f2103c43b1271080639d809e83cf26642cf899680ab0154103890080ab01540f3820112b90df61698d4680ab1bc402a420783ce081a1bdc0911a95080e0c489fc83cf01540f386e912c1079e10181e712010dd61a0840e81bb038406e4205812227ca101c6f700a903ce0498c4880b306343b6405592b20154480820312920164437846101e501664aa895907620eac02c80551202194c2ce892b0b0a2544101894914be25141a0859f116235344a6865704b6232c0bf85130ace008c21a872912821a245db420392aa25641d883ab00b2015448086530b3e22c46a6894d0cae096c465817f0b0a2544289859d125608cc2b383ad06f60df41d78375040621bc21e8023040a251457789410d120c9429887f90fee1c643b987c9036628bc0c9889118920a14040809915be13c4059420580aa24040f389610dd62574206820312aa25641d883ab00b2015448086530b3a13ac34a846505921b3420089f4840725644aa83b107560164329858512a2204c4ae820312c21a2c2ce892b0b3e22c46a6894d13c61a544a08429089e1a24102405b87ae016a409c0551202079c375896080ab256402c895507560ec402a859f0ca5015617c80551a9e2572102c945064a0f5c263834100b72394207405592b20eac02c83b112aa195c02a805b05f2099c35d8bd1040a204c37c89489a9f01644aa805b00aa0eac1d88657170a099a6a6c05912aa0eac1d889590b22194a6a5c02b0199352604782769a8f022c13b4d45857e09da5f9c01308112da616486cc853f0254624420795e2257202cc05912b10806101896083cf0ebc1d88c1481e7058c5b4405992aa0164559894c80b308040d281e712aa016c02c837d06ea149410386010d26161410180f313de0b2417b81a3050103ce35782bf0d9203cc14f420792aa0dec5f9820717a11c0619a8362840f0dec38082071026252416286f91201204e02c805507560ebc16782c515a2059c13c850b0a1a10044094cc78006071a100c8b104022552101c6a9198d080638d895881e703cc13b41e780b60df40f38203040209d26a1c4b50d9130ee61d8c7f06913506343868512cd34ee69d89a30dda243269fc4f50dc134f64e18a39184d34d669a89a30d761bd465a4d3b8dee1ba44894d39916e091c4c24cb39966241a69bcd371a7226342b8898e9a7315b42bb89969a6f22e445e8569117534d63758cb49a6734cc2bb857b126534ce4c78579126d34c63548d2f8d8e0e6c36443b980420ee2447c325103a1764447876a964f021459347db85ca1f6a107c4b50e221b22023c047041d34b632c83950ca934ae1a284269a53187432b4d278bc21b32692c04f1029346618a830f04ca296a672c4610d31338e2ec8325183d1ae635c80d90539337e2f086c68e7b1cb439e809e98b72be45644ae395c62aa2540c5bd114120762bc881c8e0317cc2f18c028687023425286c486370c6c1a146038112316a057c68f015d)))) (q (q (q (ReplayFast.packedGroup 6 0x1c343fe87b70c1e29c2663c51302fa095468a42f7850207040c38dd105ee088c6634e3194aa38be37689a49c5707043f681c99c3207226d1c5a10fda33040ce81c8998316843f68cc100b9304e70c827297af386413c4a238152288c4bd4a55843206bc34a8a5f08ba295438d8ab10b321bc40548997126e25e4511898e94ab06bc17c82190512295434a845d0852297c5eb8da3115a304c714c6f11179304e1eb8831156622ec45c8341015e2b840c987c118260a1252ac21914aa1c6c710c6ed0de2268252ac2890dda2302511cb95015d1e1e0c48a5483df0c942898787147207bc148481f94f63484181c4b10d8908663788e290dda269417e8303060a06bc17c899f10fa2bf436782190d83023c13c8191011e09e4360893908be161c1e58e25103e188c14082230cb11b0645f8b8511b226440bf83e91b8622ac0478279057e0df444f834f064a15e45118dd9069225ec1eb842d0d82207e0d0881f1c41288e4c888bf0af20c941a78b8511b205fc1f48dc31156023c15f837d113e10a4225834912f60f5c71586c18502070417b86c10c461594288867d0a621b143fb85c30f921c745118e2d81d20fb2715c44b12f610a44c888bf0af20c945c288d902fe0fa46e182791156068440f8005018a0264050805d07a21b042858e2b0986170c5398ceb0a691b0625884a10d8234841f387149c571b1428586ad09d108666e48999117e22ac15f8c95170a23641be889f171a255c42c89230d9e0fa44c88dc30432144c2b6817f1272117c1e5861f0986023c0518e2512f6015c1eb84e908de128435686c50b862e9c3f787f910761cc43bd86d704da09bc0fe860f007626ea455c16f096212846908a7b115508665c288d9132205fc2b6851307d2370c19285310fde1fdc3fd87ab043231146ec897a9c531bc40d78ad110f61c6c418886117372e6c43c479b8f360fd20f7ca9903de14c2713c6a7137526fe4cc85670ad615bc4c8899f0bd222c44df48ed8ff62c3c4764e2588be207c06380cd01423602711c44b1bb1388600280cc971b1a6c3518c95057e05bc36384a114f5187e283850d0962128440f8d2114f6187c32b822104460a0210cc429089625ec1a08b8d0fcd00d649c899f08be00d42d081870432074270fc3d7085a0dd252ac5e91162295270ec28103821fb402e82310cb12e6e5cd8b2114be1a54559886b10e610a443b83411c3736fc5a5463d8ad618f262fc42d06822d2c62f85549c33061c45f4e17830e220a70ac5130ada2e9a709c00300223162708c187031a22926e5c143067106be36782f90de606bc6e54e0f917e31bc46c4e0d851221f239ec093113d005e00b873c9c17113434a4b11857a2c42703c595132138063a88740835f38043798dc5035e380c70382891c1622da703ce071c171c6c6d84e07916e022409d8e07056208ec18387930e862b544988e098de21a4c2ce89849c0f2e1446841af8de6381a058c0b1035d381e44b82d3171d38160e087ed038d2c6e049816a8cbf197c58d411984762072082c00b1b52041408383cf023205b2701c2dd07761fc615f87f11a8938064728dff8de621d2161c6af058537f63dc87449bf71b246978b65097d370625e8dc09bf31c0c38f8024953f064454f4df78bde37d26b5c51f1ad514ce3f987c50a660fb26fac5e1070137ce51c85309be3170c5544c93886215cc1a08c928a5f14bc3308534914f15d419288a706a537be3e083ec97b7023c5ed4ded8b1629626b3c4a51acd27e633f89f89bd715cc49c4de982ee14c26f3c53b0d8d379646983251191370e6e1896c982702646094daf8026101a472c8e50d2a36bc4d34de38ad624e2570c68915c108663f682630142240410c4de194e6105c1a0892c86d316841b44daf9b5e239434a4ddf85060a0404c819318e31f9c218834118e13776377889c86d30f3c1b44ddb8dde235a088c1110825376604780a2890312041f34dd78026102a6eac5130ada2cfa6e9c3330b260d8a6e8c2bf04e9028e05180c98192031c03689009b9f144c4c84dcd8df61c6c4d148e595fa23926d7c9870de6243a659c8f5134923966d788e51316244c4ce8cb31b9a1be44d44dcd88b625c41be88a30922116c4b88dcd0d1237244ca4dcd88b625c4227897f07ae118c214808f118624f42b9827902ee371c0c889949967269c472cdaf0852239445489071216243c227846308b6241447e8903098e32cc1eb8341081e36fc55989089b7f1a246df48e58de623946e5c6ed131123963798dc51a92113c4b9845b12ca0f5c6d7898308c624c41a088b70ae610a416888d10de2261455989810d12144c192817f11ca14c420787ef0da231726e4c08f13e5371e2898325099e14c26e2c6f3130d370e34489909b8312a41c04dbf864a23926dec89f08b6224a2c1c4bd1a3d048e44d8341111903f62c1812301f9089e143829b044e068a6ddcb4704f136e615f8d4882a702fc0a94db7898e27225c1c3a5170536d625284b707f236ac1c04af3994217a40098af29b5f36bc4c3890f0de6269a6d9c00504f136be4188cb31b5e262c6d8c6f1130936be3798ae4968f04745a34dad8dd624ea0a9c153120136ae35587149b53001400983669b4f25c434689629b4b24f4346892e9b47241414488b497972f2c4d34da189122efa6cfc15f029a01726cec6490625) (ReplayFast.packedGroup 6 0x267c45582d111b21b3c6e4899102fe15b4289823b057e32544ab892310b203ac099853116e60c9449c83cb08be023c712867b0c3e028c02b826d04de13a4237813e8cf722ac16888d91b9226442b68b7302fe144c5c68957124621643ad878915f219ec0d883d907b6065409f41338de2267c45582d111b208ec15187ef0ff204cc4e5475b91560b4446c82bf192a0b4c44f82a3171a255c491885914de0a4c0eb81d901a6035409f8dc9132104fe289856d02fe26f429841338de2267c45582bf192a0b4446c823b0eb61e14169889f05462e344ab892310b204cc09f8c5504da09bc4ec475b83aa065c309875a98ab29bc14981d503ae034c4ec46b998aa06d443e86b91c5d315616b86f10d9e315262fc5670b26373c2a64c5598aa317c56e8bcb1062366262fc87b106221f262acd7d15ba2f52613c10d00fa005a609c09318252b8e223834494ab05fc52a4527811215dc21d832518822b8c3a0817b138628e41f98c2707b2149a3cdc71918811d7e1ec875e8ba30c9c2e8879a982f15ac60b4bcf8d523272278c44109e1171e3798dcc8b63171c2d842c188562f3a0f0c2c103c1049e0938dba914f1a244534c3d8d1e324a60bc6891b8d14ce344853297b31a3c62f46ff8d1e378218ec31d0dfd2d1e3478c708d4b049c5a345b18d4a16c25e7c68d1b6d2e7e68c8d688c7b1a3c31e4b838d1e387a00dc01b17050da601983688fcf1a3c3f34b978d521b22595c6bb1a692b36052805c8d7323d46a441e38276022405a41e18d720a6c0f081e310de34842598acc957b2cac05c41b5836a16640da8abd0de233a255ec1b5157a1c6c5cb4ae1887604ec0448c5515c12e6e22e8b14972f06d455886f1132d2af60da871b15792d8e1698d42957b06bc52f8abc966f16d42914abd835e06d41f58e370d2a10a43498567157a2bfe1eb83250a261a2451488ed01021fbc6f48278957b1bc44bc4a2987ae2b843e088ed86821f3459e88ec8f7f04dc6e546cb885a2b821f5c45d18ed0b0e2c68696836b06d455983ea836b1a540da81af1a2a0fac3df888305862c8445688b901d6112436588b48f7f12d41698c171a851b2e192843b0d1204ec0448bd90f961c6405a809910620a1445d81930c790fae0da8e28858706d40d78ad110c106d60da8ae7035d06d65cd81af1a2a03ac0da82c315660fac71b45358d5e3742161c2a314520b0c1dd8823054a12d46a186cb0d9a1ab42fa8d2285870a8c35782c31c390fae3df8abd077628a41f58535096a350c36586cd0d5a3592514ccaf14522ba635586ad07012af635786c70d9212843788bf48f7f0b4c15f82d107760fac29ac6f111390fae16e813b18821d0c3788793179e235a0dacb9b035e345407587bf036a38d41dd82dd07d60a8c152853487d724cc1f589ee911717bc1c045358d76322446486ab0d5a32bc1c043eb85a60b4444688c90276022411d817f060e1e4c57c86930ace1a540d88429173d06d60d78d1501d606d21c2c2dd0d460c942bc8023087603ac0d784eb047605fc40e87690ed61dc457c89c314721eac3c98b7d0a6a0d6418383eb16c6176c0a187bd077d06d63198e35077606d415382a5054638c425a8d430d9a349c3568b36836b38d41dd82dd036a27bc16982d11132234c09d8c4104762af20dac0230c6602a43448579064a0e14445827704ea20c452f8a0f02ee064c0da8c3d0ed6144c6f9488b864a10ec0448c4115d21d042f889c315fe1b321c2c57909d60b4c1688ae9111621144428a5f070a2252574c3250af210ec0448c410e82270c51c8ae115d2297c5cb47bf8f7e38da6c7cd8f119138de37889368f7f2e6c68a80eb0f7e06ba718c2a3104632bc4488e138d9238c436348918d561ab44484caf896217e436647bf8f7e1bc44c747bf804610ec69980a909d6297c70187bf054609dc13a8081141e05dc0c98ae3036a25e43b589c315c11efe21d86f110ae24844bc838511ae30e444e808918821f0c5704385864a1a24011843b047605fc5388bad0f261eb43e587f9060e0d6451685310a6a050c1c283bf010a145c3df4b9b995e06bc5cd8e129c6b1abc15f86c70d9234bc2f08e3389420e025cdc831173538c62f384a11121387636386c91a5e179425088910562348a6e8cdd1057e379a161c4b50585384e0d78ad10de221ea68ac1af1c421bb4657887f118203ac5908cc792760eae34983ab0b22264a1d5c3250af2008c21d84eb10621a4c4cd85bd0d2a22841d58c390682236c1aa823b19672eb43d64caf95a206ba013c02700f1304644d888d1132048c6088023064a0d5404c88ed0f4530461eb889b111a048c6df8414974b04dc6084ae38aee10ec1928b4d195e1daa538c74315f22e9252acae31699185e04780cc8433008c0db40eb835e08641448a55117e03ac49c8a710b420f2c016c02d033e185c70e402d917e2f5c00883cb0b4200b47098367088e0d2a538ca5503df1bc44cf40eb8432295414488bf1c621aec0d783e905f21bc44cf8b8d0f0e22ac4c88dc3054632cc16982bf113e325409d8bd70d9e03ac0cf82f681d7022421d8c6f11b21b3c4cc89bf05ee0c940c98cc70a26255c42c892303de1f043e587c70ff61d544ea8a71153214c430785db03ea03c4075848b0e1b034c4dd41ef864a064c663895710b2248c1f783f30932122c33c83db03de)) (q (ReplayFast.packedGroup 6 0x255c42c892301d602a436782f907962e3445582a3057e0b4464a88d9070a0dcc016842f12f613444cc8611090a12c425086c31a420fcc2d583070f1e1e4441d87510dae03b40788c370c26035401c8c34805b00d407581ef0dda25b4378899f1b86072418b82dd11560afc64a82d111b20dcc1e5838505462e34044813b01c226444ab80a90d9e0be4016897b09a226643088485096212843618d210b560fcc183878f0f221e4c41d875113861d0c36b80f1186e1a9c309803900760052308c5070a1e294c26b805300e629ec32b86c50d5618c21b9c2a3079604ec26183730a0e1e44361830707e708cc11d865b0b4222fa1c2c6cf0d162f2c268899886e7270c3a884eb0112255c49184c30a0e121425884a116b230dc07680f11a42035401d85ab06e50c5e0f7896d1b86264407586cf08521bcc4c3844712f62f2c16e802d83de1bc44cf80eb079607243768b8d11560a8c15f82d105a6325446c889f062e22fc2d0802c862f00d4044813b07ae07bc4ab8859124603ac1a7823b060e1e3c3c8879313861e043a183f3070e1a9c0f18af701362d8418b831d03aa172c308876085bb0b7464a81ef0de60e144c341059332161c1a38c9f1ada024c082827a9373025c20344f189e2266247ac9bd117d0cde0c88336839307bc01a8289039222fa3c3c09318511afe37c898689a30d1c2c38a9683df1bcc0f78e0901d5100e22b8ad685ef115c34a41ef95ce03aa0dac2bd0576221209fc017013e075439c8be5052103ae0da8dc50dda06d40f786ed01d606d449c8035054623d416882d311b2227c09d86f1133e04fc4df85e90f0e22fc11d83070f261d0c620896d095a10fc20189b8827f1bb40758cad036a00d449c86ed11ea0afc64a82d111b20b4c44f813b132204fc4fc88bf0de2267c35182a301d6255c42c892301520be44b68dc308760c9404484d1046e090417b848507de1f043e587850eaa276c1368aea89a30224192843b02761a8c183878f0f221e4c3c289c30e860fcc0f1867905260a4406881d709a10bde36782330d7e1b1453d85e107ca26b434182f7033e148a35fc2d30d9e1aac35686bf1a420f1432d86570b1218c402980570462059c5298c850a1527e60118c54937f06d401a8289117e07243ddc9bd12d904fe37680eb081a06d401a8289117e07244b68d0b195503ae0da8dc5036a1bb40f780eb0f76325416e86ed027e06d449c803512f610d415182d105a6236444f813b0de2267c2f48787117e008c11d83070f261d0c62080bb12da020425689f9137103ae09f86cf036a2f2c01a828901d622fc101896c8f7706d46e281b5070b1eec376413f836a37141c289bd0dda0e140da8991127200d44bd84350d9e2f2c4b686f101d6267c45582d3113e022457086cb0132270c6368999137e144c1a0813e8f770afc0f7c8ab03dd0e160da8dc50dda1b3c0da8bcb070a24e401a88bf132212b43dd8c9505ba2c7445582a300460a245aa82d311b2227c09d8c5a963b06d40f747bb8dda1abc36781b517960e1425682bf0d910e160da88bf132224e442c89230dda00d44b68dc30de206bc4cf88ab1c6a0a8c1688c95070a2362360c2bf1a8a100436441b58d8226f436081b50e36324a0dac6c10d9e297c5588bd5036a1bc43db46c18d82284c3dd8b1d0de625940da868b16c531561528c5a96c720c44c14b1d99261eee52f86c18f762acc6498ab30e521bc436047bb8f761bb401a87f1192a2d8c58e872918a92c765b18caf19d22c7437988b6963b0a240118b1d17421bcc4c08897054e316c46882d116aa28cc3558d6699d3324c657c72916c532764ba8c5b119d2d561688b5496c71b3c64e8b630de6365c0da8964993b1b3c6d281b512592d8e27586cf0de21b043c481b51166259c1448023195e23341528c5b0276224c67c8b6305a63272657c2d1195e28cc600c6ab1801316e11d8c5b10391b0636081b512d5327635586ad0d9a17bc5ff4c938de636c23ddce030dd91ede38d896a849f17742e687b6839b056c4804183830627f20e4c6f1133e069436780eb0d162f2c4cc819f0b12073412781c8839b0694636819f0b122b3470c81cc8ddb1bb471743bf8e4e1eec1df4c898bd615024d8c9b1126226c4219892e98ef15bc2b888ac98e3008c12381b68eb7064c5a346ed8dda1d6c37989888eb71ca43ad43758f9a0dd258bc2bd162d3156379893093b31be445b49cb812a26b24dec097135926c621e843512e51d6e710875b0d161bb4418899a8f1320c452f8bd48eb706d4376896e8d831b3c3788d988d7308cc11d865b0be22362201c67f067a100a33dc5ef17f904ce1688a32806b00d436782f90dda04cc33d896d134a024413c86b91bb22f2c47284ad1bad1ae6367844508aa2f2c472467b826600d436782f915a223944f18adb1b4d04ce01a887110fa1ca46ff40358d9e00d4099887d179637642258dc4826700d434686f10d9e04cc4188d7d15b62f52099c87b15b625e201ac6b9036a00d437689a510fa04cc30fcafd117d04ce0da8999035e1bc44cf88ab05a2236443e86cf05f2069411d88ab05461b0201ac1b510fa152c0da86ed134a1bc44cf81af07d204cc45f8e23006a1e1c4bd89bf1b86264421683410a260c9409f89c3147226c4365413f8ffa1f3c2a686d1139104ce0da83e91b92370c0da81af0de2) (ReplayFast.packedGroup 6 0x11416b802d053610a421c85630e221e0434a897a8f03299c3c089868ac725f44d28a5f13110a6e16b802d0152158c388829b0b730a0c49286e48537158c14d82d705b200b43888a670b721e0437d89868f1315dc0bf81b08b7300b43888a6705f202a43c0898712ae248c42c899f028a292427286e50dc6266402f805309c6187453d86c714960b4c1688485113e23640448043117e2cbc04c81e30e7e1d043a889db04ab05e40ca82548ac701144be89a5008a0b5c52f898919620a0438d8b1a853732543ef829b008a1e2416b85630c6601146588988853701143c482d714ce25f415f8d2f0d8e1b2414d85b91c651f7e16b80450f121f7c4d088f30ac70afc2b14815892203b22b1c29b0dc634bc36485bf0ac51f7e022878905ae205464a8781008a1e2416b87de902b1e244be88eb057e2e5c69786c716ca37d23efc6e30c3a1b9427189a51a420afc69747898d521ad447b4763874e22aa087c6b10d66267c4bd889f021e348229ec6cb0a7a2e0a38bc585167107e64a181f88c27248c42c89571a420e0c50844d58fda167c32d4045805a01144d3802d09aa1be44c544d5805a0be469d82ff96421e244188ab3127a26743498a5f132a10ec2b3883a8553138436c824f8496195a087c4dd0369011616b83e901521be437b82fd06020bfc022810f130a1a4c34a871b0b3a2c74140410f8152043c0d282830d261a5452f80990502159c214845d03262c4449b80230e2e02e20dac3c50966294a087c2830d2a297c214845d151a1c6c027cce1142d011617f830105fa1bdc37c81b5192a0b6c16c82a9103a1ac4359869b0d0e0b5c016892310b2255c6908987133e0e0c02288bf09aa25ec1eb842f008e227c044849b16b229b43e587190eaa007c076810f0e1e03541274047933e1acc3588d21078a1a6c33e80a90966294c26184e10db22b5c25980e1117e0e0c4cf895710b2248c64a868707d202a40c98ac70fbe0cbc4c8804711b217640bf8acd133206846ab809310de01741cf805f01fe013c06788150336184c35e8489142214540ec81f70ef61d8a309c839106e1dec3098bbe808f17cc1258046959b15b46ea817f1a2e1fe23efc4b3078a11a4287886f0442068469686570bd616a226ac9870d661ac4690838312ae216449182db05b20aa434d867d0d0e0b5c016840d09ba1b9c312862113320b8c04c8acd00be0f24396870f113e1f7c044849b09aa2d0421d8939065e26445b186bd0b9228441ec80d508e61d3c0764b63907220cc3aa87f31baa043a5a0c49b01121a1c0f186030e820f643a8882f0d7a093c08740458d760be40d28045050625ec04c83d7085e180c3924b1d88ca2c6e14186930d2a1074373822f0aba068a588c281050602a441881a3160b015c0534af7878a12cc4df8a5295d72d446084a8d8d26159c45e88b5115a20c45598a8d11762bfc45c4ad7814e0a1a542c3d714e610446b4833f150929be119823b0cae17cc46c4a538dce142c312886e808f0b3c02343c990de12cc4e842e389ba19fc1718d2a80872dec0d28d21133e38643f683c9008600a413c8b1b00f1285e5a789bf89c2029a392c73d17ad07a652f8045933e1acc3588d2119c207a414181a509ba2dec56680450dce1fb470c89ef01c2010c39282d50c820832022c28319c21ac43598a5f16f62b346908029133e227c3f683d102b6011403c48ab874a27244a1483d8dca1b8c2708d4a903b00b417c881d134e1be469d86930d2a2acc4c58b210f1220c42b384290892265449e899d10772bfc4bf481d85ae02a437c881d0dca0a0c3c08924903b261c53386e50f3b138414180a9014d1e1e14082830dca1b8c3498695151204a42ae846509ce16741bf862c8f030a0c372875f883a1a52392cd87030e2e0236bc99f0dca1b8c65d84e10dad13463f684d0820b08cc11d810500f11b5e312861d10de017469083af8966074e022883c836b1a1c01682f90df21bdc0da86b50dae262c69d89a7164224f421d83af005a06d40708780836b0bfc17d82fd0df21a1c16b802d05f206d44c58d3b134e2c8449e871b0876230c01181d3075f228c044849b18821d044e18b5907de25fc19283ae83a71c6c46182bd0536074c5a088dd01261e1c13d899502ee176440e81f70eee1daa0dac2d7036a1d7c15d86e50dc61c9411582a08ebf0a74372872588fe285a0dac2d701c21c940f581b48e4b0af43af432b8dea267a0fcc91910a228420dac1b513dd021621783d70d0e20e441987190ef61f140fc81f702fe05e4042849707120fb2042c42f007a1c943ce8707010a026c516832b016d1e0635a8b1111451d8635a875f8dc608ac14d46f38b7e216a378c6e5098629ca376ca6712f50ebe1d789948daf1ad4582469f92f61c6c45a467b91ba23640de88a48c271a7c244875e8c2309b40eb8a6e89a300cc03c43f385ba0c742988bb30a550e1601581d086e71ab42508bfa862f1aac1c042dd8912308a0f7c67b0d9906be11d88be805b00b40d741c9812e36220d7c1ef1b89041601988be806b091c1218e0e805b03ac376802d08a212b404b8c80805b03ac0f786f1133e00b42c986ed0bd20cda016c1ef12da1bc44cf86ed01d600d405486cf05f200b444f82d3115606bc3458105179500b60f78dc503de25b401a80890276038437682dd062e07246e186f1133e))) (q (q (ReplayFast.packedGroup 6 0x1e4c3a18af9189e008c49d82a919610eae141828505e6068a197c57110490aa62ce8692844f08ec01c84eb14be158c34a8693085e11742b3893b00460eac5388bad13421e4c3d687cb0fae200c18382270afe264c14ec5d314a9089e217899b14760d040e9cb1f052a18e450f4085808e0212087c5d31895011e00c804703a6043c37c8896821f074c52f869508ba043c3498567112a10bc4188ab315d5074e11381c50d262acc2c286950ace167421486f91302260c498802303a63082113ca5f0d2a1a4c214845d0ace089c14e8a010dee30e449b88d7131e008c11d8b49064a05fc5d687f90a5d0a760d280a914390a5609783d70d1e0d045c1841506ae130c05583b316b212142854227834a02a4109c8311439074e11d8dd5175a1fe20e2c6f917a1043e37b889c81af0bc414040478032011c206842f0df2035c5e88047081a10bc06b869508ba043c0cdc6f71179043e34985671562166437b80fd881a263c49b899715be2bfa06bc6330e3602c6349859d1519011e37c8047116e1c6c5e8404794be1a7c37b89788033011c00c89a4810b23045e989ac8037071403c40199aea227c15e8c95059e2364392810f085e103411d80390d421be44c388591246255c34383e901fa0bcc4a0886f00be013c1e884c309b21b7436f819b070216ac0f089910bb205fc0e9813704260d3c00c86bd0912125c3848a110e9a07540fb87750f0a0a4414a826f01ad006621785d902fe074c09b83d7047620cc41780850fe6075c0ea8dd5174a006c3b380190161084e1f480a908d224e42878023090a223a0e9c23b0d421a1c01c83070f2220bc35e849703a5078628f8cf4833700e435086f9130e0f4402f8633081a08ec44f88591246255c343802d07d202a41c184b3101211a40da89910bb205fc0e9813703c21af4244819b03aa07dc3ba878505220a54137826d0e09066e09b85d904761a843df870f14221c8c40b851503b2302c3ba87790efa1fcc6ea819a83c305fc2ec88591246255c41c80850ef6075463581fc83a708ec350868700720c1c3c88777105e368435e41b58bd6164c32940fd913e1be44c38cbb01fa1b9c0da8d5c81fb1be44c3810f081a1e72058c7cf0ed602c42084047934a0fa4054889f0df21bdc4c3899f021e10340f0804705ea0bcc4a0886f009e0f4436e84d90dbe0ebc690889f19ea16d432b873d00d603f2023c0a907d210340f0899f1826069401c802d19761b5c33e86b11a4212cc0da83c50db2138453782a911b2089c183878f0f9a011c43781d2808f267c65d86b11a4206d4261842f081a084c023809d14e62a140d08d68844f304c1e28a6f036a138426184b3197602a41f4840d03c204bc0a1850f08d20cbc4c8822703a7074c02e422787d202a420684691246255c1098227053a2662154c3c50be60aa214ec42f081a375456687ef032606543e68b611509089e0d08cbc821f1bdc4cf86f9130e227c4bd84dd021e0bcc0278940821f043c53341e19826069435a87e105e2078414e8cbf09020a1c1138d4d0a42216a027c86f13a20f242518d210d62013a0f0c09303c10bee2d089b4851b2fc42348508821f1bdc08740d98736142a057c439130d013e370861d070212cc5fc40458d7e269201cc2fb01b200b402782d70a0200e414488c315622c2c140899d127a064c0578599132900e61468a53005a140406c842f008a013c4d482d713de1b0c01c849113160a0c34a86930502026422e85670326078c49e874515c22c344ca859916ce230c63889a2851f1d0c0f1428d805a011402789a90e221b1c36284850073294c044813b005a140406c842f009e249c02289a912be217416b82bf05a223e446e82d905060a0404c819303c61d04561875113860a9c0788b59051e0a3401c86610d12276c4ca87570b3205e44614a53809e00b4451802d009e011458989a890270b4c3634501809e00b44d342fd87aa1402153c13b011203b206cc2fd005a013c02289a90e220b5c4bf89a70d2a1a4c141841b05021a0c2ad80d90a6e2cda06cc04f005a25fc02289a90e220fa416b8a5301b223e415389a70d2a113449e869305b2262c21c814512be1b1c36282d3090a228c04480610f962bb437d8d0e854f0a8c15282a710250186044871900c202ea529c04f005a25fc455ca5f134d0186044813b0e321d540f180ed01e2018461340d999ae0afc45580d91a5e1b1c5b68d1e924b1b944928a64937f12c42fc8a4a8fbf10e44bd8a67130d013e17e804e8f031e044c389bf0dc90a6e4d281bd1181013e14d87df009d285e34986950b4611924f6c47d0d0523de37186c916f223ae69788eb0d8d23ce16986e3178634bc36384a911d716cc1c048ab857e37ea41dc8190c7d20de69786c70b66348240ec1450112078c70088148fbf00b4388840d05ae02a42dc47878d0611f41f3420f85a6083a180c13b01121b9426189ed1739013e022829b081a0b5c4d287870d661ac460187df1962011416b840d0fbe268414081930506026421780a913121a54349845d0ace16f449d88a11872236c121804f1182008c0db877115860c0405c404f809e0a0a3efc0a905060fa434986950b7a16744508af708c91e1e0548045134a0b5c3c38cb105020a0c4c486e30d262a242ae8a1703451e1e02282d707d202a438d869311821e1c2ce8cc68537) (ReplayFast.packedGroup 6 0xa4410a8726809f00e400c813b134a126c0448687133e01044bd8b590f961e5c1838233085e0f5c02786210dc60bc44a08c9507a21a8432b85c314d9013e00c813b134a126c0448687133e01044bd8b590f961d54078842f0e3202ec01c8797060e019415383d70c06026c3e0892312ae21646b48999009e029464a86a101aa29b40f9838d13ae2abc60640a58d6e0bc46bd404f9332267c0208d69003204ec4d2849b01121a1c4bd8b590f961d54078842f0e3202ec01c8797060e019415383d70c06026c3e0892312ae21641c1804f192a1a8406a8a6d155e07cc398826d13ad013e4cf8041003226944bd83d7085e180c04c8a648083006407082f901521374615810f0cda199c33480410cfe1ad435980d91a4210a421d83c50a1a141c211842112720e741cd80a5068e35540b3836100be014c0398b710c0a0772020c10f0cd2199c33684dd185600645338a9b1ab2139402082f305e2181402f83d1085210ec2868507127225140368069009e077664a8999134a126c3438089027600e41bb839b072e2c8c1b28567067e0774183878f0f221e143fd8751105e0a441498551186e1af42d780d50436184a0eec0e105f20c0a087c4dd1856269400c80e105f202a4113867f0d6a1acc64a8d21078a0364214843b0a1a141c211842112720e6c05283471aaa059c4cc836100be01cc5b88605021d036626e8c2b0d6634841e286b5192a103400c89a509361a1c491895710b2022409d8039051e188406c86e7117e2504537805f03b90a3e26e8c2b0d66348435a8c95081a00644d2849b0d0e248c4ab8859011204ec070803905f20a744a086db00be097416a828f03bb0c1c3c881dd13862b4a147c019053a1b6c179899909ba30ac3598d21078a1ad434d867f093608cc1478b71052a1d2c49c429d8d6a3254359869b09ba30ac206849b0d0e248c4ab8859011204ec01c82e30dce026405286250c06078c02e867907b21cfc3a0805f03ba1e143a8882f060e0a4461b86bd042a16bc309422789ba30ac4d2801914ce2a6c6ac84e505e218144cc805f07a232540208429087614342838939128a01b4087804f9a4230641138641009e3162113c65b0b26148a087c6a109361a1c044813b00720ddc1cb8b2306ca16842c9833f117e264462f88030ffa1e5c3aa882f060e30dc15386bd047203542e48612808313941e88a6705e20bcc6ac84dd1856269400c82271a420f9402086790c06026408784268083269464a86a100be103424d86871246255c42c813b0072077418380410b861af441688390f0a018410a8290808308cc4d280e105f20a3c16a804105f50776350849b0d0e022409d879103ba1d4441780f1071a1af2147c49b011204ec119829d0cb600dc10080f101320a3c3a9435f87ca13744ee422794ce0bc464a84e500be103400c89a509361a1c491895710b2022409d80390706089c33c826d07e21f2c3cb875500c20c1c11b89d6844f0e0c4d28a6705e23254272805f05e61374615840d0032248c4ab88590276038401c82f9044e0e6c1ce81dd060e08cc181c29d05aa0bee0c68d048403109c1af834483bb1a8424d8687011200e43c787910f261e143a88743052230dc0f189c307e22c9c1ec820103b90a7611989eb11b208ec1fb88be844f269453382f1192a1a8427283d11ab2266417984dd1856103424d808901c200e417c874b13a224e44a28069052a0e84113831f05aa0fbc0c687c116d6083214ac5c30bd62644192856b183d089e4ab8089027600e41d089eb063e23641f787cb0f2e018411b830683e3178440241b78bde0c0a087cae3084503ee18381f1188103661e286210b1234b43738653128a0362027c539166d006e2e185d91c0e201a00cc019051200b4054801b05361c4402781bd0d2a220c1078bc311e60b4c25e84a905ea1b1c1c088eb0b6a1b84341841909cd013e589889e8037006414480a90036013c0de89d8809f1afc00dc019051202a400d81bd0d2a297c214845d0dee2a3200dc01905120fa405488bf113e304c6ba889f19c221bc027810f0e7a12cc25180fb04f23484023861d07a2098c00d89b4809f13740278d86821f0a3426c84e100ba1fb41e8880908d20bec2d084d10c3a201c1cf8d20810b0bc44924019810a043c01c88971742227c00c81b703a71bec44e41b78e361a4c4418ab305522264446802318b61e345e7412397ea29dc2f0898e821f006404282d3005a1c445e186c71a5e23dc25482f5070223ac2f085b50dc21a0c27384190d2a261c055c6fb133d021601680190e2200e4107889f010a2274055824314be1a543498895085211742b3888d021e220c011829d175a29c444c87ad0f961f5c401879314020c1c44d8b510246074a087c69508ba223421488950b322ac444c889b16a2048c08740ab8f1a22146988e12810b00b41078845007218cc38d8b21110622340118a5f10622acc44a889b16a2226471a89ef0d120eec3c68c550476050c011842f0ae60d0404283a316661d8a042c3410ae6008c21d84eb005a04dc11389c3010a065c0db87690ee21f343d58294810b1a3c1a083d70876021438787a30fc61f345c1841509a602ac5ef42278ae61dac3d281b7032e02161aa835706420efa023cd2112821ac441e40198072006402388a11872236c042823b044e26240a28439060e)) (q (ReplayFast.packedGroup 6 0xfa44cf803f1492188464b82f305e225043708c9500be130c020823304960c1c46c878f0f221e4c3c2875113861d0c40a8c370cbe0fbc0f1807d063e04fc650806c80831884248896112722bcc4c88a2f0e8e1f1445f87e90b12320c279403f933e00b400c8025008a1c444c384911246255c42c80af011204ec01c83e9007e25ec02083070f1e1e443c987850ea2270c3a1881501e22d6432f83ef03c601f41c486651b8602642f482830d8e0bc41688c9511b203545838290808300fc1a5897b004a0fa405484671332267c00c8045130e1244044804100c2170c2f885e914f623646e1899116f208ec5ac8941117e1f1c1b489d5153224e2030c99f133200fc4bd8041005a006401280450e22261c17c80e1015205ac05786c700c230ac37286e105e225043028c9501b23484168847711b21a0c11d88bf13c2148a030c475191e139a027c1290505010600c8025008a261c2488957015e022409d802d07d2292c5b385c30be2370c4c888d916b208ec11b82410f961f1c38c89d503c602ec54c809d0cc500fe4cf802d003200940228711130e1244491895710b202bc044813b00721034272805f00820c1c3c787910f261e143a889c30e862054078865f07de078c067810d00fa0e2404f87390e4600fc09f8c9505e2335a020c02d0032038401280450e22267c02084e5081a26644c3849112ae0be4054816b015e022409d83e90466013c3708605014a17c42f486430c8223646e189910d7208dc28988bf00c21f2c40183ef173228bc18f866b127200cc0828367067e002c0e58556814b00b400c8025008a1c4437282f1192a1b843028c2b0466038402084e500be26644c384911246255c42c82f9015205ac057808902760fa436380d91a4211bc1f280db0132078c40e8c190e822b0c06885110ea2270c078865f07de0e2416880a481b7108c213820108da0d7432d40d98466017c248892312ae2164044813b07060e4c1ce8079003a02ec3a08ac30ea2270c40a80f1186e197c06a80d305a22abc052c8d9046e07cc0f6877f1421013e119802d003200940228711133e139417c80e101520fa42718a7b097e1b1c1bc8b710dbe0b4402181af11b101063648a4b14f60f9427184830dca0a6406d4025805a01040528711021e0094214843b085e1f7c49c897b12820d1c1e684dd151e141c37084b11ae50096087802d003201040528711011204ec070803907d2076c01284b1094234841f38daa804b00e400c813b008202940168711021e18cc3648a4b004a1b84313804f006a0c1c3c9874303c602641688c6d0bfa22fc28e8c41127216045c9404f808202946af81dc804b006402080a5149600b4388803901c204ec044810f03b625ec2a5892312ae0fa426184d909c2279c0278dc31322017c0ee8d210b5614842f380d911b2122c24c82430f320c1c3cf871f0f1e1e443c987cd138628e43a186cb01760c6401283c1139107764c883e91b86006402080a51496170c01687110072038409d8089021e076c4bd895710b20e0c4df88d904860c1c3c88793138628e43a18b5903c6122c04c809b063a31b41d888be83b7137437086271aa61374370862714ce250417882f503b6277c69041db9496170c26e8d5f137e0f1c4c888d90a0e090c223830712721e442ba83251a79043e491895710b200b400c8041014a1c443198089027600e44cc810f085210ec21787df127225ec17982f112820f3426e8c9500be1b8428386050c5a16cc24285ab0d8e00d418387910f2a1d4461b82a701e2034c06a82d111b200ec50889bb036f07540cc8758821f248c4ab8859003201040528089027600e4087897b036e0bc44a08c9500be077424284b1094234842d58035060e1e3c3c887850ea2270c61b82a701e22d6432f83ef01a60354332838913760a440ed8a1083bb06dc179810f1ad225ec4cc802d0082029438886331496170c0ee81e117461b820f0c5c31282017c1eb892312ae2164016871109d60064044813b00720fa426184d9173a279c690809d1b8626442d585e70b6a15a431b88d901b2090c2458499060e28443cc87950c1a1ef43ec83bc83bb06dc4a0805f05e6043c4bd83d71ad226644918859005a006402080a50e2218cc044813b00720fa41bc8d5f137e18b46e1899111b21b8431b824309860c1c5ce87910f26026c51c8743065e332405d817d1bf106de087897b07ae35a40168019008202943888300821f00b400c8041014a1c443198089027600e41f484dd14ce1b84179862d06fe16cc2dd88370d8a121401a82d1060e03643c88dc30322270c56c40d991b2090c18382fd0d05029637b89a4809f01744a0862b0dc5011e4a0883c8083006404480e1005a267c0208711008e13645a18064808f0064070802d0e22013c4bd81b7011204ec01c83e914f6207c02386c50c3a0f44242865704660c1c3c889c303c201b66e18b5880cb013c1a5899912f60fa405484a106e6136465d8a4b051a370c4c886e105ea25042e185f10c82190c03688d90a0e11a41b3831f145a36a43e38da313aa385445f404f836e029426e8a6718560bd440f84a106bd01064cf892312ae216400c8089027600e44d28687093601044bd83d7085e2d6430187c10f9602743c287970e321d5418380bb01e20194027869b0d6a29b464a81f3071a275c01f826d0e42) (ReplayFast.packedGroup 6 0x34e42c58ba880db0054021800700c30fa4054803f807e1a52021c019002a001c021883115622f3402381c50d2616f403086fb126d010e0368015000e0fa40218071075632c434a841d19ed01c600c801500da0714003802d01c20fa434a86930b3216f43888cf709c610646328b370a461b141bc84be8087001c03680150032010c7058046808700544c1800700da00b400c813b00720fa463d81c513121c4467b859909c6010a036c015000e29740e7871b003204ec01c86950d260eac2c88099083a106c0f18c2b0e821d0c4e18a390f260c1c03686f90b7a148c632406d839e022449888b7130208ec1928b7d11a20fbc0bb849b149a2622030c6fb011204ec01c88bd0e921d1c3a1898f0f2614742bf83070bee08ec46b4047926222dc0198984808724c44c08985008e090c021404791a20b443638d2f1b2100fe1548464802b001c00a803588521a52012c0890d0e32da00ac007005a0064044813b00721a543498a5f08ba005455888310afe00d40128711007e011c4568933048e0c1c55f87930326157457c8d771a7e1e2426c8a4b119217e46c740478032001c34a845d002a2ac441886930afe297c01a803f005a009438880a90b722504044813b007200cc45c8ae10d9602643e582850f2e1c642ae8307017635dc69f8233048600746798a4b0d9208244524033827600e4019403f811224dc4c788bd18821f0c3654025811216f4012868709361bdc5ac89370f361f2a00ac02d000e1a4c2b3869508ba297c00c80a9007e011c03085bd0e2216e404282f51282325402f801500cb029c1d5401587ae022409d80390b3231bc032806d140624d449488c915de24cc1218307157e1e3c3c8879303261fec4e18743198a0e1c35381e30c0e183404e801480db022409d803905f201b431b86cb19a22732036c3d7011204ec01c82f910a624746678a79131a252c1838abf06821e3c3c881930f9a1fec4e185531696198428d851901360e1c7134065811224dc4cb898f15c22fdc31e406187ae001c349856700321bdc30180990756166407e4047807e001c34a845d14be1a4c0168019011204ec01c80a912f224bc4bb86f70b7a1c442dc8047075622d413e8247157d011e17c859918de25d44678cd30087174c18389e9153100fe003869508ba297c349802d003202a438d803f07ae0eac04c86030b7a01063888cff0b7100fe00385910032022409d80390d3e24bc4ba8c4100460c943a08c9d13860fbc242849b16aa16f201ac851128624644bc892f116a25d434485268067091c07d4025917a1bdc46040078032022401683e90152009414488bf10b2255c4918ce1000e10a421d842f015e24e44bd84dd1b0e0eb402883cd0066266470c850d0a0e330413c807300d212144cf8b4f038e0744178818b0022064c13e8567192a370c4c883651b16144c19f86e10c0a18b42df8ba30aa216ac10688030ffa19ec3aa89c31472174c15385d11992034c06a8c42800f009414488bf000e261c01a819f161207044a080ab0c4216243f680710cb100d600c8025000e261c144802d05f200d438880ab117e266404483e9015200fc2e185e90bc229ec4c8851300822504021846712f60d2c1b489390ad61c72021c523183101063728b3713d900fe45f8999130e03841f480a90d8a010417a89410fda00fc370860513c2264428980471272010c2b58a2f12f635a43e0834118b9011e1e78aca808722fc2368345084a386413e80291c0901063198ce116f20a0c37286e30252187402e804309cd00d60128007130e0a24054801b8df20a6a003c025051222fc01682f90152006c01a819f1aea0a6c3888a0f117e067c0208d53149631bc584894118da338426e8d771c32001c13585fd0ab20f1c341841b0a0d010631385211b5635c4370841f069900d6012801b051222fc670802d07d202a46ba829b0e2200d45d186e109ba13644f38b3719e900d601280a9051222fc2758019003635d414d802d0e2201044a0805f05e23254637867b133e00d44cc892312ae216404483e90d8a121425884a11a4216ac03083ef008e0c7c6e188b10312151a030c089027600e43e587c70eaa0a9c0788c3701a6035401d8a11137618340db4047894212c4690848516b20fc44bd83d509ba1a0c2dd8d7680831e04141401b804a0a2445f801b0c422c242c48d788037009414488bf00320224070802d1332006c388804700ca0f441318a7b1a52207a00dc633004a248c4ab8859051222fc00c8089027600e417c80a905361a1c24d801b0b8601041788941192a017c35086bd14da20b441c88330cf20f641ed87850eaa1f1414880f1186e077c1f740418d0e0a0c04c804107ae1a3c5ac8a6d0f821a6c3e686f0808301044bd401b803202a401282890536126c343892312ae216445f808901c200e417c830500c20bd417889410fda325402f83d1100e1a8432b85670b42165430289391322144c19283ef183e1f2c3e387c90036175c2e4875513aa0a9c61b853101a60354508818102e2066410f40618502018413181bb04ae011c13a86b505a901863198ce119760a04141895d03260264302861d1a420f1432d85670b42165449c899117b2288c020c6ed0d6a07a201fc6df08ea2dc425f4025804a261c37d802d003200940228711130e1244491895710b202bc044813b0072))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222421c813d020a242434a86930e3609d401f85670b0a167445482a30576242c47e88df18ea144c19286a10ea62ec460f881502f6175c2e480d50e1904162c88b6e81ff03fc4f1890281ff03fc0b58105122105ae56880ff0d261644680890c81ff03fc0a9c4630d2903fe484808f15a223f448380ff122205ac48581530b9e05b6418890c82d705ac56d890482d7123c21b83d715f6305a07fc695089e24141eb88fd120e10dc1be827704f2222416881770922305c07f890a82a705ac568815282d71a1c3428903040a24220a9c9071a021a4c34a89e3121a1674214844f12062acc2c288fd120a123c484890b15320c941eb84ce827f0f3c32c410f859209d2082c1050b2e2962082cad1120e04fc3198adb120a10ac08783e911fa054c50085990209054e1a488e5168a2f5209fcab31219043e568837d120e1244444410599ee22a448683b7121615bc1a784c309d61a54349844f0b4e2414413853507ae2e0c1a08af5192a1f5c3e787d30f9a0c843b987a90f721f9458f83b909e6043c0d681a90209043e48284c30d52212c47f88fb0aaa154c30286070cc2146c37187b50256139c237847513762f0c0438888820b270c1a083d7109623fc47d837d111204d408281b1032606540cb828506720264381808701a60436137872a820b05dc0d382790aa6020433083f081ff231c4188ab11402243448480a50d120c942678ab881fb00b44b88007110103ee1bb837f0bf903e635786c881ef04f424a80f185561a142ec86a10d7a20e43aa877b047a276c0ea823503ed036e1bb837f0c01033e52186ca816315e459f40a59212231c0bf88a8808b025406780f1081609dc169829f014a115c5968044814b02540678277057a03c4205840907c609e4002800b01b60f841a480b10149036e0a980db018902961f0846b01ee029405381cd01fd03de0a58a51197e03fa058c09504f2033c0788409032209dc00583e307c2102c15e872908b602c407f8cbf14a2037a078c09518a5036e56280fe819f033c1fc84af09760a7c34a8044819f12e425384af09760a7c04a83810d62033c02289ad04f2004c203844308b602aa06cc11b014d0116022890e816302c41f186811396025414f8b1704ee09e450782d3059e03e407b801301b205b408d890081b3014c03a81a303ca1c5c29483a1100a0e02067c6b10e2902c604a827704f203e45f940af8ede14ba052c3e301bd027e0c4859503a101c650081a300e2015c1178c8c80e32804681406d8752349430a406188e2104a01cc0070072018403688b305a21aa469886c70d92179c2528bdc80db027c030c0a5118201840368070814b01840c1803880c3001c4b788b300c201c204fcc6f007101c645f8039000e060c4b640439a22356a01cc085007201c404f80a511821aa40548729116e02ac41880428157340c50740a5813e00e40368084813f26f401c4071810a284c01cc007007202144598ab100e22ef44b18969112604ec46682b1015216644b38513013e1aa450b86950d261edc1f584290ace090c49683410b720b5c183878f0f9a1fec3f3854d032618141428d770132130c20b409f800e0214459896f0dee1eda038c007010a22cc00380710f6d021600388f512d901f619e8c8880e3001c52f86fb12c900ce6b086cf0bd200cc1a183fe80cb337c6ad404192ca110c4b94039800e010435480388083010403288c1000e22cc036c72913b101964e58041000e25bc030c71b000e011e37b896a808322fc00389cb12d900e65e184bb14d622ca019c6a917f5006e2618c2a80330bc43b04007800e0a8c4f74007805a001c00c82891186269c38d8b0b134624f400d8a6b11462ac4044899d0b32265431b86fb12fe297c4c5401b805a001c4d48007005a00644d3828911861c6c01c4019805a001c00d898b00322b9200dc007005a00644d189a70036230c02089a9041e228c0198ae71279006e003802d003625fc00c89a3134e01044d4820f0b320fac55888a3132a24f45f5899c8083001c00c803985f234ea00dc007005a22aa00cc007005a269c00d801900c1006e0168007134e006c461802d000e00644c5814500722974559893d132a008c3a38c5b114630e446e401b805a001c4d380190b8e262a00cc007005a0bfa00ac47d09d1001e01c802d07d202a400c8089000e005414481bd003622d42178047117a0104036829b00ca1c442dc894100be06f445a8b9b0d2622b42b3873b0d961f043e3878513aa1fc464a80710cf6174c55c871d02e619dc33782930522034406981d5101901c61688a4d0d8e05dc6f8406d800e02a400a81bd0512006c45a842f008e066a020c007015200540de82890032006c45a842f008e22f402086fb116d0106054802d037a0eac04c828911762e7c45a842f0d2a1174456834116961f3c4e1802500820a6a023c6330161006e0038015015206f41448019011204ec0168a5f116e006c021c6fb1179006e0de8a5f116e124452e88310d262acc45688bb0ace22e4344851315da0c9463a87c70ea6275407885310a5605dc0fa82750cf60b4400d4015802a010c00383e90152011c032c69517761a4a023c047000e01b40218015005a0fa40548cb10e2216e450b82f500c9011e00380190276022400a8043198601b40e2802d07d202a44c487110b72285c34982f3008e) (ReplayFast.packedGroup 6 0xddc50980aa86bf26044c3848b120e00b44c58989130a12f4468824306be278c43a8039116e05fc144837517420ebc15f83bb0d2a10a422b893113f22c944e243af930e122c483802d06be26244c5808d172e1b1c6b384a50b66284c673437585a6281a01cc1a500710d7e4c08985097a23442e989870916241c016898b13122594003887515b61a544b9842908c60f5c49884c5116e0c6453e835f075e130c1ba87ee898b261c2458907000e21d4016869508c624c4192898915b625cc1eb84290d12261425e88d10486174c046817f0902033c3fc87f701021dec3e48d4507da0eec24282a5178607f40748896890305fc55c414d8902053446544bd970a262225ccd671495129e22280a289330854370448b95e22622244c475070112064a6830d05ce367a238c949062509fe050827e88db05dc13a446b86821a3c5a58ceb153111a614182810132064c05c873f08cf1f343fd8c2c80e70c3c110811b00e6017207cc2bf01f1116e31282ed0dcd10de32f86bc844b19cc33c8a6c83c3152c0f041cd8a9608920b5c54b039903c60b580f0884f152c5c844259bda03c2210c54b1439107e5a980f0882f152c5d140ab8a9602aa1d5c54b075507c60f880f0881b2a440784407962a03c21ffc54b166d0b0e16180f087d72a7c07843e59b6a03c21ecc54b14f10f266c180f0878f152c41343bd8a9635a21d8cb0901e10ebe2a58cfa875b152c6c2439d8a96296a1c9c54b16a10e362a58bd48713295c07843879aa203c21bbc83101e10dce6a780f086d3152c69b4361994603c21afc54b19ed0d362a585fa8697258407843478fba03c21a2c62f01e10d0e64f80f086332ac40784305992e03c2181c95101e10c062a5882885ff150c07842fd903603c217dcb5f01e106860d080f085c70d1c07842a78c4603c214ec55d01e10a6e31580f08533189c07842958c3603c20cfc19f01e10a3e2a585a6851b15fc078426b8b1203c2131c58d01e1095e2a585a88483162c07842378b0203c211ac58701e1089e2a5862c843f1594078421b8ac203c210cc55f01e1085631080f08427156c078420f8a96148a106c52101e1082628e80f0840b152c1a542018a9618c20fac54b0b4907ce2a5834483db15f407841e98b0a03c20f3ca0101e1078e2ef865283c308c431841df859634420eec30f062a099417041db83b207da0e8c05300ae05a2067c0cf1571073e50d8a2e839b1a5434984630b4d072e04b8272837b061c55541bb862a0c3c174805481ef05fc07b40f181e226620dbc19113f903c64f780f1130606dc3948968836f03c44c18ad10d2a21e40db800711360b1c48541b781e2260c151842908c2112443c8977000e02241eb890b05720b2416288f113362354350849b036e29b42ea899681e30a8c078896903760ae416382c9058a23c444d899b037a23520e0c43719c506f63508695092210a40db86f5132d06de5598693131a159c2ce8ce3126903c607882c9121600b44ce86a913c6284c0db81a5015503c64cd80f10dea1c6c4cb40f193360a8c45d81bd12160ae416382c511e2226c46a80f113c621e2078c6f5027a1254350894f123e21544cb8c9115661a4c5098935131a159c4bb86850bb205fc0d686bd0cea145c28a882d106603c43f980830a5e18d426280d508e506ee48581bb037b1be44cd41bb92161a4c0dd85910df6265a0ddc90b000e21e4016899d0d2a113c4bb83d706fa226c2488463126a0b4446a86930ace10a415f83e9131a0c9434483ed0f8e275437d81e7117605fc29885110d12038424882d507da1aa463287c707ce11dc4ea86c50b8614ba0dbc8bb10f200e60de8038835f28e44178aba835315d40d1c00f121d06660bc89ba81871a140d48dd480cb05bc03286ab0ed902fe0cc81a313c602fc5598966817f02fc4b8883112d206bc34a8ad112ca030c375896e81870b2418a80c304ed06be12d88cd116602fc4b88bc7125a144c0d782a3059225bc34e8685035a1bac242896508c233943288a8a835f09941288a25029a253205fc6930d2a0bac14180bf1b3906b605881a98bb234320d1c9e312d5066e3f3891516fd06664f187b683171ac466d86e283071ac431441818bb607f41c4852e82f70f5459e828482e31bbc007416d86822ed20b5c6211675003e486871b02e21a540b6890b115224343498591121205ec5098449120e23f448183250d1203fc43385130ae6003c13c827702ee05ac29889110fee2f9c3e48a2e82f723f448686930b222424214816d121622a4482882706822e4404c817b08a6386c481417b82da23f4349890b120a2e44413890d0b222424483817b1bbe0a040d184c3098e08bc373891282f703fc50641738992034420b87d10e6905c6154890c82d7240c24780ff10ce23f421b8513064a1a242bc800f0a62305c3fb86710f9228bc444827718720a8c67188c6806716440198a08820b15cc10c40939bfa1f9a007c90d0e36003c4838a5f01fe084c486403f854609d2007c011001e02042758105122205ac04b80931112240c07f8525121a1a4c13a803f0e361a54418856705a2242c0528513176105ae486890914d216442a44105820a025c4814105810224340828693118e123c2cf85910b3a22a448480a511fa17644ff4105891e0fa42758011001e0204486884b11fe23ec07f809310ce)) (q (ReplayFast.packedGroup 6 0x23fc003850f127d146e37d8515884e1a52287c95706ee1a544a986fb084d03ae4ab80eb12be1aa4283892906e20dbc1b6804d009601246988b97090a0c6436388af0b86143c49f837712a615ec01a851503ce306a28ac689064a0e941d188a70cea238a287c48506e20dbc1b6804d009601241d383a5142a114c25284bb10da0e0442387a70bc2254a075c0eb0a0e24a44ab86950d260ddc2b389530dde10a41d383a50746109c224893f12860f5c192868d16691436164850b929a05440b288cb12920c32075c37106de0db4026804b0092306c0c8810f11fe141c075450989622dd2283c9570a0b0904349450389420e02280c4530d9113fe27284e1023e0594153c05d11960a9c32c44fd88be058c27043f38d0a0fca234c68f08d113ee34788ec82e71a3c5144135826a05ca0d6c685035913e614489f8835f1a140d744f785ca1d82275c11d191500e60548038836b0f0c0da416989d605a225fc4eb097d1196275846489cf13ac27340338a1a00ca27ac50b006513ce284803289cb141c01944e18a1e00ca0b0c161006505960b280328297052c019414f829e00ca0a8c1510065135e26b80328947128c01944a1894200ca24fc49f0065058e0b1803289bf13f4019443f887e00ca225c44b0065111e223803288bf117c01944dd89f600ca26dc50300651366282803287a30f4401944d389fe00ca1e6c3cd00650f2e1e5803289a313e401944cf89ee00ca262c4df006512f62708032896b136c01944b389b200ca258c4dd00650f161e28032895712ac01944af896600ca256c4b10065122e257803282af055c019415b82b600ca230c4b50065117627a803288ab11540194453895a00ca228c461006511262248032884f114c019415d82ba00ca20dc4510065100e22e803287eb0a7414043a987ae221a1c3c42908c20d2c019894b15660dd637a895286bf118437c803286970ea41d283a30a2615ac19288e6868b0e9c1d283a3004615cc1ab87a30f9a1fec207867506370e941d4854c858708641a285b3071108ae1e183868407250437341ff886a2c7a05ecd9f033a02f451e417d84a60b1418641758a26176415686a1093607fc6718a6d0d7a08943fe88390636075c0be817483ff20bc4e182b7093610da019c033130d0746465834a838b15bc1a08cdc8337064c56640bb8ed628e46ea4093842a1b8a038c2090d05010634383250af214bc3fb87f30f9220cc63983f48067010443a8d49008221d4426807100661ba4049804110ea262c0c8898100e210944988575054600cc0c688d1038a278c16386950316259444b84290155024e0c880710c66010443a818702d501c60c88981006601c42ec8be880e3010443a8adb12e626141bb8bc712620d042b58a7d0a2600cc34281770a5a1fbc3e6871b084e278c34a809912ca10a45a54041817626040f389ef017626040208ab31309010602089650066001c48382c7112e126c15c83bb0d420b1446882a300e2069434380a90c66175435e88330f8a00944b986950dd2262c1758093075502ee0208965000e241c03880bb0066074434e89ef033600ca0e8c0bb00e201044b28007120e00cc4c5818b13de066e15182c7058a225c468849b018504ce13a82e50fb61ad4099418b8d361a8464a82b904ea0b943ed8133861a1b8c0ff822a817701044b28007120e00cc05d869b0d3a1a844c58c9506c20ae417287b1061a271c18740bb808225940038907006604cc2e780bb112e0b1c5c7413386ee261205dc04112ca0224019849b0d2a1a4c214824112620c941f787c713aa159c24d8c1f054611b42974071916e01c4019871b165501c645b804112ca001c48380a90d2a1a4c38d85a300e21192055c49b19c5024e20e841b0dce062c0e6822706260c3416381d080e30bac141841d16ed010601986bb07d201c44c0868502661a5422b80411262024c45b80ab07ee241c16288d10bb2025c13c871b02ee066c6048cb481270fa434a80410266115c498834100e226042b5844314fa10a405480330d76008c64c8203120e00b4144898b008a2e8423482f105aa063413c8081141e02ec0c98092840732640198685058a23442ec817f172a066a0e2cd01006504ce0e28697048224c40f485670586025c13c8daf07c225cc4d88132838b1a4c221845712620fa402084290ace07a41318133916e01c44c0809704ee0a8c13c8177004600cc4c285cf0d0a246c4a3818d11a208fc0e2890705720b1c1dd889702661dac3b88777147206bc561823d03ee07f45f080e901ce07545b080b28267008c0548c6280e3079c1018070815702a40168039131501c61f486950082115c4988341088629f42148033116e008c2b98071120e00b4144898b008a225c5d082b508d20b5c0558ab31a7102ae1448a71159101c655980ab05d601c414040ab80661aec65a4033930e1a542458907131200b44c3813310ea001c4b28375112e262c0558033097a23441588985007222dc20189310af6008c69c8ba1051210a4221804103ce29c453e834108d21e4c63041339b9202ae4c3848b120e00b44c4808d131626041af871b026622dc468817f015621d456d89e30d2a2f1c349837712e62594214893114fa0d041eb8c171b7e272424284c3075f292c32086e08157261c2458907005a2624046835f0e36262c054800712ca) (ReplayFast.packedGroup 6 0x1864408880f0e0e149c04d8060826f018c1a88553099900664b584c10b1221c4016897112da00e4459896712d615dc02388cd02fe006447482a50486174c42786fb0b1624b45a6876b0eee28e40fb81fd030207542c684f9028604ec09b85568b1b25ac4b6802d12e2162443880390df6162c16b8d8d0d260a3c1fa458b88061a522c4c96d12d6157e34a86fb08a100664b58019057e130637b896e803300b44b8804700310e9e4a481650375096606980d50ab508a6186830f02a20152108c3970981011e023896d0422240c16280bf12d608a44b8820b04b225bc37a815102ca1fd4495830c84531ba4377896f074e3004363421192da00b40238971041625bc37b896b0e3622cc37c86930d2a157c1bb82a90ace10a42248871125a258c1448023068230e444983ab0276026423480b912820bd439f83d1049e1814415411d823a0c52105c2d114090476108820b00d204741144047808e2e144b74047808e016448145878dd225c2023c0470b1625b405f86931206190401689710b121be425944f7888e139226cc15102ca0172188c96b0d8e1b2469785e10b0d04c61e884d908e102fe18889710c66213c48b83770d161a4c2b3859f0b3a1644459892d12ce144c22d88e90d4627bc15182c505920b1c466896f112605fc05885d9035a1bac3f787f913aa123424e84310ff61dec4b1823d06821f9c2a681970da6183c36880bf0aa221c4068809d02621cca22dc2b913dd0c46349858d119a0c4415184f7147e23a4155889312b2094452043118c6602fc2ce831108b61696232869488b7116c18881e90b3e22cc2c889670b1a23342d28c870d29169634d86a912de030c24a889312b21924505445b8622015c22d8c7d0d661a54273841d0b891636162825b19490c462d286b30d622ffc1e285a70d261634466825b0622195c0b286db0625169e2d286b30b1623342c686928b4b31f42d282eb0dc9169625e88cb00ba0594505458d8b4a25bc354858d0c8217bc2f086e109662ffa2d2c59112ce1674496859f116607a46ea87ef0ff610c44b18c090fcd163635486c7149612b42508bff0c3a30ac37184cf0612195a269c15d094613d2188c25b1256134c16283108b1717cc2f18bfe89a7096c0a8805d0c4a116c25984d316b6195c2f98bfe8b131b9c4a086e1185609743598bfe845308a402e45078b42141a2c3c4a117fd16160488db30199160635080c28aff0b1c0ae894c81d70f2c11a844705c62a5407542a782ca0544153457d87c6127c4d54549846a15222b4c33b15051596288868281db034c04180ec83c70a540f14563859209ca2b0cc2518cd157e291896c8abb1c1c1d240f7895a148c5fe4049809203da0ccc04903310fce02483f28ab701244dd43bf80920efa00bc049002d0c76024831c8ab3012431a4557809231aa1eec04907b9133602484cc8aa701245b04551809228422a5c049177d149e02487988a3b0124396433980920ce21d4c0490f650e96024870a874701244ed4387878a13821bac16512910cee0c8833a86e3015c410433b95d219f42fa833b0a8d05360a6894c86df26944d3836d8dd2267a1b1c863000e231a1a5c2c915420c341878261049a29d420b86e6809301244ab4345938225245ab41f9879a059401940eb85c6111c1b1404d802209e2025c44b1bb10126293893f01d6256c1b8836f06da01340258049074a0e8c34a86930852159c1a2894b06ea24a4192838706a607e43d284491386123c37a865d12a60d2c0f443758d261a54075895b080616741ba438781d6256c293893f0d0e0e941d183a9064a19a434788e306ee173c4a943458d26165c14683871252250c3478344870f03ac4ad869515660dd422443458a4e24fc01a837106de0db4026804b00920e1c1a583450a390e1e293893f006a1a4c0f385670752252a1a2c527127e00d4075895b068a21b41c386948a4f03ac4ad852712ae1bd44a989e319221c6c34a886d125222bc50983770852250c1a2895706e20dbc1b6804d009601243478a1303f115261e5841b05c61c022a1c3e3093e315a29ac49f070114ae1e284ab09c914a618f89b88a4f14544ab407589e601d42724521896230aa18dc4ad0a0503ae075831b12ae10c62248694874f12b436640eb874e23fc16483f701d50e9e075831b12ae00b44af803915b621b2075c8af08620c6c07589570a42254c29388ff05921a4c705828f0dde257c04683a68a4f10c429086fb12a514864ab80eb0636297449483a507462acc56d86951426252c4368429127e144c1928689000e0d2c47188ff0d16170c164808d0d8d10c618d80eb0ae615c44ab892914ba254a18dc5210636254c377895f0d521bec47f82c919350e9e5508a7f1a5e17941a683808637255c55989570a4e148407589430d1e252c289831b10021f541d3893f0a5216742cf8929115e10c41a289e310d914a63498956874f0e9c1d2842b1391149e4e789568a43255c4a1852110da148e22886948a4303ac347837106de0db4026804b00921a542148403084e24a449f83450696147645785991835143e32186e08a0f0f2c32d40eb81d6254c1bb895687530e9c1d283a3075103ae287886d0a0e24a4075837100920134025836d06de0b4c42383a50746255c4f1869503ce2b6c49f842908a2252c4a1849107ae229a287c0eb0592))) (q (q (ReplayFast.packedGroup 6 0x2312241c8d7080f0e5437d88c6872b0b246b742c19192233c1a0839d1bb60b045598dbf11a50dbe46c852310c5067e43188d9033e148a1a2c2eb0dca1b9c358824d844e06f61178280833f067c0d3c6f511b5067e0c288cd11b61a1c4318afd114a236446b819d085211442278463091e233c46483d71566234c6f283ed0f821f1c3fd87a90d2607a41a087e7182e069c51b419d8d2a23620c2c86313c623620bac8d9005a00e446e411b8806101a042c2ad0d421a1429687ef0ff21fcc3c2877b10660a5c0fd80e50d7900a645f8187033e22fc241819d02ea00a44d38085030a187c43e810f134a046c64a81bd072a0db20dec10f134a16a426c81bd12f60d144fe896d058e227c16288d900a2269c08789a50d3a1ba4189899f0b1a368c4c88939087615ac05541bd934e043c4d2869d13fa25b421781bd05460b1416388d9113e162467689910dd2170c189899f135e25220dec10f072a0dba0bac19f02ea09344d2417580521bac4d3411b917e06f40cf4029917e120c0ce8193033e02140c2861f10fa046c70c802919e2159c0ba45a985460abc39e827282eb0bac1a589a513fa25b4343858f087221640be830d1366236415c889f192a02242d48175013e264208dc19f117e0bac0428483033a171402e811b062516a619589a48b4f0bac52286e70b471acc273458f89b20c4a2c6c59507a2196432d85b303c1120e70c84828b1310bc2ec8cec890722fc0428c51038d09ae21d80aa833f22fc30f887d121e001c3dd40858c3e21f40cf8085121d04860908482833f22fc0cf824d9c32043a0cfc19f134e015412682610b8a0ba40948b4e833f2694130836c830b187c45f826b0b1221f4487800712da0fdc01689a7076225040cf80d7008a16340c282d48b1b21f4487800712da00b44d386a90df6114c2c68561887e15822c6c19f141d162645f826b07620bac4d386e90b0f2bc44d2426b917e267c135819f1c550e361d9883a805700ac30b427f88aa114c6eb40a38896028a065c27d045a01746c080ca82a737244ca89e312e2054c49e86930d2a2b6c214845112fe21340bb858701321bec4d181e9071a09fa2c3c283050a08b45c481e915c9049e0508283011e049a2c1c60517b1035606a80d10aa1032e0b080ca8aaf0f4403c450988961422262c16308aa033213fc341169633ac0e1c5130ad6070a017c187005d06fe3758992817b3774451402f805e02f413f8582837724dc4b5863d131d00be0dd80bd005e06fc238427f8376067426241bb817a06ec2ab8055061209fa262c0a104fa2ab402e40bd898a02f22c1c08f0189158e23a84e68aaf071c05e802f08e1053e0b0814f00b915064a086e4879b0f3427044178462105a275c41b09bf0f2c270437b88aa0dea266c3cb0ca513161268d9e820304040048102898307640ea855088030b4c4d043d382c60c4a1d3c1bb074e054402a830c872b09841d3830c802b109c4d4808d08a6130400a86970c961b1200ac9a9011a114c260801518ae1b141ca88dd07c6163a00ac9a913460d3c0468401084e114c26086c518ae0e541f083d300a2005403a4401811a05fc4b8869508a2112444080fd12fe244c06782c901121002260c42708a6315c27084e507c60f842d6440199961b221e0c20f0d050d8604683610bc2204a1c8c35111850d861b0808d17850d86254858286a3061c57e888106a2001c4fe897086a3244c66a8913160626a40de88f91146244c57e888119521a841b089a70d2a10c43498351003210a44bf8a4719d90d8637a89a30e36269a1a8c69506a226a40468a7f0802061c2b143518e36268c10ec6950dea109a089c113043a0efa0a1c4530d8900664b6814312060064349830512d61664146869513e20b244b786f50dd225c4175828117120bac110822f1416137c373414392da0064349830512d6166434a828d02861bec188c44908410c1600c8ab312d9076e2a083910ca507461288b8883070ae44a68ccd09d6232a0bdc4b30931050e6e48018826f0c141b081d0803300644b6406d833e086a023c151098a00ca01acd810c2d006e11181828033006405f8903006a1a54228801b0df225ba00dc019017e240c0168971006a0aa4496837715b62edc4b18047119a1c6c459823b12ce213c0468db906fa23a4449882300362a245c4401b86ee0d0428986930ace1a542288429055205fc31982850502026416b8941026a017c00d87d70fa61dec3dc87e70a9a065c03685cb03b5006e142809902f6319437f801b041d00d602388cd003202fc481802d0e3622cc11d896702fe18cc4388289026e050c496802302321dac51c8dd512de023401a88b310e20a24016897106a20c441698893075604ec04c89c486a30a240a289c501320eaa0a1c2a9003104de1bb801880c3064c19f821e803301844b78019178904ce2d184030d3101864b585870032240c03088e9057204ca030c96d0d2a25ac03086f5080501864b586f5008e23344b68019120625ac030823f116610c434a8451026d018600c890312da10c44b1869508a221c43498429008e233403088b3026f33842e282eb19dd018649685670d9e35044b58967109e245c0d2817f00460a3c0308c09036501860bf82ad0ba61da43b58af90f9a1ddc51c81af103207dc0fe8181078214bc59f8b7317c2075433a81370c7e) (ReplayFast.packedGroup 6 0xeb443340f781ee0b2c105887d00b600b4440808d0d261a542ce886b05a20bcc23683ab083a1b8432082a485a31a543498d8d0dca0a0c320841d0252158c36242cb90f6016c165887706960b2416843ad8df6016a1a5c87d0d260cec20385a91a5e1b1c1c0853718f10b2e43e86950d26082c292828f089a1082105c05b10fa1c6c43d820b11020c6416582d18df6219a165c2eb0695082e43e871b10f61bbc02dc05b10f903de578886680b7016c01f80f710ce00b4440820b05a22e5c2f3831a80b7016c121c51510e1016e02d858b10d5016e02d859903ce07be188869480b7016c43d80f710ce090c016808d110221dc2ba8689064a174c218887307ae10b40ef831910c205fc24080cf0ff21fdc3bd87c907da12145cb8bc305462e2a0efc51309a903de07b8877059207ba07bc0f703be00fc1658acf1b361b220efc695084e21c42248873080621ac02d887b059227d413a808102ee033a07bc695084e21c4201886b064a1a24224887307ae10a402d887b090a0c6c07b83ed03be16fc3e3803f13aa120454c831910c107be20385a90635016e02d8881005a219c1d681ee854f0f2c11a82a683df29fc16481ee875b016c440802d10ce12b418d8bfd0bc226da02dc05b075a0c6c2f0861d1526195403b84cf0036017417a86e6875b1aa45fd8877149617bc2f083810966126428985c300b60eb4272887d08061794213886b10e621c42b584d5953217443f743ad8bde17841c084b30d52143a02dc05b075a0ebe2f08a4a875b1aa402d83af00b612cc1c085ef1495016e229831b10e2148443984d510d610b443e85910b3e07a4615887710c20eb41a084c30d120c9402d44d58b3a21f2152c6470c3a0bac433894100be0bc443282f505ae210c434859109aa21dc43085f10bd600fc52582a502fe12146e08d6710be21c434a81c308521fbc60b87850cf219c41ed8291194e07540eb80d10ab917c6175886705ea21fc34a83ab014e1be422445eb8be2082a0edc5eb03b5097612e803e8c3311040e44347846a0d1a0c7c18f007d016602c803e846f064411b8ac08c2f025c3f5461385a200fa2f6c5ed007d17a61e7803106d514761e585e8828f14743ae81468c1b0f2c22f82a709fa11d40194607817e25aa301c9a3005a003a2ffc995005a242227ec3cb09f917ee3558cde852b0a5469045f98d0a1a742ec86bc89e311042788c248bef12842568d208b6316c401f45f5800e21da0cfcb971b1a067c28045b1831a27f228cc0ff10cd132628c85b08223132408845e9829e00ca2f2c4490d210b0e10482c28ba31a3c1a087cd0ff62c045c145cb85d60d1436c85c909ce0dfc1138a890501172609485c48b471b9c2d186e28b8f04a4273425b84b600fa05dc0bb0231088e312865904461b8a1c9c42b07d9072e44c889f039622842e785c7026610c418c888d112a0e4c1a08515112610b462545c783961bd445041cb85f22f9c0e58aa10d9a1b1c45188910dde12b20e5c2f917ce0e9c17c8be70c66072c5cb86ef1145072e0d282f917ce072c1cd84bf18de03ea2dfc5c30ba61b1c165803e8b77145444941cb9c2e072a2dcc6af057e14022d7c43f13a5120e30e8483185516b615586a3194e184412c45a98d563422243c4870ab516361998237071110161f0843f080915f620d857c8a73024420544ef841215142a381ed0bfd120e371812b09cd101e19d86c8873b0c3c1ce830c80e701cc186439d82a2232a1b7c3e11b5d0d8e21f88e0834f069470841858d06114c0a1809707fe14e420441758796106c1f582051ba5032e22f80ca807f0614054839d07d2069c46b803f11b205d41b7859d0b4905d620388a5034e235c46c8185073a0ddc01f817511b610e452e8ab31192234c0118363027a022451786eb0f96237438c8d0707550d8e1ce81850152120c1b1440791b2069c46b859f06dd0e760d388d711b20e7438d88a4873b233401f817511b60e7437c88c6873b069c46b88d9073a3244464439d880e069c46b88d906ee0e7401f8185119e10cc01183410ae62acc469858d05060a0404c8193168e119c3d184ee8b1b00fc0ba88db05d61bac46e4407942623620d3c03f034e05d657888c711b200fc0ba83770df6235a0bac185007e101c464843d15e2231c0ba88a5004600b40548363119a0a2446c88dd028a15cc50988cf068211a4296c2f308db2e245074407830a2bc40548363119a0bdc46c42c1859228bc3e389d508da070a0cec33b0592379c087403f807e236c57882c0807f0674203863311b20b040c284290892100c21388cf11922334343803f03ce1a3c1a08c1d093602243da84c3068a1ba446e403f880e234c2e788d9080623242ba8427119a1a1c22488cf058206142418025093602243e387c50e3a2754419866f15521af40bb803e890703cc4424407880e30fc46c440791ae23642038ab311a5101e46b88d9058206141bb836f0b3a232421a86950afe109c44288cd011205ca1b7c69311b10b0646c818501520d8c28a88cc833f1b840958562830b0dbc46c819f030a23344318afd114a1a4c16081e911ae1bbc0c288cd10c6236457e88a5033e0dbc160869303d2235c20388dc85832b6c46783d70d2a118c46486930ace10a41ce83410582237438884831566234c6f286890a2636fc5c184c30dc21814473854d09da)) (q (ReplayFast.packedGroup 6 0x5341648dac826b18cc0d280c102a6003c09a897f0dd605341648448826b18cc0d280c102a6003c0c78353029a0b240df8994818318cc165800f060a0aa41fa84010e36063c34a8ab30852113c1bb8693068a159c06083d91266214c48e88b912ea0d040e186a903be1d3c3d183b906fa36e41688899192a0b5c179814109220d0413a8193032a065c14283a30132021c09a855c84eb0fa413a8b890dc20a14302809917b1077e1eb87cd0ff6103c5a584c301321b843028b0f0aa9070e37c899281830fd43498567060a1a54227834506ee10a4559840107d20aa431982cb001e077c0e180c10df224ea060c3450d52030413ac20f0f0d070e0c7817f038609d41be88950922305c1ea820f18c909d637c897c83bf0fd4349856706ee1a542278429031e1c6c20082a9060a0b2c34f88ad038605dc0ef86a90d6a09d413c808b05a9077e34484ef03be121424785c314962302224cadb12f910061fa89e300310fd631982cb001e0fd420083bf0df20c12200c71b06ee284c21043f58c660b2c00780f7000e006438d86a9060a0ddc509852d05a10f0623b83c0877f21fc003896e860b0efc18243f18ae62ad2182c6330596003c0c7852307ea0fc455983770d2a1454114842908920c142ec8007153221cc3f783d709f50fc620085230c660b2c00783f110fd100629186330596003c354805b000e006421381430a8637da1fac5230c660b2c007886b07e3001c28a8018877f100c53042cb8d261924165435382fe070e0e187f70f561fbc3e683250682311421683d7170611441a984ed182d0b2e16582eb0e360a0c1df8c0706ee0fc43128b8885970bac16583d300ae189456d85a2868b0dfc1a243f18ebe30521dfc5c501b2282c3248692868b1ac4241418b8dd61bd435d89a303161bd437589a30df2068c50982ff05d61a4c1fa82eb0b4e172437342ff868a172c2e485a68227044c45e400180021e0a116c4ad1495071e1ed808707e10476046811c831f01640c781c7001d063e2d88019005a001c116825310f6063c309808d0b05063e2d88019000e094c0c786f910fd0aee07b887e845b1bec0c741c7831e071c1164253811e10020a9c02d02a508a61148966838f184c37a89108377063413d418f8a2a1a540dd82530a32006411682cf11120aec64a861312221a8400782a30852112420181c7120a23f42e185cf004a24243e3863b031e0bfc2cc87a903fe008c45442538032148c11682cf0c26001c43f885f0d0e126c34a84290892100c439886b077e094c298c3d7064a0fb427d87c084a721dc559825289df0f5c28983250ba237ba1dfc019000e21fc1bb82538dee0f7a04ec09d06460efa116c18d04e908a62fa8908838f001c4828ced111106ee16282770862071c29181ba838f0b140d3822904a60c5426c8003045a071a0ddc2c50aea10840dd8a0e889b145434a845101f910060c68278872b268422689a3080221ec00383951219100622689a10e22268c20084ef0c26175a200c4011a8d13be08988bd07d2267c56d897907ae1a5423189370d26159c214889d092237244c7868902fe0c941f687c713aa14c429785110b86292c63c8cf4882f2e5c69886c7097e03ec23a8b7903ce105c370444d9342267c3678af10c0507ae0f5844c81f707ac07d424f83d613ba01fc24f007d0dc60f583708baf2f6c01f40db83d6036a052c1eb0149010e021803e8b7f07ac3794583946600fa2bac955007d15360f58bee8497092c01f4249849200fa29ec1eb0c01143e0f585fc84a7094c01f426783d6099a134c1eb04d107960f581e485ab07ac16a446d8bc600fa20ac5f3007d0aee15d803e831b063401f42cf859e00fa162c2c5007d0f7e4d083a703161bac4d1418b92d626841d3899f07be1a4c2b386950852062c24782eb180e17140c9809900e60a8c162803f082a263c0f38597068a24dc2e4841d12f2160c2d344158ace044c45e80c319c6090449b43df93420e9c658890c874f267c1d3896b0226148c34a887b0892001c48689ef0b8a0b1422680a6874f267c4b589a30c061a7421889791b320f5c34986950ace10a4228840310f624dc4f782a3058e0b1444e803f004a33b43e08b490f9a079c1a0835f17ee10521afc3410f9a1fec5c186d10aa90d3656e8ab7024e032a11bc209046d06ee0d084d882fb30cc35e41338462089a08eca7f05920d341054113933e019e0898067121a180c01c887b06be1a52089c067121a180c01c887b13421a4c34a86a913c60c645318adb0b32159c214896b126e25e44c783d703be1a2419285130b86174452587c11a39019e23680670b32263a033c3df19aa227418c808907d2215c29286890a260e9c4d0849b023a10c40998979154e24dc21783d716b206ec29e8341064a15ac3e087c70e3a1f343fd87a90bae10542a6806702260d4a08ec3a7134214941ef8cd5113a0c6417c8b0b126e28bc3e389d503862a640bb85c3169200fc515817d058a04721d3c3df19aa227418c83a705822c2c49b43a785920e9a26ac6ad1ac50f7e4de860681a709bc069808307be01fc3eb841488db00bc43d444d80ae0bbc1b8858e880f058c1d6cc4d007d0d2e1e585930cb50b2e6cf8312841729fc69784be81ef016c43e80f704161a4c1bb887b19b20a9635482eb07ea2912105c87d01ee082c1bb887a8417) (ReplayFast.packedGroup 6 0x17842678a4a8487090c48842478476153448642438dea243210ec02d121d025604a8038831727bc089c18b116622fc00a8113043a146c454421d917e0b24460818b1166005410e811284830d04233420b87c2110468941eb91960f4a0c5c2a3117e00540c7811303d6230434385d50316090445482c7057210c401c8c95116a126c35086bd10661f14012820a848322fc003820b8a4621820c5c8bf002a07ac0c588c083d722fc00a8113059222a4003855f10c107a601680fc83bf0f2c17d41dd82f603f20abc1570071072e00a818a8387138468d8032837f136c32c419f891600e20aec41b054e137a087c18d021d054e0ae803881fb0d444d380fd1102072c0a980fe81fb269c05481bf0386265407e89130d2614544b8819d033e26a20e1c1bf134e063c1a888c3002a268c0bf81c3122610c434a851512fe100c4b8893d019e02040448c490071070e4d381bf015203f628a80fc837f06fc48989a7002a2b920dfc9a7037e070a0e5c5230396074e01c82c71a8d072e070818f002a06fc4d482c90d26285404686c7041603ec29d89fa837f005437a89a2833f063c00a89a30baa062c34a845b0a4610c421483bb110225fc0df86a119da03ce079803882e707741ce416d812e101208ec2d70b1d02f61e2803e8073227c00a811d017a05cc450811d114600b4444819f00720054349869508060674147411d833e05cc4508039002a1a4c34a811d0a2a100c2288893051e217c003819d111104760b988a10d2a1b3c0cf801502da2234231845710be224c003811c82db1a542148015113a00e4441819f0ae20edc0e588931b7a284c42f889502da008c44481ff048e0a2465941cb802a05cc450819f0d9e0fa40e5811d823a22220e5c01503a5067e0b988a1033e224c0e587111146005444e818f03be148c20b86fb17cd077e0cf889302e6228434981cb1146217c00382a51111067e509851503ce05cc4508015113a063c0e588a3011a1bec4448be7154234c40cf82990a1d072e0b988a1005a2bc4444417382e622640e581e6826b0a3400a8c3b0269072e0c78039002a227437b86f50dd22224451843103d6148c05383aa82e700540b9888d0d2a062c2014173802a00e40b98525069e0a3c34941738072220c0c7817f002a22742bb823f0d260904446817310be008c0e581b3169a064c4448c070dd2228a0e5c0391106005444e818f0ed628e424086f50b7505ce00a889d0dea148a0b6c01505fd04d619e82c2807304d4444802d114600e457e885e826b166400a81cb1139048e0bf85d9056e06ba060c079129102d604d8083016902fe0fe81f705b60b6419c803b03b2149a03dc08d0c26140200ac015017e10c200ac16d02461bac00a81350486005409a871b10c203046bf887302460aa41bb807b156621da03dc57306820f5c216868710d2210c1928dbf169605cc27d853100f61f043f7849707e502fe09186eb02d900560b681230dd618cc00a800f03be145405f41df8d260aa421d81230d0e05b43198015001e159c2c881e90d16077c21889750afe0d0444c849b011200943da87c10da20d7c5fb882a83bf0aa419281e90b3e159c21d812302da1a743198015001e063c21885d915321fdc3d5826b03be008c1aa83410afe22520eec2e102ca0772135c2b704d505b615481230c66005400781350182220455989950d0a0a7c28a860708760c9434985670b3e07a446185130046063c218817f02da25fa14fc693024618cc00a800f053e284c303848f01822acc4ca813511020aa42cf88c3031e17640bf89ff0102022462488a2853f03043198015001e2acc4ca82a902460aec05f83770e36144c461818f053e060c4518c951952125435081ac857703044bf82a9026a220421e812315662654342834f07d2123c19283d708ca0fb459886990f8e230c0f487a900460d0451b42a98552048c060893d0dd610c43198015001e15fc446892f0182048c49e869d026a21ac3198015001e1a54213860705762acc49942bb8246063c13ac2b70b11048e34a82cb0c6600540078123084e181c09a82d10575077e2bf88828247077c13a8305156618cc00a800f0c0e04d443b863302460b4444c4123859a135409186c719fa0c5a182c1df060909d60ef8275060b2acc4c9427583be18cc00a800f04ea0c1409186ad14fd0c165b4800e84eb077c3198015001e12dc252812307021aac4db41df83be09d438d88c083bf04d415d81df0c66005400786930b3a0c06578893a85a31a4c57885bc83bf077c165c633002a003c13a82c191422f4c62442758c660054578800e83bf18cc00a800f06ee03840ef8a130d2602fc1608a8083bf18cc00a800f06ee06940ef813515e225f4263830101321d6c50741df8c66005400780c103872bc44d44015818200b41c881c303be1be400a41df8182113200ac0c1005a04d407e8c91127a0be455985ff0af222040118289135200541bb83611426051421e88a312fe0d040c7846904760ac463041c381820be455985ff005a04d407e8c91127a22043c98af90386230c14480230232063a0e1c0c1005a0d4209acab3026906fe156818e826b148c1bb8135037e0304017814d11861bac16488c0837f04d40608633001e00b41c841958572053209ac1a5018218cc34a89e302a6118c22786930032003c2b38135127a)))) (q (q (q (ReplayFast.packedGroup 6 0xfc20c3c45f0a390616216846a82f70984283417783da078a032c01500c905be34382dc82c300546ca415f802a364a033c01500cd051e4058c2f0a6904de22a8538823724e400a89368233216400a8856821312cc07e40f190fa005443d40e7924600544904073850201cc14140df857a00e206bc2d3007102fe1be803881770bc407e407d8afa106c1998593150e0e0403e8681053d024e25880fc80f309840c2406b82fe145c0eb826d17c21cdc0d581f680a30e942a8870703b209bc5e04045891e1a84156852512720b440e04027843a03f40c88991121e063470c823b05a224e40bb8027128200f443e828103360f2201ec90f0566176410e80fd000e008c4b680bb023201143b580390eee08f46ba80bf01e23252013c90f031a087407e819113223864168893902ee017c013887d004602fc05d8c9501e235d2013c90f1aea1be40b08051121e0634159821d01fa06444c88e1905a2061c49c863307a2009c035806f007a03c40bd8c9501be023c35080cd085211544b680ab19c6311c01c403d80a6017c48782b30bb2087407e823b127205dc0f98dd50a262b345c485090fde1fe40cb80d7050225ec1de87fb0f2e1dec64a82d707e207dc0fe86a103b20c1c30a80c301ce203c1c587230079009e35d8191132238641688187031a087407e890f1272024c06d802704ae02ec32c801d0046187443e8d2102c20e7c03c402780be087407e8191132238640c6817701e2325405f887d02c2002c01340bf921e0acc2ec823b043a03f442c8923000e008c4b68119008a1dac57c80390eee06bc3c9813b091a02fc18340938126195a083c0fd133e05ec6ca400d8ada00341684101933e014407e83d1007e024e32d8257042900c622f8030809f041c01c403180620584066400d801a013c049845f0212024c22f800d009e159c1ae82150cb20f24132810082130dcc33e813702031be44874093809e04042b381a5001a024c2f4821504060424181890e82130be437c81df079612f412582670446088433e841e812704241988093121e1be40bd409387d2085407086bb042234841a186b105fa0d6c1a280930cb225142704109826e1ac43598d21073208aa080c567001a013c0478a2704f20f2400985e8809f267c2bb8237132100360f4811b121e05bc43e820b007204044c88577133e15b4027896d10b2248c16880fd0ace161c24d8195192a0abc00682e30dd60a9c1e583ad08be13f4306803302fe17642fc81c3164620e4084812904661d543bd80c703ee08f404081d503ae051c1d1400d83d2046c4878101132215dc4cf816f10fa15b4168856706060f3c0af803104ca1ffc00683668417046c0f4890f058e046c0b7887d03d2243c08089910aee05344cf416f823603f40f48101132215dc4cf816f121e0ae40ba850a82df046c0f4890f01fa05bc0bac6eb0b0d04d6248848f007204d44d2416f81fa32543518101023626442bb899f0ada013c4b681e9121e0b44153801b01d626944bd894d0afe0eb41518589007104d609a82cd0bf504d61668d6d02dd046e00a811b020207a448685771211046e0d28101002a0da4168804f01fa159c09a86ef023504062b3869313de04046f58567041227cc1388bc88203159c08082091725040602781e90ace15c40d18101026b181c00a83df0d761a641ca8402820307a42b881a301fa013c2b3899f0ad226943758569134a05d40808135056e17b412d834a82030f2c01c82c7066e364c25184d308fe040209ac96d02ea15a44d2833709360f2c07e869d0d0e170c6c986bd10661f140f0897b004a04d443e845f0385078622384d7006505d61e5815109b2232c1a586590bbe07840de413589360f2c34385c31b261af425a883300661f1422f802510f9013e0f480fd026a0b2c487804f0ada15c44c8899f0ad2269404b820b0dd605d2027c2cb026a0aec02783cb062d013e16581350576106c0f4890f0636152415381c300660ba402742bb85960c1415d89a486370b2c09a8317933e15dc1f58990860b0b2c09a8305133e15dc4c882090b1a0cec4f289e6860b07a4165890f0592019217fc4f118cd0bee15c8b6c859704d42b38c7e854b24342bd88fc826b0b4415282cb026a24e42bd899e854b0b442b380151bd60a9419e838885c30ab464a42a585a200546f5856705490b6e0fe81f700761302152c0151b26082416d853f07c60a9434142db84122a72168cd33002a24e42bc8990859706942b98c77126d0a9604b82a4858715fc01c42bb8dd603f2154c4a900710a9623c840882e70ae40b9429f89562a92148c4ab07010a361df891084d70ae4187417b8d6605ea116c4d709ed006e286801a83e3075c0f2c1d90ab5006e00d80fd002a08720c2c163062903561488ca703aa035200dc6a9030a29fc0f285ef0036140a0f2caa1030b0794116818483cb17bc0c2c18500361aa41c084b3094201d42a0418580360614259888b030a117452541858d5206141e88540830b1aa43728185002a243a0c2c94100360614003805b02c20c6c27a41858036061425c8018830b1aa424c801b0bde0e04354801907c6061200dc6a90c3a1b8435485e10c3a148400a84bd04d62a4c32b801b0fda017403783af08ba07940f885c1040a147c12b83650022314a0f2c4bd0c3a17841358657003600fc59d81e484d7) (ReplayFast.packedGroup 6 0x3c449c88bf0d0e1a7416e8023056e02240d78a6d0d7a066c3fe87410cea0f6c41980b70216007c00b821714e1098e130818918a2027a100c04d002a37ac0dec015005104b60268015025a378c4c8412d840e170c242801b002a26944c889390d3a0c9460f82a30a1501361cd801b025a01341bf8200809b01340f6839b003606f2103c0150c66081c07841bd8a7a0a2a026c12d00e20e6c00d81bd0cb2096c026824f81b608065ae82c2809b01c40de865904b60e6c00d85df0322013412741bd8c9e136c1e88470825b04b42da85b70d06319c1fe83fb07f209e4002800b04c613141a48a0f081a0684326864b09b20306060858e835f270c41781ae825b0e6c29a40718036005414f839b0b66348423b84790a7a19143208071025a03d42858201050a06f2096c49f003204b4139429f8b660e6c00a828b1a42094c139849f00310a2e162850a84fb0b741c04273802a18cc0788007121d069e0c4853d034d07ae00d81eb00f1090e156829f00b907ae1638b1916b907762d083cb143106fe0f781dd0701000600a8001029b069401440f584460c4c2c784d1042a0af2063c39b0036101c043812d16b900060df839b090a006c00a89a5117e0004487821d024e094c159812d1a42057c07a85b70b6626440ab808b059603f405d829b08ba325402e80c70d4200c413e80c3014904b600d8dc901b503d6129821d073634845ae85b70b66285416580bb01c1000600a88bf000206fa043c163058e0e7418a8243119500060b182f9002a2164491801b134a02a42e18485029a0a8c07a82d70446252416f82e70d3a0f4464a812d030e00cc49c842908aa112c4b6897b0d0e0f5c35e8a6d105a20cc3c287c50fe62f8c4c885ed02be184416e808700020a2a096c0f504460ba423a845d1bb20b4a07ac14d02c6006c1cd83d303d6193c05080f508ba32e207ac033025a115407a847b16b906fe2e1801b002a09cc1bf847508f211dc24f82dd054a22fc4b68289121e05cc2858277058a087c06d8683041214dc142828116f62e24465822f037e0c4a152c01510f90a164a482e706120f44100865884ef088c1664273802a0e6c00d838104e62d7443e8015117e005414482c3121d09ce2da846d0b6e177c2d580150b86121400d8633033e26944918859132222fc0788685056e05fc144890f02e6325435080c30d7a1a0c633882d107220cc1fc83fd07f61e143bd87f304f20014507823d04c606841a482d112721034594852f0646193408e80d484c70f2c11a836a848f044c285424381161a94139421f802a18cc4d28c95055e08364d2897b01e21a740cd41ef83d2078c1c0412985c22692090c1290241073e2ed849300760c8c1c7413f846a04fa007c00f121d06a61f0843f0126108a0c2c235099905c61a0843506a901b624f8a3080c302ec165400f8d2a01b400c842704c601840368019001e1bbc28a406180da006400a808d02e222a44f1818511fa0a940c786930d2a145450981a9051e0f94362806101f62ee430b8a0f0d020a7417541a980da00645098905001e0edc433802303ce0d041e381ff0f461f343fd8a0f0326155461e8605098603f20c2c06d05ee00620b8c06d137a0062085c43b0046042c56a40ff87ae0e4a052c20d053203f410f8093069101b6052806d03cd02960368519031e003c48485d30632029407f808902e223f40e780cf086224120b8c06d0a0903fe03680ff0a0a23f207fc00f1212063c0368319115227bc5f389110aee005412380a50a3203fc37a848100461fe43b9843118c501b60368171161622a20b8c0ff034a1084705806d82e201b40f7818480db05c403683e9002a09dc0d481a50486064413c8695002a0cec0088d6b02661074141828505362e22099c0fd02660b3213bc0ff0b4907be0d280ff03dd098e0e58910835305c40c2c599115105c6036851911fa10ec0c7800f1212174c1928a99015a1fdc48287c902e210c41f78aed0dea12144888be7011a1b220b8c5190112020400784310dea24445f38276815b174c54c87f70f560c942b7843b068218dc0c280ad06a901b603688fd031e1a540b88599121105c600785d315321fbc3fd860b0dde2eba036c69501fe05c418840618b6616d4433800f002a242417680190a0a23f40d4843b00da22a40528247004612043fc87f70ee61eac0d98061146d01b6131806c85db16cc2da85b706fe1454175c00f0dde0b2c07e812b18ce139a0c2c5d303090b56236803e84af106c26e86570cb6095c10540e181c20b520b4c0e102d1059e07084be820703840b34039820600e2167c2cf0071052e0a5803882b7056c01c42e588c200e2171c4af00710b7625180388293052401c415982b200e20aac15500710b6e25d8038858f0b1c01c408b811600e207ac0f500710806367820085a71b3c27440fd8dc203f2166c6e501f90b2e37180fc857b1b9c07e42bb897a03f214cc29901f90ab617780fc853f0bb407e429b85e603f2138c2f501f909b627180fc84830a6c07e422b85ca03f2111c2eb01f9085631280fc8423187407e420b842a03f2101c6df01f907a635980fc83c71ac407e41df8d6a03f20e1c2ab05b5035615580d4810b176404241c18d122122055c2b7015506be343843682d700540b541ab8d1e0902069c09b01a5066e2178cec826b005409a41978d1e)) (q (ReplayFast.packedGroup 6 0x1c643d58074809f106c1e58069009d01d60118435068205c405c809d06ad009e01380748117063c4cf806312f603c409d808b05ae09c414d830700ba1e3c1e887fb004e18141088203032e24e420d804f8a5614d42724027853609c402e83d1009e0424013408b831e267c031897b01e204ec03a8605042200cc40187190ee6022c49c841b00d214ac16681e9070101a6084829100d1022e0118435157a0412019c3bd12f6267c0cb854f1272064c20d83cb050e029c06c82bb006501d616582bd03d2078c15d8161017a0e0201fc017031e267c083820b030a025c01f82710536092c080805c807f005c0c782cb057a078c01f814680db005c03680208097006c4cf4017801e00640038017006b03c400386f700b5005e00c800f004206ec2918253024e0ac400b899f00362694006804b0a46006c4d2849b04a625ec045893908be0f2c03a8109006a084410a820b1a42053c6c08205070e0e5c1b240358036094c03080e11a91005e00780210a46094c158823b003206ec2bb86f7134a023400b8939069a148c0dd825304760ac4046801b133e005c49c845f04a606ec291801b133e174c046823b024e00d43028095065e07d410287f3071a2a5a04ac45f04820a640a7805d0bee0f3201ac45f014a053c01a40178ba605fc24087f90fee1fcc3bd87c9103207f404a897b0126112c00b82cd0c0a08c431f814f076600ca04ac3250d120f5c067842d1c59003600681ba81170f5c216806e80db11540488a1500da09e406480a101ba0634045827f01c1022e0ef8061017606c41504075830e0854124406f8bb20c94671866f038101a627583cb023e040c0848069009e08441c08335082a0e82031c09303520f8421f852b00c60e040f4849f024213cc03a810280c7078c1088016809f0b5412e8380804f03f415e81e903c609c4013403f85760424125816104ad009e01f8415070100860c58027001e0a24010824700b5008600780270512098c04a800f056608ec0ab808b0a46049c051897b019601bc0278021026e0062027c45f09bd00861eb892303761764342817f05a224e4192842d0a5e28843fc87f7006e1dec3d587c9009e0fb40b780df092e32542a5802100c60d62037c15705ba0b8c69081e304220b2c07e80a508ba133c02e80cd00de031a065c5231aea003a04ac027001e094c0c78e0c804f062c013800f045202541df8515134902560658027049e18cc13980f10032067c04a814b02b700540dd817f05a200f449c414b89d6106c0a5815b1016017410a80a4849f003c12780190a2a35d2131c6f701e1093e1f486f7074d016e02d887e84930a6c15e40cb804e032c0078007031e21f2013c027048f148c4d28229811a0b9410fc0d70d91032e065801880c3077c03040278376094c291890f117e009c6ba82b302ae117c1e584e1090a0b7417180011a42078c108818501861a840308c94804f148c045802704f1086e11a813f1a5a06ba10bc22316ae1362103c3cb046a061400084fe839b078c0e683b0840308ac16541eb821209da0e4c57506ea07220f0c2c9039d06ee0dd8990818f031c2704155858e05541878315055a232a0eec41b012e102a0e7c22300e50726186830f049213620ddc9ef037624240e781c9132600540c78b490a4621dc28a8967086225d415182b9058e23bc350819a839f07240e5899281f703ec0b341c983762bc448441bb85f2264400a898f0df6148c28a8228826f09e40098136836316fc14040b5816a156a0d7c24303de04aa0d6c3b5039d069e04982cc82cb086400b8348825b1a244d289e312dd04ae10582ca8217088c18940cb812a0b3c0dd40c7800200cc32b847505a6080a05bc0070031029614d82ca80e30c940e0404d812616ba00bc09301f900061cd801500e234842db85b3002e018400d8015134a01c40b0804d121e0acc00b815f13221a141cd8d210b6a16cc2db80010b8612143198c950d421af441c8797014a06f4061823b046a03f4165821b05760b5c18380cb01e209cc09d819f003102962e18485003600544d2807102be26443428161009a243c15986a10d7a20e43b98017073634842db800100520acc06182d102fe08ec0d881930149013600b801500e20e6c6908161003602dc094804c816f08ac17d404d802a01c40af899102c205cc0268c94802f005400b4071802a01c400bc21d00fa005a038c47908ea01c407e407d803e02dc063807c809b006c00a89a50d42013424280f5818600a2063c5df073601c4063801709120af2063c0710bbe0e6c2e1801b0796007c2c980190cb2094426c827d16ba11d40f08187057a060c10f40b7879601c405b85930cb20c2428540b7803e01f61cd801b049e0a2a00fc071009a007c20d83cb0cb2232c02382050e01007e20d83cb0c9a01f40198313025603d424f801f07c20b4a03ec07d033e127c03881dd009a0e6c24284d102ca02dc2368380816f05cc00d8a351292006c00a839d057a044c4d2869d0186264200fc0170836072200bc017003e127c063401f802e02dc0438247009a121400d801e816f101c1cd826103d6006c1bf80db034e16541c24017809a121400d8015002e006424f819f0052007e00a89a5002a1a740af89911272058428982b70359005e026868b0002170c242801b002a18cc103812d0bda080413189a502be) (ReplayFast.packedGroup 6 0x39c0218067005e267c4f183de805f06ec2ec868500ca05fc0138017000200541058155032a0adc24a800d192a048c59486a10f9e1af44168839106620d43c2877b0fe608f45b98be1174e14bc3348675063e01a44b68091005e24e40d680d504b20b5c14b812b057a07543b284c308521114239897b02220142034c6850bb20adc24a86a10d7a20cc3f98ba70cd214440bf852f17c22dcc41c877b047a20b43c281230f9e2ca41058015008a0c9c12c823500fe0a5c10c897b03aa0cfc21587131391019e4d28015134101960c58027063200a202ac1df040100be105821b08b2232c13282ad035e30bc09540278002005c0138043005e01540d28065007a1bd443f89a50d261a5414785bd08ae006201ec03d002d019603283de80ab01540c5806700521a4c0e585bd137a25ba033c87d039621fa02ac18b058e019c12f805504860524187402f8086005c00081bb002a26940de803d005e060c64a4067858e0c3418a8159048501964cf86930d2a115c1474063892202240e38486804f06ec00b80010086009c0d2816b134a1bd44cf8155032a00bc64a4027804e062a02ec9f7002d010e0f08016805f0aac24a8580804f00bc00bc017001d00860fd80e3052d005e00080170df606940338028802f062c0108017011a00040dd800f000e051400c80a1004e267c031805d07c21a0c02183ff0d89010e04683e1133e019415f8c9500861db410882cb05ae13e430c811a80bb0234000805d011a1db4037821104e20b2a031c08d001e05140038019012a010c4cf8065057e3254158817f04760464073828902560b5c27c830702361e443c9808505fe1ddc3a185c31bee25ec0fe81f708de10cc01d81d903ae02d2013c1bb011a010c0bf823b051200040a280150d2a110c22b86c112f2046c64a8027164a13e2021c613031e010a010c017011a000405080f1004202444f1899f024e129c13c806f00ea01763628df70bc201ea010c0a101e2008400b811901ce003c04582b10002050411d86bb00320e54093806315ba2adc14d805d171202341058dd901fa106413686831bee084c03b4063802a000424881bb0d1205fc046897b08560f5c03480f90d8a32542e18df708de018c289856d1c2a07043f787f90fee0c9c12a877b0f9207dc0e381e480c711bc00a897b07ae00042158491037605fc105812b01fa029416b84c308fa0174047856500be09e40028071027e08d41e789451b52031419f809908221f5c3bd8063038501c60dd82d100e224e2034c001011a01a2037c08d0eda158c10880fc80d301bc10580690255028600786fb0001027669786c701f61b2204ac0d7011a1aec10f86c705520b6c6fb83950031022e00b80bf01ed02161058235014a01dc133865480ff082c1a3407b841e279203ac08d04160b2c07e827100262a8c273406f80de0dfc1e0406f87ce059c3418379041d01a607e82710ac5005e00780010df2269400a8cb08003005c00082c9002e0004111808d061e01a415e84d10d91005e00080170446085c085826100aa0aec15e81cd04ed01b63428089093610ec192817c80d30c3c18681510f5d018e068811680c3044c0e7404b83c60a64165403189560e1a00bc00105f206ec0258017006222fc4918859134a01840bf85d9056e018c054822308b60a041418c950326026435080690a2637542b680c30fde1fe43f9848d093a1fec12a806d0dfa210441f852703b23014042406d8ee61dec11f84c903fa06cc1d480e901ca008c3d0870704de01fc33583dd181d01a6000822305060a040d0809709b209e41898069014e0dc415d820b057901a621f836e80c700c400b800110fa058c020c4550b0900c628a8017809600040dd8017117e370c4d2896d093600c4044806102fe176415b80411272088c22d8281192a1a8413a80c312f60684049844703f22702030c001009f0b140e74031893600040dd802110fa05fc2ec82b702c600340278c950d421af406188330fe614bc19289390606023c018404f845609aa00bc04b037600540c780190316148c21883df02fe1a5434985d30aee10a420180170b7a016a00bc689002e21ac4978275004a19bc5d5404b800200f616381ce8043063c129887c80030084000403598621af2000c001001e00640038afd006900ce131805a804326f4000401d84e22dea00bc49b056e02ac338806e8003062c010800f00da000400b803300b614544d2804b0c6602340a185b9192a114c28a8859124600741f481bb0ac225ec01e85b30a1e293c02781dd1271013e2e982b1047605fc09d8b4d09f2009c3b582d90eee08f40fb81d70aa500f62e98577056208ec0bf813b014a0b2c16b8271060e13e402e879100be1ddc51c81f7030214bc0eb81d503b20ca412c83dd0aa6020c0864033831e01ec4d24027886a2712000c00f002e01b4000801d8a2a3832000c021001e0ad400b81bb00da1bdc078813b004e05fc11d803f002a018c000856d0a263754102803d0fde1fe449c87fb0f2e1dcc20d83cb060e06e416b801d06ca0cb40f782cb0c0a00ca000c0170042003c03686f7007e0ad401380f10d76082c03080e1012e056c13d841b030a00046eb403f8a2a267a013c021001e01b4078813b0232005c0dd818f133e018c4bd803f0a26009c3028211009e15b449c808b032e08e412288031002))) (q (q (ReplayFast.packedGroup 6 0x325415786a1000a25ec0cd85d5009d009e15c81ce800b001c00086330036004c223809303f2090c0d382bd03c60932000c007001a004c00d83df007208140188223000a0a04000800703a201a200dc6e9001a25b400980f307be006c01382b7007208342e180348073009c1e58447008e232c32d807d045a0002018c013079600c2009c03900261a4a01cc043134a00de0a680f30dd6088c14080071712014c02b822102d20c4a015c00707ee108200dc0270035001e032800d12da00ac5788006805700344b6800700c624e401b89a500520694006896d12462164079805908b63254015822300720014140804b133e064c0d08d2109b20e0c085826900be011401fc6a1056e1a1c24d85d50d7a20cc3e288390ee61d54416857b047e022421d8023186e29b459386a7036607c433a8179033218243be402b934a0db401f800b008209e4008802a806f26940318036800f243c0038045808621f201bc6eb006e0caa01cc20b007e01241e58039008a06fa00dc3cb04b6006c32d404980d60104105804903dd01ae020820b02c900de020820b007e0864024834903de00dc07e826d0001019e37780668003057c000406986960002032c1e70001018e11b800080bb067400040558b520002028c33b000101260ed8000808b05dc00040439b920002020c209000100fe0f68000807b027c0004039836a000201bcb87000100d619b80008063166c000402d8b320002015c5450001009e2c98000803f151c000401b8bda000200bc1890001004e2cb8000801b06dc000400b83220002002c1e903d50006002818f00020014016800f0016043c4d2400b80720004016800f000a0b140e44005800a000437480050376005c2bb823f02fe003400584310a461a5402d84270032004c01184810ff21dcc631401780020014374800d001614540dd8005001a062c000802d001e002c18c852300b610c400c8013015a2bc44be4013800200b40078301001a002c2c5400d800a00043748001005a161c007400b80021bbc002c005006e009c01f83a6800b000401b869d03761764342801f056e001424286bd0ede010a002c027006a00c4006801b02360054015896d137a062c168803d0152025c13c8a0f034213640c9800b000a004c01181bb02fe102c20483d5002e1fe43b981b3046604c40604017806e003407381190036046c00f8035002a00ac4b689bd03160b4401e897b030632540dd85d900021a7415b817f008210d4346868501622dcc5f0867704b2010c246831d0106026c397872b0f161f3c00b85ac808706ec00d811b004e00d400a802b12da00c44de818b006e02c433b82d10d0a2dcc00680e70232007c01e80a9141e06840c98183192a1764000869d056e05fc02080230d7a048c416876b0f0a06cc2d6823302390106342849d064602bc35e403d8036009c00a802b12da26f40c582d1037605fc01b801f056e000434e85d90d0a10fc1f0816d090a1af441987f30a5214ba018c037003e0adc00a802b12da006c08d8119004e00d400680010d3a06ec289868b0ad600c40c580231baa030c3f787f7090a12340c187fb0f56325412a816d12f610d41a08171032e034c3078558806300540a6402b8036046c0068001006e1a740dd85d9003e0adc036401b804e00d400a802b12da106c00d82a702ba081c018849f0529006e01b8027006a0054015896d007a0adc00d818b08360f2c000869d0376030c24284eb09ca0544020854305a5010620d8c68807b054c0cf84ea8057009c00680a9002a000401b869d0376176435d801f056e126c10680f501d5007e01382c3006900360138035002a21f40b1800d008225b2006c027003e021c00a8037031600340dd817f0d76065409480010d3a176424d85f9018620cc3f9852f063e0c9449c845f046a17a4181401f804e058c00a801f06f625b200fc027007a046c03c82c7002a00dc35d81950252058c000869d037617643428325093600ac4bd842d003d00ae225802a807b13f403e817a806b005410e8000803f0f5c01a401b804e006c00083cb02f6007c20d80db09d6139419a815106c60b4a01cc6eb000100de000802d00a2068a013c001004e1bac0334027800200b457881a2802f1b5420940018002013c00b402188ea04ca000c02100021bd40138017000200dc02189a50d26284c111828305020a7416582bd03d2171a01bc03d006e006401c89a510fe00ee2de869280730084319801700020234164809c806f06ec01085d30c6601940bf8017000200dc0e98039011a0b2402e809c80732694096893b15b6278c4be80191552124419287f70f9203fa01bc017004e1094017c1e11349008600080690042072c4cf4021837601a42ec86850d7600bc078811901ce01940bf8027002e000400a820b00aa325409486a1006e25b401c803d092a04f435e8b29105a20e441987850eaa1dec3f980ed047a01ac5d380490cea008438381d5074a034414980ef022a00ec239831c8073009c105801700ca159c168821b1196099415681af02560f0c33f86170ca500de1058055192a1a8435d801502521764342817f026a10e402286bd046a086c4168839106608cc465826504a21dec3e287f30a6607f40fb82ad035e01ac193803703b20af41e18063024a29d432982c7073600e2034c01700a32bc4033402f8232) (ReplayFast.packedGroup 4 0x2e00189bd000e001400081f3009a0024111828300b2029c06c83710215002600382230502004c5c4800904462c141414009800a088c049801d057a232c10a858e8007001400180150a2a1ba41d34003802e21f41b680030876003400c4003800e005c014892310b221f402c80f3056e1a2c35d80050c6605cc64a800312f60d04069800d12da1a1c1068089093600943da85dd0b9a1f0426583a904aa1c1a001c007000a05cc64a8017005221f40118573124621640798059001609e4040800d12da000c0048011003e2dec14082831196064c04c8313025e02cc39f82550035007e002850b12920c2418585568037001c3fd878509361a1c13c808100b20adc34e868b0036089435e8a6d106619d43e2854f07de183c36983210b59006e00387fb0f0a1a7434580590b8617742e6801f04b214442a786d30da216b433c826f08e6156a00bc001127100160218007002e088c14180990502064c00d80150d2600b434a81cf0ace01740308429058e00844d0800510fe0edc2de80230032284c4be81ff03561e8a010c1cb0037005c01b802e802f05d400b869300ba019a00bc1cb02e90016000893b00a20b2453f80551a5e00141c04013802e0984628803c800b001c1bf802080032bc4009858b134a010c079800d0036006443e8001004e)) (q (ReplayFast.packedGroup 3 0xc05b8032800300040068007000a0a32003c003001a02dc07b40058df2000e007800180860004002805b001a000c00c8007059200aa003c001058200ec4d240038002001421885868003010c003800500b20004001822300e60a0c140845b05460b1c04c8193001200440058693005a1a5428a83bb0ace018421483a700321a842ea868709361af4416883910661c643e28bed002606ac43988510046022405983ef02720c8401f401390d6066c497400b800e001400182230502002400881930506026403982c705460164000800b074e00642ea887d127225ec21d81c5033500460038093034e0af40f1822f044d) (ReplayFast.packedGroup 0 0x21800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h66 h90 h91 h92 h122 h123
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3791,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1109,Z2156,Z2804⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u101 Z2320 101),(R u121 Z2942 121)⟩,⟨⟨Z701,Z4069,Z701,Z701⟩,(R u64 Z1616 64),Z2474,Z3318⟩,⟨⟨(R Z887 u2 2),Z4147,(R Z887 u2 2),(R Z887 u2 2)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2676,Z3542⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,(R u71 Z1161 71),(R Z2217 u123 123),Z2837⟩,⟨⟨(R u91 Z525 91),Z3978,(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z1499 u89 89),Z2358,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z742 71),Z4095,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1723,(R u121 Z2525 121),Z3372⟩,⟨⟨(R u91 Z961 91),Z4163,(R u91 Z961 91),(R u91 Z961 91)⟩,Z1957,Z2692,Z3645⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3889,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1196,Z2251,Z2886⟩,⟨⟨Z581,Z3997,Z581,Z581⟩,Z1534,Z2380,Z3194⟩,⟨⟨Z774,Z4115,Z774,Z774⟩,Z1773,(R Z2588 u122 122),Z3433⟩,⟨Z1003,Z2048,Z2748,Z3707⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3940,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1226,Z2268,(R u57 Z2916 57)⟩,⟨⟨Z652,Z4051,Z652,Z652⟩,Z1581,Z2418,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z802,Z4131,Z802,Z802⟩,Z1854,(R Z2642 u123 123),Z3485⟩,⟨Z1051,(R u121 Z2093 121),Z2781,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3805,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1122,(R Z2168 u122 122),Z2810⟩,⟨⟨Z453,Z3965,Z453,Z453⟩,Z1411,Z2335,(R u57 Z2954 57)⟩,⟨⟨Z705,Z4073,Z705,Z705⟩,Z1634,(R Z2484 u128 128),Z3324⟩,⟨⟨(R u90 Z905 90),Z4151,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u37 Z1912 37),Z2680,Z3593⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3866,(R u66 Z179 66),(R u66 Z179 66)⟩,(R u71 Z1169 71),Z2223,Z2847⟩,⟨⟨Z546,Z3984,Z546,Z546⟩,Z1504,Z2365,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z749 71),Z4103,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1734 u2 2),Z2560,Z3384⟩,⟨⟨Z976,Z4167,Z976,Z976⟩,(R u37 (R u7 Z1974 7) 37),Z2697,Z3656⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3907,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1210,Z2255,Z2892⟩,⟨⟨(R Z596 u92 92),Z4005,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u90 Z1539 90),Z2389,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z787,Z4119,Z787,Z787⟩,(R (R Z1813 u67 67) u97 97),(R Z2593 u122 122),Z3439⟩,⟨(R Z1018 u92 92),Z2053,Z2758,Z3713⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3946,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1231,Z2273,(R u57 Z2920 57)⟩,⟨⟨Z670,Z4056,Z670,Z670⟩,(R u91 Z1585 91),Z2434,(R u64 Z3266 64)⟩,⟨⟨Z806,Z4135,Z806,Z806⟩,Z1869,Z2648,Z3508⟩,⟨(R (R Z1075 u69 69) u81 81),Z2117,Z2790,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3821,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1128,Z2192,Z2821⟩,⟨⟨(R u90 Z482 90),Z3970,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1469,Z2342,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4077,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1656 u128 128),Z2488,Z3331⟩,⟨⟨(R u90 (R u66 Z910 66) 90),(R Z4155 u60 60),(R u90 (R u66 Z910 66) 90),(R u90 (R u66 Z910 66) 90)⟩,(R u101 Z1932 101),Z2684,Z3615⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,(R u71 Z1175 71),Z2228,Z2858⟩,⟨⟨Z551,Z3989,Z551,Z551⟩,Z1514,Z2369,(R u121 Z3142 121)⟩,⟨⟨Z759,Z4107,Z759,Z759⟩,(R u66 Z1751 66),Z2565,Z3390⟩,⟨Z992,(R u101 (R u71 Z2000 71) 101),Z2722,Z3663⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3923,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1217,Z2260,Z2904⟩,⟨⟨Z602,Z4010,Z602,Z602⟩,(R u90 Z1544 90),Z2404,(R u64 Z3219 64)⟩,⟨⟨Z794,Z4123,Z794,Z794⟩,Z1819,Z2617,Z3452⟩,⟨(R Z1022 u92 92),Z2057,Z2765,Z3719⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1331 90),(R u37 Z2278 37),(R u57 Z2924 57)⟩,⟨⟨Z678,Z4060,Z678,Z678⟩,(R u91 Z1592 91),(R u64 Z2451 64),(R u64 Z3273 64)⟩,⟨⟨(R u1 Z817 1),Z4139,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1880 37),Z2654,Z3514⟩,⟨Z1086,Z2140,Z2794,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),Z2197,Z2832⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,Z1476,Z2347,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z733 71),Z4087,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3339⟩,⟨⟨Z930,(R Z4159 u60 60),Z930,Z930⟩,(R u101 Z1937 101),Z2688,Z3620⟩⟩,⟨⟨⟨Z261,Z3879,Z261,Z261⟩,Z1187,Z2236,(R u64 Z2867 64)⟩,⟨⟨Z571,Z3993,Z571,Z571⟩,(R u90 Z1527 90),Z2373,(R u121 Z3150 121)⟩,⟨⟨Z769,(R Z4111 u60 60),Z769,Z769⟩,Z1755,Z2573,Z3424⟩,⟨Z996,Z2029,(R u101 Z2736 101),Z3675⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3933 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1222,Z2264,(R Z2910 u128 128)⟩,⟨⟨Z635,(R Z4014 u60 60),Z635,Z635⟩,Z1555,Z2411,Z3251⟩,⟨⟨Z798,(R Z4127 u60 60),Z798,Z798⟩,Z1844,Z2621,Z3464⟩,⟨Z1032,(R u57 Z2070 57),Z2771,Z3733⟩⟩,⟨⟨⟨Z386,Z3955,Z386,Z386⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2310 101),(R u57 Z2928 57)⟩,⟨⟨Z694,Z4064,Z694,Z694⟩,Z1606,Z2465,(R u64 Z3280 64)⟩,⟨⟨Z865,Z4143,Z865,Z865⟩,(R u101 Z1892 101),Z2663,Z3530⟩,⟨Z1100,Z2144,Z2799,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3792,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1111,(R Z2164 u122 122),Z2805⟩,⟨⟨Z441,Z3960,Z441,Z441⟩,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2325,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z702,Z4070,Z702,Z702⟩,(R u64 Z1619 64),Z2476,Z3319⟩,⟨⟨(R u90 Z901 90),Z4148,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1905,Z2677,Z3586⟩⟩,⟨⟨⟨Z161,Z3837,Z161,Z161⟩,(R u71 Z1163 71),(R Z2219 u123 123),Z2839⟩,⟨⟨(R u91 Z529 91),Z3979,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1500,Z2359,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z745 71),(R Z4097 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1724,(R (R Z2537 u81 81) u97 97),Z3373⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z4164,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u37 (R u7 Z1962 7) 37),Z2693,Z3652⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3895,(R u66 Z286 66),(R u66 Z286 66)⟩,Z1197,Z2252,Z2888⟩,⟨⟨Z585,Z3998,Z585,Z585⟩,Z1536,Z2382,Z3204⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,Z1787,(R Z2589 u122 122),Z3434⟩,⟨Z1006,Z2049,Z2753,Z3708⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3941,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1227,Z2269,(R u57 Z2917 57)⟩,⟨⟨Z657,Z4053,Z657,Z657⟩,Z1582,Z2420,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z803,Z4132,Z803,Z803⟩,Z1865,(R Z2644 u123 123),Z3486⟩,⟨Z1058,(R u121 Z2096 121),Z2783,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3808,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1124,(R Z2169 u122 122),Z2811⟩,⟨⟨(R u90 Z478 90),Z3966,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R Z1417 u26 26) u27 27) u60 60),Z2336,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z710 7),Z4074,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1635,(R Z2485 u128 128),Z3325⟩,⟨⟨(R u66 Z906 66),Z4152,(R u66 Z906 66),(R u66 Z906 66)⟩,(R u37 Z1914 37),Z2681,Z3595⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3868,(R u66 Z181 66),(R u66 Z181 66)⟩,(R u71 Z1171 71),Z2224,Z2850⟩,⟨⟨Z547,Z3985,Z547,Z547⟩,Z1508,Z2366,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z751 71),Z4104,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1735 u2 2),Z2562,Z3385⟩,⟨Z977,(R u101 (R u71 Z1988 71) 101),Z2700,Z3658⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3909,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1212,Z2256,Z2897⟩,⟨⟨(R Z597 u92 92),Z4007,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1541,Z2394,(R Z3209 u122 122)⟩,⟨⟨Z788,Z4120,Z788,Z788⟩,(R (R Z1814 u67 67) u97 97),Z2594,Z3445⟩,⟨Z1019,Z2054,Z2760,Z3715⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3948,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1232,Z2274,(R u57 Z2921 57)⟩,⟨⟨Z673,Z4057,Z673,Z673⟩,(R u91 Z1586 91),Z2435,(R u64 Z3267 64)⟩,⟨⟨Z807,Z4136,Z807,Z807⟩,Z1870,Z2650,Z3509⟩,⟨Z1076,Z2126,Z2791,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3823,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1129,Z2193,Z2824⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z3971,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,Z1470,Z2344,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4078,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1657 u92 92) u128 128),(R u57 Z2490 57),Z3333⟩,⟨⟨Z917,Z4156,Z917,Z917⟩,(R u101 Z1933 101),Z2685,Z3616⟩⟩,⟨⟨⟨Z186,Z3876,Z186,Z186⟩,Z1182,Z2230,Z2859⟩,⟨⟨Z568,Z3990,Z568,Z568⟩,Z1515,Z2370,(R u121 Z3143 121)⟩,⟨⟨Z761,Z4108,Z761,Z761⟩,Z1752,Z2566,Z3403⟩,⟨Z993,Z2011,(R u101 Z2729 101),Z3665⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1219,Z2261,(R Z2906 u128 128)⟩,⟨⟨Z605,Z4011,Z605,Z605⟩,(R u90 Z1545 90),Z2406,(R u64 Z3220 64)⟩,⟨⟨Z795,Z4124,Z795,Z795⟩,Z1839,Z2618,Z3454⟩,⟨Z1023,Z2060,Z2766,Z3721⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3952,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2299,(R u57 Z2925 57)⟩,⟨⟨Z685,Z4061,Z685,Z685⟩,(R u91 Z1597 91),Z2457,(R u64 Z3274 64)⟩,⟨⟨(R u1 Z821 1),Z4140,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 (R Z1888 u5 5) 37),Z2657,Z3515⟩,⟨Z1092,Z2141,Z2795,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1141 7),Z2200,Z2833⟩,⟨⟨Z497,Z3975,Z497,Z497⟩,(R Z1495 u89 89),Z2348,Z3105⟩,⟨⟨(R u71 Z736 71),Z4089,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3341⟩,⟨⟨(R Z943 u27 27),Z4160,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u101 Z1939 101),Z2689,Z3632⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,Z1193,Z2238,(R u64 Z2873 64)⟩,⟨⟨Z572,Z3994,Z572,Z572⟩,(R u90 Z1531 90),Z2374,Z3158⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,(R u66 Z1757 66),Z2580,Z3425⟩,⟨Z997,Z2030,(R u101 Z2738 101),Z3689⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3935,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1223,Z2265,(R Z2911 u128 128)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4015,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1556,Z2412,Z3252⟩,⟨⟨Z799,Z4128,Z799,Z799⟩,Z1845,Z2624,Z3467⟩,⟨Z1034,(R u57 Z2074 57),Z2772,Z3739⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3956,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2311 101),(R u57 Z2929 57)⟩,⟨⟨Z698,Z4065,Z698,Z698⟩,(R u64 Z1610 64),Z2466,(R u64 Z3284 64)⟩,⟨⟨Z868,(R Z4144 u60 60),Z868,Z868⟩,(R u101 Z1895 101),Z2666,Z3534⟩,⟨Z1101,Z2148,Z2801,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3801,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1113,(R Z2166 u122 122),Z2806⟩,⟨⟨Z444,Z3961,Z444,Z444⟩,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2329,(R u57 Z2951 57)⟩,⟨⟨Z703,Z4071,Z703,Z703⟩,(R u64 Z1624 64),Z2479,Z3321⟩,⟨⟨(R u66 Z902 66),Z4149,(R u66 Z902 66),(R u66 Z902 66)⟩,(R u37 Z1908 37),Z2678,Z3589⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3854,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u71 Z1165 71),(R Z2221 u123 123),Z2841⟩,⟨⟨(R u91 Z538 91),Z3980,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1502,Z2361,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z746 71),Z4099,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1726,Z2541,Z3375⟩,⟨⟨Z970,(R Z4165 u60 60),Z970,Z970⟩,(R u37 (R u7 Z1971 7) 37),Z2695,Z3653⟩⟩,⟨⟨⟨Z288,Z3897,Z288,Z288⟩,Z1199,Z2253,Z2889⟩,⟨⟨(R Z593 u92 92),Z4001,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u90 Z1537 90),Z2383,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,Z1788,(R Z2591 u122 122),Z3436⟩,⟨Z1012,Z2051,Z2754,Z3710⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3944,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1228,Z2271,(R u57 Z2918 57)⟩,⟨⟨Z661,Z4054,Z661,Z661⟩,Z1583,Z2427,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z804,Z4133,Z804,Z804⟩,Z1866,(R Z2646 u123 123),Z3488⟩,⟨(R (R Z1070 u69 69) u81 81),(R u121 Z2102 121),Z2784,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3809,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,Z1125,Z2170,Z2813⟩,⟨⟨Z479,Z3968,Z479,Z479⟩,Z1459,Z2339,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z716 7),Z4075,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1654 u92 92) u128 128),(R Z2486 u128 128),Z3327⟩,⟨⟨(R u90 (R u66 Z907 66) 90),Z4153,(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,(R u37 Z1915 37),Z2682,Z3613⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3873,(R u66 Z183 66),(R u66 Z183 66)⟩,(R u71 Z1172 71),Z2225,Z2855⟩,⟨⟨Z548,Z3987,Z548,Z548⟩,Z1509,Z2367,(R u121 Z3137 121)⟩,⟨⟨Z754,Z4105,Z754,Z754⟩,Z1749,Z2563,Z3386⟩,⟨Z978,(R u101 (R u71 Z1997 71) 101),(R u37 Z2703 37),Z3660⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3915,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1213,Z2257,Z2898⟩,⟨⟨(R Z598 u92 92),Z4008,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1542,Z2395,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z790,Z4121,Z790,Z790⟩,(R (R Z1817 u67 67) u97 97),Z2615,Z3446⟩,⟨(R Z1020 u92 92),Z2055,Z2762,Z3716⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),Z2275,(R u57 Z2922 57)⟩,⟨⟨Z675,Z4058,Z675,Z675⟩,Z1588,Z2437,(R u64 Z3268 64)⟩,⟨⟨Z809,(R Z4137 u60 60),Z809,Z809⟩,(R u37 Z1873 37),Z2651,Z3510⟩,⟨Z1079,Z2138,Z2792,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),Z2194,Z2830⟩,⟨⟨(R u90 Z485 90),Z3972,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1471,Z2345,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4079,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1658 u92 92) u128 128),(R u57 Z2493 57),Z3335⟩,⟨⟨Z921,Z4157,Z921,Z921⟩,(R u101 Z1934 101),Z2686,Z3617⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,Z1183,Z2232,(R u64 Z2861 64)⟩,⟨⟨Z569,Z3991,Z569,Z569⟩,Z1516,Z2371,(R u121 Z3144 121)⟩,⟨⟨Z762,Z4109,Z762,Z762⟩,(R u66 Z1753 66),Z2567,Z3408⟩,⟨Z994,Z2022,(R u101 Z2732 101),Z3666⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3929,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1220,Z2262,(R Z2907 u128 128)⟩,⟨⟨Z609,Z4012,Z609,Z609⟩,Z1550,Z2407,(R u64 Z3221 64)⟩,⟨⟨Z796,Z4125,Z796,Z796⟩,Z1842,Z2619,Z3458⟩,⟨Z1025,Z2064,Z2768,Z3722⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3953,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2304 101),(R u57 Z2926 57)⟩,⟨⟨Z688,(R Z4062 u60 60),Z688,Z688⟩,(R u91 Z1598 91),Z2462,(R u64 Z3278 64)⟩,⟨⟨Z833,Z4141,Z833,Z833⟩,(R u101 Z1889 101),Z2659,Z3527⟩,⟨Z1095,Z2142,Z2796,Z3780⟩⟩⟩,⟨⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u7 Z1148 7),Z2203,Z2834⟩,⟨⟨Z500,Z3976,Z500,Z500⟩,(R Z1496 u89 89),Z2349,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z739 71),Z4091,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3351⟩,⟨⟨(R u91 Z948 91),Z4161,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u101 Z1940 101),Z2690,Z3635⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3881,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1194,Z2241,Z2875⟩,⟨⟨Z577,Z3995,Z577,Z577⟩,(R u90 Z1532 90),Z2375,Z3183⟩,⟨⟨Z771,Z4113,Z771,Z771⟩,(R u66 Z1758 66),Z2583,Z3427⟩,⟨Z1000,Z2033,(R u101 Z2740 101),Z3690⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3937,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1224,Z2266,(R u57 Z2914 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4016,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1557,Z2414,Z3253⟩,⟨⟨Z800,Z4129,Z800,Z800⟩,Z1849,Z2627,Z3472⟩,⟨Z1038,(R u57 Z2076 57),Z2773,Z3752⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z3957 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1384 91),(R u101 Z2313 101),(R u121 Z2939 121)⟩,⟨⟨Z699,Z4067,Z699,Z699⟩,(R u64 Z1613 64),Z2468,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨Z871,Z4145,Z871,Z871⟩,(R u101 Z1896 101),Z2674,Z3536⟩,⟨Z1102,Z2150,Z2802,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3803,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1120,(R Z2167 u122 122),Z2807⟩,⟨⟨Z447,Z3964,Z447,Z447⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2330,(R u57 Z2952 57)⟩,⟨⟨Z704,Z4072,Z704,Z704⟩,Z1627,(R Z2482 u128 128),Z3322⟩,⟨⟨(R u90 (R u66 Z904 66) 90),(R Z4150 u60 60),(R u90 (R u66 Z904 66) 90),(R u90 (R u66 Z904 66) 90)⟩,(R u37 Z1910 37),Z2679,Z3591⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3861,(R u66 Z178 66),(R u66 Z178 66)⟩,(R u71 Z1167 71),(R Z2222 u123 123),Z2843⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z3983,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1503,Z2362,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z748 71),Z4101,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,Z2559,Z3382⟩,⟨⟨Z973,(R Z4166 u60 60),Z973,Z973⟩,(R u37 (R u7 Z1973 7) 37),Z2696,Z3654⟩⟩,⟨⟨⟨Z293,Z3899,Z293,Z293⟩,Z1200,Z2254,Z2891⟩,⟨⟨(R Z595 u92 92),Z4002,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u90 Z1538 90),Z2388,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z783,Z4118,Z783,Z783⟩,Z1799,(R Z2592 u122 122),Z3437⟩,⟨(R Z1017 u92 92),Z2052,Z2757,Z3712⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3945,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1229,Z2272,(R u57 Z2919 57)⟩,⟨⟨Z667,Z4055,Z667,Z667⟩,(R u91 Z1584 91),Z2430,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z805,Z4134,Z805,Z805⟩,Z1867,Z2647,Z3501⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2112 u73 73) u97 97),Z2788,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3820,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,Z1126,Z2191,Z2817⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z3969,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,Z1461,Z2341,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z719 7),(R Z4076 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1655 u92 92) u128 128),(R Z2487 u128 128),Z3328⟩,⟨⟨(R u90 Z908 90),Z4154,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1931,Z2683,Z3614⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,(R u71 Z1174 71),Z2227,Z2856⟩,⟨⟨Z549,Z3988,Z549,Z549⟩,Z1510,Z2368,(R u121 Z3138 121)⟩,⟨⟨Z758,Z4106,Z758,Z758⟩,Z1750,Z2564,Z3388⟩,⟨Z991,(R u101 (R u71 Z1999 71) 101),(R u37 Z2710 37),Z3661⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3921,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1215,Z2259,Z2901⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,(R u90 Z1543 90),Z2401,Z3211⟩,⟨⟨Z791,Z4122,Z791,Z791⟩,Z1818,Z2616,Z3451⟩,⟨(R Z1021 u92 92),Z2056,Z2764,Z3718⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3950,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),Z2276,(R u57 Z2923 57)⟩,⟨⟨Z676,Z4059,Z676,Z676⟩,Z1589,(R u64 Z2443 64),(R u64 Z3272 64)⟩,⟨⟨Z810,Z4138,Z810,Z810⟩,(R u37 Z1879 37),Z2653,Z3512⟩,⟨Z1083,Z2139,Z2793,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),Z2195,Z2831⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z3973,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,Z1472,Z2346,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z728,Z4085,Z728,Z728⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2497 57),Z3337⟩,⟨⟨Z924,Z4158,Z924,Z924⟩,(R u101 Z1936 101),Z2687,Z3619⟩⟩,⟨⟨⟨Z247,Z3878,Z247,Z247⟩,Z1184,Z2234,Z2862⟩,⟨⟨Z570,Z3992,Z570,Z570⟩,Z1520,Z2372,(R u121 Z3149 121)⟩,⟨⟨Z764,Z4110,Z764,Z764⟩,(R u66 Z1754 66),Z2568,Z3410⟩,⟨Z995,Z2028,(R u101 Z2734 101),Z3670⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3931,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1221,Z2263,(R Z2909 u128 128)⟩,⟨⟨(R Z621 u5 5),Z4013,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,Z2409,Z3237⟩,⟨⟨Z797,(R Z4126 u60 60),Z797,Z797⟩,Z1843,Z2620,Z3463⟩,⟨Z1028,(R u57 Z2067 57),Z2770,Z3724⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3954,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2307 101),(R u57 Z2927 57)⟩,⟨⟨Z692,Z4063,Z692,Z692⟩,Z1603,Z2463,(R u64 Z3279 64)⟩,⟨⟨Z864,Z4142,Z864,Z864⟩,(R u101 Z1891 101),Z2660,Z3528⟩,⟨Z1098,Z2143,Z2797,Z3782⟩⟩⟩,⟨⟨⟨⟨Z158,Z3833,Z158,Z158⟩,Z1151,Z2207,Z2836⟩,⟨⟨(R Z519 u27 27),(R Z3977 u60 60),(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1498 u89 89),Z2356,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z740 71),Z4093,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1712,(R u121 Z2519 121),Z3352⟩,⟨⟨(R u91 Z952 91),(R Z4162 u60 60),(R u91 Z952 91),(R u91 Z952 91)⟩,(R u101 Z1941 101),Z2691,Z3644⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3888,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1195,Z2250,Z2882⟩,⟨⟨Z579,(R Z3996 u60 60),Z579,Z579⟩,(R u90 Z1533 90),Z2377,Z3193⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,Z1765,Z2586,Z3432⟩,⟨Z1002,Z2035,(R u101 Z2742 101),Z3696⟩⟩,⟨⟨⟨Z334,Z3939,Z334,Z334⟩,Z1225,Z2267,(R u57 Z2915 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4050,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u91 Z1580 91),Z2415,Z3257⟩,⟨⟨Z801,Z4130,Z801,Z801⟩,Z1852,(R Z2641 u123 123),Z3477⟩,⟨Z1041,(R u57 Z2080 57),Z2780,Z3754⟩⟩,⟨⟨⟨Z410,Z3958,Z410,Z410⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨⟨Z700,Z4068,Z700,Z700⟩,(R u64 Z1615 64),Z2470,Z3317⟩,⟨⟨Z877,Z4146,Z877,Z877⟩,(R u101 Z1901 101),Z2675,Z3540⟩,⟨Z1103,Z2154,Z2803,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
