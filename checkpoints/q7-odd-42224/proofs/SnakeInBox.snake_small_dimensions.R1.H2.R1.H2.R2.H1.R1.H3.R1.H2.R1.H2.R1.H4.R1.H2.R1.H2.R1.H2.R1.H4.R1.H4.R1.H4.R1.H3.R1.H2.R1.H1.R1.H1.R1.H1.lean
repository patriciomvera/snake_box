import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2487461 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104465886920854) (lf 68727060930667) (lf 12080611380)) (node (lf 46730922074131) (lf 106115691421873) (lf 17114816699) (lf 14362312790)) (node (lf 14966579355) (lf 8855446076609906966728) (lf 3506487) (lf 14966579355)) (node (lf 102815948431523) (lf 140202833862815) (lf 11543830572) (lf 102815948431523))) (node (node (lf 13221568645) (lf 35738222026797) (lf 69826438324327) (lf 12885590080)) (node (lf 47830836387863) (lf 125907840311429) (lf 70927023841377) (lf 139654083887216)) (node (lf 123708011454617) (lf 999917328870719638) (lf 3342667) (lf 123708011454617)) (node (lf 12819226791) (lf 8634112179769926238370) (lf 1106044) (lf 12819226791))) (node (node (lf 10268778629) (lf 103915996946589) (lf 141303419363565) (lf 16107724912)) (node (lf 84122774184073) (lf 8560262138234951729288) (lf 141303956119745) (lf 84122774184073)) (node (lf 12148121765) (lf 136904298930391) (lf 3473761) (lf 12148121765)) (node (lf 132504104607917) (lf 1071983720075411622) (lf 94568469331996) (lf 132504104607917))) (node (node (lf 927837191354318982) (lf 140200686117047) (lf 1024101) (lf 16107823216)) (node (lf 87421711769747) (lf 778319) (lf 3260687) (lf 87421711769747)) (node (lf 8486322024707295297670) (lf 53332555817045) (lf 3449251) (lf 8486322024707295297670)) (node (lf 103366241173668) (lf 15638257865) (lf 11543412780) (lf 103366241173668)))) (node (node (node (lf 1597573) (lf 66524279136281) (lf 68727060930637) (lf 13087719478)) (node (lf 46732801187861) (lf 1153027620231151792) (lf 1720445434923434078) (lf 131956428636256)) (node (lf 35736342732825) (lf 12544200349672429617172) (lf 3391803) (lf 35736342732825)) (node (lf 59926672416781) (lf 9371954918371161129118) (lf 12886007872) (lf 59926672416781))) (node (node (lf 13221798021) (lf 68723839311925) (lf 140203773452463) (lf 126456722931776)) (node (lf 118207768879251) (lf 127008023060679) (lf 70927023743041) (lf 118207768879251)) (node (lf 8265006124671490523280) (lf 48934106603545) (lf 3424597) (lf 8265006124671490523280)) (node (lf 35737416622125) (lf 1062975421309026468) (lf 98966247473176) (lf 35737416622125))) (node (node (lf 13490069641) (lf 35738356244527) (lf 9445818464106941382832) (lf 1597564)) (node (lf 119307280507017) (lf 1925325) (lf 1157561459784024256) (lf 119307280507017)) (node (lf 15369281669) (lf 136903762043033) (lf 3359079) (lf 15369281669)) (node (lf 8855301943827497320592) (lf 66528037642343) (lf 105563585773596) (lf 8855301943827497320592))) (node (node (lf 10805715081) (lf 140200551833775) (lf 827445) (lf 15033172052)) (node (lf 1286173) (lf 1827023) (lf 3408153) (lf 1286173)) (node (lf 15637815463) (lf 68725987057741) (lf 3391869) (lf 15637815463)) (node (lf 103366241058964) (lf 16712016101) (lf 102266661453876) (lf 103366241058964)))) (node (node (node (lf 1597587) (lf 1531963) (lf 132507057823949) (lf 136351656640566)) (node (lf 86321931657349) (lf 565315) (lf 141304358887615) (lf 131956697071716)) (node (lf 53330676293657) (lf 1540279456911376406) (lf 3440961) (lf 53330676293657)) (node (lf 7449468971) (lf 106390194929471084095471648) (lf 14362402902) (lf 7449468971))) (node (node (lf 581639) (lf 68723570810909) (lf 1974385) (lf 139650862661696)) (node (lf 118209782145171) (lf 1646665) (lf 70926889394241) (lf 118209782145171)) (node (lf 12013854883) (lf 66526426882121) (lf 3490135) (lf 12013854883)) (node (lf 62126769446957) (lf 1612349146718330918) (lf 10201235480) (lf 62126769446957))) (node (node (lf 9887797112474236461060) (lf 35738356211743) (lf 1859795) (lf 123158724870216)) (node (lf 972865490711134356) (lf 1053962173398220994) (lf 3350935) (lf 972865490711134356)) (node (lf 8412526040113556504708) (lf 136903761928345) (lf 3506535) (lf 8412526040113556504708)) (node (lf 12148170899) (lf 132506789404901) (lf 123155772080156) (lf 12148170899))) (node (node (lf 7674638256168252833928) (lf 1581121) (lf 141303956185305) (lf 16643981396)) (node (lf 4228128799) (lf 62128917192781) (lf 3277083) (lf 4228128799)) (node (lf 96768164659336) (lf 53332690034775) (lf 3359103) (lf 96768164659336)) (node (lf 1396149973036613654) (lf 16175145161) (lf 13893009460) (lf 1396149973036613654)))) (node (node (node (lf 872488965) (lf 105016045559979) (lf 69826572574827) (lf 12483264570)) (node (lf 702645114753925252) (lf 1859779) (lf 1153061708313116862) (lf 136354877866086)) (node (lf 123708011454623) (lf 119311441649815) (lf 3408201) (lf 123708011454623)) (node (lf 16040468655) (lf 15504023779) (lf 16107233392) (lf 16040468655))) (node (node (lf 1630343) (lf 103916399665309) (lf 111225898279995991999184944) (lf 14362894422)) (node (lf 84628054144109948558278664) (lf 119310502125705) (lf 141304358969537) (lf 84628054144109948558278664)) (node (lf 11611185315) (lf 66526426865689) (lf 3342687) (lf 11611185315)) (node (lf 16174686383) (lf 1071984270166999238) (lf 131951596797976) (lf 16174686383))) (node (node (lf 1302673) (lf 69823216705583) (lf 1024121) (lf 13422788680)) (node (lf 1269787) (lf 14027432133) (lf 3178765) (lf 1269787)) (node (lf 15503581351) (lf 6241869851) (lf 3457393) (lf 15503581351)) (node (lf 12550824099) (lf 136905372803303) (lf 10469998620) (lf 12550824099))) (node (node (lf 10403111059) (lf 96718788228421268288241696) (lf 16712007896) (lf 125358687682646)) (node (lf 12819112095) (lf 101553901283135817486237712) (lf 3391789) (lf 12819112095)) (node (lf 127555161325704) (lf 69825498701855) (lf 3473791) (lf 127555161325704)) (node (lf 855784546461073558) (lf 16040943843) (lf 125356405981236) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 35737953558581) (lf 62129722712109) (lf 139650057355316)) (node (lf 29139004497941) (lf 141300197744829) (lf 16846119099) (lf 139652339056726)) (node (lf 12819095703) (lf 14698602707) (lf 3522871) (lf 12819095703)) (node (lf 1053937981860438178) (lf 140202699612375) (lf 12080701492) (lf 1053937981860438178))) (node (node (lf 10000375941) (lf 35738222026781) (lf 69826438324271) (lf 117660629778496)) (node (lf 47832447000599) (lf 918844288368394372) (lf 70927023841345) (lf 16644014200)) (node (lf 123708011454609) (lf 1777753) (lf 3178833) (lf 123708011454609)) (node (lf 16040452263) (lf 1062977070778040516) (lf 17046757502) (lf 16040452263))) (node (node (lf 110511187370117) (lf 864795044787617948) (lf 132507192107185) (lf 16643981379)) (node (lf 119307280507029) (lf 8560262142083443769480) (lf 141303419248833) (lf 119307280507029)) (node (lf 11611185285) (lf 123709622509721) (lf 3490145) (lf 11611185285)) (node (lf 12953460881) (lf 1908841) (lf 98966515908636) (lf 12953460881))) (node (node (lf 1140957193) (lf 105015911309487) (lf 1024085) (lf 1015887)) (node (lf 102814874558611) (lf 909391) (lf 3326223) (lf 102814874558611)) (node (lf 11208532105) (lf 53332555767885) (lf 3187075) (lf 11208532105)) (node (lf 103366241173652) (lf 136905372803301) (lf 125355869110316) (lf 103366241173652)))) (node (node (node (lf 1204359) (lf 35737953542169) (lf 68727060930605) (lf 12214501430)) (node (lf 86321931657363) (lf 1153027620231151776) (lf 1720445434923434046) (lf 136354475212896)) (node (lf 53328528777241) (lf 1761367) (lf 3350935) (lf 53328528777241)) (node (lf 90671650296583557193433100) (lf 1843297) (lf 13422878792) (lf 90671650296583557193433100))) (node (node (lf 7231862348606289805445) (lf 35738221912093) (lf 8855513644349823500462) (lf 131954281152576)) (node (lf 100615985504407) (lf 7896134315035445444742) (lf 70927023611969) (lf 100615985504407)) (node (lf 11208532131) (lf 53332287348809) (lf 3359063) (lf 11208532131)) (node (lf 62125695688749) (lf 1062977070777794724) (lf 100065759117336) (lf 62125695688749))) (node (node (lf 13490135177) (lf 35738356244511) (lf 9445818463007429755056) (lf 17047249022)) (node (lf 88520954912905) (lf 1794243) (lf 3227907) (lf 88520954912905)) (node (lf 99517413499013) (lf 136904298930377) (lf 3408231) (lf 99517413499013)) (node (lf 12282405043) (lf 62129454243913) (lf 13087506460) (lf 12282405043))) (node (node (lf 11879456905) (lf 140200551833759) (lf 696373) (lf 15301640276)) (node (lf 85837127663781805736280084) (lf 1958095) (lf 3424537) (lf 85837127663781805736280084)) (node (lf 15637733513) (lf 53332555702301) (lf 3416479) (lf 15637733513)) (node (lf 1499191) (lf 15638241481) (lf 105565196386356) (lf 1499191)))) (node (node (node (lf 1597603) (lf 34638576050203) (lf 132507057823917) (lf 12214829110)) (node (lf 99516339658901) (lf 1614019) (lf 141304358756543) (lf 136354743648356)) (node (lf 53330676293649) (lf 12617996333166656798742) (lf 3473729) (lf 53330676293649)) (node (lf 7449468967) (lf 106390194929471083827036192) (lf 15033491552) (lf 7449468967))) (node (node (lf 1122439) (lf 68723570745373) (lf 62129856946257) (lf 13423370312)) (node (lf 118209782210711) (lf 44535120437257) (lf 70926084087873) (lf 118209782210711)) (node (lf 15235113123) (lf 53332287332425) (lf 3539287) (lf 15235113123)) (node (lf 62125695672337) (lf 1612345848116068390) (lf 117657945423896) (lf 62125695672337))) (node (node (lf 9887797121270329483268) (lf 69823350956087) (lf 1859763) (lf 125357748158536)) (node (lf 972861642219094152) (lf 1679437) (lf 3449251) (lf 972861642219094152)) (node (lf 1368103) (lf 1117015867454570696) (lf 3285391) (lf 1368103)) (node (lf 12550856883) (lf 136904835916005) (lf 125354795368476) (lf 12550856883))) (node (node (lf 1812127763) (lf 35738356228145) (lf 140754200363224) (lf 1015892)) (node (lf 4228112411) (lf 62128917192777) (lf 3326235) (lf 4228112411)) (node (lf 127555161342116) (lf 69825498701915) (lf 3383707) (lf 127555161342116)) (node (lf 105015642841255) (lf 16712016073) (lf 12080283700) (lf 105015642841255)))) (node (node (node (lf 4630618117) (lf 9224227824150620029098) (lf 69826572574823) (lf 13087801408)) (node (lf 810733704834072708) (lf 1613893) (lf 1148555359906676926) (lf 15436054630)) (node (lf 88521223381137) (lf 999917878962176150) (lf 3195211) (lf 88521223381137)) (node (lf 11745452199) (lf 15369789603) (lf 16643981319) (lf 11745452199))) (node (node (lf 1122313) (lf 103916399599773) (lf 111225898279995991998988336) (lf 15033983072)) (node (lf 84628054252200188107210772) (lf 119310502109321) (lf 141304358904001) (lf 84628054252200188107210772)) (node (lf 12148056227) (lf 66526963769417) (lf 3375457) (lf 12148056227)) (node (lf 12953460909) (lf 1071984270166999206) (lf 136349643374616) (lf 12953460909))) (node (node (lf 1433745) (lf 69823216705567) (lf 991333) (lf 139651399532616)) (node (lf 50031738724379) (lf 15906480325) (lf 3195149) (lf 50031738724379)) (node (lf 15503646887) (lf 6376087579) (lf 3482023) (lf 15503646887)) (node (lf 12550824083) (lf 16175145191) (lf 139648446742556) (lf 12550824083))) (node (node (lf 14161207443) (lf 96718788228421268288176160) (lf 140754200363224) (lf 126458199326806)) (node (lf 14966595743) (lf 123709085524113) (lf 3359031) (lf 14966595743)) (node (lf 32438613270563) (lf 105785658223678075989245982) (lf 3506559) (lf 32438613270563)) (node (lf 104465887019174) (lf 16846282987) (lf 126455917625396) (lf 104465887019174))))) (node (node (node (node (lf 1204357) (lf 31339772813337) (lf 68727060930661) (lf 102266795671606)) (node (lf 46731190542357) (lf 141300197744817) (lf 14020102025498287898684) (lf 125359358771296)) (node (lf 14966841503) (lf 14430134419) (lf 3277113) (lf 14966841503)) (node (lf 1417261) (lf 140202699579551) (lf 12214919222) (lf 1417261))) (node (node (lf 11074183301) (lf 68723839311931) (lf 69826438291503) (lf 123158187999296)) (node (lf 84023517546408279781031942) (lf 1026932878448541828) (lf 70927023808625) (lf 139654620758136)) (node (lf 8265006124671624773784) (lf 53332287348821) (lf 3211601) (lf 8265006124671624773784)) (node (lf 16040583343) (lf 1062977070778040484) (lf 85772107743256) (lf 16040583343))) (node (node (lf 13490004101) (lf 1564735) (lf 141303419363505) (lf 16644595832)) (node (lf 88520954929289) (lf 12175328519692063703106) (lf 1157564758855909600) (lf 88520954929289)) (node (lf 12148056197) (lf 136903762043081) (lf 3514795) (lf 12148056197)) (node (lf 16174817457) (lf 62129454243941) (lf 100066027552796) (lf 16174817457))) (node (node (lf 5435957257) (lf 105015911309471) (lf 1024053) (lf 1695868)) (node (lf 120409073885339) (lf 1712335) (lf 3277079) (lf 120409073885339)) (node (lf 15637733541) (lf 68725987057749) (lf 3219847) (lf 15637733541)) (node (lf 99517749035156) (lf 16175145189) (lf 11543740460) (lf 99517749035156)))) (node (node (node (lf 1335431) (lf 66524816023577) (lf 62129722466349) (lf 123157516910646)) (node (lf 99516071190675) (lf 1153027620231053472) (lf 1720445434923302974) (lf 15033401440)) (node (lf 53330676293661) (lf 1540282755513507910) (lf 3375425) (lf 53330676293661)) (node (lf 130304812916909) (lf 106390194929471084095537232) (lf 688135) (lf 130304812916909))) (node (node (lf 73735) (lf 68723839311917) (lf 9372026984762365821102) (lf 136352327729216)) (node (lf 118209782161559) (lf 8486430125394151096454) (lf 70926889525345) (lf 118209782161559)) (node (lf 11476967587) (lf 66526963769431) (lf 3424599) (lf 11476967587)) (node (lf 62126769446959) (lf 1892455) (lf 105563317338136) (lf 62126769446959))) (node (node (lf 7379382255801213173892) (lf 69823350956091) (lf 2056419) (lf 13422461000)) (node (lf 119307817394325) (lf 1925315) (lf 3285391) (lf 119307817394325)) (node (lf 125906229502117) (lf 123709622395033) (lf 3424615) (lf 125906229502117)) (node (lf 12550840499) (lf 66527500755017) (lf 10469670940) (lf 12550840499))) (node (node (lf 11879587985) (lf 7084410014100092207262) (lf 2039929) (lf 15435874388)) (node (lf 85837127663781805736230924) (lf 1712209) (lf 3522841) (lf 85837127663781805736230924)) (node (lf 15637815461) (lf 68725987057693) (lf 3473789) (lf 15637815461)) (node (lf 1396149973103861798) (lf 136905372803273) (lf 13087703092) (lf 1396149973103861798)))) (node (node (node (lf 873787397950718084) (lf 1414164371881812010) (lf 1080994218401956012) (lf 13087752250)) (node (lf 99516071190661) (lf 1630403) (lf 1153061709118554302) (lf 15301836900)) (node (lf 88521357631641) (lf 119311441748119) (lf 3506497) (lf 88521357631641)) (node (lf 11879702695) (lf 106390194929469984315408416) (lf 15301927012) (lf 11879702695))) (node (node (lf 1237127) (lf 106115557187765) (lf 62129722695761) (lf 688195)) (node (lf 7895918115861830975622) (lf 99135754527527676485877768) (lf 141304358969585) (lf 7895918115861830975622)) (node (lf 8338730055520019054755) (lf 53332287332377) (lf 3539291) (lf 8338730055520019054755)) (node (lf 62126769446929) (lf 13208364209916567142438) (lf 123155503644696) (lf 62126769446929))) (node (node (lf 918828892453707908) (lf 69823350956079) (lf 1728691) (lf 131954818023496)) (node (lf 972865490711134344) (lf 5436448837) (lf 3547567) (lf 972865490711134344)) (node (lf 12282290339) (lf 1008925627905540248) (lf 3375473) (lf 12282290339)) (node (lf 12282388643) (lf 128108608659657) (lf 126454307012636) (lf 12282388643))) (node (node (lf 10134659219) (lf 35737953509409) (lf 17181909224) (lf 17046683732)) (node (lf 6375596055) (lf 53331750363153) (lf 3391773) (lf 6375596055)) (node (lf 127554490237064) (lf 69825498701911) (lf 3408255) (lf 127554490237064)) (node (lf 100617327796375) (lf 9150666052579048063176) (lf 117659824472116) (lf 100617327796375)))) (node (node (node (lf 10000343173) (lf 9224227824150620029082) (lf 62129856897071) (lf 109964048269376)) (node (lf 1237015) (lf 55531042054213) (lf 2105473) (lf 136355548954736)) (node (lf 106113677861009) (lf 972895731106496662) (lf 3244363) (lf 106113677861009)) (node (lf 12819226795) (lf 15772475619) (lf 16644104312) (lf 12819226795))) (node (node (lf 40133852274697) (lf 106115557138605) (lf 111225898279995991730552880) (lf 15302418532)) (node (lf 84628054252200188107210760) (lf 7969930299079227113608) (lf 141303956250849) (lf 84628054252200188107210760)) (node (lf 15369281699) (lf 53332287234073) (lf 3408225) (lf 15369281699)) (node (lf 11879686289) (lf 1044962122311188646) (lf 10201563160) (lf 11879686289))) (node (node (lf 1302663) (lf 106115691372719) (lf 991317) (lf 688207)) (node (lf 10404368998033204142098) (lf 14832738445) (lf 3162383) (lf 10404368998033204142098)) (node (lf 127005875298467) (lf 1558297154291458074) (lf 3252619) (lf 127005875298467)) (node (lf 1482805) (lf 136904835915977) (lf 102266124582956) (lf 1482805))) (node (node (lf 7748434236364146507923) (lf 96718788228421268019740704) (lf 17114816747) (lf 131955757547606)) (node (lf 10671579287) (lf 132505178546321) (lf 3408183) (lf 10671579287)) (node (lf 58827831877675) (lf 140202833862871) (lf 3539327) (lf 58827831877675)) (node (lf 104465887019158) (lf 16040943787) (lf 131953475846196) (lf 104465887019158))))) (node (node (node (node (lf 1335429) (lf 35737953558553) (lf 62129722662957) (lf 105565330604086)) (node (lf 46730922074117) (lf 869299194305052832) (lf 2089087) (lf 126458870415456)) (node (lf 35736342749209) (lf 981902380672499858) (lf 3359035) (lf 35736342749209)) (node (lf 59927477755949) (lf 8265145767599913156766) (lf 12483354682) (lf 59927477755949))) (node (node (lf 13221666949) (lf 35738221977629) (lf 140203773485287) (lf 125357211287616)) (node (lf 100615582834835) (lf 56630687899719) (lf 70927023743073) (lf 17046683772)) (node (lf 8265006124671624773776) (lf 48934106603593) (lf 3391829) (lf 8265006124671624773776)) (node (lf 1450033) (lf 1044961022799544484) (lf 94568200896536) (lf 1450033))) (node (node (lf 10268844169) (lf 35738356244535) (lf 141303419347121) (lf 1015875)) (node (lf 119307817394327) (lf 1679555) (lf 1157564758318907584) (lf 119307817394327)) (node (lf 15369412773) (lf 119311441666201) (lf 3539297) (lf 15369412773)) (node (lf 16174686353) (lf 57731273498697) (lf 102265050841116) (lf 16174686353))) (node (node (lf 10805715085) (lf 140200551866551) (lf 827477) (lf 14362001492)) (node (lf 981886983952629915) (lf 1695943) (lf 3375385) (lf 981886983952629915)) (node (lf 11879637129) (lf 53332555767837) (lf 3375485) (lf 11879637129)) (node (lf 846776247694688404) (lf 136904835899593) (lf 100067638165556) (lf 846776247694688404)))) (node (node (node (lf 1335443) (lf 11511308769138242404404) (lf 132507057873125) (lf 131953610063926)) (node (lf 99516339626131) (lf 1153027620096835744) (lf 14093889002892771967038) (lf 126459138850916)) (node (lf 53328528744465) (lf 1540282755513507862) (lf 3408193) (lf 53328528744465)) (node (lf 8707709976289488486564) (lf 106390194929471084095537184) (lf 1106004) (lf 8707709976289488486564))) (node (node (lf 188423) (lf 68723839311901) (lf 9372022478413690945710) (lf 12885917760)) (node (lf 100615985488019) (lf 8486466157489704943750) (lf 70926889525313) (lf 100615985488019)) (node (lf 11476983971) (lf 53332287348761) (lf 3473751) (lf 11476983971)) (node (lf 35737416605713) (lf 1612349146718330950) (lf 109961363914776) (lf 35737416605713))) (node (node (lf 1155085) (lf 35738356211759) (lf 2056371) (lf 117661166649416)) (node (lf 720660063086346376) (lf 1925339) (lf 3326211) (lf 720660063086346376)) (node (lf 125906229436549) (lf 136904298930329) (lf 3457383) (lf 125906229436549)) (node (lf 12148170915) (lf 62129454227529) (lf 117658213859356) (lf 12148170915))) (node (node (lf 14027071633) (lf 9371810785588751483038) (lf 13872528070709319761976) (lf 16107044948)) (node (lf 121508719730837) (lf 53331750395977) (lf 3195163) (lf 121508719730837)) (node (lf 15637717129) (lf 1826911) (lf 3506557) (lf 15637717129)) (node (lf 1396149973103861782) (lf 16712081641) (lf 109963242962996) (lf 1396149973103861782)))) (node (node (node (lf 1089541) (lf 1414164371881811994) (lf 1957999) (lf 12482936890)) (node (lf 99516339626117) (lf 1728707) (lf 1153061709118423230) (lf 139653278580836)) (node (lf 106113677910169) (lf 122610110881943) (lf 3522881) (lf 106113677910169)) (node (lf 12819243183) (lf 9445746396616225063072) (lf 15436144742) (lf 12819243183))) (node (node (lf 1368199) (lf 103916399665325) (lf 111225898279995991999184976) (lf 1597524)) (node (lf 1253401) (lf 119310502125765) (lf 141304358969569) (lf 1253401)) (node (lf 1351717) (lf 48933972287513) (lf 3211615) (lf 1351717)) (node (lf 12953460911) (lf 131407143526599) (lf 125354526933016) (lf 12953460911))) (node (node (lf 9961593105864873607174) (lf 69823216705591) (lf 137454121795762) (lf 136352864600136)) (node (lf 972865490711117960) (lf 6241787981) (lf 3383707) (lf 972865490711117960)) (node (lf 12282355879) (lf 1117015867454455960) (lf 3408241) (lf 12282355879)) (node (lf 12282388627) (lf 15638257893) (lf 136349911810076) (lf 12282388627))) (node (node (lf 14161191059) (lf 96718788228421268288241712) (lf 17181909208) (lf 123159664394326)) (node (lf 10805829783) (lf 62128917192721) (lf 3522845) (lf 10805829783)) (node (lf 127555161342088) (lf 53332690001951) (lf 3441023) (lf 127555161342088)) (node (lf 105015642742935) (lf 16040960235) (lf 123157382692916) (lf 105015642742935)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 69826572574767) (lf 13893107776)) (node (lf 30238247673875) (lf 125907571875973) (lf 70927023841393) (lf 16107143280)) (node (lf 123705863905425) (lf 999917878962077846) (lf 3260747) (lf 123705863905425)) (node (lf 16040452267) (lf 15504007331) (lf 1015815) (lf 16040452267))) (node (node (lf 9731907717) (lf 106115557138589) (lf 111225898279994892218925104) (lf 15436636262)) (node (lf 84628054252200188107194376) (lf 8560226109437932765320) (lf 141303956250817) (lf 84628054252200188107194376)) (node (lf 99517413499043) (lf 66526426767385) (lf 3440993) (lf 99517413499043)) (node (lf 16174686381) (lf 1071984270166769830) (lf 139648178307096) (lf 16174686381))) (node (node (lf 1433735) (lf 106115691372703) (lf 991285) (lf 1695828)) (node (lf 10404369013426501148690) (lf 663631) (lf 3211535) (lf 10404369013426501148690)) (node (lf 127005875364007) (lf 14967070875) (lf 3375481) (lf 127005875364007)) (node (lf 103915996881045) (lf 16712016103) (lf 13087637548) (lf 103915996881045))) (node (node (lf 1220629) (lf 96718788228420168508112928) (lf 17114816731) (lf 136353804124246)) (node (lf 12819095707) (lf 132506252353681) (lf 3424567) (lf 12819095707)) (node (lf 58827831894059) (lf 123710025162911) (lf 10470088732) (lf 58827831894059)) (node (lf 100617260679318) (lf 1941613) (lf 136351522422836) (lf 100617260679318))))))
set_option maxRecDepth 524288 in
private def p2487461 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4a214ac039052904be01b812e855f0b9c15742ab85ce0aaa0cfc2e7033d004e00982d080130024168401180220b4200ac6410029182631d80148bdb192400a45df8c8a00522e5c609002915ae30d80148acb17b400a45638c7200522adc63f002915662e580148a9f18f400a45458c96005229ac5df0029142e319801485970b2c00a4295852a005214bc29700290b1e163801485270a4c00a429985320052279c50b09e5146e2b2851a89b7159426d40578ac6015a284c56b0a1114c62a2853089bb156c2ac442f8ab6153a1aec53506b9015e26e8056885700243ba42a58e460a921bdc3290fa50c06253875c82530a5409442f983a61d3a16fc2df05f10ba6170837a814b00bc05242e584ce1c6207dc2e901f50a8e14982a2809b00cc026419b85ca0c0205ac035016904be0cd812e85d70bac2154161806e05821c4c2e907110c1e14b8306885b0bac21643a185320e821c3c2e9070d0abe14a82ae85570a5415542ad85d610ba0cfc2950559060e0cf81828f6f00cc3db410185d204023eac41b07611f4e051830e89c3138402b47198902126a2b9c03f02e1141e2b9850680db01b438c47d1816207f20c0c18104351f3e0de806085bb010406a4023808e1d9c06b82dd004601523e6c0b303f91f2e056831e83f300d401b81f88f93011c067455382a607b2270c55309c11f1e17582e7077d1d160fe81fb01561d123e2c15703f51f0e04e830e84bb097c12e80608e1700dc01c83be8933070c38543fb8932125c175844f07f607ec0ad842a84d709a413580608f8302b406a4767808e01c21fec0450ecd060e1fe81828f7f05241d247bd809205da3ddc4a1091914b6051810b061e134e1c784d30a591ee618e831f06060e223dbc069003a032c02645218f4e1a9a162c52105890fb623c847707da131a3dac0bd0d5209fa3d9c46b0ce91ec63c686748e2f07fc0fe81a10e2d1ebe0fc816303c91eb60e581e48f5708fc0f447a986de0c823d3c4630ce91e961a084768f470d1416c47a1897e1aaa3cfc0a303dd1e761f483a68f370a9c1d9479982aa1b923cbc10b0729158619e878489db08f40f044eb8ac213aa26ac4d509d9137e26f80568f2b0a9c1d7479388be180a3c8c2f900ae148c2b184dc8f1f056c0fd478d88ce1a5a3c5c07503c51e260a381e08f0f117435243d187a20e923c2c2f307291e0e05881fe8f03088c08482788eff02b418e477d866a044405d429d86ce0ccc14e83088ef70f5c1d24779815a07f2062c0c502e1147e0aa81fa899b0b14266851e8eef0a7c1d346a98d5213aa3bac14902ea0e941d382db00420a8a3b9c0ad03fd1dc619f846e85530e6415483d507791dbe1eb81728a5715cc295476d823a070c146476b846a1be23b4c3e90ecf05240ba40fb81f601b40304765815601823b1c25304ed1d861fd84568ebf06e4030444b87e2112a3aec41b06ea123a094c2af07c20aaa092c12500b204a2080c10106be0e223adc1a3033205da294c5610a511d6612b81ee886f106c21b451b8a360b123abc23704391d56110861886fb0df424b4139827205c23a9c37509191d4613381fc8e9f055c13181f88def0fcc37b474d88c616f23a5c45d0cd10e4622c867286b30d6c1ac83908e931b542b3474782ee04ac0bc474582ae01823a1c5f30e83118c300473f88d61194339472f8e5e17fa396c72d0bf317cc23385f88e7b04f40ba473b87320e8a27ac56b09e91ce60a081bf02f11cde13581fc8e6b056c0ba4733893a11d2398c18d03911cbe23586708e5b11a4235866a8e570d4423c472982aa07540ff472788ba1882392c0150e470a4c14a82c08e43116c38fc45d0cd51c0e38186928e3b055c12e82008e3705540ea81f88e33065c38bc0f900c11c562f5871388d61882386c45b0e191c460db815702ed1c3e22f87088e1b117c2fc44f789aa13da385c1b700c11c2622e85f28e0f116c381470582760782381c4670ce11c061a882d987e611e2152c2c305820b6415244d389a614fa37dc3510df513be2b284ee89f315ac27c46ff88ce16c237ec1d1011a078a36ec3950a4f1b7429346fb87ce11e235bc6b709e91be60e681e08def0d4423d46378c6e005237ac3510ce118562c7865f00c1161e30a858700291bce0a381e88de319a433a84b70ce11bbe1a883470cfd1bb61f4847a8dd71224374c6d50a7513ee27d857309cd1b9e02b82c509be159428d46e583f607fc08180b48dc70f4c23a46e1871e1b7e28a85438a8a150a2b4c5690dbb15ac29e46db8cb2118c32646bf8daa15522b8c6bf0ae115362b0854c8db30d2436b450389aa140a36bc3e908f11b562b985708d8f1b1c24546d38a9a15842bb46d1839607f2367c39907ae0eea26bc4d70a560c3a366c375071d1b2e2bb84ff8ac213fa364c1cb02b607ec1de83bf073a069421646c7861e1b162bb86c38ac214b2360c3e908e91afe2b9850c89c7054c1d844d180ae134427146bd86da0e3a35dc0470b5d04be09781608d730d2432746b78ad6143a35ac50f0d6715ac2b446b1828e07922a4c5730a911abe28686ad8ae613ea355c3ef08e91aa62b085108abb11ac2f7451789aa145a28ec45d0c99132e2b5852684db016402d826c8003000416284cb0aba1472267c00109a2133a1b5c3db02b605da166c2cd00290bc6178836b0729080e10182070b51) (q (ReplayFast.packedGroup 6 0x13c406e821681fb03f405a422983aa05740ff415183aa0a5205ec4b109661a7a035c17300d605d2041c15b07be11e42ca8319010602f40fd820108a6075401a83bd052a20c43b4872c817b0f7c23c81510ffe056c0d28227077a00e4155883106a205d40bb86e5088a02f2113c7ff02b60f7c1db88370ba611140bb415182b60f7c40983bb0e160aac22983510dc9020e18c859507be11e40ad87c7000a002c00781d703fe07ec081808310260eec418839902ea05dc0a881970f9d020e0ad81d703f609140ff80a70206027400583190b2a0f7c23c83230ffe12743e384910eb612f425f875f06d600ec41883bd073208a42fb80830bf102e623086008107020c37f85b68107089c0858083017213ac28885a4844f08c4113862e8b4b042c2d286270b93118431745a5841609e2114c5cf0b4a17442e185c90bb617641ba820b0452200a3adc1d703f6069424881ff00f620dc3b0842c8633056c18c859783ae1e0a18cc3df08f220d43ff815b0b2e05d40bb875b088a056c41b83bd063207fc10080bd83aa074c1428295017a050c02c81c8906f114c1ce81fb092210b241ac15b07be204c1dd831908a607fa419c399029204f414a83bc8b2f165c1ef84790b2a056c2e9831903fe114c0ea829508561cb22fbc66908d617da2e9c03302b60f7c3e38813077a1134229839f03fe07ec38c8103034a00fc030459587be11e43ff815b0f8e072c0ff81fb006a040c2ca85d30632204c1de8491034a11341cf86c900c21c643af803f06d5174e0ad81cb03fe00d41ef84790dca1cac06482ab0e6a0ef40a2813b089a1c622cac15b039607ec0ff8103006a0f7c23c87ff0f8e01d405880a70f5a078c3228141105e16540bb88311026174c05e483185720aaa2e9c3df02b6072c0ff80350f8e1ffc05380b10c8a07ec03a87ad0282078c417859502ee051c081847906461274131806100920aac40986c9082e12f42e987b1039607ec12288310d1a1a041ba86c69063122c2bd854308c216dc342867902160dd435e45d38ba611842ec482f84ce090a2cac1cb02b607ec0ff81030ebe02c43ff83df0d920aac2ca84c68eaf07343ab47fd854e0cac1ba87fc905b070c0db825d00c220ae0558200905302ac06a40f781ae03dc0694827838a05ca412c049057d1d8e0f2801d009915c6251876288e712dc23944098ae2136a0d6c4090359208e260847a90431234374838e902f028c40b463d8c7a122a40fc4b50d5520761f784bf08f5206e1e984788da7106c3694819897211da40bc2a7062110fe2568587022210fa1f1c3e308e9107e295830c8833107c20c86e68f771b543dd4815803a00940ba443785e60f2c21b481387be0efa05ec491034a09ba052c0bf017a020405246d38b221b4c1da4811815a1dfc18f8455092607f21d7c41b075d1f561e287d48f2b106c3ca480f8ff20c4a406c2f30725202e36a859090131b7c1c947b9863e0c743dc8455020a1f32363c1fb03fe091404e86c6900f0abc1a2819e89b317b440083a280a3015c26c8050900b0f7c23c4803865e136c26b850c900300a415147ff87be11d23fec3af0aa214c41864437894e10da3ccc1cf0f311fee08580ba8c2f185c23186188ff314c42a847f7828a0b323fac39907791fae22981e48b0f08942c347a5843e08a40f085f2887f06c4205827b03b710fc26e8512834706840d1849483b312dc3d2418181c616040ec818081c7076c071821c8faf1e7c3f5837a8ebf071c3af44db89561f5a13ec141039a08dc0f040f383961b440ff824502a609f41d8842f0a25014e07580ed01e6014c26d84de8f170fa43b2c4670d29057e12e81fb03fa057c3b24775839607fa2f4c1d503ae0a4a2e3c531061d161e10f8229045a08bc2f485dd0b8e1dd40a5813f0b0e1e2c0e881e28fe7072c12081e30bbe04fc3f147f186ea12223f7c3e70fdb0d2c23c47eb8a621402375c6eb07191fa60f181e903a2073c0a6814f05cd17062e0858505cd17162e280970ad51f9e25c84748fcb0db42e647e3812e023c2ad477583c207a40e881cf0ee913b60a684ec8fc3095c24544238846122a19fc33f0c991f7e13081fc8fbb07442b547db825607ea3ecc6650026002400885808faf044413c47d38cc2004c004801100291e2e0478775812e161a3aec223021a09e23a7c361071d00be017802d01791c8e0e581e285ab0b5c16a83088e330a5c14c8456820f041c125827881eb041c07a80ba8c7f0de431f46bf829607a22cac34b0b29192e0f1812b004a192604785808c8b072c0fd81ff0dca0a0c3c546418836122231fc25b091918f635f84388c7700ec05f4639849a1d4a31bc3f705d518ce0a9861b83f607fc081860980ea02d22f6c39907a60e922efc1cb03c1172e1dc83bd034610b22d1c6c50619133e26782c586c20d8c162459d85ea0bbc2c545998a860e522cbc3450b2b0f7423c45918836122a2c5c37306f21b9a2c4c1cf027e07822c2c1d1011e078a1ecc3d908e914e60d8843e88030f4c1cc82db874e0e9416d82a2835b06b420086e689a3134429c4071807e01c200ac5990029160e2c986088b0316842f6457f8b3a177a2b5c5850b9515962c4856a8ac7160c2b2455b8b1e18da2acc5910ac5153e2cb855a8a8b15fc2ac45358b2a153a285c5a30a890b9e2c0853485a3162c285412985ce) (ReplayFast.packedGroup 6 0x163433685cd0e620dd420d836d04b2096c37582f709c10e4e24e84630d021a6c1ba841b061e1b14244420587e6028423c834b064611d40e581310f46177c3918789028a08140418099001620ec32242058e460814231839281430fcc399805907e602842d6862f0fce1a9a2d6c0a100b21bfc05ac3f30fce1e9a050c0a10b6a028402c87a307e6198431085eb0ed6185c12b80b50b5a199c398823f0f5607840e787e2816b0fcc05a47318b9a19a408587ce8e0b118429a466188c6028218cc1cf0e090aee04b8760814301643d1861305b219cc1a5868d014218ba05ac34b1045028634083750cc20dec3b586c30c2e15dc12b875280b304c4050820706320b64305834b0cd2044433981cb00b21e9411681410bc10166138843103960aec12281fd03f605540ab86a10f460fcc0a385df0f5a01d42ad80b5008a009c02c81790e620eaa15dc3f308ea0b641a582710862131c334849d0cbe1e8c13d850f0d66118433581470f5a08142e6836d090a0ffc20583ab05761782303c4610ce516de231868084eb051c13a4319840e04c41f9879108c6184c33285b70bca050415d85df08ce1a541d5818d063205cc0bc80450c0d16de1388431030a16dc0e583f30f46177c3d68393105e07f40fd807502aa055c2c080b5008a01640e48178857705043d682d907e60aec013817902ea06f430348418472078a41ec147106f119c34247ed86960b623e1c1470f191e46098827108620fcc24f4761828a07a2098c3f3026211d22f5c1470d4104c609881ad906e20c2098c131035206b416bc4630cdd06b609881a9103e1e9a098c1ad0b7a0fcc23c81ad07e61fb43468131093a0c8c16b8672888b119c34842d782220dd410387a30c26119c34a81470f5a0e4c2ec8367071e0b5c41043938b42023c04b87990b0106b623081ad0726051c2e94393840e04c424e85b50f460fcc23c87ad06460d2c2f5811106ea118c10285cd0f9e1af416bc2450a761b4429587c2840b163c04787990fc504c63d185da814304c422287610a9a051c3d1820501420ae6333827588ce19e2050c147014209ce33581af88c61a52050c0a108c206a634f881f0d4d02861f9847906960ae4230837507e611e41918141093a0ac4418859f0cc617941398275035206bc3a9857b0a62150c1878393071e028416b87908573119c334420587e61534102847906960c8c3d181310282051c3b081a7108210c415c883d0c8a1b1e2f281b10c5d0c061ba83010836054c36348458c4206c42f04645839612e4322868d0d4e1a54340869b02a60c0241ec54d107a04c22e9c4630cd5153639f8742876311ac339430188360ec42a8854d013a15dc0fe824506010ae61f9847902b605dc15c83bf0eb6174a418c62f097e1a7a102c845040a20c43004205888a08143098831888a20c4422c8450262051c424c6a10ce5211e12b8590908b04c422284630cc1210e37f82070b692106019803702ed135e26b853a907f082c310483d828e20ee23186a188c219aa330c6730c26081430085b7828e1d92222c5b10262119c23585b7028e16a2098c131040716f40d6c4630b6104c609883f3034e05e40228173063211d40d68445040612d4290464988c61a9a101c0370c56198435082070406183c0aa815704d61b4400a80af00c1111625c84bf0d4106b61f98475093a069c0bc847906961e8c0988445008a05cc18c8649035a0fcc23a883788c61f920d6c1ad0c5d1f9631084bf0cdd192613982750416081c3a186490bb51f3e33486730b9a0dd41b688208c93192430586690ce605543d683751042156c3c1c08f0fc91926324871388c61a32324c37508c62084309836702aa1eb432485d882630fcc2188783090e04c424f46cb86ce20822b5c20b0e25127e23c87cf08e904c63c1844507e6069c0bc804502e6054c18c81ad093e20dc23a84790f461dac26082bb0572185c09881e103ca08fc141809900ea1b442e385d10bd614b6051825703e21b2c3a94131890e10c401b815308a6072c09881d1074e160c16685590a6a15ac2e580a30aa2153a0d6c3f3035a11d43d184c10d021a341ba852d026207442c0452d8ce61304346849d03c2079411f82830bb202641b380750a5a1b4430941ad806e199430082050c2605540ab858103ae06b2418c831040a16d241cc4630ab520de232883188c617ca0d6c25d03591e0e3b087830a411f3e1a584c68f070fcc0d38179008a05cc18c84b9040617c43c1870a8f8f118c3174783840e06c430385c68c3f118c3094607806e05540ab826b0f5a177c03086d1015e026412082e68be3197c278c4630cc9080e10185f10416187a101c20302ae00dc3c180608407080c27886068407082c101478382aa1e0c0eb8563041615923c1c1550f061cdc05785648f0700dc105820302aa055c1358563035b06b4030476187e611d2156c3f705591c2e31786ff88c618822fcc68d0bd7118c33445db8d02174623186668b8f184c2dac4630c1515461ba841b0762171c2a841f184ae07c21d8c3c5076116b61918595104618842d683290c4516562ca85a50cd20cbc33345a5866a0ca433b45958b6216d419285b289e317ac10285ac835b02bc0fe40db836a03ac24280db0359080e10185e6892309f430b444586460b621dbc3f3009605e218cc3f3009301240bc423189c2))) (q (q (ReplayFast.packedGroup 6 0x19140a881fe8ffb056c3d347fb82b61e9c0bb47f582b608023f3c04701a9014e08e81170849006e00d80528fbb046c21241438ebe0daa09cc143037a04e42bf426b884a09ac3e6473d887e09ac3a2464f82aa1cf2093c05b024d0c963ee83250666193a3eec667065619321c3c38709351f5e020815b040207fc17b881500da033a3e7c3d707f90f0602082dd01a601b4012817087770f7c1f9819e844f0ef41df845303fe07ec05381a5044d0cfe19c833e80730f0401c83ba85ef114c0ad83bd05ee05423ddc15b02a219123dcc157084905460eb81508ea3074c3a8465f83aa197a3c2c4b30f091a9e35384b70d191eae0d88111096609fa2f8c111101209e2030c5f100c112662f884988f4f17c441645498be215223d2c5f10f71057e2f8815e8ebf17c43af40098be20022008c5f10021004e2f8801284bb17c412e406d8be201b2135c5f104d51d162f88744885717c421546c98be21b223cdc3d7073218e41fe804c8f331a8c34683410d01140e0e981fe836b110c29985030f3d044e08981b504fd0c36153830c8f2b0dd41874791812a07a23c1c1470f591dae0a081e88ccb0f940a38826817311a405c46318d1e199434240618206098c030462586960d041554199833210b22fec6250c56187431885690c5116462fe85910bf51da61a4835105551d8e12b81ec8ec307340f141a1834205c2241c1cf0fb9039624180e504391cde26d87bb0a191cce1b6810d06ea0cac410419d820607ec09a819d04dd1c5e41c858089f7024c420412b825616020f7c4fb03dd1c162c283190576160237cc13f02961602180c3250601076e25881da801f003400745ad87be16b206dc22301b50c0625383008b3b129c2c8458b86ea200a20cc2e10b390cde171841884b70b842c5423b866e096a0edc22f03b5003e0078798830308ec0c0442b887e1c5a1fec3fd085518e61eb8832878b0f143ca4443864e205a0a1c1bd02850636221818c808b0fac02243d187320f42094c4ab0c7100e601c8128855f00e4157419f8072067a0cac0410ed205e40ca81608dd70254372c14503c91b7625684848d8f028c19787fa8ccb194c2b486788cc30dd43eb465f83ae15fa2b9c15b0c8901260e180488287050c2b943fd87d60ff2322c3d70fe918561228752864311540fa83208bd710fc37244d987320ee42e582c907ee1362155c0390555174e231869a8a9309743e68060809b01ac026817484c7074c0ab826303f5138e2a484e303f5163e1f4872c8ad30f2c20d87fc831b06341fb8414878f001c00e8815004e05e41d381950732058212dc10b06ce1b74042829c837f1e8410181bf016507761e383b2837f06fc35584bd07de01641aa8478837f080c35584bd093a1e841f7843100ee016412d864d0cea19cc3f286690b1e197c0ee8111067a072c2b481bf0ab60c1405881ff03fa056c122819f0bc60dbc08088210f0601f212dc2030d5612f424e87a107de01dc02c84630d4e1a3432c825b0c5e1684332833d0ad2072c08881bf0b020c1405881ff03fa056c122819f0bc60dbc080807d011e1b2c2ec41bf83960fbc0a285d30bbe1eb40df875f012e1f3413282428ad3072c09d815500d615a22f1c30501620c822e9c1450f5a16d600e81788b5b20d423c42f585ea044c1ca45a7878e1e6a2b5c375061915a63b18174820707fc08181fa8a0b132c14e40778a0a01dc28fc4610d82174a282c07709c113c6233867289c306a423a449f806a00dc10042d7867a0bcc25682d680ef01dc10144938b0e08b413e85a683b70db408681da80ef082c03b443f806a00dc0ff420b87d220ec0d4c78b0ce501de25c8059041606a403b80b3908602ca175c1d1011e079216bc10b06da076e1ca8569090902ce30982070c5d01de23c84b70972072c059813b028a051c0a0849303fe07ec01a824504ce0b5c03b80b103c60aac10f82eb03b61b6c23086270d0a178c34782f3079610fa0edc49d0d8e18bc32c868d0d361a542f2811104f60bcc1e5840703b5124e0a38145027612dc01b815b100e0b5c1aa80b1060a1b44249832085af1c142c040b3839609a425a84b90166072c0f0815b0106090417240b388f212dc1aa81cb03ca01dc0f08269096a12e416b80b30482025c172815508e71f8c18bc4630b010b960b9806b039109a60ab826903f502ce23c84b706aa072c0f2807703c2026440a815701650b5e13382e5062e1b42059c0030972090c01f82d70166109630a84f100c10b5e0e586d10e6e09ac278861480ef12dc005807700ea023c1aa86d10106124c4038320835312d424382d70351082e25c820b0e290c563fc831085ef05cc00f817685d712d40ad83bf077a1d6c214822685cb120413381d305ca07ec0fe8157062a0bac1fc8456841712e410582f70c0100fe0de803f028605e21d8c1d50a3d0e4e1a5847285ef118c0ee42bf88c6096e2b5860084ab11ac2fe405980b2153207ec46301f9083e14d82ed00760afa102c73f0be503f61d8860080f301e407e41dd907e17ca098c255084a122a022c045016b05240bc405980b2080a050c21f0df2161a02cc3f300b2028438587e7016a1a9a050c3f3026210c4243849f03ba016423680a103d6083c28283f308f20d2c1918475093a072c09887a3040a08fc11a82830106185c0fe809d0bf20e4c33986670cba) (ReplayFast.packedGroup 6 0x17422d869905f215fc0aa80608087012c02080330396051c0f281e1018204d43ba829902d60b6a01ac2a3000a010c01a40f790461a2a021c0d3053e067201ac0f7000a0a8c069803500860abc02f815108ce20bc3384151905e1a4a021c0ad008607743948150833b1c1c02e40f78e9600140cf81dd006a0a8c06981cb01ee0674318830f038e116c34c41c7838e19341808654838f15a422d869c833b072c0a381e503c20254161813582aa0ec41cd819d043204d207bc0d3039603dc0e381790e8e05140a3880308b614d2069c08d014e034a0e3c75f038e02ac215882881ef0f9407b868f0d3103de1f2805d061e0dd407b845b0cad03de11480f7011a0cac04e80ab044e1d7c189432b8e52119c2ad40f781ee034c3af809d014e089c189c15302e2119c41a4229812a051407b80d30ebe02741148170861f116c33f42c38ab20b443ee854e8547001422f86d70e5909be1f7826e853f056c1eb86390e6909be3af817680df1efc15183a280bf012c1f5864f05860b0414f87250bd2029c06a806f0855017638f8692806b00d401b805d00be127c281826e85f3134c32b42758ad20b4211bc1a50cfd08a60a982278b4e0cac153880e83bb02b43d24197839602b403487a5045202340a8c0950529050e4198670822b08dc2f24043815a1e9403480d3033e010c0a84069815a034c0688069085504061b9874e818711540a8877e800b00143d98603022a023404a80c3020104563d986030cea1f0c3d641018e52142a002c143020200143438669022a1ca40cb883d0e4e1eb20cbc0050bed04561a4867706a2194415385930646027405380ab01920c44297842f022a065c3af868907960eba0cbc74702ee05e42c181530292169c342411587d20fbc34283c50d11001608083510286001408a81970c5218742fe86210ad21aac2318830832f0dd41a883230956089c3d681dd027605140a3866d0a9e065c05385d50da204341b382451041089e2558323011a024c04a80c30da21ca4122855b044e15120eec4ab06ea0d4419187ad028e065c1df864d0b9a0a9c086841f0a761af43394197873e212208ac349022a023404a80c30e52156208ac3490cce09d43d640058202050c00280c30e521c540cb835106920c8c17c88090122022c2358562800b04041a8834902860c8c002809d006a029c05580c9022a18a4311861d0bfa0dd415383ef0ebe0c3c3a3817702f214bc2b28153029210bc0ee8626822b050c08a82558ba619b208ac005019202ac0538035013a04041a88143064604541ba82550c9a15a4153866f06260fbc3af852f0e8e05dc0bc842f0ab6054c0a485a70cd509561ba80c90156029c01a809d06a20d24191830f0a5e1b0c21785770252185c0e9843f076207ec0a984fb08c615742b485a704aa1d7c0bc858102921a5227dc3c307d20fbc318830107660a9c32a443f864602741ba830f0d8615dc2558614822b0d2441c40058e2a04041a48143064604540eb81fd048a001421f866d0cf613ec2ea44d38b46185a21fc32306920d4400282f98e7e12ac2fa85ef0be6170c1ba84d283ff15a4337400583ae07fc0ab800b000a0d4408d86cb084a033c070816302d601f422882db0e590456394812700820452093c56308d6156a08ac11502021ca41a48323019e10fc30b824d024e07f422985fb05f2163c39648398cce201e23585f48b1f1b041f483a502f2111c263412781f2049c137443f819e0454080872906920c8c0e9843f03fa0914036858f0bf715642ad854509f70dd427d458f85f2163c0bc42f982921cb208ac143022a065e2fd846b0cd9045608082f90c2e1ca41a883490646045402085590b460b4208ac1010236033c40381150dca163c0cb47dd8ad20052318c6310d210be608d81d305f21f74132843f08491d2e3a5868a9047116c3424727811a02542c146cb82361b2a316c7270c59040622f81cb0202029c06188230396116c0f2813b028a051c29a4835827605142ad410188be072c0a1882702021bd402584670d260fac0a3864f0a520792080c19f06a6072c39485290202208a419c4630d4520be02581cb08ba116c33583eb028e193c0f2808d012a156a3fbc4630bb11a3e22d868e8f73010404887b88d970454212445f8d96117c33845a386ea168a3eec1d303f9117e365845f0be5168e15385a30251046e023811b019d1ee606781150fb904060eb81008dcb127c3dc8200832f074c0f9826f032e05da365c45d0e5d04c6255848b0262108412d44fb86ce0434255882089a70a9c086836709a615aa1cfc1cb09f6185c09484630af61a6c32c8531054e15aa113c10d0d95069622e86668287089c0e5843f02b61dd40fd8103015a029c06180c902860e7c01c81a5085a1b9409d87f68dcb056c3ba80c30f590e7e1cf86e5053120b614c81a500711e563ca8680904f1164384c45d0ce5089e113870908be089a1dec68102521862113c3bd0396056c1138775014e030c411c80303c914a604680950afd0efe2318764877b089c397439d8a5214fc3c24199877a0efc1ce8198844f056c3b483df044d13661e984d8900f031c4034817811602442ac4809811602442ad4807823610aa080c305016201f408085e2900704ec0a2857e8f9f056c0e5839f027606723ddc45302b61f3c3dd47d7804e0e9a322c15b0fae)) (q (ReplayFast.packedGroup 6 0x9f41e585e1108a0b8a018c0170be500b6018802d05690bb637c85e485cf12442f2416b839a05aa103c2530146162a01dc03b0e71064e00b8848800b081c33882070ce6081c173848704e200140c986a085cf081c2d842e38836128c20584390c7a155412284e284f702540a781e481d705140754207802e20ca0f7c20703de02ca0cac7d705b504c61b3810d04f61b7c081410f88d617fa00cc02d003104060a4819481b712bc06d405d821e0172031c10102610066031801885c3000c1e042c587ae191215fc149078d0ace00187b8822712cc08940e183ae0382151c11d0f9109de11e876a84c7072c2414231808e05c2059c109010a02ea00bc017077e049400b83bf0166121c0a885d2816711ac00b80b3077e049625e86c08167005c05987ed01bb118c32c40b3877e005c05983410dad02ce11880b7056204941df80b30b6e0374131804d02a6069c0e74263875a179c22186c50b2101361f48147009a098c3f583fc834f0f2c15386d281bb094c30f40b3839e0efc2db80dd054e04941e580b3043e1d040b9c1470bbd02ce405850d077e02cc13b81a70e820fa40a3817302a61b4a06ec0dd039d08c61df83e9002e08c4148c34108f108c61df83e90166005c1188291054e064c09285bd0b5216e42d58493028e0f2c12986d31016054c2868173034e15c2148c1930b6508c609283bf002e064c2d485b90b66051c0e583cb01ba0a9c36986330f590376122824d0c2e074c06e81fc826304c43ff420d88c61792021c5d9011e010a0a8c81b0fde189426c40b382a202cc15140e1815e038403e40b382a209c415f8151016e06fc02c812501661b6a092c4a309521a7a059c151016e06fc0e78151016e005c02c83bf028e0fa413880b30f5a098c0a986d7090e06fc092820d0716118c34d879907960a9c11882450da5098e40a804c8463072c36880dd83f602740a980dc8443118c3c541cf88c61a7a0ccc04701ad064e1a786d682a3117423186a30e9a005c1a786d7077d04c60ad83df100a0d04312881303321d6c17b85ea824b0f7c40286250d91040625e83d881bb106c1e580dc81d704ec2c040dd864e0a9c18887f90769005e00b8712814b150c081409f822202141b380ea80a3176417581e9009f0c64021c2910bb100be2de820d0d45005e243827108c6198c32380050b7a167c10c873f0e820b1402781d1039a073c0e586170b02010c3098051002e19842ec868105760acc10f82410cb2136c2f2802f0a1a1ab42838759042a027c0be817b099d013e243827108c6001425582190e7e1d0416285bd066a04443318647009e185c028824d0bb20b7c2f2822109b6143428885150d5a141c36a84eb0a860ef4094863f02020acc32c802f06c602943ac8215042e027c0be80dc814b12ac2458417091a0cd408886630c8e167c30985ad0d36108409884cd007a1394052402f849a12ac26d850d0daa122c20b8111066a14542a18101091a18fc28386ad00a2198c323859f072a0bd4177802f0262020434d85ad0c261d8c0c98230809f121c1388463000a086439f8741058a16f413e85e500e217640a88367009d01c611c8704809f118c24382710e7e08643a0827d0bca001425582c50b7a0cd408885a1048a094c309826303fa07ec1d8809d05aa04942ec808504561df427384e909d614ac27a85110a7e1e54076827f072a1f34058804f034e0bb421280710b010b7e12081e103c61614012813f0b010b560e682390c960782095c02502550b1613881bf098e1b043b2416b843e08b4117803502d6161a159c34507d90a8e10688328523025c2c0405186ce02141268111066a12ac028878082a30d9c0428111066a12ac0a8805180ba00be28a854302220cd42558051005d05ae18c827d02d6078202ec5110a2a13ac2a1805d017d05ae01285c080af0c640f481e3028a05040e882e680a312ac162402f866a0e54080850d0a1e144436a84cb09d60cd4017816b017e0c2416a829100ad006600c805081d708ac13f86b701d5015e15982a305be1494291851b0846015a162c37910410b0e27784de8547122c151848c85830e7418442a587be056c0b942a386f20cda002c0050a4108a604680950a15001600285f8832b001c0ca422783a202340f2419587d2065201ac21f0ec2161a002c227072219c438082270c42001430582530ce612ac1c886710e7e17cc01a86670c9a1ccc2e6809308c219ac1f481470d8207942638453074a0b6c223804102f1089e3e382190e02086439f8035064a118c255822704a600d415586010d02196423387530d2a15ec1f481470d8214c4263856b054e1a6c1cc83d108820ee206ec0dd09e60b1201ac3490069089e002861e8433118c0f3c45d0d4507761e7840705e614e20e3c3190dfa156c41a8790832f05f420c416b85c60b842474151821a08ac13c41358bca08942ee410386661e1207bc0950d7d01961ee872a80530a9401482c080c3052c0f3405d80ca0e52021c253049a1812019c45d0c15001601980050cea010c36b878c80871e1c019c005006600d623c847707de131a019c62d0546072c0028035006601040238043032e056c3a287750206018405384250f9e20b2021c035008e0a8c0e5800500860234053842b01a1010e00280350096067c0ee82a3008603dc0258047008200cc0e583250572) (ReplayFast.packedGroup 6 0xbe01780010c1500be02c800f005e00da026c0010ce500be00085e1000219cc000802f022212c411682790a1a1ab405b84610f3e19ac33381ed0f460132017c247005e185a02cc00f000219a40008673096e147a028c4650be501360a9804c806f0004102402f847204a200dc00f0002207c337400f8ce2000607e800f0002087c00d80370c2e088c0a0805080370004038801a801f0004112861702d6000601a8649016e086403b800f005e0864074808300e60864099805d00b2003c15783670002042404285a508c602dc05e878b04f211e428785110a2a0d5426584eb0a860c2405f820f072901ce02c8219006a118c35386c1106d00be000800f010a0164099805d08c600bc08486130d0202f436386a904f100be2d2860d005e19da02ec13304321e8c02e804480c31b8413c405d80b2003c0848001093a09e423180dd0d1a145434f8367014900be000802e80b3086425b8045844211d2021c0450e0500fe17e844a805f028c0f7400f801e02dc231802e807b12cc0a8400f81fa118c2ec803d0396086416f85e5016e207c34f803f0d1a02f43d5851309ba010c3d1800e808719640ee8695028e01343d68155008500fe231803d043202dc0ec800f801e1d9201ec463043200f434681110c26000440f80bd04f2143435687650f3e1a043d180b70aa6013201ec0010c2612dc0ec80e50ffe1a0432c81b50d35000601a80010c9100ee406803d0075000623580b708c60004017c077005d006e2ec822b003500ee26882e88033091c309400188c61804000821f00321764111822b05cd006e13e85e48033091407480190396177c39187db0085006602e861280031174000400f8396003c0a3804303c9000623186010cc6167c01d83290616091435180590da2027401f847f08fa04943ec824905a6207c34f8061022202f400085d9010a02cc1b384e909d613d4265851101da0c243d5811300350006088824b04920914368809d0396118c32386630b3e0ca407482df0bca1eac0d8850f0a22145c3da84f909d600643be807f0102021c3d68137031605f4109817b00020d841b8835c80c3118c122830b103e072c0fd80b70d1a1b440e580e2807f02dc23186a3048a1b4403c809d039600d40fd86630b3e207c34f803f022202f40308619049201cc23186a3048a00d405b881f007e0e2c0f5807a80c3118c12282d50eae17642f280b30d521eaa01fc1cb03f61b4434686a7007d016601a84630cc6167c1948613049e028c40f869f00b21274353811100c201ce2ec808501660d9c27484eb09ea132c288853f01da0c243d5811305e2006a030c46300bb091c038861880b3118c1238619039a049405183290616091424b836f06f614cc26a80b30bb208e402c8061030100fe0d180ae807700ec23186010d0200fc23182470c26079c2268463048a0764346881f0d3e02f436880b10f460ec407586590b021eb41798043004e08ec3c583a70d2900fe22e84630c0200ec12386810422091413886130d46072c0fd86d1016201742d083b104d201d42c0826b04861e2c01f405d8e4604ac2ef403b88c60914092805d06720cd4340868d00761a8a02ec7410c2e04d4231805d0d020594231812508c60914346811100e6045411c87ab0bb2144404284eb017602743684073839a086c36887230bbe02c4012812d0b01017609a81650862118c092859f0cc6184c346824f04a2044405e80d9022a08e43d581b10bb2144428a808506ce027c27585430efa01741c7807306b60b0c06f40d988c61a340e68245043a036421880bd00e209f42ec85e50362027a0b2c4630d02118c09282450076079a09ac4630d3e04ce40f8218824b120430c40e587e60e4a071c269015f12dc23a83fb02ca0e0430487ac80f71b440e5878f076201d403d80af05d6115c0a383a1059e0fe41c3407581d2072c0fc83b10e3201d404bc1450f59018604b806080eb025c2e281f90e31016624080e501c6125410d8307030604cc22b403b896e0df201bc135045a1d5201ac45d000900c60e58778802f0cbc3664005828600143d18036800b069c00b860b04a6199c01b8005016e0164092803b0946064c03a80310b2a081c18c87310fc600d20d3c03b024a00c40b9883a80631cfc0184125807600dc00280b700b21e8c2518193043e001405b8595002e199c3348205024a0dd410381110c2e1cdc3058239048a173436886bd013a135a0c9c7ed006d0496126812482a30bcc2f841298576161418c855a824b10240944075802e19a2031c4630ce100de0a180370077005c33940378e7e018c2518193000a02dc243827107d2005c32685f30cd21b04026814702220cf42638153014206fc01b8617049a09e428685110d5a13ac3b1860b02e605543d687e300fe090c01d80be806f02dc0a380a1009a00dc3268669067a04441f484a3039a07940f082390b9a0db4092860b0dae0afc129835508020b6c04c8821033e114403a87a8824b07340f0823903ca01fc05b81bf08f20d54092824504ca09e43af851102f213ac31d41258da21f34058875f0b6a0262031c193000a018c30b824d0e7e128c09240638e7e128c0318125824a0fa405b8487002e19342f9866f009a054c0a882910cda069c333406384a6018c00b860a80c702dc243827103a61b0403184bd002e19342f9866f0cda)))) (q (q (q (ReplayFast.packedGroup 6 0x85c10080c902e1049e33e81270d0504b6337866b0b9a19cc202836d0909049e3ea867880b7195432987d50cb500e60e5803900b605c40bc809f03ea07cc14680d508e2117a08bc027040d016e0d38117007202ac067821102d2072c229805b004e0e9c396405b842205a40ea81d70396114c1038563074e11a429a403983ae075402081cb024d0036088817d001a060c0b8812d0082011c09981cb0e1a197a006c17d001a011c0b78165026500360be800d0222086402d815f0396064408d813b028a1dcc13081ed03f210b401c42198266072c0afc15f01ea117a0dcc1b90d39083e0b8809f008e08620dcc4590d3d06de0e682350f1105d60db80528247052411740df838a037c127828881bf093c09140b383a61f141074007828e001c02080b3043605d40dc80de82370234053822481c3029c045811b01c206d2048c0910116142a0c0c15d014e0602145c3f3048a11ea091c1d30246000a08cc289051604640d3429f85e6076a017c673005e0a7a07bc23d01ed0a7e22c867081ef03dc2ad808d0ed50a6608c812303690926122824905550a5e1af826885230a44373418b831604442cb82aa830f0bcc20d8437030e10f2149c3ff086d01260e180490d7605e20d5c41d035610f2113c147044d0a4633184630cb9056625c8158826312cc098427f8716131a13dc38b098909e61c5835284df0e2c1ab426b871613220cdc38b033509a61c5838884cb0e5c2fc411f823e17e2091c1230bf1046608c85f8824304842fc425d868617e212cc34d0bf1095617f85f884a70bec2fc425186fe17e2127c4c30bf109361a785f8849713042fc4249868217e2123c4b70bf109161a585f884770cc4186423182fe1da409a40c589720984146409f80a6055c062871c801b027c006422f87d61dda0ccc11d033108960e5871d0546014c0e987af019d087e18582ab031508761cd81f880ef1b6408083e900821e7415580a100ee036a10dc1cb04f5027e04f804703a508660e9828c842f0a1441581a6815302ac0da4003800602a205ac003016902ee00180ba80bf000c02f4213800609ba0bec00302f9014e001805282bf000c0af415d80060572108c0030f4d083e0018548840f000c2f44133800604ca0fdc003052507e6001829883df000c16541ed80060b320eec003052d076600182c683a7000c12e406d800601b20dfc0030e8903ee00180fa836b000c21241a7800612620d1c349102211da0cfc0d902120e9a0acc4bf08e205620cac3f105fa209201fc3ad007d019603282548143028412a409f813e09520c9c3ad0c6d06463c78254831b201412a418b8ae609520c1c2a504a904061d6810083030a7c12a417f89b209520bec7fd04a905ee367825482d71eec12a416585ee09520b0c7f504a9057e3fd825482bb0b1412a4039807209520adc79b04a905662e5825482a31cec12a41378ffe095209ac81b04a904ce0af8254825f17b412a412d8ede0952095c2a904a904a60ac8254824b057412a411588520952089c42704a904460ad825482130f4c12a410787ae095207ac3df04a903ce1f0825481d70f7412a40e587aa0952071c3ad025d037e1d6816081b70ee412a40d987320952063c3ad055d02fe1d683f4817b0eb40cf400d86d60952005c6e304a9000e00680030016156c23185a0816b012c05680b50e3a014a05dc053018e1c7205ac3470f8100fe17e805b07e21124156803e8167010405a40b183d207842298194815f0d9c3cb40a9851e0a2c12f8498814b07540aa82310e79028e2078411001102861cc877a813f0f6c17b878e810f0c14054831c81070db425680748103147c339407b8f4219ba03cc5c90c4e01e41f1862a80f31bfc4184077854206340bc4075881608cc242400f816e01dc00740738fc61732038c459000901860e981fa80bb001433a80010b7d016612c82150322122a01dc1cb0fa100de0a383e502f1006e15383cd0765003e0008673007601fc0078001003600dc028403d83ae1f4201bc1410f59003e01d807f000219cc007801b0c1600dc3338465030a00042f9881f04fa015c3378617048212bc12385cd0f3e1abc3c040378002182c01d807f0ce6003c00d8465090e061400085f3103e09f402b87a30cde185c120864d095e091c2e6803702121e04378851505e60cf41b685988077006c00780010ce6119400086350b1a197424380b70be6207c0a0827d0cde028430b84af0076182c3f985cd0106042433680590cce147c25b86f10b2a0db401e875d00c2143c288851506ee13d435984eb0a86036c36e80bb072a10cc21a809d01e500f608484af048a092c368809d017613a427584f50d66144401e40598212000440f866f095e18d42c6865d03b21e8c334864d067a0db43c285470a7a145c27b86b3020e00f606d827e807712bc00082470076199c3cf86ad0a1a118413c866b02221bc4360403b848e12bc00086350b1a197418587a30c9a00dc3788111067a0bcc01e82790a1a144428a850709d6150c10b8215017e03d41ca835905d20da401d853702fe146a01bc001005f1b04350401b805e0004007801b00b20174339822f06da00dc20587ab0d6a1b7202ec0010b9901660008673090e0004378851e806f00042f0402f801e00bc0008673107600041388051103e0fa40e5814704d21eb417281550fc5) (ReplayFast.packedGroup 6 0xf43bf830304d2068c22f403d805200c40368015006a01a4065802502f2025401cc3bb08bd00d60148015015a07cc17080c2806300a400a80ad01aa0b74025804701861dcc0ab8111006a06d2015c029002a02b412e802b01861dcc0ab8111006210ac0da8039006b041405e87ca8063011c08f80d48057005412e8029015a0b74170811f03e610aa014c015015a1de422a802904ba030c18d82dd04a2047c3724029802a00c405c8015015a058410081570ef2113c229803d006200a43948003007e001401a8349068e04742ff857f0d2619c435280bd00820acc0a483210bae0e141c18089021a0d9c372802b019e045c1d480a3032609ac24a402b8292010419180cd01f6019c0bc802b07ca0a6c160869c806b1de422980c3006a048c3d18692807f0054018870e806b02b43bc816108aa02f43bf402980061c2a011c06904ba02b418280e100fa178c07f835f052e1d440734015802a0ae200fc24d048e11da00ac015003e07540aa813d0e7a01ac1f48236803f007c2ac82271071007e0068838802b1a0c0018623006a199a006c095012d000e006845d0006003400a88350e1d0056006811b0e1d003600a808b001a1934045800d002a0372006c003001a012c05a83f30df60d440638028802b0054056871d00861ca402980d5028a033a00ac003007e029c02a803f003e032405d80ab034e029c1588003001a0934062802300b6052409e801500be156202dc03f0156007c05d80c9004600340d380c500f60932011c1a7097e084c0fb828c803f00fc055800d003e008c090805302ae016c36b821308ee12e403dc5db0122119c03d40918d2e15a4348405b807e029c001805590061cba00fc03f014e000c00f816f08f20242011c03f0156069c05382b10006003406b80250046074c0da8287013e1c440ef80bf015203141d8805b0135008e00180d7004a00fc05581a7014e0ac400680bf004615fc05487468047008c05f80d70dae0154049872c80ab00fc05581a70006009405382b10136050409d81d900a9026e0018025007e029c04d4055833601543b340bf81ae20740018025007e029c048402381ae00fc05581a7014e027c0fb8177017e037c12783ef04aa04e413280ef004502fe0018025007e029c158800d0152092c23b40b388c213c2054c57f027a02fa04fc00301ae009405380a904960246351857f08c204f4349403f8e3a014c02180d5007e022e338800308ce1a4c0a3845e807f010c01f824c8087000c0b1804703a6080201fc71d00a6033c3d080030e3a014c021800d007e199c03dc1ff0ce9010e25c80c502da11d201fc7290c92003400180430ad200fc23581470e81016e048881701161f72021c003004a156408d880680070034021805b013e03040a98155016604cc06a80cf00fe000c03d810f023a057c40b867f0cce173c12686c1024e19e4282854a82bf02cc04f813301aa043c06780c102aa05161a4815e823b1bbc35c8656821f010c068c45d005d01ee09981c502f201261f283ef0339000e021802f0266027c06080b3019e0354001824d02aa11740af403f888a19ba01cc04b04b20352001c00d0086027c001805b009200e437b803f051a07140dc403f83a60a0401f81b88073012418580b30086027c001803901a2074c140804701aa05e413c83ef088a01ea068c0b3028900e6059809f008600e4360827901aa011c0e981be816703040ab804301650306021809f0006083c0d38281105502ce05581f70eda06d2024c05b008600e400680490d821bdc3d885690c9a0c04329405f84ea142a024c09f0086017c14681d3104e012202fc827013e069c055804300060a04100816710520c2c02f8278813f05d404f40a981a20a3202fc04b01761bd414681a701561c6c0678529021d0126006805b0d4a15a432b804b008600e405b811d03861db4024817103ee0fac06a869306021bd202dc04300721cf4130876c8087017c02184b90285010e021816502aa055c054805b04521ecc301405b80be016c125814280b7010c0b281570072014c059805f01820034138805b0d4620c436b8695060219ca02dc05f00b6018c13881ac80b7010c0b2815302ae00e402980b300be03041ba849d001a10c42b4864104f615e436b842f00b6012c1db80d19052069a060c67f0dae0ae202fc00d0072010c0b2815700a602cc06380c100be034434140b3815a1f9c05940d19022069202fc0d10a3a010c006830b018e017c39040d181820034021816502ae02a40aa8153007205f404e87df04521e4a060c00d02ca054c0688169013a03040bec2a706620c5400d40c182ca055c0b480ab036a010c05480c1014e0274068815502a600340be80950e1d05f618580c703f607b40f781d905a2065415e87d300be094c29a832d0aa105a6387816502ae014c02182dd02aa046c38b40d1808605940ab80530072034406a804701660692068c0ad034902a60298199015203420b2c21702e204ce02381d3007206fa021c1330096010c10b81708087209c0998351009602ec0aa8165014e02ac2bf81a7008505960aa80cf02bf14a422f4133904e04cc0e98285008e05e423881428267209c01c800d0ef204cc0a98145013a02ac06481a702f211c432b8323034e05e4238867f054e0c540d3817908e219fc15383c30765051601c81fc8267)) (q (ReplayFast.packedGroup 6 0x384074861a802b005402580ee81d7073406c80ed018a1bac06b40ad80ba02b2069c827028502b606680cf0632074406981fa8013002405640a5814a03aa050c0c5014103ae09480ea81f711b401384a701690126024806681f30044028c0510e1502e610e80b8804b009405c4015802a02e2021c0430171017e02f80b881ef06dc05c400b801602e2020c0410171015602a80b8800f001c05c40f3844e02e2077c181017103b608380b881d705ec05c40a1814202e206cc0d9017102c605880b881d304ac05c40e7833e02e2072c6d9017103863c180b8806f00dc05c406f80de02e206fc1730171037608080b881af0b6c05c40d58cca02e2069c2bf0171033e37980b8819b1e2405c40cb874e02e2064c2a10171031e1d580b88027004c05c40c5828e02e2061c3eb017103061f380b8804702e40118040817302e413940bf812e1a8a05bc0eb08e902d635180570d3d027e0078463003d025630880570c1d018604f80608127027c0fe40198032186201fc6a30c2e19fc03b84a10a59002622680950126002406d4025821200fc012408981d2022202ec23f00b9023e047805c8167121c13d40af890e09fa056c49b0a4102ae12385208153044c29040a5822a1482051c2610a41027e1338520813312ec29040978972148204ac47f0a41024e23e8520811b129c0c34041802a0102038c36700e1002e084800a800f0f940034087866a02ba02ac0d900a902060088142804f015c013400f801e188200ac21f002901de2dd80570b7101c6042810b01d9014607e800f801e0e44338402984720172007c46d0052003c3788080801f003c0088204801f19cc42480290a4211b400785b10dae0c8c02b866f08160d4432682f303b601740288147038e024c3c186b108a601da014c0710ce5007e014862e8003000430e4005803e0012017c00506a22062002c00508ce00ba002c02f00ae148400283510692093403381af0462118c03f405b84960a2a002c701005e118c2368521000a18bc34a805b0a42015c34f82310cb215a436c868080ff19642b48680805f19cc2908057005e0d441a4824d0c9a19bc3338569046220ea017c02f016901ee002870a805f01ec125802e80fb015c033407b80f61bb4350407b80ae09fc03d861708ca1d0c11a81c680f7148423680050fca015c13f84650e86004402b8027038e000c0c6823f0c16106c02e87e106da1d2403a4079881608cc16b405f80ae091c122824902fd002e06c81350016056401f812e80bb1fdc2e6405b84961bb202bc43100ae207c05640578f4201e2026c0110e8500a602685bc800316bc000864c802300440148467005d00a6008802f035e00443604027895a019a008c46d0022009c02e80290f8e02aa013c011097211b4101800f0e150046008805708da0254046826300da025c38580050a42171c39e807b014a1c5a008c05f004e080c014870b015a12d402d849d00ae0044049808d00fa156c04380a90e02173411185cd0ce60db4086806703d601fc29e86b3025a0e6c03b407f8c9a1e1419186d7107501f6014870b015a12d4033805b08c6015c049807f002217641b3810d00fa1c0432c81030a4e0a7203ec057011a160405482ed03d61a541cd80be8053016c01380690152080c01486fd062d016e0138057012a080a013c02708ce027a013c09900b6027c0d7800100fa009c04b87c6804f015c013807d08a608841d3409f80ae026402d807d004e181c335809f08a61e7204cc1d1013201ac05b846d0145027e05b846d013e028e310800f0155026623180010c5e0744035c06d012d016e05b8057013201ac054847280af028c385805b000201b4101805b00ae02cc3d681e508a602fe0d780778df60fa403b405b816611b438580050cea19ac02d800f0f061b5c1f4805703ca16c437a845300ef01dc16d40b988ce212204bc06903c100460088247008b01140174011817211dc05c82450022025c05140bb88c600ba008c0b90176172405c846d017e1b0400840bf80d202a405f81e30fd207a40e8807d0a6902fe05c828b0172025e034806d0232025c14782990f6e068205dc46d08ee093402e405f80be185a05cc24b016b1c2c056c46d000a1482055c05d0c4100a607b80288153162401440a384ee00a204fc4ed0051026e0c28414812f06ec0144091830a0722045c18f005102260c28242810f04fc014407d829600a203dc1bd005101b60a0802880d709040144069847a00a2033c1cf0cdd017e13e802880a71174237849d005d008e011805280b705340144055829e03943bb4013882600a2008c697000a189a004c0130012004414a405382d60642023c2570429010e12586c08083062c088815a807f0fdc06d403d838200a201cc4a70fe100d61b9848880630cf419d85ba80570db43cb4023822203cc0114029841a1782012c10902a1008e12f81d3034e1ef200ac015015a00941a38023017a04440ae87750e59008e00a8025069200a401581d70b2e055c011808d08bd00ae00a80ad004a0d24394802b0ab611742bf402b802a00941a4800d08bd009600a80ad0e520094015877f010e0772015c015004a02b43948295006200d403480cb01a61dcc08880bd05b2117a012c015006a00c403480cb005201b404a802502f200ac01c87ca805700a40188015006a01a404a80f90056) (ReplayFast.packedGroup 5 0x8601980070026009c00083c9094a15342de80f704121dc430c855f0daa002a003c0070026184c05a80130041009e0048658804300042a6800900ce19642de83cd01ee035419f82090c32054c3b186ad0abe014a009c013002f116402180628027000401384a1002600a41b68007004215340408069002d001e000854d01e6031400480670092001c015c0b901ad004e0008027094200a41b680130056008603a840b004100ae00984310a9a004405980ba802700a4013807d00ce004c22c809500ee000422c86430b36042c018836d0942153400480bd01ee03540a98617007e095c410836f005607c404e826f063d00ae08584a106da095c410823309fa140427f85090a8615dc0238059032e00aa009c0010a9a01b40348013007a022c07180d48053153402e8319018a07a42318072804f002436d4023800201fc05a40218ada137421b401980020f2c25385190a7a155c2ba8001083600d41798437005a10f40d5840d080606cc2ce829104b603c4406401788ba071a004c00900b6034a004c0d3005e000406980c108da002401080b50b7a042c33983670f46006434080fb083600e437480168043000406980c100ae00240138465009a1e8c00c80670836020c2b386d50fe2174200fc45900c50026004854c8033025c23a400f812e0112005c8470001002602e80df00ba030c06280ad019a114c065400181a6015c236800900161c2c02880f900f6003c11580670362008c010800108c61964025813101d60062000c00f003e00042058333053d008e069846d00f602ac09b402181a6002c032809e8017034c07a80d908ea11e400580230016034c07a854d08f20c8c23a805f093a015c0338011001200541b384630b7a1964042810b0ac214f426583090536031407340158ce6193403c85b080171534062800a8013008400a800880471da406d815905920fdc037402180a2008c004400b81a603d4020400981a611b400481370156092c03d400981a6153400880f500ae036400481370016019405784790ed2031405080db01ce035c05480c90135002606980570a9a019c00880f508da036402a80610e1601ec007801f000208b40d884b306ca102c19982f30dba15b42b784dd0a8610ec1c680c5014a105c1b780e701ae02c40648021005200240bc826d0121018606980f500ba031405840558a9a027c069805501ea036402e80b7063211e401281ed052a0562012c1d1011e078a005c0d301ea036409b806508f21da40ac800b05922004012404181ce002c15b8478802b0054020404b801a012c2c0812506320184044404b8396029c37e8093011101060e581110082))) (q (q (ReplayFast.packedGroup 3 0x21c1848541053613740628293018d004e0088045002200a42a68005039601ac0048271035a118c00a40118286034422c80b30002153401380110d020dd411d852f085e006c0a980d48023153400281cb01aa071401b80e1019a055400e828300761602002c011000a003c00f4011904e001405f80450d45002e04c869e800f153402e8025009e033a002c013000e002c00486a3000a0394011400b80261c22003c0130c260084009800700861a8a003c54d01ee185c00384a7001615f42bc84f709ba0004003801300421534013843707fe106c25383cb05e610f406286a30b7a06a400880c7011a062433980710159) (ReplayFast.packedGroup 2 0x7c00380050a9a072c051806b0012002c009801500cd002e0088007000a15340e5806b0012002c00ac45d0029004e2a680050012071401b80e10f6e0a32008c01100060012008c0110026138400080130022153400281cb00d60024138849d0cb220c42de864705e60cf400c84cb0ce6001c3c58367010a)) (q (ReplayFast.packedGroup 1 0x82c000802a800703cc00140078e02000a002c00d0005000600080dd0007027c00280030ce6010c0f34005802e000e00280030022003c00f86a30022) (ReplayFast.packedGroup 0 0x2a68001000a034c0038003018a082c015400181a615340038003018a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487461 : (runProg 6 (evenMask 217) (s2487461,get4 s2487461 0) p2487461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h84 h92 h106 h123 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487461 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1392 u92 92) u123 123),Z2755,(R Z4032 u126 126)⟩,⟨Z444,Z1634,(R u121 Z3144 121),(R Z4145 u126 126)⟩,⟨(R u71 Z746 71),Z2058,Z3578,(R u71 Z746 71)⟩,⟨Z1054,Z2418,Z3902,Z1054⟩⟩,⟨⟨(R u65 Z65 65),Z1502,Z2817,(R Z4070 u106 106)⟩,⟨Z500,Z1757,Z3267,Z4164⟩,⟨Z803,(R Z2222 u123 123),Z3670,Z803⟩,⟨(R u71 Z1172 71),Z2537,(R Z3936 u126 126),(R u71 Z1172 71)⟩⟩,⟨⟨(R u84 Z181 84),Z1543,Z2887,Z4096⟩,⟨Z574,Z1868,Z3309,Z574⟩,⟨(R u84 Z901 84),Z2255,Z3761,(R u84 Z901 84)⟩,⟨Z1223,(R Z2646 u123 123),Z3961,Z1223⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1586,(R u58 (R u57 Z2951 57) 58),Z4125⟩,⟨Z626,(R u37 (R u7 Z1973 7) 37),Z3386,Z626⟩,⟨Z969,Z2330,Z3861,Z969⟩,⟨(R (R Z1336 u92 92) u122 122),(R u84 Z2683 84),(R Z4008 u106 106),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1404,Z2767,Z4037⟩,⟨Z459,(R Z1654 u92 92),(R (R Z3232 u59 59) u61 61),Z4149⟩,⟨Z770,(R Z2139 u41 41),Z3591,Z770⟩,⟨Z1092,Z2432,Z3910,Z1092⟩⟩,⟨⟨(R u65 Z71 65),Z1513,Z2850,Z4074⟩,⟨Z523,Z1799,Z3273,Z523⟩,⟨Z810,Z2227,Z3710,Z810⟩,⟨Z1184,(R Z2592 u122 122),Z3942,Z1184⟩⟩,⟨⟨(R u84 Z186 84),Z1555,Z2910,(R Z4100 u126 126)⟩,⟨Z581,(R u101 Z1892 101),(R Z3316 u126 126),Z581⟩,⟨(R u84 Z906 84),Z2259,Z3784,(R u84 Z906 84)⟩,⟨Z1232,Z2652,Z3965,Z1232⟩⟩,⟨⟨(R u71 Z365 71),Z1597,(R u58 (R u57 Z2955 57) 58),(R Z4133 u106 106)⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),Z3433,Z652⟩,⟨(R u84 Z1003 84),Z2343,Z3874,(R u84 Z1003 84)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u84 Z2688 84),Z4018,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2791,Z4047⟩,⟨Z477,(R u37 (R u1 Z1666 1) 37),Z3246,Z4154⟩,⟨Z777,(R (R Z2194 u41 41) u59 59),Z3616,Z777⟩,⟨(R u7 Z1145 7),Z2459,Z3924,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1519,Z2859,Z4078⟩,⟨Z535,Z1818,Z3280,Z535⟩,⟨(R u65 Z851 65),Z2231,Z3722,(R u65 Z851 65)⟩,⟨Z1197,(R (R Z2616 u49 49) u59 59),(R Z3951 u106 106),Z1197⟩⟩,⟨⟨(R Z269 u5 5),Z1559,(R u121 Z2942 121),Z4107⟩,⟨(R Z595 u92 92),(R u101 (R Z1904 u69 69) 101),Z3328,(R Z595 u92 92)⟩,⟨Z915,Z2269,Z3791,Z915⟩,⟨(R u121 Z1271 121),Z2674,Z3973,(R u121 Z1271 121)⟩⟩,⟨⟨Z386,Z1606,Z3095,(R Z4137 u106 106)⟩,⟨(R u7 Z713 7),Z2025,Z3446,(R u7 Z713 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2383,Z3880,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1367 u25 25) u59 59),(R u84 Z2692 84),Z4024,(R (R Z1367 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1475,Z2808,(R Z4063 u126 126)⟩,⟨(R Z488 u106 106),(R u101 (R u65 Z1704 65) 101),(R Z3262 u123 123),Z4159⟩,⟨Z794,Z2205,Z3653,Z794⟩,⟨(R u71 Z1165 71),(R u121 Z2516 121),Z3932,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1532,Z2881,Z4088⟩,⟨Z568,Z1853,Z3297,Z568⟩,⟨(R u84 Z891 84),Z2239,Z3757,(R u84 Z891 84)⟩,⟨(R u84 Z1215 84),(R Z2641 u123 123),Z3956,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1568,(R u58 (R u57 Z2947 57) 58),(R Z4112 u126 126)⟩,⟨Z599,(R u101 Z1932 101),Z3372,Z599⟩,⟨(R u84 Z950 84),(R u37 Z2285 37),Z3829,(R u84 Z950 84)⟩,⟨(R u121 Z1279 121),Z2678,(R Z3978 u126 126),(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z424 65),Z1629,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4141⟩,⟨(R u71 Z739 71),Z2034,Z3528,(R u71 Z739 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2392,Z3884,(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1388 u92 92),(R u101 Z2738 101),Z4028,(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1395,Z2757,Z4033⟩,⟨Z452,Z1636,(R u121 Z3150 121),Z4146⟩,⟨(R u71 Z748 71),(R u121 Z2102 121),Z3579,(R u71 Z748 71)⟩,⟨(R Z1072 u69 69),Z2420,Z3904,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z66 65),Z1503,Z2821,Z4071⟩,⟨Z503,(R Z1760 u106 106),Z3268,(R Z4165 u126 126)⟩,⟨Z804,Z2223,Z3689,Z804⟩,⟨(R u71 Z1174 71),(R Z2588 u122 122),Z3938,(R u71 Z1174 71)⟩⟩,⟨⟨Z182,(R Z1550 u126 126),Z2889,Z4097⟩,⟨Z576,Z1869,Z3310,Z576⟩,⟨(R u84 Z902 84),Z2256,Z3762,(R u84 Z902 84)⟩,⟨(R u84 Z1225 84),Z2647,Z3962,(R u84 Z1225 84)⟩⟩,⟨⟨(R u7 Z335 7),Z1590,(R u58 (R u57 Z2952 57) 58),(R Z4128 u126 126)⟩,⟨Z631,(R u37 (R u7 Z1974 7) 37),Z3390,Z631⟩,⟨(R u84 Z999 84),Z2340,Z3866,(R u84 Z999 84)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2684,Z4011,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1406,Z2768,(R Z4041 u106 106)⟩,⟨Z467,(R Z1655 u92 92),(R (R Z3233 u59 59) u61 61),Z4150⟩,⟨Z771,Z2170,Z3613,Z771⟩,⟨Z1097,Z2435,Z3916,Z1097⟩⟩,⟨⟨Z87,Z1514,Z2855,Z4075⟩,⟨Z525,Z1813,Z3274,Z525⟩,⟨(R u65 Z840 65),Z2228,Z3716,(R u65 Z840 65)⟩,⟨Z1186,(R Z2593 u122 122),Z3943,Z1186⟩⟩,⟨⟨(R u84 Z187 84),Z1556,Z2911,Z4102⟩,⟨Z583,(R u101 Z1898 101),Z3321,Z583⟩,⟨Z907,Z2266,Z3786,Z907⟩,⟨(R u121 Z1265 121),Z2653,Z3967,(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z366 71),Z1598,(R u58 (R u57 Z2956 57) 58),(R Z4134 u106 106)⟩,⟨Z675,(R u101 (R u71 Z2000 71) 101),Z3434,Z675⟩,⟨(R u84 Z1006 84),Z2344,Z3875,(R u84 Z1006 84)⟩,⟨Z1341,(R u84 Z2689 84),Z4019,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1461,Z2792,(R Z4048 u126 126)⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),Z3247,Z4155⟩,⟨Z778,(R Z2195 u59 59),Z3617,Z778⟩,⟨(R u7 Z1148 7),Z2460,Z3926,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1520,Z2862,Z4080⟩,⟨Z538,Z1831,Z3284,Z538⟩,⟨(R u65 Z856 65),Z2234,Z3724,(R u65 Z856 65)⟩,⟨Z1198,(R (R Z2618 u49 49) u59 59),Z3952,Z1198⟩⟩,⟨⟨(R Z270 u5 5),Z1560,(R u121 Z2943 121),Z4108⟩,⟨(R Z596 u92 92),Z1905,Z3333,(R Z596 u92 92)⟩,⟨Z917,(R Z2270 u106 106),Z3823,Z917⟩,⟨(R u121 Z1274 121),Z2675,Z3974,(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z398 1),Z1611,(R (R Z3099 u122 122) u123 123),(R (R Z4138 u106 106) u126 126)⟩,⟨(R u7 Z719 7),Z2028,Z3449,(R u7 Z719 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2385,Z3881,(R (R u84 Z1018 84) u92 92)⟩,⟨Z1378,(R u84 Z2693 84),(R Z4025 u106 106),Z1378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1495,Z2811,Z4066⟩,⟨(R Z491 u106 106),Z1712,(R Z3263 u123 123),(R Z4160 u126 126)⟩,⟨Z795,(R Z2219 u123 123),Z3663,Z795⟩,⟨(R u71 Z1167 71),(R u121 Z2523 121),Z3933,(R u71 Z1167 71)⟩⟩,⟨⟨Z141,Z1534,Z2883,Z4090⟩,⟨Z569,Z1859,Z3299,Z569⟩,⟨(R u84 Z892 84),Z2240,Z3758,(R u84 Z892 84)⟩,⟨(R u84 Z1219 84),(R Z2642 u123 123),Z3957,(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z321 71),Z1569,(R u58 (R u57 Z2948 57) 58),Z4113⟩,⟨Z609,(R u101 Z1937 101),Z3373,Z609⟩,⟨(R u84 Z952 84),(R u37 Z2291 37),Z3830,(R u84 Z952 84)⟩,⟨(R u121 Z1280 121),(R u84 Z2680 84),Z3979,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z428 65),Z1630,(R (R Z3104 u92 92) u122 122),Z4142⟩,⟨(R u71 Z740 71),Z2055,Z3572,(R u71 Z740 71)⟩,⟨Z1028,Z2408,Z3885,Z1028⟩,⟨(R (R Z1389 u92 92) u123 123),(R u101 Z2740 101),Z4029,(R (R Z1389 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1397,Z2764,Z4034⟩,⟨Z453,Z1641,(R Z3182 u61 61),Z4147⟩,⟨(R u71 Z751 71),(R u121 Z2106 121),Z3585,(R u71 Z751 71)⟩,⟨Z1076,Z2427,Z3906,Z1076⟩⟩,⟨⟨(R u65 Z69 65),Z1504,Z2824,Z4072⟩,⟨Z519,(R Z1763 u106 106),Z3269,Z4166⟩,⟨Z807,Z2224,Z3690,Z807⟩,⟨(R u71 Z1175 71),(R Z2589 u122 122),Z3939,(R u71 Z1175 71)⟩⟩,⟨⟨(R u84 Z183 84),Z1553,Z2894,Z4098⟩,⟨Z577,(R u37 (R Z1888 u5 5) 37),(R Z3311 u126 126),Z577⟩,⟨(R u84 Z904 84),Z2257,Z3763,(R u84 Z904 84)⟩,⟨(R u84 Z1226 84),Z2648,Z3963,(R u84 Z1226 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1591,(R u58 (R u57 Z2953 57) 58),(R Z4129 u126 126)⟩,⟨Z635,(R u101 (R u71 Z1988 71) 101),Z3427,Z635⟩,⟨(R u84 Z1000 84),Z2341,Z3868,(R u84 Z1000 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u84 Z2686 84),(R Z4015 u126 126),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1413,Z2769,Z4043⟩,⟨Z469,(R Z1657 u92 92),(R (R Z3234 u59 59) u61 61),(R Z4151 u126 126)⟩,⟨Z774,(R (R Z2191 u41 41) u59 59),Z3614,Z774⟩,⟨Z1117,Z2456,(R Z3921 u106 106),Z1117⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1515,Z2856,Z4076⟩,⟨Z529,Z1814,Z3278,Z529⟩,⟨(R u65 Z843 65),Z2229,Z3719,(R u65 Z843 65)⟩,⟨Z1191,Z2594,Z3945,Z1191⟩⟩,⟨⟨Z189,Z1557,(R u121 Z2939 121),(R Z4105 u106 106)⟩,⟨Z585,(R u101 Z1899 101),Z3324,Z585⟩,⟨Z908,Z2267,Z3787,Z908⟩,⟨(R u121 Z1268 121),Z2655,(R Z3971 u106 106),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1600,Z3052,(R Z4135 u106 106)⟩,⟨Z678,Z2011,Z3439,Z678⟩,⟨(R u84 Z1009 84),Z2345,Z3877,(R u84 Z1009 84)⟩,⟨(R (R Z1363 u25 25) u59 59),Z2690,Z4021,(R (R Z1363 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1469 u25 25) u61 61),(R Z2803 u126 126),Z4052⟩,⟨Z480,(R u101 (R u65 Z1698 65) 101),(R Z3259 u123 123),(R Z4156 u126 126)⟩,⟨Z785,Z2200,Z3618,Z785⟩,⟨(R u71 Z1161 71),Z2461,Z3928,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1527,Z2871,(R Z4085 u106 106)⟩,⟨Z541,Z1843,Z3295,Z541⟩,⟨Z859,Z2236,Z3741,Z859⟩,⟨Z1202,(R Z2619 u59 59),Z3953,Z1202⟩⟩,⟨⟨(R Z298 u69 69),Z1562,(R u121 Z2944 121),Z4110⟩,⟨(R Z597 u92 92),(R u37 Z1906 37),Z3339,(R Z597 u92 92)⟩,⟨(R u84 Z945 84),(R Z2271 u106 106),Z3826,(R u84 Z945 84)⟩,⟨(R u121 Z1276 121),Z2676,Z3975,(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z415 65),Z1623,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4139 u106 106)⟩,⟨(R u7 Z723 7),Z2029,Z3452,(R u7 Z723 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2388,Z3882,(R (R u84 Z1020 84) u92 92)⟩,⟨Z1381,Z2694,Z4026,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1496,Z2813,Z4067⟩,⟨Z493,Z1726,Z3264,Z4162⟩,⟨Z801,(R Z2220 u123 123),Z3665,Z801⟩,⟨(R u71 Z1169 71),(R u121 Z2525 121),Z3934,(R u71 Z1169 71)⟩⟩,⟨⟨Z159,Z1537,Z2884,Z4092⟩,⟨Z571,Z1866,Z3307,Z571⟩,⟨(R u84 Z894 84),Z2241,Z3759,(R u84 Z894 84)⟩,⟨(R u84 Z1220 84),(R Z2644 u123 123),(R Z3958 u126 126),(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 Z327 71),Z1584,(R u58 (R u57 Z2949 57) 58),(R Z4114 u106 106)⟩,⟨(R Z621 u5 5),(R u101 Z1940 101),Z3382,(R Z621 u5 5)⟩,⟨Z958,(R (R Z2299 u41 41) u61 61),Z3854,Z958⟩,⟨Z1288,Z2681,Z4001,Z1288⟩⟩,⟨⟨Z436,Z1631,(R u121 Z3142 121),Z4143⟩,⟨(R u71 Z742 71),Z2056,Z3574,(R u71 Z742 71)⟩,⟨Z1032,Z2414,Z3886,Z1032⟩,⟨(R (R Z1390 u92 92) u123 123),(R u101 Z2742 101),Z4030,(R (R Z1390 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1400,Z2766,Z4035⟩,⟨Z455,(R Z1653 u92 92),Z3211,Z4148⟩,⟨Z764,(R Z2112 u106 106),Z3589,Z764⟩,⟨Z1091,Z2430,Z3908,Z1091⟩⟩,⟨⟨(R u65 Z70 65),Z1512,Z2843,Z4073⟩,⟨Z522,Z1773,Z3272,(R Z4167 u126 126)⟩,⟨Z808,Z2225,Z3708,Z808⟩,⟨Z1182,(R Z2591 u122 122),Z3941,Z1182⟩⟩,⟨⟨(R u84 Z184 84),Z1554,Z2900,(R Z4099 u126 126)⟩,⟨Z579,(R u101 Z1890 101),(R Z3314 u126 126),Z579⟩,⟨(R u84 Z905 84),Z2258,Z3764,(R u84 Z905 84)⟩,⟨(R u84 Z1227 84),Z2650,Z3964,(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z362 71),Z1592,(R u58 (R u57 Z2954 57) 58),(R Z4132 u106 106)⟩,⟨(R Z649 u69 69),(R u101 (R u71 Z1997 71) 101),Z3432,(R Z649 u69 69)⟩,⟨(R u84 Z1002 84),Z2342,Z3873,(R u84 Z1002 84)⟩,⟨(R Z1339 u122 122),Z2687,Z4017,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1416 u20 20),Z2780,Z4046⟩,⟨Z472,(R Z1658 u92 92),(R Z3236 u59 59),Z4153⟩,⟨Z776,(R (R Z2193 u41 41) u59 59),Z3615,Z776⟩,⟨Z1124,Z2458,(R Z3922 u106 106),Z1124⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1516,Z2858,(R Z4077 u126 126)⟩,⟨Z531,Z1817,Z3279,Z531⟩,⟨(R u65 Z849 65),Z2230,Z3721,(R u65 Z849 65)⟩,⟨Z1196,(R (R Z2615 u49 49) u59 59),Z3948,Z1196⟩⟩,⟨⟨Z247,Z1558,(R u121 Z2941 121),Z4106⟩,⟨(R Z593 u92 92),(R u101 Z1901 101),Z3327,(R Z593 u92 92)⟩,⟨Z910,Z2268,Z3789,Z910⟩,⟨(R u121 Z1270 121),Z2659,Z3972,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z369 71),Z1603,(R Z3077 u59 59),(R Z4136 u106 106)⟩,⟨Z697,Z2022,Z3443,Z697⟩,⟨(R u84 Z1012 84),Z2382,Z3878,(R u84 Z1012 84)⟩,⟨(R (R Z1364 u25 25) u59 59),(R u84 Z2691 84),Z4022,(R (R Z1364 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1470 u25 25) u61 61),Z2806,(R Z4056 u106 106)⟩,⟨Z483,(R u101 (R u65 Z1703 65) 101),(R Z3260 u123 123),Z4157⟩,⟨Z790,Z2203,Z3619,Z790⟩,⟨(R u71 Z1163 71),Z2487,Z3930,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1531,Z2880,(R Z4086 u106 106)⟩,⟨Z546,Z1846,Z3296,Z546⟩,⟨Z864,Z2238,Z3752,Z864⟩,⟨(R u84 Z1213 84),Z2632,Z3954,(R u84 Z1213 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1566,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4111⟩,⟨(R Z598 u92 92),(R u37 Z1907 37),Z3341,(R Z598 u92 92)⟩,⟨(R u84 Z948 84),(R Z2275 u106 106),Z3827,(R u84 Z948 84)⟩,⟨(R u121 Z1277 121),(R u84 Z2677 84),Z3977,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z422 65),Z1628,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4140⟩,⟨(R u71 Z736 71),Z2031,Z3458,(R u71 Z736 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2389,Z3883,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1384,(R u101 Z2729 101),Z4027,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,Z2815,Z4069⟩,⟨Z496,Z1754,Z3266,(R Z4163 u126 126)⟩,⟨Z802,(R Z2221 u123 123),Z3666,Z802⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),(R Z3935 u126 126),(R u71 Z1171 71)⟩⟩,⟨⟨(R u84 Z179 84),Z1538,Z2885,Z4094⟩,⟨Z572,Z1867,Z3308,Z572⟩,⟨Z895,Z2243,Z3760,Z895⟩,⟨(R u84 Z1221 84),(R Z2645 u123 123),Z3959,(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z328 71),Z1585,(R u58 (R u57 Z2950 57) 58),(R Z4115 u106 106)⟩,⟨(R Z625 u5 5),(R u37 (R u7 Z1962 7) 37),Z3384,(R Z625 u5 5)⟩,⟨Z961,(R u101 Z2317 101),Z3858,Z961⟩,⟨Z1331,(R u84 Z2682 84),Z4004,Z1331⟩⟩,⟨⟨Z440,Z1632,(R u121 Z3143 121),Z4144⟩,⟨(R u71 Z745 71),Z2057,Z3575,(R u71 Z745 71)⟩,⟨Z1038,Z2415,Z3898,Z1038⟩,⟨(R (R Z1391 u92 92) u123 123),Z2753,Z4031,(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487461 ok2487461)
