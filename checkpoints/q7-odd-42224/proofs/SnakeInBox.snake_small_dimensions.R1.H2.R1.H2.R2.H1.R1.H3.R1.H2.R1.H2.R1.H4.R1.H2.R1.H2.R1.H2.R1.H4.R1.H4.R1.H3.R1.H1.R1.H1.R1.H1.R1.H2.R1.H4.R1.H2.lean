import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109962437656616) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 119310502109321) (lf 141304224653533)) (node (node (lf 112711552966797) (lf 109964048269376) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 121510599237829) (lf 3326235)) (node (lf 7822122132367603810436) (lf 35737953542185) (lf 139103053717709) (lf 3424597)) (node (lf 12819112095) (lf 4362592311) (lf 7315742763) (lf 1105974))) (node (node (node (lf 4630585349) (lf 13892943916) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 1925327) (lf 17249050849)) (node (node (lf 5435957261) (lf 1597526) (lf 5435957261) (lf 5435957261)) (lf 62125695672361) (lf 53332287348809) (lf 3178801)) (node (lf 48930482233353) (lf 35738222026781) (lf 53332690051161) (lf 3375457)) (node (lf 53328528777233) (lf 105015844126878) (lf 139104127639725) (lf 835591))) (node (node (node (lf 1122439) (lf 12080300084) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 15906611405) (lf 3326211)) (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 1008925627771322520) (lf 3522875)) (node (lf 32437539397651) (lf 68723570810909) (lf 15906709701) (lf 3408241)) (node (lf 106113677861009) (lf 1153027620231151776) (lf 7449960551) (lf 10201194520))) (node (node (node (lf 92919001391241) (lf 16107044918) (lf 92919001391241) (lf 92919001391241)) (lf 90673421238059478307651620) (lf 62127843385361) (lf 3244303)) (node (node (lf 86321931657363) (lf 131955623329876) (lf 86321931657363) (lf 86321931657363)) (lf 103366241058964) (lf 68725987057693) (lf 3408201)) (node (lf 103914654638229) (lf 139101174472885) (lf 62129454243913) (lf 3383707)) (node (lf 29139809902627) (lf 14295867589) (lf 132506789224625) (lf 109961632350236)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274993704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 8560226109437932765320) (lf 140754468831452)) (node (node (lf 9961593105864873607174) (lf 12885606464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 120960776315028) (lf 3522845)) (node (lf 47830836387863) (lf 1531963) (lf 8265136760400524181660) (lf 3424599)) (node (lf 14966579351) (lf 34638576148511) (lf 130857723322538) (lf 1105987))) (node (node (node (lf 78582687194285503361908741) (lf 11543560236) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 89464347790445215167578120) (lf 1053962173398220994) (lf 141304224555201)) (node (node (lf 5436219409) (lf 1597542) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 53332287332377) (lf 3473717)) (node (lf 84628054252200188107210760) (lf 68723570860085) (lf 12986944728738600517664) (lf 3490145)) (node (lf 53330676293657) (lf 35738222010417) (lf 139104396091597) (lf 16912449543))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 778319) (lf 3449251)) (node (node (lf 84672462880915) (lf 1695830) (lf 84672462880915) (lf 84672462880915)) (lf 7084346957107568115856) (lf 14967087323) (lf 3350935)) (node (lf 102814874558611) (lf 106115557187765) (lf 15839592644) (lf 3506545)) (node (lf 8264866511433774596240) (lf 565315) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 6198790635083801870468) (lf 13087752250) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130303739125901) (lf 123709085556937) (lf 3490065)) (node (node (lf 117108525670547) (lf 16107044950) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 123709890978005) (lf 3162443)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 1974505) (lf 3506559)) (node (lf 29140078338053) (lf 98530627489893313900199942) (lf 9445818464106941382832) (lf 10469687324)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 630851) (lf 1153060608667254972)) (node (node (lf 1695889) (lf 138551351017536) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 1540282755513507910) (lf 3424553)) (node (lf 84023517438318590189256710) (lf 104466222637226) (lf 6510338139) (lf 3227993)) (node (lf 35736342749213) (lf 4228309039) (lf 68727060930637) (lf 1105999))) (node (node (node (lf 10000375941) (lf 102266661453876) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 5167947789) (lf 141303419248833)) (node (node (lf 11879456905) (lf 16913031292) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 15101272277) (lf 3408183)) (node (lf 720660063086346376) (lf 35738221977645) (lf 141302345474257) (lf 3408231)) (node (lf 123705863954589) (lf 11806208975238779568160) (lf 15906480301) (lf 94568200896536))) (node (node (node (lf 22541666230281) (lf 1597494) (lf 22541666230281) (lf 22541666230281)) (lf 102816082649251) (lf 1827023) (lf 3383707)) (node (node (lf 15944596496389) (lf 1695846) (lf 15944596496389) (lf 15944596496389)) (lf 3825639445) (lf 53332555817045) (lf 3473729)) (node (lf 1286173) (lf 103916399665325) (lf 129757942939812) (lf 3187075)) (node (lf 1335331) (lf 1613893) (lf 13577312605488510992432) (lf 92369446043676))) (node (node (node (lf 24740152582149) (lf 116560715481146) (lf 24740152582149) (lf 24740152582149)) (lf 8707709976289488486540) (lf 132505178546321) (lf 3408153)) (node (node (lf 117108525703317) (lf 138553498501216) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835849238) (lf 121510733455517) (lf 3293515)) (node (lf 1302559) (lf 7084401006900703232156) (lf 1908905) (lf 10470088732)) (node (lf 99517413499043) (lf 1646665) (lf 696373) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 105564659515436) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1695949) (lf 25636356158)) (node (node (lf 1695903) (lf 1695939) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 1777753) (lf 3195179)) (node (lf 1253401) (lf 104466155389082) (lf 6376054815) (lf 3277151)) (node (lf 18143888220177) (lf 106115691405471) (lf 16175177963) (lf 704519))) (node (node (node (lf 73735) (lf 109963242962996) (lf 73735) (lf 73735)) (lf 1044928033423917192) (lf 15906513101) (lf 3227907)) (node (node (lf 14027202705) (lf 13422477384) (lf 14027202705) (lf 14027202705)) (lf 132504104607919) (lf 14564368537) (lf 3522871)) (node (lf 972865490711134344) (lf 68723839311917) (lf 9445746397716005191840) (lf 3539303)) (node (lf 106113677893785) (lf 141300197744801) (lf 7584211051) (lf 105563317338136))) (node (node (node (lf 79791760605864921497911300) (lf 14227767350) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 24741897609229) (lf 62127843418185) (lf 3178765)) (node (node (lf 46730922074117) (lf 16913129596) (lf 46730922074117) (lf 46730922074117)) (lf 12617949348) (lf 68725987057749) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 1612349146718330918) (lf 3416479)) (node (lf 11476983971) (lf 117111747322053) (lf 13577312604388730732592) (lf 102265050841116))) (node (node (node (lf 9887797112474236461060) (lf 131953878499386) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 8855446076609906966672) (lf 3522841)) (node (lf 99516339626117) (lf 31339772813337) (lf 123709890928797) (lf 3211601)) (node (lf 4228112411) (lf 1564735) (lf 132506789159081) (lf 11543830572)) (node (lf 11611218085) (lf 99135754527523827993837576) (lf 17248887001) (lf 102265856147496))))) (node (node (node (node (node (lf 286739) (lf 11274936360) (lf 286739) (lf 286739)) (lf 12148121765) (lf 119311039013001) (lf 141304224653501)) (node (node (lf 918828891648401540) (lf 12885549120) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 119311307415701) (lf 3375389)) (node (lf 1237015) (lf 35737953542169) (lf 121510330736797) (lf 3539285)) (node (lf 10671579287) (lf 4362592303) (lf 7449960491) (lf 12483354682))) (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 1794243) (lf 17249050817)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 35737416605713) (lf 53332287348761) (lf 3309873)) (node (lf 84628054144109948558278664) (lf 68723839311931) (lf 53332690051153) (lf 3408225)) (node (lf 53330676293661) (lf 1581121) (lf 16980517101) (lf 1106022))) (node (node (node (lf 1237127) (lf 123157382692916) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 15906480269) (lf 3350935)) (node (node (lf 10134659219) (lf 14227767375) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 6376104027) (lf 3195197)) (node (lf 50031738724379) (lf 68723570745373) (lf 15906709669) (lf 3441009)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 7449960495) (lf 13892780056))) (node (node (node (lf 110511187435657) (lf 16912449590) (lf 110511187435657) (lf 110511187435657)) (lf 90673421184014633310388236) (lf 62128917192721) (lf 3260687)) (node (node (lf 99516071190675) (lf 138552693194836) (lf 99516071190675) (lf 99516071190675)) (lf 34638441930791) (lf 51132995575837) (lf 3424585)) (node (lf 121506840682645) (lf 106115557073053) (lf 62129454243881) (lf 3408255)) (node (lf 29140078370853) (lf 14295801989) (lf 9445818464107210014928) (lf 10469629980)))) (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 8560262138234951729288) (lf 140754468831420)) (node (node (lf 1187975) (lf 123158187999296) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 118761551593620) (lf 3260711)) (node (lf 47832447000599) (lf 1414164371881812010) (lf 9298167940976811278492) (lf 3473751)) (node (lf 14966841503) (lf 4228341815) (lf 1941613) (lf 1597575))) (node (node (node (lf 10000343173) (lf 131952938975276) (lf 10000343173) (lf 10000343173)) (lf 89464347826474012186542088) (lf 5436448837) (lf 17248952545)) (node (node (lf 82209907429036952849055752) (lf 16107044931) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446953) (lf 48933972287513) (lf 3506485)) (node (lf 84628054252200188107194376) (lf 33539064438813) (lf 12986944728738332016672) (lf 3514795)) (node (lf 53330676293649) (lf 35737953509409) (lf 139104396091565) (lf 16912539772))) (node (node (node (lf 22541666164741) (lf 12482723894) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 909391) (lf 3482023)) (node (node (lf 1220629) (lf 15033172047) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 14832853147) (lf 3375425)) (node (lf 120409073885339) (lf 106115557187757) (lf 15839592612) (lf 3539313)) (node (lf 8265006124671624773784) (lf 581699) (lf 62129856946257) (lf 10201382936))) (node (node (node (lf 7379382255801213173892) (lf 109963645616186) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304812916909) (lf 132506252353741) (lf 3211543)) (node (node (lf 117110136283283) (lf 16912449622) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103861798) (lf 139103322218715) (lf 3195211)) (node (lf 8117414157133615939724) (lf 139100905971885) (lf 16175145161) (lf 3539327)) (node (lf 95119098552483) (lf 98531217785703672605851654) (lf 9445818463007429755056) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 98967589650476) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 745549) (lf 7449862207)) (node (node (lf 1302663) (lf 13422362691) (lf 1302663) (lf 1302663)) (lf 26941189365801) (lf 1540282755513507862) (lf 3457321)) (node (lf 84023517546408279781031942) (lf 104466222637210) (lf 6510338135) (lf 3391835)) (node (lf 35736342749209) (lf 4228309023) (lf 68727060930605) (lf 1695879))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 128104984289445) (lf 100344827939109294114897932) (lf 1157563658807279808)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 123709622493337) (lf 3424567)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 123709622460577) (lf 3424615)) (node (lf 106113677910169) (lf 11806208975238779502624) (lf 139104127393965) (lf 98966247473176))) (node (node (node (lf 40133852274697) (lf 13422362678) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 1958095) (lf 3178761)) (node (node (lf 29139004497941) (lf 16107044943) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 68725987057755) (lf 3506497)) (node (lf 18143888236565) (lf 103916399665309) (lf 61029942616103) (lf 3219847)) (node (lf 2885984291) (lf 46734412161093) (lf 111225344864161882050265136) (lf 94568469331996))) (node (node (node (lf 24740957921293) (lf 12482953274) (lf 24740957921293) (lf 24740957921293)) (lf 8707709974640019669132) (lf 132506252353681) (lf 3424537)) (node (node (lf 99516071190661) (lf 16107044966) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036613654) (lf 139103053766813) (lf 3342667)) (node (lf 4228128799) (lf 9298023808194401697964) (lf 15638012073) (lf 11274616839)) (node (lf 11611185315) (lf 44535120453641) (lf 2105577) (lf 94569274638376)))) (node (node (node (node (lf 1597603) (lf 11543273516) (lf 1597603) (lf 1597603)) (lf 96218610196643) (lf 1794253) (lf 210014103650366)) (node (node (lf 1695919) (lf 14227767363) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 53332287348821) (lf 3260715)) (node (lf 31337759301641) (lf 1548349) (lf 105784551419033653416149022) (lf 3293535)) (node (lf 35736342732825) (lf 105565935583406) (lf 139104396091627) (lf 1106006))) (node (node (node (lf 188423) (lf 12080242740) (lf 188423) (lf 188423)) (lf 1044931881915957384) (lf 14832738501) (lf 3252619)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 15101272265) (lf 3359035)) (node (lf 972865490711117960) (lf 68723839311901) (lf 9445746397716005126304) (lf 3309933)) (node (lf 123705863938201) (lf 141300197728433) (lf 7584211047) (lf 10201096216))) (node (node (node (lf 92918464454789) (lf 704566) (lf 92918464454789) (lf 92918464454789)) (lf 33538393350181) (lf 62128917192781) (lf 3195149)) (node (node (lf 46732801155093) (lf 14227783764) (lf 46732801155093) (lf 46732801155093)) (lf 12617949332) (lf 53332555767837) (lf 3227973)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 1612345848116068390) (lf 3473789)) (node (lf 93469629776035) (lf 13758963909) (lf 132507192107217) (lf 105563585773596))) (node (node (node (lf 9887797121270329483268) (lf 138550948364346) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 1744981) (lf 3195163)) (node (lf 117110136348821) (lf 35737953558569) (lf 139103322218701) (lf 3342673)) (node (lf 6375596059) (lf 35738356244535) (lf 15638012073) (lf 12080021511)) (node (lf 99517145063557) (lf 99135754527527676485877768) (lf 17181769944) (lf 105564391079976))))) (node (node (node (node (node (lf 548883) (lf 13892911144) (lf 548883) (lf 548883)) (lf 11611185285) (lf 8560262142083443769540) (lf 141304224522429)) (node (node (lf 253969) (lf 13893107776) (lf 253969) (lf 253969)) (lf 11745452199) (lf 121510330671253) (lf 3391773)) (node (lf 30238247673875) (lf 31339638497305) (lf 139103053717661) (lf 3359063)) (node (lf 12819095707) (lf 4362592287) (lf 16040960235) (lf 12885426183))) (node (node (node (lf 2483200005) (lf 11543429164) (lf 2483200005) (lf 2483200005)) (lf 89462576903014139050622984) (lf 1925315) (lf 141304224686305)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 62126769446957) (lf 48934106505241) (lf 3375413)) (node (lf 84628054252200188107210772) (lf 33539064504365) (lf 53332689952801) (lf 3440993)) (node (lf 35736342700049) (lf 35738356260921) (lf 16175177933) (lf 16107044871))) (node (node (node (lf 1368199) (lf 12080431156) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 663631) (lf 3391749)) (node (node (lf 10403094675) (lf 14228774996) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 6376087579) (lf 3277117)) (node (lf 10404368998033204142098) (lf 95509714816837451367415836) (lf 15637979301) (lf 3457393)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 7449927727) (lf 116558433779736))) (node (node (node (lf 110512261177481) (lf 105565599039546) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238059478307602444) (lf 101553310987325458780586000) (lf 3293455)) (node (node (lf 117108257235091) (lf 15033172054) (lf 117108257235091) (lf 117108257235091)) (lf 34638441930775) (lf 68725718556701) (lf 3457353)) (node (lf 121508719763613) (lf 139101174472877) (lf 57731273269289) (lf 3441023)) (node (lf 24741763391493) (lf 7822338331541218279556) (lf 9445818464107210014896) (lf 13892812828)))) (node (node (node (node (lf 1204357) (lf 11275124776) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 8560262142083443769480) (lf 140754468700348)) (node (node (lf 1302673) (lf 12885737536) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 120960574849172) (lf 3309863)) (node (lf 47832446984211) (lf 1414164371881811994) (lf 1826911) (lf 3490135)) (node (lf 8191210140627843104918) (lf 4228341807) (lf 68727060930667) (lf 13422362631))) (node (node (node (lf 11074084997) (lf 138550008840236) (lf 11074084997) (lf 11074084997)) (lf 89464347826477860678582280) (lf 6241787981) (lf 17248952513)) (node (node (lf 10805715085) (lf 16107724912) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 53332287234073) (lf 3522869)) (node (lf 88520954912905) (lf 68723570860077) (lf 12986944727638820388896) (lf 3539297)) (node (lf 88521357631641) (lf 96716463925156082222497824) (lf 16980484301) (lf 85772107743256))) (node (node (node (lf 40133852209157) (lf 12885426230) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 1712335) (lf 3522821)) (node (node (lf 29138736029715) (lf 15034081376) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 122060556427418) (lf 3408193)) (node (lf 120409073868947) (lf 106115557187741) (lf 15570862244) (lf 3252619)) (node (lf 8265006124671624741008) (lf 1614019) (lf 62129856716849) (lf 131951596797976))) (node (node (node (lf 7379454313395251101828) (lf 12482895930) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739076749) (lf 132506252353737) (lf 3277079)) (node (node (lf 86321931657349) (lf 15033221216) (lf 86321931657349) (lf 86321931657349)) (lf 1396149973103861782) (lf 123709890977949) (lf 3244363)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 16175145129) (lf 10200743943)) (node (lf 99517145063587) (lf 98531217821735768159698950) (lf 1024085) (lf 10469818396)))) (node (node (node (node (lf 1335431) (lf 11543167020) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 876635) (lf 25636487262)) (node (node (lf 1433735) (lf 13423370312) (lf 1433735) (lf 1433735)) (lf 35737416622125) (lf 1540279456911376406) (lf 3506473)) (node (lf 83573018345606) (lf 855787295844155546) (lf 6510338079) (lf 3277149)) (node (lf 53328528793625) (lf 96111964126363120197550110) (lf 62129722466349) (lf 14227767303))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 14027432133) (lf 3187075)) (node (node (lf 11879587985) (lf 13893173320) (lf 11879587985) (lf 11879587985)) (lf 106114751783081) (lf 14564368585) (lf 3473719)) (node (lf 972865490711134356) (lf 68723839311925) (lf 9445746397716005191888) (lf 3457383)) (node (lf 123708011454623) (lf 11806208975238511067168) (lf 9298240007368015970476) (lf 10200989720))) (node (node (node (lf 40134926016521) (lf 647222) (lf 40134926016521) (lf 40134926016521)) (lf 1053937981860438178) (lf 1712209) (lf 3227913)) (node (node (lf 46731190542357) (lf 16107823216) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 53332555816989) (lf 3522881)) (node (lf 51129237069845) (lf 139100906021045) (lf 61029808136231) (lf 3375485)) (node (lf 2886000675) (lf 46734143692805) (lf 13577312605488510795824) (lf 98966515908636))) (node (node (node (lf 24740957888517) (lf 123157785346106) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 3473689)) (node (node (lf 117108257235077) (lf 16912449638) (lf 117108257235077) (lf 117108257235077)) (lf 35737953558581) (lf 123709890928845) (lf 3490125)) (node (lf 6375612447) (lf 9298023808194401632412) (lf 16175145161) (lf 11275395112)) (node (lf 12148056227) (lf 44535120437257) (lf 2105561) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 13087637548) (lf 873787397950718084) (lf 873787397950718084)) (lf 95668720124038) (lf 1925325) (lf 210014103650366)) (node (node (lf 927837191354318982) (lf 14228676692) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 48934106603593) (lf 3309867)) (node (lf 48929945346057) (lf 35738222026805) (lf 122610177917086) (lf 3318163)) (node (lf 53328528777241) (lf 105565935583390) (lf 16980484331) (lf 15033171975))) (node (node (node (lf 319495) (lf 13893009460) (lf 319495) (lf 319495)) (lf 1044931881915941000) (lf 15906480325) (lf 3285391)) (node (node (lf 1543675923) (lf 13422608456) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 15101272217) (lf 3391803)) (node (lf 1269787) (lf 33538661785629) (lf 9445746397715736690848) (lf 3285391)) (node (lf 106113677893777) (lf 869299194305052832) (lf 62129856897071) (lf 13087473688))) (node (node (node (lf 92919001325701) (lf 15033172022) (lf 92919001325701) (lf 92919001325701)) (lf 59926672416805) (lf 62128917192777) (lf 3162383)) (node (node (lf 46731190509573) (lf 123159530176596) (lf 46731190509573) (lf 46731190509573)) (lf 12148048020) (lf 68725987057741) (lf 3342663)) (node (lf 103914386186389) (lf 106115557138605) (lf 13208364209916567142438) (lf 3539325)) (node (lf 1351717) (lf 14295834821) (lf 141303419347153) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 6241820693) (lf 3244315)) (node (lf 117110136283269) (lf 35737953558553) (lf 123709890863261) (lf 3375445)) (node (lf 10805829787) (lf 35738356244527) (lf 1925227) (lf 12080701492)) (node (lf 12148088997) (lf 99135754527527676485861384) (lf 2072701) (lf 11274838056))))) (node (node (node (node (node (lf 548899) (lf 116559507521576) (lf 548899) (lf 548899)) (lf 12148056197) (lf 7969930299079227113608) (lf 139104127525053)) (node (node (lf 385041) (lf 116561118134336) (lf 385041) (lf 385041)) (lf 12819226795) (lf 120960776315076) (lf 3440925)) (node (lf 30238650343447) (lf 35737953443865) (lf 139103053652125) (lf 3408215)) (node (lf 12819095703) (lf 34638576148527) (lf 15906726059) (lf 12886007872))) (node (node (node (lf 4630814725) (lf 123156845821996) (lf 4630814725) (lf 4630814725)) (lf 89464347826477860678582308) (lf 1925339) (lf 141304224686273)) (node (node (lf 5435957257) (lf 835651) (lf 5435957257) (lf 5435957257)) (lf 62125695672337) (lf 53332287332425) (lf 3391797)) (node (lf 84628054252196339615170568) (lf 33539064504349) (lf 12986944728738600517712) (lf 3473761)) (node (lf 53328528744465) (lf 35738356228145) (lf 16175177901) (lf 16107233392))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 647239) (lf 3416479)) (node (node (lf 10403111059) (lf 704591) (lf 10403111059) (lf 10403111059)) (lf 132504104607889) (lf 1558297154291458074) (lf 3277119)) (node (lf 102815008792731) (lf 95509714830349899516968988) (lf 15906414757) (lf 3482023)) (node (lf 123708011454609) (lf 1597507) (lf 131407344681134) (lf 10201251864))) (node (node (node (lf 110512261243017) (lf 12482797626) (lf 110512261243017) (lf 110512261243017)) (lf 130303739125925) (lf 101553901283135817486237712) (lf 3326223)) (node (node (lf 99516339626131) (lf 835670) (lf 99516339626131) (lf 99516339626131)) (lf 31339772698647) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 62129453998121) (lf 3473791)) (node (lf 29139809902597) (lf 56630687899719) (lf 8892402629997261095088) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 131952670539816) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 8560262142083443753096) (lf 139104060407996)) (node (node (lf 1433745) (lf 131954281152576) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 990910679573102740) (lf 3375401)) (node (lf 47832447049751) (lf 1414164371814563866) (lf 53332690034775) (lf 3539287)) (node (lf 1318945) (lf 4228341791) (lf 62129722712109) (lf 13422878792))) (node (node (node (lf 13221568645) (lf 12080037940) (lf 13221568645) (lf 13221568645)) (lf 89464347826477860678565896) (lf 5436448781) (lf 17248821441)) (node (node (lf 10805715081) (lf 16912449603) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 12691792317210304249880) (lf 3359031)) (node (lf 119307817394313) (lf 68723570860061) (lf 123710025212065) (lf 3359079)) (node (lf 106113677910173) (lf 11806208975238779568176) (lf 16980484269) (lf 92369177608216))) (node (node (node (lf 40134925950981) (lf 548918) (lf 40134925950981) (lf 40134925950981)) (lf 129205167038635) (lf 1695943) (lf 3547567)) (node (node (lf 46730922074131) (lf 835663) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 1810525) (lf 3440961)) (node (lf 981871590655615122) (lf 139101174472891) (lf 15839297700) (lf 3449251)) (node (lf 8265006124671490523280) (lf 1630403) (lf 13577312605488510992464) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 13893058618) (lf 1155085) (lf 1155085)) (lf 8707709976289488486564) (lf 123709085524113) (lf 3375385)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 139103053766869) (lf 3260747)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 1908937) (lf 10201653272)) (node (lf 11342749859) (lf 113263053914246) (lf 1024053) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 102266124582956) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 12175328519692063703106) (lf 25636487230)) (node (node (lf 1433759) (lf 1597519) (lf 1433759) (lf 1433759)) (lf 62125695688749) (lf 12617996333166656798742) (lf 3522857)) (node (lf 86871553228934) (lf 103366643761306) (lf 6376087639) (lf 3211615)) (node (lf 53330676293663) (lf 106115691405487) (lf 13429788191944845393964) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 14832771277) (lf 3195139)) (node (node (lf 14027071633) (lf 116561655005256) (lf 14027071633) (lf 14027071633)) (lf 132503030849705) (lf 119311307448473) (lf 3506487)) (node (lf 972861642219094152) (lf 35738221912093) (lf 8302034753247350751392) (lf 3506535)) (node (lf 88521223381137) (lf 11806208974138999439392) (lf 1957999) (lf 102264782405656))) (node (node (node (lf 40134926082057) (lf 1695798) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 53331750395977) (lf 3326217)) (node (node (lf 29138736029701) (lf 16912449615) (lf 29138736029701) (lf 29138736029701)) (lf 103915996881045) (lf 53332555767885) (lf 3547567)) (node (lf 51129237020685) (lf 103916399599773) (lf 1612349146718330950) (lf 3391869)) (node (lf 11476967587) (lf 11953832472922519257092) (lf 13577312605488242360368) (lf 10469425180))) (node (node (node (lf 42334217805837) (lf 12483084346) (lf 42334217805837) (lf 42334217805837)) (lf 3288719403) (lf 8855378520966094717072) (lf 3490073)) (node (node (lf 117110136316053) (lf 138554572243056) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813353) (lf 139103322218709) (lf 3178833)) (node (lf 2080595991) (lf 9298023808193998979228) (lf 16175145129) (lf 11543085063)) (node (lf 99517413531813) (lf 99135754527527676485877828) (lf 1908953) (lf 11274731560)))) (node (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 1794255) (lf 17249050865)) (node (node (lf 1140957193) (lf 704579) (lf 1140957193) (lf 1140957193)) (lf 26941055115281) (lf 48934106603545) (lf 3391789)) (node (lf 18143619751945) (lf 35738222026797) (lf 1843297) (lf 3342687)) (node (lf 35736342732817) (lf 105565935485086) (lf 15906726061) (lf 15033491552))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 1400875) (lf 13758931085) (lf 3293443)) (node (node (lf 1812111379) (lf 131954818023496) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 14564270233) (lf 3506491)) (node (lf 32437673631771) (lf 68723570810925) (lf 9445746396616225063072) (lf 3375473)) (node (lf 123708011454621) (lf 1153027620231151792) (lf 7584210991) (lf 109961363914776))) (node (node (node (lf 110512261111941) (lf 835638) (lf 110512261111941) (lf 110512261111941)) (lf 59926672416781) (lf 53331750363153) (lf 3211535)) (node (node (lf 46732801187861) (lf 14227914836) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 53332555702301) (lf 3375433)) (node (lf 121506572230805) (lf 106115557138589) (lf 1908841) (lf 3359103)) (node (lf 24741763391523) (lf 13490495621) (lf 141303419347121) (lf 13087506460))) (node (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 12544200349672429617172) (lf 3277083)) (node (lf 6641530511650192507012) (lf 31339772715033) (lf 139103322218653) (lf 3391829)) (node (lf 10805829783) (lf 4362592315) (lf 7449976939) (lf 442375)) (node (lf 11342749829) (lf 119311039013061) (lf 1711436585126035516) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27ce4de889093e3071425e813893df0e6404e49ed8502060404e49eb8be2221a354c64b0d5127a6226844f0819279e25f89b493cb07bc11e46898c9e1a224f1c3dd0a9927860f682d893bf0d8416c49dd8b56182a324c6490e49276e206840b086a11e2335c66b0cf71d4c33d469f8eb21a7a4a7c36105b51bfe4a786fe93b3038c16d49d78b5e182a4eac2d5120a1b324e9c66b0d331d4c34c49d181ee122a4e7c5af0c1d27361ae82d893970dac16c492b92561a124e4c35d138f080c16c49c5897e17ea4e1c61f0bf5227644e801c938315cc4dfc4bb137b18842fd49bb8ade26d24dcc4b9136f15c44dac6230bf526ce1ee854893631e5c462809c90d321a43c1801c935f0d844d6c1fd05b126ae0fe82e0935315bc2fd469b8cfe1cf434d49a7858608ea4cac8330c4621224b7c57303fa08e2489c60d11120d8442045538aa6185a345c73d0d15191e4b783ae80df214c0378647116e265445e85ed1182244c1b5881f06c222044d18801053a0d54435831b06f60bec4d2c2131245268e2b885fa932b191c45b85ed1182244c1aa886b06da1f841b0888106d6207c18d8895132a17dc45e8853132220040fe854b05ba15342d6803507c9267e39983b2932b066c0d187bf097a22ea4c8c37b124925464b187209227264432388b70bda2304037878f116a2254306860b05b60b642ce89511226038c26049918c8e22dc2f688c100de182c2fd854305b125f628984928d5f03dc16d46478d5e191c3c7889512a20b624adc95b0cdd1ae635c84930c9e1c3a357c06f132a032c07b80fb0f7e1f8445e88b910a6042c4cf88bb096217ec357888103362642357c55f06c20d741a488c1103e21ac1c585710ad2200445f82ff0b2625f42dd82ed0ba21abc4d0c7610e7d264618d838105fa26424cfc10b033a144c25184930e0a1c2432886490cde1d9409282fd11020d24435899d871618624cdc12513331abc3b0866e932f022420b865f0ea61baa4c7c98f0d5d2656323878f112a254416e4993821626461d8892105d9263e328898d8d960ec24c5c4b1131313e424449578962255a3afc5050c19191e075806f12ee0b7418d8203103e1d7c440834903fa200435984b10c8e22ea359c9650bf5191e43586470716214a323c8bd1172214c28982130c321d8c3b286470c921af4359830d05e604f408180c892af13dc244475f92ee0c6c07582dd03fa200414e88bd10a6084c4c3406f8f1e225403788c10bda17bc45b88390ebe07f410189511002207c45e885312ee084c18d895711020a744c3c2fb130b0e04491c923075d260e36987298e561ca24abc62d06be22fc4ab87e0930317e44b2c5450915255e15085631301253e3ac87228ebf01bc46085ed116e17bc41c82dd05b203dc07d831b0f7e1f844a7854b0b1622f442989830ca21d7c4ab85bb117e18b4315896493071b2c3aa85ff09c222ec317888103360bf41c083b092af214c45c86170c2a0e0428988810c5e22ea4a7c06f118217b445b85ef10720b7407d87e101ee1efc16c831b0abe15c42b488bd100222fc4be89811102066c18383b70da2192c3a289570b26207c1a8886b06fe253a4abc569117e22f42af895693030c6c317835d1176207c2dd84e10b2617444bfc5ff0eae1d024bec2ab054222041ae881e92f7174430a897992c61cfa4bbc0eb05b525d630182d892e70a944b8c5bb076625be399861680df01bc3df86210c46259645d88811172214c289894c929f15c445e88010b760aac30b8941876a1cce4a0875e8dab144c341c6d5129e1862037c623110201bc1c0885285a31d3c399406f8c462204310806f117509d632786b880df22e428986190ebe194434186cb12ca20e42f888b70c3e12e445f896f0912133c30286010a0a1f8419981a307660ec414882a505560b4440f880102b607e4037827492df03c43f0833303460ecc15282ab103e20044b6c5af03f2259e2b8854a92cb22e428986190eca192438487630c8e1af43af86510e42259c45b849b0926040c4b280ef0fc225ae26d81a30a5125a62dd890092cf12e407b84890c0a0b6a4b2c78f112a0b6c16e831b06aa254443580c9027a0c324b1c7610ebd258618383b492bf03f4170495d8e661d3c3b2495b8a26256632887050925255e2dd85d092ab144c294495383360eda4a8c1f5040e00724a7c64f0ed5252e289894a929b0bf41c0894b8216186417689498eca251e3a786b2928b1d944a1c74f0e11174e2c584550ba525063b086ca8d5b193c35646a78d4e1d64338493f81ca122249ec08900b219743a88652927703ec16f46678dba190e04486430ccd24e603e809c926f1384294493583b20872499c1b5038e0272497c569125d24c62d382030a9524be2d3854a925b032c16d492b8eb21b323abc7590ead24a61b083be924f1d84397492585f60a7410983ad12470bac490c6cb123f1d84357491d8e9e1b3a48dc15b02b201d40a0813f1233002404486370ea6197a31dc0090c7318ec31c49178c9e1b5248ac7590dfd244e27584fb0851244600484170c721d34376490f89ee1822486c3610c15242e23982c50bd124260a58316920f1abc17649058eb21a9a350c65d0ea21a82481c1d704aa1096212801c9203084c2ac44df88b6137c29648ff89aa143c29448fd87ba121a47dc2a5075d23e617a82fd0f65) (q (ReplayFast.packedGroup 6 0x12b4544475385ea26123a8c093145d0f3e22783ce803b1e9c00e474f8f3e1d3a3a6c7ab0e991d1e3b787468e8b1e043a247358f0e1cd2395c77d0e551c763cb889c8e371e6c38e47138f461c6a388c7710e251c363ba87108deb1de438646f18f1e1bd2214c79308511b263c886c8878f1e241e34285808a0a121f7c44f07dd0fb63c986f08797111c1e543eb888e0faa1f4c44707d10f2e1e583ec87d70f2c1f543e987960fa2214c78b0851006e00d8428802300442144019803210a200ec8ad00391d3e452801c8e9b22c400e47478f7a00723a2c85100391cd643f801c8e5720dc00e471d9142007238dc8a900391c4e3ef801c8e231ffc00e470d903a007237ac89500391bc644c801c8d93225c00e4423884600721e3c3c700390f361e6801c8c831b2432046818d921a0232bc6c90cad105e38e841681131c7404440098e3a0022375c71d0e351b9e3a687108daf1d4c37546378ea618da361c7530d85196e3a9865a8c9b1d4432640298dae00a234bc6d70d2d1b8e3a786e2898f1d64263463f8eb218fa35ec7590d7910ce395843281571cac05546e58e561c32334c72b0dcd19963a387448cc31d1c39a465d8e8e1b92263c713098d10ce37a8432882f1bc420b40ab8cd202aa044c6650111193632e80888c8b198404440298c9a00a231fc6450051002631f80088c831904004491b8656246a565cad515ad2a262b38a888d5300ec3544a878ace2a1a53bc01114ed28be04c8a2e93230c7c4c8493d807224f2505c49f15dd0f3e1e78a0a955b15e4565496f80ce25ba10cc03d0431119e222846687af0f241eb451b8892146a02cc03900b10fb601f83ec87d700fc1f543e9807e0fa2232c44508c9044e01d8112822300ec0884a69889a2b9249ac62b15590f961e683e480db01040364069808201a2035c04100d511de226847688eb113423a4479889a11e208bc043022d0a161428934843b011410e451d88a214721f7c3cf07dd171e22985c6822b010c08a412d808204b20afc15f14d12bbe08584928cc7198c04449ed821621ca31bc63700111d86109822a849b093413746c18dae1b0235dc7610d7502d605a89ec95db082c177463984960c421cec145001218e433e439b873a025c1cd4003828a000c1234acf90de2b3a575c5a70aa1146628c8517132d2ba60fc85508743023c04683a0920f1d844834ae788a2113429e473d842616ec2ae46638e7a198a572c43708f12b8e265831295b721d4289887295af2b5c56d4ae1809204da56fc3d10aa12b76105823495b717a42f584410b0a10a256cc43b086e101256bc3cd079e101256ac453089a17a2569c45d0bb12b46024822a94c3017c5304acf8f060272566c1ff0a952b2e16280650475143e28784908db71d3436d46558e9a19521fbc56107ce0fdc36fc4910e0a1b7a564c10b033a124c384c5290c9319243844ac78b521822096c0af005604b40354ac5933204a2561c57713851bce379841695830d4416f4abf82522af653c83b69577117c1fd4ab98e4a14b255bc35f05c12ad61a982d8956712fc2bd806708152ac617e837b075a2abe4908aa8955b15d4555c4bb0bf51aa6083810512311a4e35486929553042c1764aa78ae21532552c56507ce156a350c6a101112a8e0ce852c94ff12b45464679895a29fa339c74f0ce5193e32786788cbf197c0444aa185aa241437046a785aa1a9c0954a9f86c21aba54ec37907852a6e07d82da8ca31944085890695331b3c4a38a728c97192c3494a9781121bdc3a8865c923b247411746918e9e1a4254ac9830a592a4e11783b5123b24743484a9188ba06a41fe83b5151f24743714a8d88ba14b2545c32115151bb637684169517066c1d84a8983522a1e155830700ae08bc0958a858d261d1c33a4a83895206a40924a7f833a29fa540c4ab14ff015c0954a7d83ca08ba377c31f075d18f620b863d0ddd29ee107838705d519de395867694f324743394a7794ba07fc11c854b0a9a10f401783e494eb159c22e83fa94e7084c175498586622612538c2130aca08aa537c4ef091929b627b84b1091d29ae2dd85130bae124439f87058ec21c12534c0c514cf132c0a74a6586920b62531c57114c307fc11c4a5f86c2183252ec1ff07c6153252dc18f076129661c083ae94af0adc04e4a5581ea122a374c2c70572027231ac6350dd2105a529c5bb0a26186a528c2af08c617620e7c5bb0ac624020e5c1cb011a073a051c0a501460ed2527c28d050608ea380c74f0e0129361c582ec949717b44034a498bde2042523c46d0a7929162dd85ce8dd71bac20b4a4393aa0eda520c5f10f6528fe18f887a947b07f416e4a3b8b46223a51cc20b03b528de1258316946b03c428284889467094418849ef872e27ba518c5130c3128be0be8a0d86260c5c0c08a0c945b0d6c3064a2b8af627124f9c9f3111528a62f88858944f17c44034a258bda1f3a511c50514430d9c3064a1f86620c7440b49a192c61d52397c9a10e5d28762f888b6943717bc3f84a199426285e41f8a158bda2122509c5f1142317bc4714a0f86620cd44164a0d850e0272505c04707dd28262dd8558940f0dac0f882de940b080c501c5af0a9528060f889ca8d0b1d6434249ff8b46152a4fec43d087618224fdc5f10f8927e625e89bc93b727a44ed49f78bbe152a4fac5f11065) (ReplayFast.packedGroup 6 0x492000c44b06f61e7445188ef055616fc2dd85b9076a064c0d2864d0112198c32186d90d3a1c6436e80010a361bcc24f810b092a0fac02b856707a611641fe40018826130c262830f048e000410681d3044a015c090811f07ae11fa57dc8dd15f62382088c5af0c21021e08880dc80130dec3ca889b11861f9c1908a8b0d96247c35d8963149a2254175830b0c2e0414043820d0b06002434e824695132aa442048379552239a06ec83701b9246e00c801b0de920de456891b0f621edc14e831f106d246e4568a890c42187c582881710ea21e414e81a90702246a582c37b160a1b2c48f8af8960f159c2c585d8960b1bbc413882b15f706a415583b495f30dec4c24ae5853a0c7c1d7830d0d7a1b32544c8ad1322204c418829d063e0dec1d786cb108a274e48f8a728ddf0a74377499186da1832458c991116122561c582ff112a29323efc36b0c19044645682570fbe1f3c3db87b30f5a0dec1b583210c1a188430f87c90f9a0aac52c86cb123e1aec4b18a4d05d60c3418586170c32083c1068141027e160c123851313a604423efc8ad0fbe1f6443d883103360dac306861f10f228be1c082ab12370ed43658927039e21da454c01b003221a23efc8ad06f61f7c3ea87f106d61834310861f0fd61fbc0d482ab11520ed244ec01b00321c423efc37b115a28ba3cbc12b024a012c02888948f131b2c48f863f94e6237a207c057095a29d21eac01b0f11037606e87f50ff21fdc3e8881107aa1ef43fd43d58f5e22b454440dd881e1e5c06e882d10261ec440a8b1b05fe1f4c06a8817093222741bd8897151612ec3678827104a19cc0858a8281bb103c3cb80dd105e218c3da884b0fae2c7c1c3c32b01aa1264183829d03360edc36786d30ce61ca4095805710a612ec42e8ae510b5037620783870f9e1edc3d987ad160e22b41bd832b053a1f7a03ac0dd00ea0f5402781e50c7d0e1e3cb8b1300e5060e1078b1080e72c24039832b161501ce24c80731236188c59087db09b62be4444407396120bfc24c87f10f5222bc46b80d500e612ec47888eb09b6067408581250cde19c40c1891f0d0a0e1c58b82ee92372c2424c891b00e612ec4898b050c1a0d8457d8842960b222c57dc4db15f3144c564491b8faa297c3ed407385fe126448d8af911821ea445788d7112218bc31688f111ee159c039491b85fe126457d8b0480e7015c06a82ff09b6067433c866f0ce219d448f86850c96056c115807312352bee06a82ff09322bea53dc05715ed246e53d891a96270a7444e8499163212ec58987d90fd61fa40d48ab096270a7417f80d503360edc36586cf0ce604ac092810b10e6227c463837b16252c6614e889d05fe126444b87d906f60ebc365891f15521fa2428c30b061a186412184c50739103e3cb885116322c74207882f10c62c7e3de884c881f0bfc207849f09522c7c59088910c5e23c2590c6230c42222a58fc91311d52c763fa87fb0f7a204258dc7bd10312c663e787b3160f1ef43dc440f881e2c1a0c1c66f0ce2247c34282eb03062c5e0ad820d00e6246a120c24112312c564a48a72881f2c244d48b150fe222bc46b889101aa18bc47884db033a103c57b810b11d52c56311862110fa220c3ed888b01aa136c0ce8b0f081f15bc1c58049081e247c5898a4c881f1bf4390847f0a5a0f4422a840e96270144025891f11292c4610686a8961f0e2c095866f123e2c36539888c960f2c245838b0b8faa1f6c3de87f09613219443d87bd10612c1e57e8b05918223d4475838b14e60f9c581c10b16031adc57fc6e509292bf606a8af915f7244c0858afb0cde049c02b888114be20e257dc10b15e92be606a86230c42187c440888b111e136c0ce867908ba2ae63398ab895ef049c3378af5923e2932579c2a10bb12bc63488742845708340ef822a90a31e5c44e8851102a218c3fb87b510961f5c578849f10b52bc6183829d03360edc36987290d96258c42d8af115af0dfc56b4af18c422174572c4db12a92b5e30c850d0a2614e442e4851913a22b44288ad70f5a127c3f44ad7915a2b5c3d7849f10112b5e56b87b1093e209256bc29d15ae20dc3db4ad7893e21cc4c8c19b13222b5624f88e6915b0bec17e87ae913b22743e9831f0fb1214642887d30fb21f4414e88ac90a321443fc87af15130dec433ca8b0d96247c554880890a32144433881706f628be54586cb123e2616554887f94e6239a433c38101aa066c14e83b70d9e19cc092812b00a2012c365891f116221fc436886703061aa2458c19b01aa0a741db86cf0ce604944c8810b11cd22b61bd83af11531b2c48f8a730fd922962a6854b114310f41f2489d86420cdc40b489984860c2a44bc0d50336225c1bd881710d60a7402b83b714f204aa44bc3b10d961b3c48f8673024a04ac025805700a2224c459889583061aa443fc20d05d521463d887b7053a20de1bd87df875e1b2c48f8a730f951e5e438883f0f8a201c47188590fce208c3cb87de903b023416547ff80e6117c05547df910e1ef61b0879f8c4618323cbc32b06f6066c49288de8307083c17540c78306031c08b4791853616344cb42bb85760ef23c5c14906250af63c5831285670d2c15982bd13de02740a383148f170534211478980321c723bcc24904960fb404e4771910a093c00888850496093c00c87348eb3))) (q (q (ReplayFast.packedGroup 6 0xdb43ed4867885a10ac23f47bd86d60db43e9438f888a1124295437d85320df41d7417582e605d430c438d8896112430a437b8a2a0e3a050c38d0b7e185a000c0010ff2201c40887bd0fee0dec45680a10f5e2c7c43389910fa12c764028b1c8f7b1fec3de8807163f17c43fa40a18f5e1ff43b988030c46188430f87fb1016203c45681a90be21fd40508b1e8b0719842ab40a1835212a41bd832101aa136c54586cb0d9a1b4c48f86bb12c61a1439482eb0616186430b815b09be14b413e85830142064a58fc7d106da1a2c18f87f314020b6416d8201163d2506085851312811a2e1bd83b10d96247c35d8963149a0bac185830d070e186430b8105020e09f40ea84c5028a0864345867e963f039c3864b1d8022006c00c870c870f0dfc001411b82361252000c001070e218a05fc19d09b6117405f4ad38ace2b4a58dc5bb0c292c6629585cd0c3514962eb85250c350e3e1c78618962f168c3044b138e521a524bdc5630b7625ea588c5bb00062c3e4bc85d0961b16743074b0b8c06152a1c3c001070e2162584c37f0ddd0f5600883d4960f0dfc5454b058e32237a1c3c5f1070d18d6132826100f2091431a865895fb0de4001416f910a05ba44ec01111392bee36589630c352be60f18a4291630e0c1c28644870f00044588387105d2b963658a9192c628821c3ca91070e1ed256bc56910550e1e183884b0c1a0c6c1b5836d102a1f5c14e838703360edc365896315ae216a548cb1f105d29ee2d6859d082528be4208a2186fe28c2209c83d082527ee0d4819b0fd5261642b801b002200643a248b18002187c43080011162212a4a0c4a91506124c48dc7050cdd22c631180011162213205fc0bf0bad244e0738734916318843da82ab060e217c42e81a906fe250400148a992c6000c47643df87be1522428c20313951f7e518885a8f2f2514248471f89a2135c379471986fe1b661d786c58e66000a06ec45f08ae064a05fc7490e5214b2001c5bb0c2d0006000800311c61f3c43d80bf0be2037234dc2130ab5130e2b485e481bb224442480dd019603543f883eb86be0b6a06ec87b0716037447883eb128e1d9430c851311d50fae17f898481bb0e2c06e85390a1a23ac30c89451415037617f8499097623ac460810b14f502fe44882ff071618b447b862f11e202fc06e40038002000c43885f116110d1e00888a8832b0224331869d0cfe091c0a2830e8327144428a8996810f01440d3812a80e7015c2b3822e800700040438003071601cc4f582ff0be2021441181e303261ac431f4193810a208c192890505aa288406987e68223004448d40738c4627aa001c38b0006064c3de8813107e044417f819510860d1c423860d06ce1f54039853f08da20e42558afc868f0bfc1a387bd10260a8435a89470cca1d9430c850d0a7214ec03984bb08aa0d9c1f588388827006c00c80110e55064e00181951116221c08882ff0826223c58688331032251c3b286190a1a14e40c980728827221c17f8b0d10320a8441986b5128e19943b286190a1a14e429d8073097611541b6888107d72c1c308419582220bfc0ca83479552244a0cac9470eca1864289891283270db42d1861082df006c00c80110e69044617f86231642187c4478b0d017f251c3b286190c2e144c2dd88e6800702fc1c58002817f20cc4ca80848007095c3ef8623110e0bfc3118b210c3e21f444184a9111e05bc001841305fe0444441887d0f0a2c3425486b10d6e251c0c986bd0cee1d9433f830d0c3205ec26280be80070bfc08888830f0a06740ca81a70cc6022433f869d161a1ac44a386bd0eca0c3418586190c2e13142c1800282df0bfc311861f111e044459084a9110621f43c2816f07d60d1c209c0d5161e012c0288895128e1d9430b85bb11190fae17f81110952220c43e87850d8a2c340c9c6b7128e1ca43b286190c2e145428885b90cc618f423184d70a5905be0ce8195034e0d1c361865e8223083c2df82eb1292185a043c7b90f7a27ec3d9408586ca1832004c20105b100060008a13001217c44384009915a0c741bd800913f6021c2f887951136230c41186ef03c61b2c16a891f0d76258c06980d70109021e1bd86a5120a247c3668a730dde20a2004c31d115a095c4fd8087022217c43f380d305aa079c004411186f61a94482891f0d9a29cc54587ec810f22b44fd825706f60c740a8836f0222188430f85f115f61b2c48f86bb12c62934175830b061a186430b8105020e083c1068583098a051434d8246800322b400088e30f9e21ec4248087105a0c7c0b788b10fe105be0a8816f0f9d02165268105010905be1bd86ef0d96247c554896302de29345728619020a041c26281450a361a0438f416f86f61bbc365891f0d9e19cc4b186bb063e238c0d484a911ae22bc3d488e30f2e033c06c808590a2021444a412180ae0aac2b38a90810f0dec3e788ad010e1fc454586cb123e037653988f4810f0da40b7836905b6039c3a681f105b1000645680dd010e0dbc00087b70c1a188430f887510f206a4517400186de00043d9812102df01fc07c816e82430dbc500811f0e8d00061b788ad0002044208fc0e705b5000630f862104ae2be41bd86b10d6a1adc48f89470d7a2454325865d0dca1b2c3b28afb06f6185c30c80010352144c1da82ab11d102fe0a280bf020a) (ReplayFast.packedGroup 6 0x24960ce812487ef0d1c49288310bde17c443d88710c46188430f886510ea21e4521854d10ea0f441ee886b10ee21cc25083f69487032c0ee803303f207bc40b8a1f10d20a9407287b7060606a45214925868e07f416c831b161621ec2f6887101f603dc3ec87b70a9615342c583dd10d6212c43b887302160f9c25284950e0e250c3ab87650bfe138443a862f0c56219443c838100050d1e1a388710be220c44928a3d0ff12496425834710e217b443d85f11062253c4328adb124a2e1430f887905f60e045b18876970b27145d24a6f87ce2e12492c34710e217b443d85f11062253c4328a6f10ea1edc0d48bad10f2187c4258baf17620c6c1b58925102d2ec62d1860a924b249443b4baf8702212a5d6c7b7109621dc1a388710bda21ec2f88831129e21945378875060e06a45ca4bab94e624841da4b958ac60aac2dd8b9497431b9439b4adb868e21c42f888310bda21ec56d894f10c92b6e5378875068e21c42b7886b094e15a443c88770abe0aac5354a7585f60e045b14a6b88ba21cc1f38a6a94df0d1c43885f1106217b443d862114de0d844328a3d0ff229d43db84bd155617ec439887710d6157c2b4884b07ce21e4550c3810b760bec5c64a75868e21c42f888310bda21ec3108a3d0ff229bc1b08865060e29d2542c1dd05b929d62f888310bda21ec3108a6f06da1f641b08865033603544258873093e042c092866f123e0e045544a6f8c1a182c2758baa930313dc310860c8e4f08bc5428128824312b409046b38cba1c9a2fcc307055601ca212cb9d076d0d1e35988310bde21ec21283d107ba21ac1a384ef12ae122424c887707ee21e430f8b1687ef21cc43a845d15b60fda1a3c6b3106217bc43d8bab12ae0d1c2a5855f0ad215c443b88790ff217e428287d913022194311860b10960d9417b8213102e078c1508969844e1a3c4938968930321d418082ab03460ccc4c045f98bf212221a3c6b3106217bc43d8957084a2eac1a38505091217d430443478a8a077443a886f07c20d1c41885ef10f62eac1ee886b0fb229bc25c84810f6e2c3430480d30c46187c432837110f21d640fc87f894df21d42f7887b0bf6188c30f886510f2068c1998a6f0ff207e440b82a513020bd44254a6f86020aac4c0c3b70d96258c5d044258d6620c42f7887b14da29bc43a8bab0a9e15240ee85690ae215bc43b88790ff221ac24685050fb2122c4c084990972182c3db887306360c1402b80d307ce2a8453a420583e6081421245f98bf218225d5c86f0b3a16b41a34ba38426262e1f38b728d670b7416d831b17460d7c432898b0406205c0fe87f9053a077443a8bab10ee1acc25c84b50f6e21ac0d4830700ae159448ec91d076d2eae2fa81fd0ff2122c1ee8ba5909621ac43b887307ce0e045c24ba3974621ec101881703fa1fe43ec8375175a21d45d584e1175e18b45d28879054221dc56d897a975f2e8c43d87d904060dd45d68baf0916126425c87b710e621d42708adb1592212a5d7c87310ea13841ee854510d617ec2508adb109612e456487b6975b18bc25886b2975721d40ce87b70972122c1e883dd0a8a21ac2fd887315b618b4250887710f211741fb4ba38406253c4ab886510ea0b6c1b687d903462e8a5d4c501068d2bbe4398adb15dd2e9e2b689fe974b205c5d1836110f6164c43c862d0ad217ec24c84b9096221cc56d884b0f6e2b2443a4ba383fa1fe440b831b10ca212c43b838112492e864258adb070218625cfc19707612df61918b7c973b19943684b7195522dc45054a57858a295a5cdc38105d92e660fb835105b12e5e399838687e71b2c36786d1124e19cc332855702560fcc2eb4b9584260e041da85590cc21b42504c5bb0aad196e4938a0882f3042c092407b82b2056c0bc807b0cb6197a333c927039d0fa62ac85570422199c1f44b938ae220425c8c4f9171f03c42444b8d842629cc5c5c55d1713198435a40d1809603440954b8784a6076a5c2c56504260bec2ad873904ea29ca5c1c4a90e12282a5c0c35f0fb125e630a89790b9d2dfe339872496fb0c6c19a8339067620c440b87d905b207c459982da96f715941f383fb08aa178c2db855696f3144c30a4b7785fe2da25bac4c10bf52bae1018aea8de718ac23684bb0a7d160618680c106160c342c081450d021bca540c30701aa066c5404aab8ade2aaa5b9cb0105dd2dc637286b696df1f4c08f86f496c31fb407c8b6096db1f5c07c874492a70aac4a94b6b85fe0c1c4264b698716252a5b3c94915512d961c58b6394e625240014b618fda039c3894389820e0e225afc29907060eba5aec323065220ca5adc38b0c2d2d662e18616834b0aa40d283b696af0d7c1ae87d296ab05dc1864b538fd6039c07c874e96a30b6c16c8207040607d437a80e70fa52d3e15287f2969b1c1424a41df83be18ec53ec04b14f92d2e0a2830c83bf077c106822696930bac0c182ec87130e241764a97819e2442232ca9708c92d1e46c801b002200643a64b4583520ec25a1c37f05560c741d743d5918a0f525a0c5a30b5a2cfe46a801b0022006400e4b3d8b46211a59dc5a310552ce62d187ee966f0a841558818966b0e4c1c8865e9667039c07c8868966301440d2812a965f0c84596c1a307612cae07380f90e8d2ca61018826964f13442944b25807600e40944b2386c2)) (q (ReplayFast.packedGroup 6 0x97e1d583a9074e12642fd8c3704be0bf4251882f10ba2e643158815054a218212fc7b317322ad416e87b10f5a032c15287cd0c561f2451884e10ed61d8c344875702b6097c2ff4c398af612642fd8c370936127c3e48621144930de42d82fd0f8d30d618182f50f6930ce2bd8067047930c62bd8c2f80ca08f25a5c67f169530b60d483071831035e06b804d025530ae0368138985304d40158138984f309c3fd83030f5d309e18083050f71309661187fb05ea1fda611c30105ee2132610c8071016126c4044c1f846a02c411c40df81be034c3e24c1d91e217bc4214c1b86820ccc448489d86060ec23f2c7e5113921a61f384a10a2621a260cc057095a04aa60bc2870516076a60ac32b0619304e5398aa90f95304606284cc981f20540f187f692770da449d44d589aa14442944c0d88ba149a605c13b02fe04da2d4c5070b52183a603c1bd180d30261618234980f06bc04e4c0585ba00ac0354c0387ca10745774c01805a01aa5ffc5c1132d1cce3998b448f2316443c849198c5e17ea107c20f041a24624c5c10b094a262a5c4cb890ab52b2e387827505dd1bce4a18bc2899312ec315846d080a10340178069015e02c4379853d09922b2a5fec27515512fee0d48a3102522fe6327876a97ef18644a8852897eb042c1f38494961f2c3c30b4bf3819e036431b4bf181f626225f7c27505d52fb6333868e97d7258c0014be99342000a5f3c1b901e204d25f2c62b17c715a42fd495d8b7625725f0c4f90a712ae655c812a97bf16fc2dc899697bb258c30c4bdb876229e40944bd9805600cc11c4bd7805e00dc11c4bd5809208ea5e9c57103f208d25e8c45d0ac229125e7c19d126d2f360fe854a92bb000c4ae855c979719242484bc981ee080c16e4bc78a3e18ca5e2c0fb09112f065e0861897871d9430c4bc1928a125a5dfc5690a992ef619c83ae9777156c5d0849697730f942d6843b0c1d2ede2a6854b0b5a0f925dac45d0a551c964cd82ec85a71cb4392891705a60eda2e6c5cd0c2d2ece3b28a3085a71a44339812b05a608ba5d7c9830a5519660fb89ca80f3193432c807892eb07f44ba854a8bab0ed45ce85d4975b16ec5bc4ba987020baa5d1c38305360ed2361c10302710d1632f86c306892e5607782da970b0f9c3cb4b3389de1222585c95116f12bbe2b48549086a0a0e2f585e30506171a33cc0d30cf12af62518b4512b21b2a550c73310e529ae2ba89c4948f15242a589fd006e0f92521c9830769258622e85670bad225e22e84a70a5921ce0d4896090d71cbc2ab48698aae1cdc37284908f0706f416083c48eb30bbc4cc81268d570a8403946938d2601ca1fbc2fb05560e044d24347860e0aac0cd8abd150103d607a87b7170a0fdc4358575068e20c42f785f110f621c41ee86478b4615221a3c3f710d615d41a3875910e217b443d861f0c8d0fde07a83f70f6d191e2d18bb105ae152a07ac647068e1aac41885f110e203d407288688d57191c1a380f301c621a21fbc3f10c8e0fdc3fc83470d5621c42f685f1095621ec418861f16661f645d8831b06c20dac4258b6b112e2192355c3f70ff2015c323834701961d6441885ef060a21ec30f85690b46182c18d878310d203a43ec854b03ba082416a83650d56219433b819b148604aa3c1c3e3006615423acc647068e03ac07e88688c8f291c323887b0ad221e42f68871068e17bc57788308c8f191c2f98a468c2712b418386128c8f191c43885f1106207d416c8a470c8e21c42b7886b10ee17c44188b0b10f2157c1fb87f906c22194439884b07ce2a82323cb0b10f2291c2af801707ee1fe41a38783172a15bc43b886b17461d64304848509ee191c2a78875040a205c1508a6b094221ca3acca47106215bc435800f002e0fdc3fc83470196181c2a085af102e121c0f184b909621edc07f88750eb20d9c4324ba38c161674323860c972b2c2c43c834715df03dc57787b6961715a4523c347148e1edc5d18b0b01ee03c441885ef10f62e5443c861f1762168c1b881f30a952e5652387b7068e2c2c07b88310bde21ec5d1886501e21f641fb87f9060212e41fb87f9137a21d4425887703462e52585ca470f6e003c43885ed0be221ec41881f50a9a152c16c843d161627141f24ba3948e1edc5d188710bda17c443d883106c22e960fa82d897470d1c25c80f7136a2e944184a47948e2e1657788788c2706a4155805708ba159c09586750ce6199436787250bae0ed4309852a9237124c48d812495df0fdc3fc884b10ee21cc17f8adb8216158c10985bb05de2e242ac4a4795b60fdc3fc8a47109621dc43982ff0216084c5d182ef10d61adc25d86e515dd291e56d8b8510960fdc3fc8347019621dc439821302160bbc5d186b710d619dc372812509262bbc0c7850d0c56291a5d2c5ef10f52e161fb87f905fe212a56dca4310d6126408c800f002e0d1c56d8871170a20c407f85ef10f6141447e4b8595b621c4521886b03ea278a56dc49f10e5290e252887287ef15c41fb464790de13bc5d443f7868e0fdc43b884b148621c42f685f110f620c450281fd102e0b642a5854d174e0c6c1b0843d006a21e443283e50b760a941c089c50c8e0bf43db4a4387ee21cc42585fb09320d1c06584b1090612e452e88750a9a1edc0fe81ef02162bbc41888690e1e0be4074864f0fb2) (ReplayFast.packedGroup 6 0x17a201c57b0bf612d456e405f8586017c0f68c3104762ab420185e90bd616142e38097051e3022618cc59043a11c404b828b18130f0c1df835f0391017e161857b0bf612ec25a8c09186208f402f8c508777319464383bb0c5a17b463d84b503fa31521ddcc65190a31f464385fd19221f3431981fd07752b762f688e08777299407a857b10c20b6463783bb15b931966498c650f9a187c3e74c6599260bf46328860992b23c430f88ee992715ec6498bc583fa2f12649c1fd05fa15ec2f689e310b1324661b89ca9767124c4a18bb2991f238c30f88e0991b222415288249917221c1528822991322341528828877b0d3460383bc990f321c316862311ed321e447861f11213216315862f111d31ae4798c698c5a22324e5c8890c5a23a2091c5ef10c504264e5810902462ad46348995190a12d46354c69939604240918c430c460be44318c85096a31a2642c9cb021231ac4e581090246310c2bd82910dce0fbc12fc57b07ba26cc47e840b080a1104032825e9907133c5fb410983fa042263fc8870c46238a4f9c7350c5a0072489c47b1872244c28f891913e5319630f88629227317c61a86231112188c42685131226311c3ed4c5f964223c2143c28704a9314e42c82f9107d30f642182f910b92f5662b892985fa30f2373c041008a08ea179c303110d048e179857b0bf6048c25a8c3c85e7048c2bd85fb096a272c08482f903fa3192091c9cb0212317c6418c530212272c2bd85fb096a12ec1488c35024607b40fd81f712520d844a78c7f0202182c0628397062e161c12a412385f215ec2fd84bb096a12643be883f1082318c42187d50216144c37380d5033a124c07a870f0716193c13a82f30246082c5ea4c8398a604244e5857b0bf612d425d8291186a21643c0885718be1b9c63f8c818be220ba63fc92906c20e841e281810391317e0fe8c4298a704244e58291186a314c62f8c4303da07ec1b682db01ce1d1262fc57b0bf612ec42e885b0a2612641b3860d077e0f142678379031e2fda629c10913960a4461a82fd05f2244c1b3860d078a058c4a78841021615ec2fd83670c1a0f140b1894f108212ec42184990a26124c32483a89227310c0f681fb06da244c16d43a98af617ec24c8367075130d643182f903fa21224e5cc350f8a12d42bd876f07de04244e587b518a61ee41ee89b3080a102c21c80b304bd314e0fe88f8986b1eec08449cb821215ec2fd84b50f8a1eee2f881fd0f651b9e1a783bf13de0e5c03284e584760eae4f2821c875318341e284cf031e14a2084c2910af608f40848c530bf5086e47c87b4821304243e3821b0f9a1eec3b687c1052215ec11a820b18be1ee41d483ab054a30d43d887b317321ed407a89cb05b20b743e587cf06d2032c1c387ad0ed61d8c13a86890eae30fc08786e713c613943e24c5f8c461f3c2bd8bc593c60e9e2f687c48437042410d857b052208f411a89350f92317c316861f0f721f3c1d383ab186e144c2f68bf70f8a133c27084b50f5a30d45e287b298bf15ec62f4c7d911618b44774c7b910e18b44704c7991ba238c3f3851309c22fda63bc5ed11e131d62898c7389b62fda638c593102931be085838b187e31b64a48a3098d73194634c2f91879319e42d82f9108131962f6883e98c720f417c885698c317b44624c5b86d20b82621cab5095e213255ac3031569042610d857b052208f4024823518860e9c1d483ab06060bf461b8ab505b20b74065810910c2316c62fc5fb08063162084c85f109e1dfc42a857b054a20545cc836b06d203d443187d7070e1dac3b1864f0d121d5c09181090dce278c272885898b724d430f885d10c6144c2f68bf710b2138407d87d69887086c2bd8291047a017c11a8c311886316c62f862f0c4618b447b886111d223bc17c8513108e0b641af83490fde03d4270819d07162fda62fc5fb096a12ec2018c5118b2317643082f9108d316e2bd823d046a223c62a84030bea31662f585e9051a16142e34c558af62b0c62c889098870a442bd823d1886213425782d918aa147c25d89f318b3278c62bc5ed110d31562e4854d0a9610042fd86030c65310e10d857b052208f46218c5388021532628c2d905ba0d7c0808017043a025c14581c90785310e2bd8919136a278c62082f91886313e4788c4d8bda2372621cc43189723ac624c5ed11b5310e2898c431092238c16c835f0fe2311e26d8ac89887144c6218721179e17b441f87e7188b0d7c16c4c438a261c144b18a0b16f216ec46f4c4190c630f62f68858843715ec10d89e3187930fe1c582f2987b15ec61cc4990f22246444387b9093e22223c8c7911872237425188da987312a424f88e48f231f143e4849b0f8d12be41982f90f71097e48c862d08f1086e2bd84990bf60a4411e805f046a011461883a707520eac61a8c39186e2ad416c82dd0196097c07a84af05fa128c42a885910ae1dfc427885f10ba03ec075862b0c421f5c3a2886110c6086c001809d0ed61d8c0b886890eae1b9c26788fc8dcf0abc0ac85ff02861e42257c3a30af612642fd8291047a017c11a804518620fc43e0876d0f861f1407d80eb0e8e086c04e8171187a0dd425789310f9912be1d185c9055e0a6c31986450a3e1b9c2574c3d9586272c3e682a50f61097e55a82d904be0d5461dc7cf05fa218a55ac8f9105d)))) (q (q (q (ReplayFast.packedGroup 6 0x2af205fc4ab017d037622480dc97bf12a46234bb788962f7a392c2f90e49083e01e820e8a33112428c4bab85f62eaa0c9c449032529de0078bb68003087c000494185fa25023ffc1a10ffd29865308a76961715cc5854bf5893a2fd2264c5750991069618381a496630c1c598424d8b3e0932632c2ff18c9046e08c811a8ea302343a84b9189662e4263ecc8518f92cae0778b2a995f16745a04b3b8b5e2cea088c821022109360f9824c995b0d845d84cab8ac60aac11349dd8c3e2772654c0c30271329e081818f0269329639c8697044d300e1038c030a91298e02e8a63194708f413f821c994303cc0fd82dc993f15dc2fd4c0b9816045a64ec0af00d9326e2b789e29933093c18b4c9787ba122a649c5a10c15324608584a31249263e4c782ea98f329e40924c678aee18ac2fd4c658426262a62cc58b0bfd31560468061185f045c09c4b719072155c42049538d9e0ed215ec30712a50a1e2898b70829b053400b800d084e0af41438316872f0c4c18b839704a92d361f38b4c85830b046174c53928a2de2530c57314c131461a783c0988b16743054c398bda23d261bc5ef11e9307e60f806b047130d61f1848692c3258439f89270ab12f562898bb4978b13cc53d48a1823223e402f88a118710ad61df83c1056a301a47cc8f9105e0bfc3fa48f985f20c143fb48a1986e319c2abc5610b7621a201ac571134607f451e80350a9a152c24188a088d70b7401ac0350a99046e08a821b00be11ac0fe88f90ae230d462284a507ce15342dd856107a2046c2ab446b90c20bf4447411580be15dc62881150c3e18ac235821b11f2244c60484ad17aa30d42898bc51802310e07d8a3c980b26845184bc583fa0e945e24c018fae0bf43ed4bc589c22f3c39187570bfe162c2a54b858bde20ca52bc3e7179527de38284908de70f442a6466988be14aa2edc357029205b2235c7cb0f6a31443dc8381022a18ac3e4805f0f7e1f1c1cdc4a1058b144c5c28a30856f27dc11e423188be0ff208acc5108d60574118811514ad046e39b86690dca046c1fc42318f0e1e0417e876e82bb22143e182fd10ad04562bb8c51043611ac162805f022a07f40ae41b18a2612420aecc05047104562bb8c51043611ac15b85fb00be08741188017001e278416e8115031a04045e2836d0bda244a08ac1150bf61efc3e387cb07ce05740c6c4830a9905763dc87b5070217ec24c8b7502020d4c0d8815d0736063428686f3092111ae2bb85fb18a2017c60084b10bb611ac629821b9886086c3dc4c5383fa28f42a6803507c9176e2f585db0bd130062bb805f180131462bb805f0c5a0b0c2fd8473180330042f285e9087211d4272c08f09c930062ed85eb18a2023c1468c0098a3171c20e847509cb02cc27245db8b0a176c2e38c59011e30065278c010469242e2f285e9087202dc23a44738586314411a823b005a01ac047890b08e6171c2c285ea98a30b0c62c853308e60f0c145821d001e01ac4f24c45911a0bf442f4c3990a60be441c4c37908a0be442f4c3591120bf442d4c0990ba0bf44454bc590b20bf44434509883a14225d3c757156b133c2ff4975865e1f6a489c86305fa224247cc88105fa214a1d4c235183e0b321d3c235005a08ea084c8430606222a02fc10900be310c1d482f9074e12be2f88c52874f1e042bd83a68753042402f8c43156a12bc2bd877d18ce0ea41d3883e875317b44ca85ed108a212441785131416250c3b287050e42128c6238b790faa16ec1d482c318b90bce179883e895f042402f857b187a302462143ef8be2237212fc5ef0f65042602f87b30ede15ec1f787b511f212bc2f887c5096a097a02fc05f0f8e04242bd89130f9e26fc3e489ad06c21ee41b6892903461eb2489c05f0af62f121d2c31b05b1017e1d2857b00be244c42687810bda0e9c42c491380be17f41d2857b122625d40fe8a6501ea0e2c61889e31872236c6228ba6986315ec6044ba78fce23740ce8c7892eb15ec5858886922717b402f440381f2100a02fc3a500be244c4d789130af6221c25a89750bf5244e2bd88e311221eac1d3c4b507de097e12f85fa80bf017c1d283a70af6244c4488ba711e2302625d8918974f23ac2898c35141629944a180f50eca2b261c58a30922715ec1d2847b1872017c1d38ba70bf626d44898b2111120b6456484db16452e9e25d85f518122e9c4d7888a974f2e9c5644c09935e2222284c4270a112b2608585130926250c3b28ac916460b6c16c861503da16ec5b04ba7899e136c591860c874f15ec426885b10c6188c4da83bb096a12ec42c885d033a0e9a1d2c57b05fa0e9442c8b0b83fa278a1d2c3a5186d2ab62f688ea93ff0d4c16d43a5874a0bf42bd885d097626f44cfc5ed10c524a618d835501ea28841bf899e874b144c2f681a9093e0bf443183bb01aa136c294872d17ee1a241bc83a506fe056407a813d0f770d5418943bb8fae0db41dd440383f60b821ddc7d7023e0b6416d81ed16d90e9e289849f10be100c2dd8b0b0a51017e2bd83bb0bf612d402f87bb12521eec2bd83bb0bf612d41d347bb8af60eec02f85fb096a27fc3e687cf0f8a1eec5d349ff85fa218443181fd13fd100e26784db13221f5a02fc57b0776100c02f889114762f3202fc05f135e23da201c3bb0af617ec25a840318ae017e2bd85fb0976) (ReplayFast.packedGroup 6 0x72444282ab1752235441e8857070205943e180ef05b6234418d83f682cb2abc4394163839222145d488d5107a113422888c907da06ec3e1853b116a12ec29a816302ca0b6a29dc235094a015c2b3818f055614ec18d8161150a247229dc2d905b607740658a8687db11342288ae70a7612c427f88c50bda23620e4cc170f86232442b8b8703922aac45a41c9982e1f0c42b88d5107a087c11a85c90136026404888cd11922f7c5bb88c501ea0d24532897715360fb40e482cb07892f7e10f82350b92107c04d8091084210642898b7717be03d43f2834914ca047c2f682db07da23641658a5f02c60f125d4cba90f860bfc42b4ba997522334164888505f6215a5d4c85705fe1f0c5c1cba91706232256dc36d1729235646a82f710ad235646a888515b61f0c60bc8c9059223345c18ba9916a2e762b789c4970f31944684adb846a215c4688adb11912e0e11a855711a12d062f888c491ab114c42b45e786b2275a2cccb9d0bad114e4688381046a0c04155841f084210642b183f70b7617bc2cb831b066623644a387e50ea61d9429288cc859312f42cc4235846a235422684530ad2178c30f88d9099a024411a88d5089a114c2b485e70136178c3168b4112620b225a0c8d5046a15a45a08bcd10792d0646a8453089a08d42b485e30c3e17bc46c4b2d870232c257ec1e305a92bc61998b2c94670d5416d49e984062b024c3c21305e118de10a863687d703ec1f543ed83e208041f6496789ee14d22ccc1c515cd08d611a88d5083e10845a085a70b32208442b856911a2084c49188850c5a17ec4648c61097212d43e18c651169248e14e8339130d1e0e2898b828b2f0bdc539434b86960efa11ac23510090ade03389e8846b08d446a841f08420adc5a088d8856f026c2f7883d03fa08740078bbf05ba165c15b89a3090631822cbc1fd012217b44628c9b01ee01aa160c2f5175108d646a82c1046913362f7883c846b23642b685ef107a07f411a854c8583107c2108b4084a7066c55842358ad208d411c85df006a10044d1425186922e920ecc10505dd051e0a382530f06172400a82c1099a07640f78939182e16b42ce839f04a205ba266c62305690b061ad84190842107c41e88850c461d7c2f883d484a70b040a34251831613cc26641d981020d6c18983110296075c0ec825304a2006c65a85f307510b0649c82c106b61e0c41e841f013602642108419074617244c2839f07020bd431c8821054a0cc42cb47538c4213fc30642c18b920e8c3a9859d05811d4e1ad83bd8a0e16b430742c181020d6c00d814b062e076412883bc828f1e0c46c80811092051c1a68891105a0a942e481ef0ae2152c2a6843d0b6a2e1c105875310c5051e46c80810b9207bc2b8854b0a9a10f42da8253196e0c5c60b814705820e7a3c1c35313c1165e2cb83bd83de15c41d442c191b202044b388f5002a0d3415a862f11e21e0c5198291077a27bc49187670cca291422e81ef0ae20b0446043bd869a00541de478391b2172400a855f0ac223040f7854d05820f6c2a589ef196e16d215ac34d0f0627bc15a4a3392ce17240f785710a9a152c21e85b5196e0de458849678b1624e60f7896692470d3446c801505222bf41deca3307791cee63288be8b63247c17845978416248a1dccaf10ba107ce611883305f620ba040c3570772092c04081f28a4b1b3c3a185250769105e20b873b0b2d02061ab80810c7109ce2f788f684db17bc42341f383e609b4139459f908e0aac3fa40b5830a02d4140809d016204ea2c4c80b055623ba039c7b3108e20e403987f484db167c2d84081849600541dc8357010201f400d89ef062e06141cf8c17051e09b42c445f79116223c2a7c8810aae2232126c24b002a0ee41ab854f06220c5c2fb8185127209325e0c80b100220243fb880d0f5e144c1f3810b178109360f9824d0a9616c62d8801a946f202c4008809146e203265dc847000621123efc7df10b924e61408938949329243fa493985660e7a2a7c24b002a0ee41ab8cbb03e6305c2a783e10036167c18b8273030a24e22a7c1f3090e153c281859f003532ee1ab8638997317bc4484cb58c1611043064abb80aa2aea51bc557101d13661c582ea888713bc2808984826701b409943b986ae052c51b41bf896a23f20b5c151023e0b6c5d28b6c806300c40c781b9037e1ed442e816b06f20ee465a88630886216425484d917ee1796289885a88872a6c1dcc82f006205ac1dc8cbf0c1a048a0d7c5e9087217920b5c0310f02215c0d786e90c5a0efa018ccbb00620b1c65c40319972215c3c08cc3197e1ba431683c1030a05ac0188083087e110c2b48548998732fc0b48cc3030a18b41e04cc38f02215c3748cb8997f32fc4178cc305b5331625e85fa997f32fc0914cc3998603ec65a8c409987330465f8862998317bc4174cbf8c4e32ca65ec4850a9132ee15f8cb98c5a0f1265bc587062132d63138a5f1967182c2d484f30b362612336c6630cda044a658c68316892d1e27081a30a2612845fb49ff81de27fa2d2c1e703c218ea2ccc5a50b322d1a623c11f13c2100c3a64999825226641784b43897a319a266c14b09991a2e17e868a95df16945774121860e0482318c30116850536009814c87e715841f944738c6211ca0efc2ff03bd2d2617f8b48856f15b415b4abd8a26)) (q (ReplayFast.packedGroup 6 0x76a670c3010662078c4ea8bb2945f144c473419f945e20c20c8cb5f03220ec40cf83b699bf08d447f899699bb2c244124cdb87ba15ac2024cd986aa0b6266bc51317ed068625081a099ab15ac4d94b278a222c9a5d7c331175d28262b08a0899a717c43954c61908220e441f87d50a263182668c5f10fcd333e5b88846999b17c44204ccb908a33262f888de835b07b40fd874e826304c40d64cc783da07ec38e4cc383da07ec38d4cbf81ee28f2639c0f305b906b60d6809c8343144c1f387970a260f9c24881a30a261c3c38289170e420ec45c384d5034208d41c189970b822de2098c061036e04c2631c5ed190d31861f381a309b61c240d84bcb834631ca49bcbcb126d308e1b789dc983712e43f34c178972236a603c7ed17fb0f9c3f04bdf83462cbc1d88177106122c64588bdf10262fe619b87d497bf2ecc19987d2977313cc0b44bb386620a741d74baf853a0eda5d4c31b06a222c61d783b1053a068c3e9466991d61c6c19c8201104906860d08668833f0aa445841918322067c3224b9f86b2273a5c3c385173d2e0e4b18a31113d2d7601d803f092a1e623ecc7e914421f625aac8eb144221ea507ca0f10920ce44094b418fea0cd44084a1f943e20c418f8812832f065c29447c38f861fd257cca55110d2b9e5a388e2950f144c5d94a858bda230252ac5ed112128e62f788f0941b17b440840ed81c203b43a64a0386fe27be5728b2e937f0a7457c458196aa16024b3c4f10a06104a49ec149019124e61b289d6916b0c6c4eb860b0c1a167440a88b5067a1f5a46cc01100362362499c3e314a9240e0e081b3013923ee0fc8a0291b300643a348d586b2182a468c8d10936129c45c48d191b6128445b406380c606dc09d48c9859e23245ae833510c92326464889082ef05dc199831d0fb12336009800b0e25232618e887a918b221c18e8870916b13cc283898482ef219419387da822705dc089417f8a0221ba056c16902da05fc05681cc86270d6c18948858022006400d871a90df0064008801b0e9d215e1f183e1107b10a400c801b0799208600c801b00221c4a402c0cb024d1fe600d86f08f870c743fc479391ba13fc3f3475f9182275c40f46e98a0205ba35cc8bd094a239a335ca3904590ad60d48baf0761024604882b4816b024405a408181220202126c091049919060488c0680230244008401981220062159c0910565006e048801a8b330244374453b812224ca292c0911419106604889ee813b024404e43cb88320f2a228ca0f11220cfc40c444f98361fc419a87da889b183465a860b0ea613ac3f285a10fa510b61ad875e884302cc05c823a883f078c41444018aea17ea089c0c1028a19ac0894397967620b42d388f685932cec282860b0c3e1fba11ac529085a14aa0aec50509de14043f2409986fe0c741d84091859223642268451046a23343108091118a12c44b3409191a2232411a88cd01220e5c3e182c911b2026444289bf116a215c0ae838117ea2ff438740918ae202421cbc2c911b2024415bc57113f108d611a88d0850b144c35c4235919202644428091046a113c2268557116a15ec14287c300be06a415b84a3118a12d4206804910ae042c1c0812917f2294a15bc235013222144648557116a0a143e188570a260e04505894514a50a16048857b097e0ada12ac5bb0ac2173c5f5873e813716641da4099813221bc16488d90122234411a8571136a215c4d788c9071620f404d87c3083e17c44a388c50eca12c429d409b859223643118091119215c4468823513f228ac29288cc81330b2446c862311a208d404c8421069e1de43068641107a0a1404d89470eca16bc4648401072e0c440af837914a623344ab8b4081370a1416488d90c4602441a787790c82026c21088c90ae216bc12a831106f2107c3e189f91706233220fc85718c62aa2200c2c911b2188c1a7809b0842275c12a4285859223643118091069e0a14306800f03de15c42a689b5047212042008bb8850b0b240488235083e026c04c821d050a005c0a3814f062d1de6311872f869e182a36ec0211279190616488d906aa26b40484583866223ea29dca531199007e00f893c8833190436e42bb83720aea1d4c1fb03910b261d488850122106446682c9118a12c4266c57112310b261d48885012210644668c31116a18bc16487c31192234411a85bb10ae0f9c2b08bf50b061c2a20cc23511a20244227844d1192155c45a857b0bda231425a83dd08090ea604884cd03fa215c11a83a30bfa15c416e854b11a20e0400183a905b21dac135827517a617b410588c505d603dc0ae43a9812215c411a85c90136108420c85b5075224e410e409181222012229c3e70921058e2c582628123058c048883d10ae14ec46c862308a62212169c1a905560c142b3805705a62ed22f9c4a1092514ee04884cc8a4b155c45a43ed8eca14920e4c0f305c106ee2e8872f120102460b18235089e11342fa85f311a2232404888850c4618bc46c88cd0aae22d420283dd18c1024642b88d1046a1e4c04d809901220e8c17d83f7073e2d9418d80f505b60b641898311006603143bc890282c708d420f809b0132108420c88d5107a2ea40e4888502c61f9442b839f11a20fdc5b2831b066e0cec07a882111b20c4c188860d0c16057c13382de82c7058c46688c9046a) (ReplayFast.packedGroup 6 0xdac50382e112ee08043884d37908203dc1b58a0705c225dc100871a961333744738a2113de1dac3e98917161133761098a731786247c28986cb19b934d642d882f13de2b6c3eb4c75916221044178381146a1b545ef48b181ee28ca31fc3ed058a18fc1c088b101ea28d469986cb15e21fa42898bc304261fb2458c381059e28d469986cb11622bc463a4d338702346648f896314e628c44734c7586b227743f487ef0a2634643f6414f8622053c18b463f87da0b1463a8a350fae217c42581a3066634cc365896310b6144c42a884f0efe06844298b1b0c7e2182699cbaf076e205415583591a0727744304c7590b634cc40a885f1a0603d44f78c749a672ecc691c6cb12c61f7a681c51306b227744308afb034631d651a87d697bf1f545ef87d5034622c41da835918e933362b789b29897068c19d83b090f733fc584887a95f320b4191881695cf03cc60d43ed87da2be41f6884d18960e2c4328379110e2b9c4fa4c4b87da221c52a85fd07da1fec1628c4b111e321c5f14c4b909a222444685bb14a630862b187670cc22402502cb1514a51a0e14282ec87db0fb43fb8683140a201c1c08c2117951a0e1f688070d062832502c51310111e265db86168d070fb43e8868315b61fd2341ca2707db0b141f681a318960e0417d8683140a238c19d8789076128162f688f507020bec2f689d30e4225ac47546838d062814517851305f60e045b188e8940b0e0417d861f0bf615d44688a048d070bec1c08d030d063332681c5f11a46340c47982fb0702068c15586830769340e17d83810426274c68c8bc30d96211c07a8d03105628cc50080e301e60072691c2fb07022f740d186cb0e420ec4681896b0636348a625c3ed10b217946254d3187661b2c4b1800310bd053e0c2814e9a5f16ec15585130a2a0ed404d86cb08ba118c49383e898970b144cf85f1105e312c1bc884b1a5b0d54519831105b2038c0798d2983ae1d12625c85f1896218468ac61f17c5312e2dd861b0ed21ca44b5885a95f70aac2dd8afb07690fb61f68c4b0a261fa2625c3ed0fce34541628c4b0fd21fb41c08d1914de1fbc3f0863f8c3e10021f6cd1507020fb431f8d291a5728c446d4d2991c60bec1c0876b122e33fc4118a13107e344e0778d0e8c7f0fb431f8513155918fe1f68d150be230e417d838104262f0c31f80f497872f0c26c463f93fe28521f6cd151a260fb407a863f0ed6288446d463f85f60e0413a863e87db344c2fe8d1506b60fb4647cc8f11c2349e3068cb50c1613cc2cd83d487db0fb446f4d139a26144c2f88adb1081349628988409a4727744124d219052277447943ed85560bec1c08a730b76158c4a383ec9a27345417d83811a2603d430c876b122e09d45848a730be2347c5ca88449a3f0db41b788129a3703bc09a4d139a2a0d6c2f88d131a3a346c4234d1d8c3e16a4306860b09e6166c2094d1b908a34661c085bb0c361d9c33081ce9a2f052464c80189a2b216468a87d69967187c659860c9a2b267c64080ef06da0b8408f8a188d47084c26c45cd815202242e686a3056125ae289896a9a2703bc5194bc3928e2f0a685c1f5040e1c4a542c0a70a590b1625c82c482ff13bc0bf4a438556290c5da42c5858a2a1442e880b111623743f583ef108617b447888ed0426342c490c2fb07020d541b58875104e1bbc49084d89a17341c1fb8337138e209a683c5fd11de32545d84d03853a0cdc1d74a8589322a1442687fb097e2224440888d04260f9c2b281b118832e842ad4c1b83e21cd2573c35514660b6418880e301e6075c39a4a85858a126454287f7100e1f441c084db0346335c4044a85858a126425f8a85183631041c08d0311b62b9c45b4d038346136c2f68cf799ae23aa60dcc1b189717b43f84a85897e126454282fb10b21f5c42d88530a2625ac390870503620f9c42f4a85897e12645428a050702212c42c885b0be220bc1aa8d0a940b312c50288db0daa3332502c1a309b617c45fb85131082239c5b18bab11d20a742b48a05104933360d183b507620a74155831b104627744704c75916227742cf4c4b8346216463a885a950b12fc3eb87e90fc20e0453787ec858b12e41624a1983ea33da162c2c5189e0fbc56d8842858b286461282c5110e20cc0778d0314a90b1650c84bf09320b140f982fb01de2164681899e943312fc24c8a190ff60b163fb83810589286650c888714aa28644f58adb1065286625f8d070702333450c80ef18962a144718a310ed6245c67f88231a1f0da416d4a859a1e2a12688c31b05b5343e1c08c4b0bda29bc47a4ccd9a0e12fc56d8381199a236c45b8a6f11bd34362f88812999b0e0466685f1107229bc4224d0790b2341c4cf4d0b90a6217c2ab88611a13168c30f860a9a0f2b6c64088589a0b08043864d0386da0b6a680cc23104d33fe14e8bbc9773052c5dc4cfd8a86182a162c80110120b144064cfb8c1a32d430584f30b362c7267cc20703ea1c3267bc2070e89212e1c0837f109533d6033857387ba15cc20544718af211c2667cccf108912461f384a1092133ce62b8c8692d7126c4b54c07980e06c2678c31b06420c7c5a84cef86b2204a676c8e719ce23a2675c7ed0fde155c3f0447188e21032674c55711b5339e155871899cb209440f85571055338e06582d48dd313bc37441db847e))) (q (q (ReplayFast.packedGroup 6 0xfb41d48089097e22242f88833099617da1f6c3a901122b0c44483cf0bee0ece033857b1566103421a83ab88f2023c05c83ab08410ea604480e107020ea418d83b30932126c56183ed034617c4420836b11d2239c646897087db126c21d87e887670ea418d80e1070202241d981a30be20fb4561841517960dac289882511d225cc47343ed8702068c2f884db063612fc1f68bcb06d6144c41288b905ca23a4265c61f00690ece1d480e1070202242658ac3079e17c41d987e90faa1fbc3f687bd054a155c49487e1150e063c03386c287672b0c1b683b31082019c2bd8ab3150e103408181b7886a11e40db8138899712fc2f883b306da0d543f487d90ed21b9460343b38faa210441c835b033e1da437281b107ce21121d4c0890766126c2f8884113c227641d4871a887712645618063893223441e78062876703841c08089076627844ec83a908761c445e585130e3510ee07789aa876703841c08089076617c41f68ac3082b211c422884114a625444b543ed82a212fc6308844876703841c0808907662b0c2f888450faa211c1e78841199e144c52980670af62acc3b4840d0dca10d423c8493036e1b0a031c0670af62acc206843500c611e21d9c4bf0be21f5468e8cce86fb16742a541978a2a065a18cc3b50a5a09ec2e641ab83560ed4054852c839327844ec871d198e0722172c2a5151a260c1d942c5902604cc3ea42778896112430d424d86b62ee2070c089109a2164514882f049a0eec07a884b01c22b0c4308277054a196440a42778642068c69840e1893217945e54063836e018c0708c54849b0d544f08a331942038c3a2415383da07ec3a24133834602f619b83b08113022442e880b111602f40a98843026623c4476824d1792209a126c213124504ce04481531086222c405813310b9054e0448153147106861f38b8c82a70224445880b10ba23b42fe82fb07021e7445188cb04262d8c53988ef192a1ac448f89050d7a1b2c5d98827184616ac3f588d5066621d44c78191061a05040a985a505a902f604488dd18ee0224445880b10ba02f4421813385f60e04476821312422d8c68340bd87de022604480bd07da1fec1628133106603dc446848b091210ec426821312660f7416e81f51112220439a8513094215941f381a1048e28c41728bba848f1da4110c6e50921068628980f7042605f41c5886513fe142c26580c902062b2c24b417d962a28c2099c089197202f61f68089058a222405e883301ee122c16e83dd0a8a270c2fb40bd8112213416283ed184a22243fd888d079e084c05e85fd0266223c6438a3b0ad232f458b4133911a17242b185f70cb60f742b78c9b0d1e102c0ee8ad0817b022442682c507da02f41c5886506f230941678889091213bc280816f09161fec4468213146a24cc1ee859d110217dc25083e70c3e15a45b988d50a96040c10481d7002e0c64533808d02fa04ca05ecc250ff6213444485130bfa22345028a73111e321c35b86e50922100444040998a261284606408987da022404c8c250fea03dc3fb8381058a20242898a310ed21b94406848b07ba1244400409981121fdc1c08277102202643e88c4b0d96258c5188808813302243fb838104ee2044162880914621dac48b8275149227fc07a8b7d149a0ec4081818f1a35022613b83ed058a022417d81f310c603dc04c87d70346216c289885f09160f7442984a107ce24da04cc86313fe212c42d87df0ed61da448b86e50132344c40a40998a2627fc5be884b01ee0a741d9818f1a36040c24583dd0be6214a044c27707da0b140448099017a0e041108381048e312c3ea87e901ee28c40d0876b01ea2df413a8a4d194e0ec2123c8eb10921fc44f780f701ea06865d482da817b1dfc427885510c620bc3eb80f70346138419d80bd10960b6c1a88815053a0edc36687570bfe162c2c9886119aa217c42981a110b502f619d81a31a460ec204cc08904ee0fb404c8381017a088668c86ca817b09dc04483ed01320e0405e80f102a233fc11080f506460df41d78b8705520934687838110821dec41d819f0a26197c3b58bc30cf61a6413a86c1041a2934185830d021a091a126c38119ba20a2110c9ff108228c43b5827514e6211205ec8eb109223d428989ff04262f0c07a409990c620bc4ff884b0fbe1dac48b8cff17922052044c27702460e0413b8089024602645788a1a811309dc50383ed04ee0b140918089013334cc365408982a22ecc2f787a911ae23ac126851301ea23245aa8bc306fa02641d78b870ed6083411081ab0d5a09d436082d50cc602245cd830b061a02f433f869d048f051420a8246849b1ff4126835701e21eac244848b0a0613c468b88b0940f0e0409148b192660f323fecbb30c7f17bc416427787da0b1431f87f70702281c61287f501ee22c440480f50a2628843b58769122e1b043948a350fa2068c19083b306160c3409f82770fe628041b582e112ee341213bc27703461dcc3fe8803054a0914151880f19be187c25085fb0aea2002503c63f0fee0e041f682c51012281c3fa88b101ea27bc51a87d0940f1fdc1c08a350fa21b5636a8af08c7f0fb431f82fb03e6216c45880f510962b6c51087d70ed6068c190891707660a74155881510c20dac4ee463f87da0b1431f8c7501ea212c69a8a35161234dc4f787d501ee) (ReplayFast.packedGroup 6 0x1c8c48b8915058a11fc1e885a98ae216bc574443192d621021ebc45b10860c5468483d7099e210c42388a10352273c2108813054a0ed436589630c3616ec42244219a4a210a1ebc151108e22840d484a910761dec2fe83d70e421cb44b18917076a0abc0cf830905120f7e28a8bf687af06a425483459a4a14a2144c1a9168a0ed45d182a50689008e01185a8834b0ed41578420832300842d4407b8512171a039c31508b6210c039831b060e06a4254883b0ef60f7c3ea80d509b601ec54080d1108225ac3968723122e1a2448a819102b611fc36d843107ad01ee06a83070ce219cc34289150d9e056c23f83b707622d7c0d2802308620a7403d43df860e0d6c68f80f506fe1bbc0a5c6cb12c6067a039c31508b6210c03987d509b6052c189c381105d052e22d8843035212a41ef4073862a116c4218d1d00e6133c2f9837906fe03d43078313029629ea2f9c847060e06a441d877b075711c4422407388b6347418a8307043e210c0d484a900c601cc1ef837906fe03d43c583130622052c1d543df908634945fb43ab8ade29ec1d581d707be1caa039c8470b3e20e40398b13112d0c5622d80630f661f2418a85e5019617cc3d781150bee017c3e687ad0f7e068c26d84a7112e1c8c48a847f07a207f455345f380c60fb418a45e58be61f241f687af022a17dc02f82db0f9a1eb43df831b06d6068c26d84a705ca1ec21f6c2fb0f690c56031845b0f661f241f687cd0be60c543d687910bc90c561b683148c7b07b40fd87468bef0db42e182da87db018c1f685f387021ed21f6c0630f220fb22d9ca750f950fb622d80630f921ecc2d983ed0f5e170c3d685e59796144c3e345c386da278459543ed8b66018c22d87b307da0b6418d835501ea339c3e543ed80c61f243b687c103ea2cac3d681a317960fb43e545b388b6018c3e487b305b60db41aa87ad01ea16ae4f787c688b7116c4f54029809600a22d4c4a908fe14b409580a710ce0fd423380590cae1bea1bec57106f9154e28384f302dd105630b84150c31142e025812a89cf1b2c4b18d2a89970d6c693447187da2bea22dc5f108b617c446e80630f8a0b3c17988590f22236c0e6c10b0d0505b60a5824d02da01f40e643ed8ac634ba11ac6d30e521b2c4b1823507da14a222dc38110b1114668087ea84df1684127826e85631a84158443b89ae116c2964421876a1e2428a8b18882b14545db43158c3e16a4306860b09e6166c46c42698a0e16cc3074181829609340b6807d04d207340c0831486330c6430b43ed87da139c38a863d0c32185c28a85c30cc50fb62888618876703bc62d43ab8ade152a107c0f30247081c170405580aa083a031c08900c60eac1d98063024628e21d5c0630246313a070c00f01c10b061c0891f12c6154c160412380c6022409183ab076732fc42143ab8246018c445885d0702022417a84b9158623b44778beb0d96160c4b688268247018c04483ab15860f3c1d981228757018c04484bf0247048c421857103fa29dc070874f0753038c16e433593b21d3a14acacd07c9048e03183ee81c315c453140638112018c65f80e1106632e407080630112222425c8ac3079e04c42fb40e180c6022465f8063011212e41e780e1105e0e0467a884114621da43728513108a124441c40e180c6022414a812301c217bc1e784b919ea23ac28982f50702230425080ed0d062f743f881030d9603c452d813481c30bd41c083cf09720c6c19a844f08a2232407087ab11d603c408180c70d0612844608067026211c4292813a8247048c14ac06301120a5425c8ac3079e04c465f8cce86df2cbc4f786cb11ce2fac47442a399d61fa214ac063011212e456183cf026209241c082f505460a5457886cb12c628c41c082f515e21b2c4b18ac311ce000c474429589722b0c6758294854712e451a4295897228d43f4424990be06de430885b0aae214a098c4b900ce15ec559840d07b20eaa076c2f507021b52031c08900c604c4076883f049228ac25f80670af606dc31942498262221c42c838100c6238c04480ed107e236c45b8b470fce03bc51e413180c629540448063026228ac31980ed0bda15ec03384bf145621240dbc3cf081a17745e6413180c623442f6899f070223ac4608a310ed21b940d883e711e903b60318a1281c31eac04080ed026e04d402e81310e9a09240a4831680c7022407083a9110e0e040db84991586238446f806303920db41b5831b06dd018e1d48089036e126456188e111be03844438381107e0bd42108089036e126456183a900c61f9a0dbc0e10752221c1c08089036e0c6c14a8ac311c2237c151883f06da0dac1b7c7e71916068c4b842a3910e0e0417a82a308421f9a151c31b110e0d6c1b780f519161c6214ac31b0702230c44d8795097e236c45b851307da20fc1b6835506d61f9c07a882303462884494876b0ed20a8c14a86c10e520c2c1868245027e337a1f6c38105ea1054289835b01ea28843b486e508a6237a0dbc0e10752221c1c08089039220fc17a83ed1586238446f81b708432bc4365896314a6236a0dbc3a9011203841f68ac311be238444381c9107e0bd41c087e711b60f3c3418557020622dc033857b156606dc20643ed910e072441f82f50702236c1f684158daa1f9a1f6c4bf116e236c1f6855711bd0fb62fe8c8e8753)) (q (ReplayFast.packedGroup 6 0xcc065874d010e0204416829d10e604f4431403b874611ec22d8005142a17b403187cf1876056425481a911ae22bc05087210e5a03644b189170c9e2d141da831b05520a7414c82d905b620b401981f101961d341ef8a83017628c401d40a1874611ec22d8005142a17b403187cf1876056425481a9164e065c296811d105a00f414e87f110e60d4c49680a082b30e04431411d86a2271a01dc03b0cd9029618d8339067634440528b7c81b306a425487210e5a247c4b189170c9e21cc06c811c827b12a436586cf07ea19cc06c4071853a21ec18f86cb0d9a1b3c48f86bb0d3e19cc526858101b201c431a411d85520a6a06cc0d90a15028636786730d9a24543658963035212a4043826080e722841838847022a1fd2002c31500e6001409e81591812035408e8185066e066c42e83b10d9e19cc05082a511de2b0c24c817881430cdc0cd83b10d96258c35d891f10ba087c0b188ef135a0d540504163958612640b140a190ea13641c4830b04a60e1c050830d0c32090c0a182190a361bac34641858cb2209a08ec80b033621740c28827066e0a7408e83ac82f305e4472411d8336035436786730d96247c45188cb023a2cc40688b48830b202c06a819b06d606144ee8588830b0ed408e8163814e042c47241598702217209ec005027a01ca08ec6cb0d9e1a44483811d044a084c476413d8fd60db416d82d903ea2d4a053cc79076900160398315000a0d5407a80a700f200a2099c1fb03da0072014c4db01aa0dfc0d484a900522a2a053c36d1802027e1b6835501ea0dfc18d81a907621b2c4b187d8807b136c06a81a9095200f2002c315000a01e617e83070013046c3fb4005862a06a42548073001200141bc838106fe03d43dd813d00f2035426d8337058a0564152829d0d0e1a1433987010e4604ac0c8847e80f30c443dd8a33018a2db40eb82d8800b06a4254800501aa136c01ec1330053029c1574005807a03d40d484a9063e0ec43698729164e1b3c3398b250d96258c30b8a3106f609dc35d891f000a00a452684d906160c3413e824500f204140a2867f0d02198c053889f0e3d01e60d4831f07621b2c35d800500520c2c48f84d903aa258c18684a90da61ca459386cf0ce62c94518837b01b2033c0a2867d113e18ea002c1a909520c7c1d886d30e522c9c3678673164a1b2c4b1861706f609dc35d80a1087601e400280870d160eec3fb4005976e198c0028b4a80f312a40d4831f07621b4c394843b054a1b3c3398b250d9a1a7c06c847d00b214b403c85cb04c900f62548a3301960ac44a0803d02c609ec043809e82c7278416c80330fd2039c38d409f895206a414e83b50d961b3c157891f12c619cc267827702561834025861f11562d2201eca3301960ac40d484a9054a0ed436686cf0da21a7c33986650256012401e805908c6021c04f84cf02c6183c2c58a510baa098c2af85bb047e0c5c0c2839f05160a0411d880c807b06a425480cb0d9e19cc09281070da61ca421d8b270d96258c01e8789174a06aa158c02903520a941da81a909521b3c3398b250d96258c1dd827703521fdc238885e855f1b4c39481a909520f7c218429b84ee2d2213dc80f0fa2187c67d402990c232cc3eb400980e6018c014837907020dfc07a87bb04f6054451980c50202002440a427b8f760b6c06288150c722db20cac0e70329021e0d48087055202a6339895280530c5403980a9005106ae3ee80e701f20f1a0cac0f9003902a626d8b50814b028c4f08b99014a0b62051c7d10fe6020407380f90e1900a60d484a9005224b405380a3053606aa053c6cf0da619cc3948a85025501661578463152a0ed2010c3c900420aac5db83d300b102960198b6e805300a407a81a9014a33c45a240a589522fdc28a86d30e5224b421840078c2e2fdc28a8511089216fc21d85b9082a001c0ca4029835212a4053892d07be09ec01480a9014a2ae214dcb7f025509ee3bb8b9913ba1dcc15587a48053029c4968029173220544a08824805306a425483d700521c843968723123e258c327891504ee04ac23f83c904f500a60d484a9071e14b401487f313ba203c14d88970b9a1dac3b1864f122a04ac36e847e80530f5c0d484a905320aac158841110ce10ac21786fd0e0600a41fac91f16910ac632186fb09520ac4233812b0cea192c5388d2084f700845fb86170a2209ec1fa864507a619545a48058886312a42968b270d961b343678963122a19cc130403d807600e401e899887af1fdc15583d6814f06a425483b50d961b3436786d312c624543398729032e14b421880a7125a04aa218c4a90a5a2c9c496826087eb09dc3c483f484c312a45928277025611fc43383c904c10fd61eb8b490fe6277440743d79a0620520b1c3110c1e08fc0b142c5866e0edc49581588563190c37d82b100ae119a130c3f5082a0b12038c26504c201c404f824504862a5c0954319832e0c62162c4670df21bdc36b8b590c9901ce18a845b00c6210c03982c50626008e18d87f503520f5c3ea8023108e228421889830761008e26d80d5035212a42e4811507621b3436786d30d0a2454339872902b6008c23f43d786361fd40d4815106b603d41eb88470d1620ba1ebc1a9022a052c1d842c588b60c4c22d8843062a01cc3fa8d09108e228425483d70faa035426d84310e5a) (ReplayFast.packedGroup 6 0x1d42ca891084df12f4310886110be20bc67380f50bf609a666c835519f909963e685b30f69096640988d50c1a32d42d0825884c71f54130c4ff145909662758412835700040d58259043217b447582590f9e2044460886318ca23d212dc1dd03c624bc4164259800207c40d54243883a2bba11fc949149908661e784c88423319442041f7926220520a4c7ed029220a20f9c7bf14de1f1a0f8c4bd17c9075637983f883a72abc1d740a38fe6028c56041cb80ae08b20b4c563055632ac117821100a2015c2324149810223345b08ac104021c4c0a481cb0bb605a403e8524839713b427e8d16835717b440881a591ee23d453a8862832f0aac36c41918bda1d320c2c5e90bd6166c2e3418186fe0c844b84029805201e61d1807882f72f6460f4179860e283206cc0d9022a1f320b6cb0f0d961b4435d89630cca305430c85d9028605ec2308459176d021e6518bd68053021c014816d000212f42b889bd0bda05c642482f510c505b6000847b0746058e5a184bd03fa15c40a58c330a960f3c033896f04fe26b4206826b08de0b320a5c1fd0ae211ac0a5415b8bda23da0a5c1fd0ae22292014c08700521ed43e5811500be1f343df85610f8e12741f3800312ba1da41738afe810f00a404380d8827b30940f987f4810f000425e8087027a15bc4de814a827b214c17d8800810f0564043813c829717b40a54087800212f40438be50289056642f82fb1019021e00180870ecd052e40882fb10c5051643082fb101d04f642d82fb1011036645687b4819f018409d40c98c4a15b42d180bd13fa0a5205ec56d0c8d02ee4248301102102b60fa82070039027e24e8452810f19840394029870200a4640407387ce282202ccbe5108d00a61c083790bda212c3da8d2d10c5008e24e83e7092a2e842ae400783fa33e2002c00503ee07b40fd86f4800b1fcc10081f10e1900060008023074611ec22d88430bda23c41aa887500c61f241b689fb0fd6001402c80070052209c18d88a3119600f436586cd123e1aec4b186850c32217406a8389182a2aa418581430a36091412c871702b6138c36b400786fe001c43a40598f920e8c604403d8fd627ec05e403b84161362014c36b18ed008e00083a308f6116c421813d074611ec000800518ed00860fa854a803f052405680c8800f0d5463b40018746018c23d845b00021ecc0d484a900e217b401d8849062600a40118d09108e001c01086d30e52007c23184210a55007e1d1806308f6116c00087b3035212a403885ed00762124189802900463424423800700421b2c369872908762c9c4b188350ef61052003c001074611ec22d80630bda21243d9802900760c4c0118d09108e01c441d88350ef6204c003803d095206a400f403d899e273a003c001074611ec22d88130076018c3d980710bda2124189802900463424423803d107620d43bd80cb00e603d423e80cf095206a402c80870d961b4c35d89630e52001a043c4a903522fdc288851500b2033c5d1865f0cf62fcc0a281d3061e1afc35e87290ec60c62039c001074611ec22d803b00c61ecc03885ed10920c4c01480231a12211c01e87d504d201cc267860f0b42060420940738bda0e8c23d845b0002212401d80630f6601c4189802900463424423803d0faa09a425481a903ba016403986d30e520d12039c3090faa01c43d981a910761dec42483a3076a0a24148817104de104c279816c807b12a40d4883b106a1dec06a84db003f0f7c00f40298746018c23d845b007600042f68849062601c43d980290faa00f468f835b0296008201ec001074611ec22d85ed1092018c3d98071062600a43ea81a910761dec68e83ab108d00a610f84a90746054406a84db17be021c157402183522d1412d83b4803f12a40d48059055e2e8c3268653076a2fdc288801f0e421cb439189630c9e245430b812b004211fa00fc1a9095201641578ba3112e10ec0d2876b0c9e007c09540018076077400082d8801325445da40018bda01cc01e80f5000200241d1806301760364014809e81b3218c14388ea81771f3c3d785f70b561eb2004c00101760e8c17e80088177000401e80f500e617b41d180630f9e17943d785c300be04543d687bf0f9a0c840d184db094e0b9432c87b0800300f405d800101b104f60ee82d8800312a403985ed007607741d1806308f60b6416e831b01962d1404382af099e00040b081ca81b301cc2f6803b03ba0e8c03187cf0f6a0b641b5836d0f621eb414e81a317561f2a05dc3a300c60c1c1f6403d80e617b401d81dd0746018c66c82d90f9e0d441a9882d0fe201e401e4073807617b403940a18e520e3a039c38106fe03d40ee82d906aa218a038c0730f6500ee1d1847b000a17b4031845b142a30ec3e7803b01ea00a41bf87f1017620b418f8b450d96258c5aa403b874611ec00285ed00762044031845b142a30ec3e78b99105a02843f88071007902861a98c4680e317b41d1847b000a056201dc3a300c611ec002845b142a17b461d87cf007603d401487f10142134426b8071017620b2038c0f502b212a40d488d7115e1ea4038886281770da416c82db023e00cc0f8874c81430e8c23d80050bda018c3e78159095206a467b403b874611ec002845b142a17b403187cf1876056425481a911ae22bc01d84db0fe20d4c08f82d905b6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c202cc841105e20e41c08cbb0ece19840398846809f036400480ed017620341d1805900c6013c2f788f5021f13dc0d2404f874604f402c8063044a09bc310817b119e229c42f88f3117a0e041558a590ace1b2c36788e7123e1a4417582ed021a043c027822f03c607cc4144225986e016205dc00901da036402c83a300c6051405d826f0c4213dc09e817b034a058e0b187f7101e0e045f586cb0b061fcc0f9c5af121d058e0b1817c834b188458b417d90c222fc47483810426165c2b283e7171105ee27b81be82c716ec1558a750ac6339c07a85e7181e243c2c585ad0b3a17444c2874b16661ab467140bb801203b406c80590746018c0a281630176204443183810426165c53a86b10d6a23dc482866111d62e4412d844f05aa032c24583dd154a23020b1c00901da17bc02cc8450746018c3fa814500b229d441740558b76249c168873f0eca17442eb8b1b0b1a16442308518809f013c02a40d9874603b40b18063000221642f788e311be0adc06c880682c700240acc001107d051625e806281db00241d187b3028a1ebc12f87cf04361f2c3e380010f8a1ed41c081590f92058c3e6861f162e141407687ac82c700043e2855714a61efc3b583dd122e16a42c187b082b315c400087c50f6a0e0431084f711f61ec458b87cd0d8a160a0a2c14504be1f3c68a8264828b00043e287b503e61f2a00fc01f0a0613c4144400980120e8c0b1814502b2018c07b8957147a20420acc3a300c603dc0f88159147a203a0acc0f71a2212e40ac8a3d101a2fa407b8bc909121fcc26785930bfd05661c08a3d0fed051600481630746087c0a2808901ee07c44ab81a4828b087c00483a3011200240b180f71a22087c25c81f1028a217c0ac88f307020b745e482ab040e07d441483af0e26164c3668ba7127d0516004816301ee344410f84b902f605f40a28861044a2f24415422584260a745de86cb0d9e247c34882dd130e07740818ae1044905f61fb82ab0ac62c445e48c7082f703dc688884b0702218416d82dd0556158c2dd8351102a164c50c85d1127e2e9c3a04163800200241d1806302f6058c403417b91be21641d1806301b329d40f888e080130b3c00087c502fa1ebc00487cb01b21f3c56185f706ae1f343d687b7055e1f2418987c700be0d1206cc00902fa1ebc3da838102f61f3406c8c670f921f1c518876b122e312c17d417b8f5e1f2c0fe857105ba326c3e3817b0f7e082c158400982fa1ebc3da8381093212c425a87c90f8e1efc28983470f9e17dc3d681a306ae1edc5018a21001203621abccd9146603ac31e434789621f2425a87bf0f8e2d1c17dcc430f5905f63e583470f921ed417d838102fa1f1a0f9c381096a07ca1a3c4b117ca09921a2c5570f7d0c8618d835903360af45a783b6863f0c1c18187f486230de41c0884b0f760d5466c8a33062200cc0628d28849b032c1264169888a05a2169c4ad05a507fe17a898e81c307fc070430986020c220d8c49b03610c663138cac82d30c1c0b4431589462fea0b2c2fd02c90c4e1bf836e84d3179c134430f87162f0a184c331137d0b9e21684ca85530c045d742538642094a144c3571a2d05ae1af816a82ff13dc0bf428786c2278211fc35f172905b63178cc48147080c05140bd8646339a014c80914ea216a000c02902da000405e85f1059a211205ecc39005317c40b68571000211ec01485c90c56056c11f8b3d017a2b34121893507c908fe000816d005228540adc62b126a00d2014c16d005200040ad8621050e0a24157849f059a211c417838102160aa407a823f070d0b3631089c100690abe3108571138200d415742878c4215c41f88035108e2104417849d07020abc5fa810b0e1e0aa413a8286855f27e43d9415b800205b41668aad055e056c014899f05cb2d9c00142cd942a11ec1d1816314490b162b881fd14c2307a158c56107ce2572157c381133d0aa613082590faa0a940cd80d5014d0a6e1b6875284b333bc12c4289938222e2143ca4d01e906ae2f6882c82db000423d81ab02da07c410c803682db05b4000802903562c7c310828901ea203c13d828710190a261aa860d0c1632d4275859d16390a1e38c82a50fe60dac4eb416d800206ac3108aab02d9098e42383f7108905b62f8816d000206ac310802908f609f441c8037108e167c422826306360a1c4eb8a1e84c7188438c834704c603d213ec47b04f609f414488bd117e0fdc429427d8c4209f214cc5ad022109a618d826104d10a26310829b055203d4144875305310aa6130860b0c1a32d42ce84eb195e0d1c3f2429b86da0d5407a828905331fbc67387ec852b006400887f885132a0453c8b06850f0c6c1308bf904b100de31085690b46152c2a4803707ca13ec563416d82da00040d5862108f609fe2b485a3148d09f62b485a31806152a0b6c5f102d909be310831b06660cc4226416d800206ac014826504f609bc0b688bf07ee22f213dc62106361d4c4eb82698c16183465a859d09d61f9419b811082db0004014826f000212f4310802902da211c4798565042617ec13488e901ea0f9c5c484d882db0e0400084bd0c4200a41558a7514b21e8446788a7108a1b2c473891f0d76258c2fd8adb0fda09a407a84d9149a0c3430c820d021a13140b68851105105b636589630c2e16e4366856702da) (q (ReplayFast.packedGroup 6 0x290a01ec01f00120dfc1c080f500f200f41888001105e2164429885b094a058c42e81a90a26092430f82e7162e22d43eb84cf0886034c294837d0e5a077435682d482c7188427b826f04c2243c2f38b170fae162c42f881510c2066c2b085bb054a10942e8403d8012007c1bf80f507020c4401d882f0fee214c42d803d10ba144c169886101a315a430f85a3162e17ec052c4810a9100f6004801f06fe03d41888381007620bc03c8621096209bc5f2816310bd00ee00083a3100e20fc22d862104c2179c3f388230336034c18440298002238a00fc01f001223ac47a83a312262304252886307020f9c0858b0105d9007e00480d10052007c01e80f516fa0e8c08d837f023202ec0528b45196217bc36585130292247c42d803b058902961d1811b06fe239442e85ef1552210c48f81fd0d962c1c3f580fb05b900f61d1811b0ae2087c05d803d035217bc0a4803503fa029431982dd0196152c2c585df047a012409586710ce61d5c36785ff168a13840f94149905e21041c081cc81db063416e403d8746046c08c88e510ba0e0408585ef10860b1401e820b0b621b2a01ec1fd17320b6441383530079028607e80eb0e9d007e01480d10012007c07a80790646052200fc5ef017604640508bc1025a01e400f8513146232c43b5833904ea2aa441782490ad207da00fc0bb023202845e0812d00f2007a050c0bb01420e041c283830fee214c427877f10b6217442f8057035203b205dc0bb117602ec25188b88293052412d41978bde204a0a4c32306fe04b45a28cb10d96144c48f887f10b5007e42d884102920ce419d801e8293239c54c8b44825b22ec472885d18ca23b2076c51307ce1594144826510d2115c22f8bfe805317bc01440bd80e620342b388bc80e715842b188008053034400483a30052046c03980f516fa212c05e882f09622a2448f89470d961d9458383b1197618643ea818f0c5614345f040bd896215c408d8119058a056c0fe820b008a0b7407e80eb01f6152c2a682d9090a0f341ba826b13ca04b403580b30a6e1434053c30f10a6217c43082b110b501ce03980bd0676029c50740bd908a12c441783810746046c05e88470c56210432886cb0762063c0cd87d509f214e4286894c817b0e04001876b122e29641d882a50336204c053c25f0fa901ce1d1811b02320b140ad81fd1732082c16e83a5019603ec0398861117e23a43f78381094a042c0cd899b05e101ce1d1807310be322447386b90fda0e0408580a38336029a039c0730702000c5f7876a80e716ec429881510b61f5c15284a503360fcc1db402981a212c4004802901ea028c3fa8be500e62112051c07906fe028c3fb84b110122aa45f8891f0fa21b2c54540a380f20c8c1bf80a300e6217c47982ab14b21b2c48f883680e701e419180bd00e5028e258856912622fc4051407380f2218445f8c6519d900a606884b1001200a419c833b00e62d044178be5108e29d44224073863612c415b82fb029201cc2588c65055d00a625880290fea20bc5f28262805301e425880290ad224c45f880a30fee20243e883810336264a051c0a31052205440f8c651049028e03c829d014603b447388bd0d721fb4085805703362afa076c381053a2692051c85310be216c3eb80570aca12941f3819b076e247436781dd0dc60752014c0790052203c40687f70b760e0430b876b122e29641d882a5033601ce05187f2805301e4258802911e621841c080ed13a6066c4c6402980f20aac0148073117a20a442f80570ace080c4f48a5901fa03ac36787130d22092c335407394ea065c40a837906a227a407e80eb0c721d12014c2ab00f2164c01488bd119e229c42f85670702296436586cf0da2247c348866514fa17642308b488053164c1558a750ac616ec42985d10e7e249c039802881a30e8c1c4845b01a200040a5883e81a30e2400480d101ea0dfc191800111ba201c0d4830709ce0ec2068c357000222dc41f88dd100e21641b4856901a20ce4498882281a3015c18384ad0352226c4618b4517b61b2c36786d30206247c3398c2d019627a441180d10fce0d4c49e82df03ea081c38e40d1853a0c1c25681a900ae03443ff8b4887130024509835707120eac0ad81588757046400088b7107e2384162820b11be0ac446d438987120e7e00088068713000445b885911b6319446f4369800220fc42c88e106d20dbe1fb88de86d30ce408e882286af0e041a3c00110b105e61838179100d0d16199831481430e3446587690352028201fc03f00720fea18ac3030336034c4ea83b0815302a409442fd850a2aa212fc0810efa12c412f42238556103c547887280b30164142816504460bc200fc31b074620943f48081127603ec00f866885f72fc43f042b795361f5a157cbf10fd10a2628784d30e11099629586b307f5097e27c8989090e30d407483cc84b7202c40487f70a260bf4596422f908220bc42182258702042c55e41f38702212c3eb81a586a62a6a0b8c0fd01d60072076c84717e21fba06cc89f109e016445140bb895a129447240598702042c18a404f8d8a2962004c009074603b40a280d9009e15c41e78063168627e45c88cf500b230dc42240598746016422780bb04e616ec2f78863118223ac1c0856107ce2fac365858314b220b41488bd304162e2c17540bb8bde) (ReplayFast.packedGroup 6 0xdfc157401f815602a4012803d003e002402780bb00e200e407a804b1a120c6c11780a3013622e2051cd0906360abc30f885d02162c5c06085050fd5026e463889f0f32239442d88e703522d140ff86cb0d9e085410b891f12c60b0433986e3149a185c30c80d70b82155406e86a900a60fea025c03900e202ec025812b063a032404d827710ba2aa44a38765070e23b204dc31d11ca239c5cb8b44807311ec04d861f1a122c5c173831b099e1404277811313f601c405d80c9113a088c36586d300721ca4051895501b1028e44f88e510b6239c44285290a5a07fc2be821701b9026e03880bb014e026c084809b0176048405181cd0216209c06081f9173e0df40ae409b813616a40fc8b9f07c20df42778884814f01c406480bb1082211c421882f0352194439081d48147160c36586d312c61ca445481a90a26294c5da88bc81370e8c45c88e511d2239c64681a908ba15842dd809a809f00942b880ab015200f400f800907461884258810f09ee23ec08d8981121e255c24385ad0a8e013c07a837102c214e429f850d08ee02cc05c82370416029a027c4f709621884487859d0ae2121c42b89570232297413080ff18221434065898106360e8c08d88fb021e028c0aa894d074623a44738c8d009d05561d1811b02c6214a051c26110722104423882f04b21f54252810b054a028a095c0bb1072210c0d4819f12a20752089c0710faa08bc19b831b13ba204a084c8ef039a2182064c853017622e40e688ba80e304641d1830300e20422055c01f004a0b3401e800902320e8c01a82c503fa187c1058cd9015603d408d812109b2247c3658a8b05461faa054c0a9004a00f400f80090746000414488db05e620fc2b8885911f62aa4411891f0d96160c064824a8183066c06987248153009400f8009059a00d40fe861f19b203d400088dd11c2237c05487e703520e8c0c08659191502a61b68403023e278438e403b8b0e0c5a01bc0010511009e5d28194804b00f400f8009007603d40128801101212940008807004e187c087880b0352144c5fb84cf162d009e0128001100e00ec4078a370c42009c18f87c3101a243c38c85af169d009e14d807904c900961838025006e02ec0138d09063604b45a280a90d962a4445c40a99a120c6c18380a9055e015c2d1861f0ad2030436586cf124e1b8c5bd88ec81830c1c58386ef08a102a602b8307113e1e6442088e503522d145ed86cb0d9e1aec4b18673061a18641bd8c2d01ae131406080d3073a044c10681fe804f02ec183804b004e20e445c88bb15ca18c2025c84711d223bc18e82ae804f0c1c0fb831d0c62009c67386cb12c628c44764037804a00ec01b8621060e012c4c0890f0636162c2d780a919ce063445e40a9908e05f4479404b80020e8c41f824b118a02a2012c30702ca02ec01285690c3e168c684831b06d60db40aa8b4502561b2c02b80510096247c5c188b3112a214a0aac8e50fd6209c42e829d04a504ae4fd83b117b61b2c36786d30d76258c33987290c2e1f7c09585b70216178c18688e50fd211540aa852c804b059418381f3030600940ab88b8830723a44778a0303061fba012c16503e602ec2b38183004907ce05d81f304b505960b28037821e00da0b2c30704fa059414d823510a622f453a88be846b0c1c02b826f04d60aac0cd81810d72098a0b2c24b04f602a667388de807700ec4008809094a000440380a9063e059440581cd0fed059600088070c4209844c084f70fa22c5c406880f0d8a0c82054c3551a12260451b403b860e059401d8269017602a445c88bb039a214a054c269017611ec18380570152187c6848b1705ce0c6c267822393f60ec436786d30ce61ca4095822301a61fa44aa87ea844721044aa8842815309a405d80a9108e23a447781a90a26088c0f1882b19062e7a111c8d30f4a22ac23d85fd044620ac5cf8359068a0b22111c1a9060e0cc415482b5062a117c11a40a984d202ec18381f70152063c0d489fb0a0a0d6c1de8b9f161a209c437824d19c102a601382ab00ae02ec18380a902160486124885c804f0aac2b38057060e227c3cc88e50352117411181210c262a4c04d8027019a07842dd83ca84d3188413084f7121e09a42f38b1705a620e43f082b7103d0b4e2c585fd031a211c59c8397056f078c18a418d860e159c15583af0d9e1b4434886650bf217442dd841f108905961aa8d09056e063445c88bf11760aac0b28852831b342415b8307025a09240c688e918ca23ca15bc3070c42260413e860d196a182c27582b18b3a0f52157c73314410a2622d883e84ef117428982b483070db454d41578556055c45d8aa11441055e14d885304a61f8206cc65110b902ae1b682d8804b015c18389fb05122a4c1da80a90d961b3c36989630ce61a443948277025608b401280d904de1f7c0c1810b08c202ac47287e902ae14b2144c2ab0b1223a450187ee84df203c47488610fde015c252810b03362b14526426b8fd21f5c63287ec84cb20243e887f7160e042c57a86ca84c713dc2588621076a1b2c36789630ce61864095850d019614e429a8a6d086a02dc23b425f800223720f9c24b0002201c46d88dd060e07ca12dc001116d092e00088e0847b034c35341f79082210c0f9c5130352290a0eac84117aa210a0c6c0bb146e04b453a81a9145e))) (q (q (ReplayFast.packedGroup 6 0x40c08686c1122a1b9404f851702c6032c07780e301e61f6c39a81d1174a0c6c2f6889106aa28044328819071601d4185863b048a1bb4271859507a601dc433843282c70b7409a8137040e070c03641618a3e2aac0aecb2114a900a60148755124e17b444380f70972018c446884d147a2f943fd81cf111d00a601485ed110e03dc25c8ab5091100a618d802913b20574432832f0fb60ecc1008c1a805320642fe8343005227fc3ed415d86a20b6c16c89d915cd05662c983430bfd0556289849682271b0413a82eb0616082c0ed410984ba175a074c24f056609c206ec62108b5031606a8c908173319444440898212037405c87fb018a0c6c06c8833019607740448c270225022605c84b9011203a42a380c881bb037444741538bde321a06ec56901ba054c44840e98a3e13dc5908608817307bc06c80330e6a039410d80330e6a03a406280d9017207e41bb40b98196031418d80d91066077416a86ad00661cd407487db0ae2054c44780b9037e05543048b2102af153c44441558a8e121c25888890a9e222a05cc4f70171054e2d1861f197a18220a4cc911111031606c8833018a223c6848cb8824318343058cb509de16740b740c5824207e4062412b8aae2222062c12b0242172406c8833006607740f7873501ca1ee42b88147079e03140a48881096a26cc0df8ad90b0e18042da41499112032c252888d109a046c08582d5169a1a92062c1dd01960364419812b006604840f7873501ca1ee444480c5062e213408d886505aa0e2c32886a4828f15c444485fb111a12d425885bb1102222c2b088688257048406c8833006604ac40c8325067e0cf443287db01d2051c39a412b81b220cc01981eb0e6a0314074844f02ee0c5c133860f09de14043b8412181b220cc019878702120484095850509de14043ed817702de0cf440c8205018a3262095c833161a273c3078819041216b4192833d03ae05bc43289090fb5048608480d91302222c04487b91142077406580d90ff620cc089c2d50d4a043e44686671099042644880dd970a036601980eb03ea1cd2064c4f7090d0306590860a8173222c03187b9033a1cb42678009111102ae00286231031021e01780868153302c09b40298052224440c832d10c9029e2eb85d90afe105a051c20b058901c607c8b6e80b31bfc23f403782161c92014caf9067228fa012c1e905a9007e009800b0e8d00262518954800b007c01b857b004a0f3c01484b5000a26041ee8d090ae610140328a69037d001600f80290012046401b805f00e2001460e80590702028c4a588ea814717bc42084a30291001600f8009023200dc02f821f004a27844bb82d903f606b40a9800519861d3419c822480e3007c01484b5079e00dc2bd83dd080a06fc29885fa80d309b447b40599982218a027c5ef108900a6000801f0012046401b805f10b2236c1c0810b0052013c12f879105f9013e00f89c1006d00a60148037004a17bc4d68158806f002408c801f007200da016c4b50ade00b2025cc35090e0f6441e4039896a15bc1e7802d87ba102c20280b300d200b44f140378012046403c800111b6201c42c8381021600dc3c8805904bd00de0008859100e007c49a824b14ea237a012c04b0072007c0278025006e12d42bd8070804b000400f80090232013c02f804b06360d541b680f50146009446d87e9096a2b0c18940a3801200e4025836d13f60d5407a836b0002007c08c804f00be0c6c47288dd10ba209c25a8ab115860a940c1404f8096007c02784b50ade01c62fd8605037d013e01c839f009e00de1d18036809f00e412f8009060e012c18d835501ea009400088da809700e418d801f00120464025805f009e028c478404f803e012c02780090232017c01c831b161617bc117404f803e002408c804b00be013a025c039063601c402588f10012028e475822510c5012e2f7801f014612d4038856f00960c6c00480a7015602e41e780a8817312d44d440ab90c2089447440a987ba336c2ee8548814f007c1ee856f00720c6c004880b11ca23bc4218aeb104e217414e838103a5028e038804f80720c6c0048001009d026e4ac872080e301e4004404b803e00e41d185c90c66012c004811900be000418d89a3096a013e1a388dd044a236a025c01f00720e8c2e486330ade0c6c01e8001100e0dbc42c403d896a17ea01cc01f007218845554039803e12ec01e804f007201c447b4039809e007c01e803911ea218c1c0831b0012012c3f8819b0d8a2272027c5ef007100f650980398072007c0bd8039003e12ec01e804f108e01c623683cf19b5013e01c803d003e002408c85c9009e017c417838119761dac13a8a88809f007c01c803d0ade147c02585c90b3e1fd400f83dd10921dec18d80090faa0af43658963108a32ec1c286d10cca1b3c34885bb0ac617442eb858b0b2215440ee8168809713e40df403d803e12ec1ee8c9b05ae122a01cc01f0636002401e80f502b224d401c836b00f2000441188e1054a2c1201cc009003e24d401e80f506fe00e400088e110b2236c17288de807b00f41aa8158807b00f40ac83510002208a01ec03d04ae00e400f831b001204641d1815103360ddc000885907020ec436589630096056c10c404b90b20e04470800311bd00f60ac835300021f9a01cc01f0012046402f8178804b) (ReplayFast.packedGroup 6 0x402d40d58b262bca030c10b12f90006473806111e600041ae882906c223d41af87ed069221dc42f838b01aa23b4602816e81ab000406a836111ea17b446f84b301ee05b4093c96505b9035647387cb01aa128c35c849f11da30c401c88de81ab00041b088f50f96217c1a488770716239c1af87ed01aa23b42708513033a2fda06ac00106be1fb41b088f5069221dc1ae882900c223cc47387cb0bda237c42f810b0c5e12c42fd8aab0ae222f440682ff00ae293457b86b101961d5c24484cf02b102be2f6814880c301843e5800106c223d4316818d17c50186000834910ee0d8447a835f0fda217c057880d024e23b44738935021622f435c805700c22f942588af701aa237a093c85f015e20345bb88e6815f18b42bb85fb005612d4057406182320bfc08a880c800301840a9800106f2217c09388ed05b207f440682ff0309049e0cd8061023200041bc885f11be03544d6880d05fe18bc55588e715aa22f40858057024e19bc48f8c12830b252c4734181811a02c46174001800201863e589d900c100060cd815311be03540c2818f10be1e8c56a81a511da239c0008aab02160efc0c088bd006a0a44479880d017a0bfc02b872703ba299457b8876834b066c0a988df09b606140c7885f0f06239a0cfc2b9077d06160a9818483371fb416c811f1a15061646f8185078101866858ba500c1065626d8aa2830b17b431188f483030efc1e082b90a75054e16c82db006625dc5d28712800318bc000888c80d7068c19983b680c30b84079871280b70014446402f80920ff2015c5c90f4617d4473800510be0084161819511da00bc015805b0972018409788df078610642f6815311ea0a3c0c285c7083a11d202dc5c9000a01ac010402f8586279411d821d149e0a2c48583c28057003c015802f00b601741d384c1043a123414681810bd106560b68472831b12e4057c5ed11bd01ae16187cb022a01ac4a580af153905be270815882830f141df81c1083104fe186830b027e05041204149829205bc316817d14d622dc2b488df02da23741cd88da830730a46154181886e11d20bec62d02ef12e45f1416f91c205f4423880f11e605bc2cb886082df23a40b78c6d02ed05f60b7817b81ee12e464b4177874623bc63e8aaa82df12e440788bf02de188c4da88e910c223cc54f88470b2e05dc4778179921e150406441778a26088435b416f897223dc0b785fb02ee122c2a282dd04d905de07b826c82df0e8c63e88bf11e60e6c4e54149874605240b7817718d618b46428c7d1396144c51883cf0ed21b940988491117d05de25c89a282df0e8c63d88e3145617bc01a883e8293188c51589b911c222dc46f8ac3058615dc5a184990dce237446d851307ce05241a781530b6e058e3cb861c82a706bc48585e907860e8423a4149877e0f14481828f1215051e214801b002200641e68486827b0ab411641218b7621ac2e84089811204f427b86210c1204842a08607090d04f6044856f0279022604489bd027902261ee89b313c6167404486e9091d04f6440888b01730084095888c80eb078c1134021804201d203bc5c90a3e18cc031888d08b6051c44480390aae2202029c053034e04a203ac07700ea1ee203bc88f017215dc0a285fa80eb222403b8833109a046c4f5810b00ee20cc03a8881111e02e42bb85fb093212c4445888d0a260f9c24b870f0c9e09d452688650bde224421687db01c7034c648407780ea00d405c4075911e02e42bb85fb00ea24d44e284b511161ee408a888708b620cc289884d05b617b403b8a0a8173223c2b4888d0ff602e409e802916d61ee205cc1491066213401487b90172054c01081491066213410980290f72038c25a84bb110e222c44481690fb6058c52a4169821603143378165923e0bba0b1c553132105862b281ca82a700840a48833109a00a43dc80e3111e054c2cd860b0c120db40ad80b9817222020adc4b5097614220a9c1491066213401487b901c622444448c65110212d462b414982922224071814511021ee4632884c8293038c25a84bb08b5038e01085fa80ef1c3c448864f018a2c8a03ac021111e01d444085750bf601d444084b5097601dc03a8881096a221c44484bb111612fc3dc8499111e032c010884d0236042c289891b033a17b44488b23176101d6010888f0ad201d42fd80e3111d01d603a806300ea0fc4010888f0ad22dd203ac88f00ea221c2588be480eb223c03a815b13e901d644487fb13ea00a43dc8075109901de22d88328043321c62b888f0042054c4198077011224ba010cc8710320584010831b06861f6c54d8c568043321403187b9109a008408dc11b16d61fea086c3530fb50086642888f00c61ee4086816118fa321c2b48cf3034a1f6c03b80cb00421d743278148804303ec07e80eb0fb61cd42708c59004105860a98832821b04346438cf30bde20cc0a5c2d901b20b6a086c88f0c3e321c1b983750bda221c07d807681df22244268b6916ee046c3fd40e38112120c5df409b8136002203bca3d0ff600a43dc80391102213405c888c80eb3194446402980c600a40f8888e805301dc4488075110e2f2440c8593005101de03a888701ee255c031407580c611ec4268889111a12f43c2888310fa07c444785bb02c222040a580bd07ce12743fd82130aba008c39c87310e6e)) (q (ReplayFast.packedGroup 6 0x14540ba8528802b12d4245401381a62492005c04f0ae20004027805b002a002c00980430e9e007c37885570e35007e022801f0086022c02780c908f2011c02084bf0819011600a800b0026010c3a7804f00b601ac02280410472000400f808b019211e43c080950126011c3a3871b0aae1bc402f840d08122da425a854701ea26c43bc8190809f0054009800b000a1cd4021804f00c21bc425a808b008e010405e862d0ade276a05ec00b002a004c02780610de202f42b78184817b002c00a8013009e018437880470059018600a8013001602f400e8141009e01840bb874680c30054009800b00c21c6a0afcc650001050605e80150016004c00289f2817b002c00a80130e36010c0d3874e809f002c00a8013012a024c04589b1009e001439a86230321013e03580150016004c0458095012626c40278747173a1bc4000871b19a60054005801300861d3c2ab801d06320642027c00b002a004c38d80150016004c3c0808b012a024c4d880050e6a1c3417f80430e9e000410981690bda1c443a683670c1618342ce80bc808700540058013008612ec25e871b0de21d1c027806182821c32027c0150026002c021808b012a024c25889b1000a1cd431784bb006a334a021c0150016004c02784cd002a004c0058043008201ac4f887470e1a0184378818d00010186035862f1555016e06487a6803f06940af80150016004c03084b10e3a00143c3862f003e016c3ba401f802a057c25e801f0f3606940a0878e80c300540058013009e024c20d815f00c210e4220862f0a3a14d20d2c15f00c210e421e8047008212ec203415f80c210e421e8047008206b43c7856f081105063c08c650f45018600a800b0026013c00a800b0026057c3a780610eea05043c080950126022c02380410f3606f43c7857b13b612d425f871d003e017c2f68b69034906f60af81ad8f36005400580130e9e05043d381a78aae1e8a0afc0610eea0054005801302be013c25884f50836024c317851d090e10d429a415f802a002c009871d02be12ec00287870c5e016e01a805a82bf0014266878680c300540058013009e05043d380610f46069c3b7815f0ade1e3a0d3c56f0f1e06360c68780834b2b3c3bc87aa80c305043d38781002a0004030878f02be007c0c6cc650f35057e02080150016010c00989f10e9e155c3cd40618f020504023800104261e9c2dd815f00820054005801307b610242058469093212fc2ac874f0f36007c39b86e500c1057e2b187a28193005400580130192013a0a0c0130b920054005800513e6090a074c3e7188206c2064c577008a01044d340bd89e6141c21440b580ae1d82030c0610f0102060d3852c80d70054009800b009d016e2f8877c809f001439a403b8f9a203c474873b10c100ae14785c6800300044228c3700b600ac4768621031a237c25880c9121e150448c402b805602f40008ccb00022114015885f05ee203417a888d0972013c4db88f4805706943e5851f00c600ac0d287cb00d6147c3d180e901021de41a781410882063446f84ef0972208465b803b0732057c05a402b8002211461b885f0002211443b8cc9034a1f2c28f808111ce01ac267802b11e60614289899d0ed21ca404c856f117906a61e78130834b069402d862301d10696035804f11ea063446f850109de20840d487ed033a000442280d3034a133c01588f30b3a333445e8a7f0e5a1ab432782d5183207741be880c8353013c47a806b0002141466541a580b6000442281a50fda0cf4193882910ee013c2f388f4834b013c47a806b00022114279850710420694414832510ee16743bc41a580d6141c27988210636324a035c06b01d3013c47a406b91ce01ac05e87cb000a223403f80e910ed01ae0c688df00d612e424441a393ce018a0cfc4b719e9066e1a7860c80d700040358cca831b00042f8884480d701ac24c88e7094223f445e406b80d6239a040c62300c501ae02d808110ee01ac3e580bd01d32da442f406b80d622f400088450bde23d4053c56f13cd01ae040887700d6029c3f6804f11ea016c1b3879e817b1f2c01588f300022282053c7cb033a00ac4798513176a1c844b1899d10bd01ae01588f308ba0fc40658001108a233c45380f10fda03a440680bd031a223418082ab034601ac18486d10da617bc332872911fe137c053418d8972000442285ef11ea26d431181538c12150424340e98972000442280050ae222344da8c36810300044228c3700b601fe1a7879e809f0004027407d869a01ec0de86410832067a03dc3c1078a0b1c20c402b800a01ec0a9807d101a00ac42f407d8002211417b885e80571724000884505f21f2c6358a2b005501ee002888d0002211403d88f50b46189c0cd872f0fda0c9c43b407b863600144468001108a1e8c1a0833f06521fb44148877010201ec03e807f08321e2c389407b8f4622342d382bf0b9203a4138807b18d6130a0a9c005111a054c3f6818d11be30e40cdc5a30c4e0d9c305418d82a61fb4002888d0002211461b85050b46189c1b3861082a7054c45e856b000a1724000884518d617c401e88de82a70fc40c68153101a00ae2b6802b0bf506360028c6882a700044228cc90ad206143e5819d02a5061625c85fa82a700144468001108a054c0f185ef105223d41b28bb082a712b402b823c8003) (ReplayFast.packedGroup 6 0xc1440341ad8af206b2106c18b0bf605e4104c005110d081642c88db0f8a080625180e381c6042c4ad41ff816601320a9c0d302a5047e1af811e83f70d8417041f998ca22da067c2ff16c9006e00d80ce8087006c02141f780360fa20f9c01b166907c600d899683df006c33141ed803619120f5c01b0d51037631180dc8353136417789ed0f6d060604b881c81ff054407f4153860a0a840f186930081043e0878020829f001440c413f8b7a0a5c2eb4131836a011204ec1fd0751006e00d88d7029e054c41d809d089604c44598001000a231c441855710d2234c2b2862d03d904c60a9883b026205ec3e0413182a620ec08c8b0b0071027604e8179027d0276095809d11a504ae0bb8be2813b0274225844702ee268c000813110a902760008563100601de0bb89a2803701dc04e88d30036231c000856f0aae22ca03bc001118e006c09587c1094607ac39080771076112422280051106149c31184cf14bd04ae04e88d30036231c00080050aae220c4f388b2813b000403b883b063204fa00dc8c7013a0014441816d000201dc41d836102561f040c589d9037a17ec02683c50782060414085e105b2030400d82330b420b2a095c88302da000403b883b035212640ab88b3025607b601a88028353000403b883b110605b41b085fb05b2150c060409d800201dc41d800502ea220c1b0860d038a06a404e851c83d7112422389f6835b06b42f5401b8c1a32d40e2801a83d3063430640438656010a05ac565016902f631180bc83bf0c1433c40e385f2038a029c4ad00a5076e17c8aa883af18b453541d5831a1e4a0e9c51f0981074628f8474839f147c23c404d8a7a01320e6c5390099072e29f804c838f071c02641b5836a01320e2c4eb0099070e274804c837b071402641b18a6601320d6c46d009906a6297804c834f13ec02641a589f201320d1c4ff00990646259804c831b13dc026418b897a01320bfc625009905e6317804c82ef12c402641758c4201320b6c6290099006e00d801900221b220abc4bb0099054e03b8000829f17b4461407780ee053c3e082f910a9053e09f8077029e200c17b8854829f15c446384490896053c30a862d0ed229ac0c286e51166027c461414f91a61124225844702da013430a85570ed222cc37281a90362230a03bc5ef00ed050603580f48263200c109855d05a21d941c6407780ee04c445981410f82129446341418282053c0b6813e829f050409888b300ee126446b814f11861274463414f8c4205e20a0c131116601dc02684a1118d04c646b81310ade279c09fc005110504c603b849911ae1f04098856f137904c603b804d0946231a096c57b13f2068a03bc0770be2230a095c449088e111402b85650dbe0fea03bc8d700ee013427b84b108920014441807f10da21541878213136e200a03bc07702561c8203bc07711ad04ae4b1838c80ef11242228527099e0e3c28f807702561f8c0ce80bd0f8101de31180768257147c5118077800a01da079c45709ba14b203bc04d004203cc03b412382562202079c04d01e6116a089c557000103ce0108089096a055a031c38b022500f62ba803c809b01340318842819f077c11680510c8903260f682dc814307040674085877201d2026c5ef0099018e04287c900c61abc064406380c602143e480a111ba03dc0fa82dc8193028446e4063810a1f2403183a918e61d3a031c0850f9201340fe8b291016000442e8063069203d41c580af0177158c2c982a1162102862f6804c810b01340428c4c81270bfc35140858002021447284b511760f9c08c8093006a07f4162885d041600144458c7d14ca158407a838b12b9024e04284b50125021608c83cf010a2c2c0164085800a222c4e48827010a028451e8093825a202a042c8e5000a222c00088bb07ce046412880f5010a17ec42e812d0c5a024c1c5880b0ac2028c4ae4085809a157c2b88569101623bc15085930241013602680051115013604287c9009a210c47883610c4626bc40580011a0e158c42e89d705fe084c41382d90cce0a840ee868f044d02760c583c0810b23c4026884306c227645d2874f0246013442180f30669010e44c804280eb0a8403a404d87de23c40028c5f000a222c04e817f017a1f24042882700fe03d4167879d1146232c00081bf1446217461e88e5117602ec3f5838b02160f9c0698aa9006e2dcc57b86b10332085402686bd008502f625c81530309027605e809d0b3a182205ec59d19990276002888b1176000442e88e507ce02f43e481850abe027440582f70426156c39c859d04ea1de426c80f4813b001404e888a817b0014445812d101602762ce85710a9212044da409588f6025425c87cd013a23a204ac8e111d20e8c000886102161f342b881851232321c1e7809502621f3404ec10b10c102562f788470127024c002888e8127218423d83a318fa024c08c80910d5e0e2c1a488788127218447487cd007607f41628a65041631bc43c401d81e6276400e407d80d223dc13682d912ee02b2034c879111e01f42138caf0b0e109c03489771536053a048c1490f9901f603f850109de2cfa005c00b00f901ee005807a8117002c481406b80160242030c00b0799016e0058422809f002c2cc404780161062022c00b0139010e195813e80830cf457e4031909a1f5c0188860803f)))) (q (q (q (ReplayFast.packedGroup 6 0x17f463f860d077a182c27982b0813b0d9c04e409b813602ac1b380b982ee0222055c3670171026e04d809d8a0a1e7a04dc5050c1a17d4044407182da07a2027ca6501e900f6027803d026202ac0608bc701362d5c3e980ab05b62e94038409b902a013c060882d013a13840ce88250946042c289809a81c3158c39e40ab809e07b201ec0e1015620ac060809d023220940828813007a1fcc0028115103220545b4894b01ea041e1bc81f8807b208c055882b035a00f440f4105809e18fa055c0ab103e15bc2fd84b51046038602781aa815700041f880c10b92339202bc21305dd013e0a785fd0156030404e80e10fa606740278571136a205424c89af104a204c08580d30e4a0de41c580f500fe0d3c3bc8ae30221013e2fe80ab01c21f4c060809d0fe6205417f804f10260d8452f80010c16084c08884ef104605a4412404f813a17f405580e10fa6030408c804f007217c4102404f8fe62054082809d01a6030440d881f03be19bc33a891f0c96197400084ad00ae0bfc2b282130b2e29c43ac816104f207740f081e703d6013c1188b3b15bd041604e80d305fe030440d87770abe15bc0008569103e084c4158057095a077c3ac866f0cea041c082891f0c96165c538804f02c209e40b540e186ce182c30684f3022103261b08cfd13bd03060008815018205dc4118157103e20940a78179013a31940be87f28183053c064882d02f2030408881c514be204c2f8882301c226d2060c0c9105a053c0bc83a3008a030441183611a1904462ce829881c316b408840c9829e05e406485fb01c2053c0bc80c90bf606b42b887f2835b027440a815f104905f601a8d0c819305dc0be409d813a02ac064817d8bda208a04ec09d02fa03243d88001015e2e7467240af94d609fa04ec8150f6205f404e882b000a206459d80ae813b1ec40c580c9104602743f98005103206f42fd8001102a20942af85bb042615bc40f83e7004615740cbc1030e6e060c09c86e5016606b404f417d819206ac41140c98f6203240c2817d15ad02be39780af102d05f63d880c902fa20b40cb814e822316742a0811109de121a0cbc1850002065c05ec18d0179065e2e4819682fb17243d880c9030a205404e87f3000a2064000821302fa065e2b78ce482fb2094000855f102a206c3bb81bd00aa03862b7881e80ab16ec1f3855d12ba0de41c883c305220152064c7b101560324002881902f212e4000848b07ba071a055c0ab1059032607b8196813b15c4000817d013a02ac51585fb097209fc672409d905a07b404e80e10dea03242f680f7104507b60cb882c838f18b4672417d831617ec0bc814e815f02bc098c62d029d02be5358005103205f4057827f105902be2e4838b000a02bc40c404382da010c09883c28087071c0b683c2804b0c9406980250085058e1f385bb02c500ae2f485eb0b0a00aa0d6c50d009900662d6859d0031067e0e28018832306f40c8813a82d716940f6410d82d60d24086416b9702219209ec83f0f661fd40cf8838816f20bc028c16b0fad013e028813c808b063430440178412216402288e1016e208c0008017035a201c0fa87c5009e21c410b8361041a238a10bc9d9041e1c720fac04511c200040d688070ac6216410980b710460a8417f81f510e229940ee896883eb21640d6880705fe01144708001042602dc41182a103ea22dc0b0868f123e1a8a0fac1ad100e21642b788db0bf62ddc0ab41ad90b207f42b8803514ca06d44e288db035a21c200bc00110b2011447080b71046005c00781f5174a094416e836106be21c44718101041a201c5158034841b0e2c05d412187ce0482022c209059e01120f2c1a70c1106d62bd81b182ae17ea0d6c7c500be2da205bc0051392221a03dc21300ae02d40b0822b03ca0a4c14f81ea809f0d24023c9d9041e2e9438e404187fe0a0a005c001008a18b42e4800b02920de442c838b10e201041df834f14210106316800b0b92052442c838b10e20de4022804f0bde06cc62888e2801701143e28217008e0de43e280450c5a01ec4038859071621c400587e701be010441182bf0695010610980410d4a247c177810b11b501ee1bc80450c5a0b0c1df8859071621c41a78a12808f1f143168047100e15dc08a85fb00f622dc3168047100e15dc2fd84990f8a011442c88db07ce2c0c0ed4047808a1f14182862d008e15d42fd807b91b621644a58156808f18b42b485fb10b2236c0e981b4808b15a441f862d008a06c40d688710692011c03d82c7016e17a20d6c83f0c5a236c42c85c903620de40a487c5021617ec0d68807022a29344a387651462055c01a41b1808a20fc31688db0bf6126442c85c903f221c41c581490f8a042c0d68807058604541e185e9149a0a140d841ad8c5a236c42c85c9071605243e285fb0002084c63781b4808b20fc31688db10b217ec00085c9035a011440381f910e20e2c0a482190f8907e61a4807b077e1d4402741b5841a055c0fc87c4808b18b42fd849910b2172416183bf07860d240c78871071605243e281150216293435b89470cee1d940948a31009206d40e38a4f008906b641f862d11b621642fd80010b920de401581490b0a1f1410c8807006a17240a4811505861f1431688db10b2252c0d642198216126463282ff130e22dc35b81570dca25f210bc115042b) (ReplayFast.packedGroup 6 0xf9c4088155022a00d4161809f0e1e0154015864f04ea0bb40c78053024a0bbc0f980d7019a18da045c5c902fa15a42e4862d03ae06140c480010bf609fc0c58243011603f4408886311d603a446040fd8ad218b40c285c901f717b40c4408b8586027c01585e9011604bc52740ef80c60152074c565042603a2006c00d00da030a015c02b078502b6012880e80fb220431188c080c700dc031807d05b1018e05680f5000a018c077806a81b3218c06c87ce81d71f8413587ac81b323ac63288c080c7018c00280a30042000408e80f5030221345b287fb036a00d2031c17900c603d403e800501b2052c44340d982ea05e40028a5480c700140bc884d02ea05e4448819902fa0e2c0c085ed041203ec07580fd01b205c439a80630ed6000c0004199806e0b720c0c11b00d505c6191897481f7069407d8177091105a621e8441090d017e47b817d00be009c3f7405f82fa007400087cd004a203c43088e905fe084c0b4403d80be00f20a6c9390079052612b8180823b047401e413384ae0532056c9cd0079028e4e4803c812b095c59b408384ae020a03ec351007901de56e88f6804f0d7c013811f015a2ada02fc363057500960be805f108e26bc47b85ed0049017e2f88025804a03d40c4805f108e0e8c03b807d0ef209ca03bc02501ea062402f8847069e09ca02fca65069225dc099402590c206244748095071602440a480250bde211c03b8aa9187e017c0514077871623a44a38765146205e403b402591ee00040b8884718ba00920b8c28706c225dc0b8813303f505fe0c5804d039a10dc23b40618692011c4ec8ba513a20f8c03040c38272030c09d40e3802e20fa052c58b0b5e1744150803c813b027400287b8813b05d407181770f8a029404e40e382ea038c04ec60d188a0272071c1750f6a038c3e68361069e1ecc3db89b50002157c1c585bb0f8e268c2b787af0f7e0bdc0d040e382fe00143dc80df01c605dc13f40e38ad226d206fc157026102961b08a40813b07140d388d8806f080c01e402592da001401e81190ae217c404e81b3136a12641c580a50fce236c06f889b0f2a076c01b86b10332241435e8024814b126431184b502ee038c0d682a30b46029458b41ad82ee0e2c24c862301a606740d681bf09de140424081af0a9106fe3048b170b1623a422e825481c71f8407188b88367221c04480ef02ed06be0ce80d3035a167444241ad85f2144c085891a835716ec49389630c2a066e2b185bb08ba118c289851503ed00761b089d9174a02b400e82e0821b043416d4189801623820bec005004105ae4708567116d057e15081e301c2084c65240c5818a053e01a81418be20152062c8630af628ac2fd87cf00be126425a810b11c6144c249870f0c9e09d40628a4d02821fc200ac3cf10c60e8c3168179190e155c28988c100ce1f3c02f810b026e128c4ac88e30cde12d42b983dd0092201400a41378a2616ec6298a0a80cf15ec25f8ab300ce0f6c20681cf0382315465480a0826b12d42bd8ab300ce0f6420681cf0382315407280a0825301bc06ac5ef00a903262f788c0810b230406480550ad222fc000855f0c460bdc10988c10b762d9407a834f0e5e1d7c2c582a10109032631180c8817b17b43e2862d193e12d42f780350f6502be2f481af013f13940e840998b2625fc06a406b80521ee202ac055108e04dc09a8005106615a44178099013e126405e8001058621041f380af0f66045408581550e1e193c13a8a4d01ea01ac3ea819d02520124576823a815f015442381370ad2061441f80af142902f602a88470ad204dc09a83f1017a1ecc0c2827f142d02f642087f5105e057c09a409f80aa211c2b481370bf5026602a88470ad204dc2fd8055108e20bc09a818b02ee1ecc420883f02be042c3fa811500022fd4387809904ea29344184055800201543d98135000a20cc0b58179013e20fc0bb882f134608443fa409f80aa1ecc09a85610b7621044178bf50216250c011876516b6185c171814e80ab04d42b085bb000a20cc0b5817907e220d43bd818b037a17ec4208571105e0f9c3fa821301c2015439b88490dca02f441f8023013e040c286813903fe060a0b5c13507e22dc4000414f81ea210404cc099142a001441981790e5e01fc0e28a7a813304d400288330a2617b450588490e1e1c141a7807f0c9e1c8426780c501321f5468e8846826b00144198839026a053c25a81570f6620fc4208513105e17b40858a0b10922654387864f04ea05ac0628a4d0faa03d40cd8bc50e5d05ae02f88f8829f20e425f8134827b02340d98189030504de3168136826b04d409bc005106504d641c81310269015e13a8056803716ec2b182130b260a8405d85d107220e4c39f874b123e1a5c0ec801a826b000442381350b760e8c4ca8179105e20e44208b79029e0f3c3b5883104ea0e2c09b87f5027a1ecc02f8aa8829f211c09a85bb02f220bc41c8b79079e1dac3b482750dca1ca42b781370fea05e428983a3132a20e409e87b300be128c5548a0b179e0de441f87d5037e26cc1a68cb712cd04f608c85ed027904de2dd8c2116f104d64d48838826318b420041118fea1ecc2f6883f0072084441c41058a221852055c135193a04da04ec0ab0136027444084b50111012e25a804a81831f1402f82148137026c055c88706ce)) (q (ReplayFast.packedGroup 6 0x8402e8000801b0054002800d005227d2006c02302ea268c0de8175001605340298061022e030c0068019011e02c41d0804280c3025c0c381490085014e0de81830272023c0588043078a0d3c1d04023802a001400588f71122230400085610b7601340bc81bd0bf6268c475886317260f9c1098022809b002c02688f6805f018c013c2a112c10056002800b0232009c02984b9002a015403586af005e0d8447b817b009b000401ec0751181005603683f100a612e400a821f004e002c08c804d007a020c31189b50abe00040db82f700c205342dd8068810701b41f880530972005410f8027009a00f400588f7000201d62ab88ea80db014c25c8015004e002c026806d11820f742b78ccd079e17ec0b48405081602bc0bc406d897226d42b7808510a501a610980750d1e249c480404d800a0132030c0050016223c04888f7071603d43bc834f00d1014e013800511c6221c0538027000a31fc47180150002002c0b588b7000a221c46d80e311c20f9c42c814d05ee057a00ac027000a002c056801511c631fc4038001025a236c45b85570316268a00ac027000a12e400a804d8112224200ac4b9002a26d400089b9101215bc25c800b015a20042ab803c802b009c4088001002a2e4c0c24015802a23aa013c00b004e12fc25c818b116e23840898c16804f009c002804780522e12013c0270bde00ba01ec179037a002c499803d01ca011c09c8117011a04f40bf404780da023405981cb009a070c28e403d837a0644244806d03860234059851d009900be0bc85fb00aa038c07b8126804f00140058119004e011c017888f012221841c580f5007a0352017c001134617ec2af85bb0ade017404188b910121174017805312f101760028122808f009c2fd8001001623842b78ce9116d009e2fe800b178e009c07a85ef00c20152013c005004e31ec3ca85fd00162f1c2f7805500c6164c043880705420004023897b06be01740b78040810f018c0e4800106be21642dd804116b613844d08158807b0d2435740278bfa002c5e3803d0116001408c8087010602b445587a5012200041e78027008202a41f183dd117e12841f3809f02aa040c05080aa8153000400580a9117e33342b78169080a102c057c0b3039d02a600587a5115602b428980050942027c22940a181ee035204fc56510d217042e283e70942144c383870b0e0a250c32e86610e421d9455d8527003e115c0f881ef098e1b1c0a1869b0729009e005802701a9020e04580530105022e2678b8f09c20102041c0830eaa258c5d68000810f00144e58809000200bc58d87630ece1d5c332805301062f4404383dd117100be00085630b761e64029802f01061d543ad89270cca066c2e7402f89c2021c291852100820f441ee8a4501e206e445c874302761b8c017405d8ac616ec3aa875b124e19940cd85d6807b002c012803d00ba014e2c9805280bb0174041c5ff063617bc357805480bb000400580250eaa1d6c4b18665175a2f4400583cf026a22e201ec4cf09c2021c49f804101e206e45f380a10152045c063805d030e059c01e843f0105021e26784e1091e03c402040578542164c569404582da0112020c00b0fde022c00287db000216ec02b87d10ac601043f887d70546084c32d873f0ade02944f38779010e1eb2045c0050fb6022c02087f1013e1f9c0ea8177090e26d42a08044813f01043f880050fb61fa400587ef000216ec02b87d10ac6022c04f818b037a26d43eb82130ade1f845fe80238046065c070409f80821fc400287db00ae1f4407581571375022e02087f10c46022a020c00100161fbc02b87d10bde01540318593054200143ed8041016d021e06780f480af002c3f7857100ae022c007809f015e1f9c3f880010fae1fa415189e7026e1eb2007c57102f206d44d18177154e22940078086815f027c2f687e6813f015c0058c9b0545015e02b808b800a1f6a02bc1fd00aa15c402b87f1136a022c0bb8cd08117002c4da82a3096a334202bc1fd01a900663bc834f02660062020c5bb0ac606ea015c0d91021002e045805700021ed404580570f8e00ac0058041013e144c2e48005004218b41238a3115920de407a81f90bde044204fc5c9000a008402b802b011602f202bc0010056002c02083f10b920014010862d0116015c2b485fb03a602bc1f5809f033a138401a84ad0fee20241f3810b001219240aa40af81aa00aa04fc4ad07e21fa43eb87d107ce042c16180af02aa16dc6294057808200ac00583f10b920014010862d011615a42fd81d300ae138407583eb01a9015e005804107e2022c2e48005004218b42b485fb03a600ac2f7805507d603ac0ce809f01da0bfc0ee819d00ae027e256885b0a26295c0044057842602d4347891f14e6041c0d4405380c60352005c5c9000a008431680530256002a029c5ed0055010601585c9000a00840208131096a03ea020c129005700ac02085c9000a0084316808b000215a42fd8177031209fc06c814f102101062e4800501be0082015c02b00a6172400280210c5a15a413f8b171762168c2fd83670a92056c02040538b920014010802b03120004316808b0f9e12a443188eb0216144c062849310221c3c17f8056805717240028021000218b404580d10f9e1ea445788eb0ad2128c2fd8863096a090c08588c101b2) (ReplayFast.packedGroup 6 0x674592803301e613540f8400b8002006c00385650006002c2dd802500ae1cfc493890100a1002e00080030116006c00383a30062084c02e82ff1316002c47440078002006c00384e1003a00940ac8593007500960518002800f000c0458087000e0b6200dc003001201ba009c01b00c5000e0068055000600b402a8029095e000401480230026015401280030b76035401e804102a6289c000802900aa00940018013004616ec06a803d00820cf41d1804702f2002400789a303ba126416a86a50be2009c02540298002008c0098055004a000c2dd80d5007a01040a98179010605dc0c68045007e268c2ce80f50fee051c1c58029186a202407f84a50112058a01ec0010ac2015401e830500d61a3c49380011202218a01ec17900aa20444d1817714250096001805500ea0094509402d8bde0082012c001000605e40bb89a300ea015400485ef0055008e000800b00120092009c00300aa00240098a1d0002002403085bb02f201540bb8853134601cc034880080270024001805500ea0322001c0010026008c2ab800300aa17c446d4023800601540048a1c8027000c01680548007000402a800b001206dc01285bb00be00f402c833d0aae11742b087c7113e12b445080d300062414009802305a900f600080090016009402a85ef007a0234311804880bf0004004800b004a01542f7803d0c46053202cc7bf040222e201dc03b0eb5012e00088db169a22da01fc34f00e1000e00085610dc21c8c3a08763000216ec082845d17a200fc2eb813f0b2a163c153800303e2064c0b98bb48067117c040401380021cfc3a5892712c6193c2ac861705d2004a011c10917a1002600080090bfa002c2b7862313ce008c1b0890d14be26d46228cb5099e126425a8157135e005c00a805f0ac616ec052873f0e921c144b1872916ba06ac5bc852d0f8e22140ce8032804700242b7802302ae26d2011c0550be215bc00489e7079e008c3e288db0946009c42c80c10a2625645b4866f01ea004c3bc807f0b3a0192016c5f100cd0026004856f00d900260068001009601dc02c87cf033a00b447184db11d616ec5bc8951001101de000800b009617bc07783cf004601dc2dd816f0eaa258c5bc8c48805b0f3c011c02d096a0f742b7800b00462b64243404b801a15bc025806d82f206c2025c001001602141e7804b00ee014403687cf002e04dc475406d81162e940438063074601b4028801500020a842c980bb071625ec086851301221c6a042c055079e284c025c56f00160f7425a802d0046106c20e80850095023e00082ff042605943aa4087810e0b6a044c50d1821020e2d681e4808305b4020808d0c1901d60b6814c80db022c4d6406b83c61aaa032c08300c9005e03a801680cb00cc1ea4059801623da024c08f0c19010e0058860804302743e74005800a008201dc66517a100a60bb8042804300ec44880211709008e205840500ca073a010c0210ff6008c1048029111201ac036884d00022c2c16288810416262a010c06b00c600ec448802110fa1e1402480008077008c1048021000200ec02c84b5024501660118089041100ee01180b90411008e4fa800100460084035884d026e2222011c03b00461fec0ae81b48093006c42640238042158c031800b004616ec01d815700d6213403682130ade0f3c087868f0e7e089c11681dd0092152c2e9840c8077025c0358881095600840058571006a07f451e89ad0196057422e8bc70c062c8c2a884db00760f4402c40978ff6220403580630016008c010884d00da084c5f68160812b0544080404183460102048c0f90081023e2828040811b0d9c020408b86be0102043c0e70081021628180408107141c020401b85fe006a034c2f700d101ee2b2807a80f30bfc05a403b89520652012c025007501d60028c7e80db01e408d406783120822030c00b117d017600587cc80a7002c455404781a6036c04d80408087070c244403982da071452f403389e60102013c8db02162162011c29d012a223a00ec00b0159005600a802701ea00343d78023100e007401988110c4600e402184a9000e183408f84cf00821fdc0ce88090716335a021c623003a001c3068c45196a067a01cc01d05b100ce0118a4a804f008c403801d00c60b6c16c8033004e1c3400c8a0c804f00745d24023803a25dc5d2800712be1c3200ec015003a201c0118801001a00e2011c00b015a0d2407a8809001a1ebc25280010fee0f9c2dd810b16b6251424a401d941a0d8400ac0050ff5003600a847b0016003425f818b028a008c00e8027000217b401e4027801a0514011836113b2188c0c5800b002a11ec00e84bf0932000401a8ba50c1a16ec039860b00a6133c052873f0e921c143948b5d0356149c289820f0e35007600e80768047050400a400d801a008c002801508f6009c0238890804f15bc014883301ba2712011c00d004605e45ce4023802a0034011800b004e015403180010ade0f3c11f89e700ce010426d85ed0b7623ac43188110936144c10982a10ac6196c34787210e7e149c2e884550b1610342a5804903ba08a2013c5f10029008e002856f18c62712006c0150bda00540058023001a010c4da8001036e017431189a3004d0176005805f0281009e311814d0abe16ec0298213004e0212029c8010aae2022021c00d000a))) (q (q (ReplayFast.packedGroup 3 0x2992007c003002a07f40078003002a26bc00380090099001e0068001000e002c2b180030012004c42980630b260a84090885a80270004003800b0ac616ec00180130036077401b85930542174439f874b124e1a5c070807907ce1f1a00dc0070016000c0318001000602ec1c5804e80270004001800911261e3400987be801700340114007800e000c004801502f200d2003c00d0002006c00385650016138400e845d004a0d0c04c401d8002002c2708007003600941a180530086017410982ff003a01e40b0807b04ba023c2ff401d800212b417f84e10aca1a3c34a892712c619dc394801f120200042e085c509c2) (ReplayFast.packedGroup 2 0x84c009802101de0bfc150801502c21a3c48f809301ea0d2400d804102da020c03880390032253c62280110129006e00080090055005600180090746230403e8361010600e46228294802700042b182130b76000c0178001000600241d188c100fa1efc1b0875f188a32d40678ba5052a03d4099805b040e)) (q (ReplayFast.packedGroup 1 0x16ec00380030012003c02888530f6a218c03186230ac20d8401a8a5f188a32d43fb8443130a0a8400b80bf0071003e000800b000e000c167800f043e) (ReplayFast.packedGroup 0 0x1400680010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h114 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,Z1859,Z3198⟩,⟨⟨Z293,Z4067,Z293,Z293⟩,(R u71 Z1163 71),Z2154,Z3449⟩,⟨Z488,Z1405,Z2372,Z3710⟩,⟨(R u71 Z739 71),(R u63 Z1560 63),(R u37 Z2710 37),(R Z3906 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u101 Z1896 101),(R u124 Z3302 124)⟩,⟨⟨(R u7 Z338 7),(R Z4088 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1195,Z2228,Z3545⟩,⟨Z564,Z1503,Z2436,Z3758⟩,⟨Z773,(R (R Z1605 u91 91) u127 127),Z2788,(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u101 Z1939 101),Z3327⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,(R Z2271 u107 107),Z3596⟩,⟨Z605,Z1519,(R u114 Z2579 114),Z3827⟩,⟨Z801,(R Z1655 u92 92),(R u63 Z2817 63),Z3949⟩⟩,⟨⟨⟨Z184,(R Z4046 u91 91),Z184,Z184⟩,Z1098,Z2030,Z3385⟩,⟨⟨Z467,Z4136,Z467,Z467⟩,(R (R Z1340 u92 92) u122 122),Z2345,Z3653⟩,⟨Z690,Z1539,Z2653,Z3881⟩,⟨Z866,(R u114 Z1755 114),Z2904,Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3991 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z911,Z1867,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4071 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R (R Z2166 u105 105) u122 122),Z3458⟩,⟨Z500,Z1447,Z2377,Z3719⟩,⟨(R u71 Z749 71),Z1565,(R (R Z2748 u113 113) u125 125),Z3913⟩⟩,⟨⟨⟨Z61,(R Z4012 u115 115),Z61,Z61⟩,Z993,(R u101 (R Z1904 u69 69) 101),Z3306⟩,⟨⟨(R u7 Z344 7),(R Z4094 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,Z2236,Z3568⟩,⟨Z571,Z1507,(R Z2458 u64 64),Z3762⟩,⟨Z777,Z1617,Z2793,Z3935⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,Z1051,(R u37 (R u7 Z1973 7) 37),Z3333⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4117 u107 107),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1229,(R u101 Z2304 101),Z3613⟩,⟨Z631,Z1527,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3831⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),Z2859,Z3953⟩⟩,⟨⟨⟨Z188,Z4052,Z188,Z188⟩,Z1112,Z2048,Z3397⟩,⟨⟨Z473,(R Z4143 u107 107),Z473,Z473⟩,Z1358,Z2356,Z3661⟩,⟨Z701,Z1543,(R u124 (R u114 Z2684 114) 124),Z3885⟩,⟨Z881,Z1787,Z2910,(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u37 Z1874 37),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z322 71),Z4077,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R (R Z2191 u41 41) u59 59),Z3510⟩,⟨Z515,(R (R Z1495 u89 89) u125 125),(R u63 Z2385 63),Z3727⟩,⟨Z761,(R u63 Z1571 63),Z2767,Z3919⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4018,(R u65 Z66 65),(R u65 Z66 65)⟩,Z997,(R u37 Z1912 37),Z3310⟩,⟨⟨(R u71 Z366 71),Z4100,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,(R u124 Z2261 124),Z3574⟩,⟨(R Z593 u92 92),Z1511,Z2475,Z3786⟩,⟨Z788,(R Z1629 u64 64),(R u114 Z2798 114),Z3941⟩⟩,⟨⟨⟨Z158,(R Z4037 u91 91),Z158,Z158⟩,Z1060,(R u101 (R u71 Z1999 71) 101),Z3341⟩,⟨⟨Z451,(R Z4123 u115 115),Z451,Z451⟩,(R u58 Z1304 58),Z2330,Z3617⟩,⟨Z652,Z1531,(R (R u114 Z2593 114) u122 122),Z3866⟩,⟨Z811,Z1712,(R Z2881 u64 64),Z3960⟩⟩,⟨⟨⟨Z259,Z4056,Z259,Z259⟩,Z1126,Z2056,Z3433⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,(R Z1366 u59 59),Z2362,Z3668⟩,⟨Z705,Z1547,(R u124 (R u114 Z2688 114) 124),Z3898⟩,⟨Z895,Z1818,(R u58 (R u57 Z2956 57) 58),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R u101 Z1889 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1187,Z2223,Z3519⟩,⟨Z546,(R (R Z1499 u89 89) u125 125),(R u63 Z2401 63),Z3754⟩,⟨Z769,Z1582,(R u114 Z2780 114),(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1020 u92 92),(R u101 Z1934 101),Z3321⟩,⟨⟨(R u71 Z370 71),(R Z4106 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1217,(R u124 Z2265 124),Z3579⟩,⟨(R Z597 u92 92),Z1515,Z2484,Z3792⟩,⟨Z796,Z1642,(R u63 Z2808 63),Z3945⟩⟩,⟨⟨⟨Z164,(R Z4041 u91 91),Z164,Z164⟩,Z1082,Z2023,Z3372⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2341,Z3632⟩,⟨Z675,Z1535,(R (R Z2616 u49 49) u59 59),Z3875⟩,⟨(R u65 Z849 65),Z1749,(R Z2885 u64 64),Z3964⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4061,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),Z2061,Z3439⟩,⟨Z483,Z1397,Z2368,Z3690⟩,⟨(R u7 Z719 7),Z1553,Z2692,Z3902⟩,⟨(R u114 Z903 114),Z1842,(R u124 Z3095 124),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3988,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u114 Z908 114),Z1862,Z3199⟩,⟨⟨(R Z296 u69 69),Z4068,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),Z2158,Z3451⟩,⟨Z493,Z1406,Z2373,Z3715⟩,⟨(R u71 Z742 71),(R u63 Z1562 63),(R u37 Z2716 37),Z3908⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4008,(R u1 Z42 1),(R u1 Z42 1)⟩,Z976,(R u101 Z1898 101),(R u124 Z3303 124)⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1196,Z2230,Z3550⟩,⟨Z568,Z1504,Z2437,Z3759⟩,⟨Z774,Z1606,(R u114 Z2790 114),(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4027,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,(R u101 Z1941 101),Z3328⟩,⟨⟨(R u65 Z415 65),Z4114,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1226,(R u37 Z2278 37),Z3599⟩,⟨Z609,Z1520,(R u114 Z2580 114),Z3828⟩,⟨Z802,(R Z1657 u92 92),(R u63 Z2821 63),Z3950⟩⟩,⟨⟨⟨Z185,(R Z4048 u91 91),Z185,Z185⟩,Z1099,Z2031,Z3386⟩,⟨⟨Z469,Z4138,Z469,Z469⟩,Z1346,Z2347,Z3654⟩,⟨Z691,Z1540,Z2654,Z3882⟩,⟨Z875,(R u114 Z1758 114),Z2906,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,Z1868,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4072,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R (R Z2167 u105 105) u122 122),Z3503⟩,⟨Z503,(R (R Z1469 u25 25) u61 61),Z2379,Z3721⟩,⟨(R u71 Z751 71),(R u63 Z1566 63),Z2753,Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4013,(R u65 Z63 65),(R u65 Z63 65)⟩,Z994,(R u37 Z1906 37),(R u124 Z3307 124)⟩,⟨⟨Z360,Z4095,Z360,Z360⟩,Z1200,Z2238,Z3569⟩,⟨Z572,Z1508,(R Z2460 u64 64),Z3763⟩,⟨Z778,Z1623,Z2794,Z3936⟩⟩,⟨⟨⟨Z155,(R Z4034 u91 91),Z155,Z155⟩,Z1054,(R u37 (R u7 Z1974 7) 37),Z3335⟩,⟨⟨Z440,Z4118,Z440,Z440⟩,Z1231,(R u101 Z2311 101),Z3614⟩,⟨Z635,Z1528,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3832⟩,⟨Z807,(R u37 (R u1 Z1672 1) 37),Z2862,(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z189,Z4053,Z189,Z189⟩,Z1117,Z2051,Z3424⟩,⟨⟨Z476,(R Z4145 u107 107),Z476,Z476⟩,(R (R Z1363 u25 25) u59 59),Z2358,Z3663⟩,⟨Z702,Z1544,(R u114 Z2685 114),Z3886⟩,⟨Z891,Z1788,Z2911,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u37 Z1875 37),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z327 71),Z4079,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1183,(R (R Z2193 u41 41) u59 59),Z3512⟩,⟨Z519,(R (R Z1496 u89 89) u125 125),(R u63 Z2388 63),Z3735⟩,⟨Z764,(R u63 Z1572 63),Z2768,Z3920⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1009,Z1931,(R Z3314 u127 127)⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,Z2262,Z3575⟩,⟨Z594,Z1512,Z2479,Z3787⟩,⟨Z790,(R Z1630 u64 64),Z2799,Z3942⟩⟩,⟨⟨⟨Z159,(R Z4038 u91 91),Z159,Z159⟩,Z1067,(R u101 (R u71 Z2000 71) 101),Z3351⟩,⟨⟨Z452,Z4124,Z452,Z452⟩,Z1305,Z2332,Z3618⟩,⟨Z653,Z1532,Z2601,Z3868⟩,⟨(R u1 Z817 1),Z1723,Z2882,Z3961⟩⟩,⟨⟨⟨Z261,(R Z4057 u107 107),Z261,Z261⟩,Z1127,Z2057,Z3434⟩,⟨⟨Z480,(R Z4158 u115 115),Z480,Z480⟩,(R (R Z1367 u25 25) u59 59),Z2365,Z3670⟩,⟨(R u7 Z713 7),Z1548,(R u114 Z2689 114),Z3899⟩,⟨(R u114 Z897 114),Z1825,(R u124 (R u123 Z3083 123) 124),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4003,(R u65 Z33 65),(R u65 Z33 65)⟩,Z944,(R u101 Z1891 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4085,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1191,Z2224,Z3522⟩,⟨Z554,Z1500,Z2404,Z3755⟩,⟨Z770,(R (R Z1601 u91 91) u127 127),Z2781,(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1021 u92 92),(R u101 Z1936 101),Z3322⟩,⟨⟨Z387,Z4107,Z387,Z387⟩,Z1219,(R u124 Z2266 124),Z3589⟩,⟨(R Z598 u92 92),Z1516,Z2485,Z3816⟩,⟨Z797,Z1647,(R u63 Z2811 63),Z3946⟩⟩,⟨⟨⟨Z179,(R (R Z4042 u91 91) u107 107),Z179,Z179⟩,Z1087,Z2025,Z3373⟩,⟨⟨Z456,(R Z4132 u107 107),Z456,Z456⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2342,Z3635⟩,⟨Z678,Z1536,(R (R Z2618 u49 49) u59 59),Z3877⟩,⟨(R (R Z859 u89 89) u113 113),(R u114 Z1750 114),Z2888,Z3965⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4063,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),Z2117,Z3443⟩,⟨Z485,Z1399,Z2369,Z3696⟩,⟨(R u7 Z720 7),Z1554,(R u124 Z2693 124),Z3903⟩,⟨Z904,Z1843,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3989,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u114 Z909 114),Z1865,Z3200⟩,⟨⟨(R u7 Z304 7),Z4069,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),Z2161,Z3452⟩,⟨Z496,Z1408,Z2374,Z3716⟩,⟨(R u71 Z745 71),(R u63 Z1563 63),(R u101 Z2729 101),Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4009 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z991,(R u101 Z1899 101),Z3304⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1197,Z2232,Z3563⟩,⟨Z569,Z1505,Z2444,Z3760⟩,⟨Z775,Z1607,(R u114 Z2791 114),Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4029 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),Z3330⟩,⟨⟨(R u65 Z418 65),Z4115,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1227,(R u37 Z2291 37),Z3602⟩,⟨(R Z621 u5 5),Z1525,(R u114 Z2583 114),Z3829⟩,⟨Z803,(R Z1658 u92 92),(R u63 Z2824 63),Z3951⟩⟩,⟨⟨⟨Z186,Z4050,Z186,Z186⟩,Z1102,Z2033,Z3388⟩,⟨⟨Z470,(R Z4140 u107 107),Z470,Z470⟩,Z1347,Z2348,Z3656⟩,⟨Z694,Z1541,Z2657,Z3883⟩,⟨Z876,Z1760,Z2907,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3994 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,Z1869,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z4074 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R (R Z2168 u105 105) u122 122),Z3505⟩,⟨Z509,(R (R Z1470 u25 25) u61 61),Z2382,Z3722⟩,⟨Z754,(R u63 Z1568 63),Z2755,Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u37 Z1907 37),(R u124 Z3308 124)⟩,⟨⟨(R u71 Z362 71),Z4096,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,Z2241,Z3570⟩,⟨Z583,Z1509,(R Z2461 u64 64),Z3764⟩,⟨Z785,Z1627,(R u114 Z2796 114),Z3939⟩⟩,⟨⟨⟨Z156,(R Z4035 u91 91),Z156,Z156⟩,Z1056,(R u101 (R u71 Z1988 71) 101),Z3338⟩,⟨⟨Z443,Z4119,Z443,Z443⟩,Z1232,(R (R Z2325 u105 105) u125 125),Z3615⟩,⟨Z644,Z1529,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3854⟩,⟨Z809,(R u101 (R u65 Z1692 65) 101),Z2869,Z3956⟩⟩,⟨⟨⟨Z190,Z4054,Z190,Z190⟩,Z1121,Z2054,Z3427⟩,⟨⟨Z477,(R Z4148 u115 115),Z477,Z477⟩,(R (R Z1364 u25 25) u59 59),Z2359,Z3665⟩,⟨Z703,Z1545,(R u114 Z2686 114),Z3895⟩,⟨Z892,Z1791,(R u58 (R u57 Z2952 57) 58),(R Z3975 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4000 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u37 Z1885 37),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4080,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1184,(R (R Z2194 u41 41) u59 59),Z3514⟩,⟨(R (R Z543 u91 91) u107 107),(R Z1497 u125 125),(R u63 Z2392 63),Z3746⟩,⟨Z765,Z1574,Z2769,Z3921⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1018 u92 92),(R u101 Z1932 101),Z3318⟩,⟨⟨(R u71 Z368 71),Z4104,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1213,(R u124 Z2263 124),Z3577⟩,⟨(R Z595 u92 92),Z1513,Z2482,Z3789⟩,⟨Z794,(R Z1631 u64 64),Z2803,(R Z3943 u91 91)⟩⟩,⟨⟨⟨Z160,(R Z4039 u91 91),Z160,Z160⟩,(R Z1072 u69 69),Z2011,Z3353⟩,⟨⟨Z453,Z4125,Z453,Z453⟩,(R Z1309 u25 25),Z2333,Z3619⟩,⟨Z659,Z1533,Z2613,Z3873⟩,⟨(R u1 Z823 1),Z1727,(R Z2883 u64 64),Z3962⟩⟩,⟨⟨⟨Z264,Z4058,Z264,Z264⟩,Z1128,Z2059,Z3436⟩,⟨⟨Z481,(R Z4160 u115 115),Z481,Z481⟩,Z1395,Z2366,Z3677⟩,⟨(R u7 Z714 7),Z1550,(R u124 Z2690 124),Z3900⟩,⟨(R u114 Z899 114),Z1831,(R u124 (R u123 Z3084 123) 124),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z969 u91 91) u115 115),(R u101 Z1892 101),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4086,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1193,Z2225,Z3524⟩,⟨Z555,Z1501,(R (R Z2434 u107 107) u127 127),Z3756⟩,⟨Z771,(R (R Z1602 u91 91) u127 127),(R u114 Z2784 114),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1022 u92 92),(R u101 Z1937 101),Z3324⟩,⟨⟨(R u1 Z389 1),(R Z4109 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R u124 Z2268 124),Z3591⟩,⟨Z599,Z1517,Z2486,Z3823⟩,⟨Z798,(R Z1653 u92 92),Z2813,Z3947⟩⟩,⟨⟨⟨Z181,(R Z4043 u91 91),Z181,Z181⟩,Z1089,Z2028,Z3382⟩,⟨⟨Z458,Z4133,Z458,Z458⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2343,Z3651⟩,⟨Z684,Z1537,(R Z2619 u59 59),Z3879⟩,⟨Z864,(R u114 Z1752 114),Z2899,Z3966⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,(R u7 Z1148 7),(R u58 Z2136 58),Z3445⟩,⟨Z486,Z1400,Z2370,Z3707⟩,⟨(R u71 Z733 71),Z1555,Z2700,Z3904⟩,⟨(R u114 Z905 114),Z1844,Z3158,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3990,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u114 Z910 114),Z1866,Z3204⟩,⟨⟨(R u7 Z305 7),Z4070,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),(R (R Z2164 u105 105) u122 122),Z3454⟩,⟨Z499,Z1411,Z2375,Z3718⟩,⟨(R u71 Z748 71),Z1564,(R u101 Z2736 101),Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R u101 Z1901 101),Z3305⟩,⟨⟨(R u7 Z341 7),(R Z4093 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1198,Z2234,Z3564⟩,⟨Z570,Z1506,(R Z2456 u64 64),Z3761⟩,⟨Z776,Z1611,(R u114 Z2792 114),Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4030,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),Z3331⟩,⟨⟨(R u65 Z424 65),(R Z4116 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1228,(R (R Z2299 u41 41) u61 61),Z3610⟩,⟨Z628,Z1526,(R u114 Z2586 114),Z3830⟩,⟨Z804,Z1659,(R (R Z2858 u115 115) u127 127),(R Z3952 u107 107)⟩⟩,⟨⟨⟨Z187,Z4051,Z187,Z187⟩,Z1109,Z2034,Z3390⟩,⟨⟨Z472,(R (R Z4142 u107 107) u115 115),Z472,Z472⟩,Z1349,Z2354,Z3658⟩,⟨Z700,Z1542,Z2666,Z3884⟩,⟨Z878,Z1773,Z2908,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,Z1870,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z321 71),Z4075,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),(R Z2169 u122 122),Z3508⟩,⟨Z512,(R (R Z1473 u25 25) u61 61),Z2383,Z3724⟩,⟨Z758,(R u63 Z1569 63),Z2757,Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4017 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,Z996,(R u37 Z1909 37),(R u124 Z3309 124)⟩,⟨⟨(R u71 Z365 71),Z4099,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,(R Z2249 u60 60),Z3572⟩,⟨Z590,Z1510,Z2465,Z3784⟩,⟨Z787,(R Z1628 u64 64),(R u114 Z2797 114),Z3940⟩⟩,⟨⟨⟨Z157,(R Z4036 u91 91),Z157,Z157⟩,Z1058,(R u101 (R u71 Z1997 71) 101),Z3339⟩,⟨⟨Z444,(R Z4122 u115 115),Z444,Z444⟩,Z1288,Z2329,Z3616⟩,⟨(R Z647 u69 69),Z1530,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3861⟩,⟨Z810,(R u101 (R u65 Z1698 65) 101),(R Z2880 u64 64),Z3958⟩⟩,⟨⟨⟨Z247,Z4055,Z247,Z247⟩,Z1124,Z2055,Z3432⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,(R (R Z1365 u25 25) u59 59),Z2361,Z3666⟩,⟨Z704,Z1546,(R u124 (R u114 Z2687 114) 124),Z3896⟩,⟨(R u114 Z894 114),(R (R Z1817 u107 107) u115 115),(R u58 (R u57 Z2953 57) 58),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4083,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1186,(R Z2195 u59 59),Z3515⟩,⟨(R (R Z545 u91 91) u107 107),(R (R Z1498 u89 89) u125 125),(R u63 Z2394 63),Z3752⟩,⟨Z768,Z1581,(R Z2778 u50 50),Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R u101 Z1933 101),Z3319⟩,⟨⟨(R u71 Z369 71),Z4105,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1215,Z2264,Z3578⟩,⟨(R Z596 u92 92),Z1514,Z2483,Z3791⟩,⟨Z795,(R Z1632 u64 64),Z2806,Z3944⟩⟩,⟨⟨⟨Z161,(R Z4040 u91 91),Z161,Z161⟩,Z1076,Z2022,Z3359⟩,⟨⟨Z454,Z4128,Z454,Z454⟩,Z1331,Z2340,Z3620⟩,⟨Z670,Z1534,(R (R Z2615 u49 49) u59 59),Z3874⟩,⟨(R u65 Z843 65),(R Z1735 u50 50),(R Z2884 u64 64),(R Z3963 u91 91)⟩⟩,⟨⟨⟨Z267,(R Z4060 u115 115),Z267,Z267⟩,(R u7 Z1132 7),Z2060,Z3437⟩,⟨⟨Z482,Z4163,Z482,Z482⟩,Z1396,Z2367,Z3689⟩,⟨(R u7 Z716 7),Z1552,(R u124 Z2691 124),Z3901⟩,⟨Z901,Z1839,(R u124 (R u123 Z3086 123) 124),(R Z3982 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u101 Z1895 101),(R u124 Z3301 124)⟩,⟨⟨(R u7 Z335 7),(R Z4087 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1194,Z2227,Z3528⟩,⟨Z557,Z1502,Z2435,Z3757⟩,⟨Z772,(R (R Z1604 u91 91) u127 127),(R u114 Z2786 114),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u101 Z1938 101),Z3325⟩,⟨⟨(R u1 Z392 1),Z4110,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,(R u124 Z2269 124),Z3595⟩,⟨Z602,Z1518,Z2487,Z3826⟩,⟨Z800,(R Z1654 u92 92),(R u63 Z2815 63),Z3948⟩⟩,⟨⟨⟨Z183,(R (R Z4045 u91 91) u115 115),Z183,Z183⟩,Z1092,Z2029,Z3384⟩,⟨⟨Z459,(R Z4135 u115 115),Z459,Z459⟩,(R (R Z1339 u89 89) u122 122),Z2344,Z3652⟩,⟨Z685,Z1538,Z2647,Z3880⟩,⟨Z865,(R u114 Z1754 114),Z2900,Z3967⟩⟩,⟨⟨⟨Z290,Z4066,Z290,Z290⟩,(R u71 Z1161 71),(R Z2139 u41 41),Z3446⟩,⟨Z487,Z1402,Z2371,Z3708⟩,⟨(R u71 Z736 71),(R u63 Z1557 63),(R u37 Z2703 37),(R Z3905 u91 91)⟩,⟨(R u114 Z906 114),Z1855,(R (R Z3182 u61 61) u64 64),Z3986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
