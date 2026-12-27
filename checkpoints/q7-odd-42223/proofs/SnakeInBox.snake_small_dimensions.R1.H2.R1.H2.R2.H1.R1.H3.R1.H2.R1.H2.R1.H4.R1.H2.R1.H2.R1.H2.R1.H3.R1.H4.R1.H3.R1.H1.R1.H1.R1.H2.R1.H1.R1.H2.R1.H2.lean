import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2480438 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040468655) (lf 123709958062288) (lf 139648178307096)) (node (lf 84672462880915) (lf 35738221977629) (lf 16980484331) (lf 139653278580836)) (node (lf 119309428007061) (lf 7896134315035445444742) (lf 140203706269886) (lf 119309428007061)) (node (lf 12148056227) (lf 14497259668) (lf 3260747) (lf 12148056227))) (node (node (lf 11074183301) (lf 3557187619) (lf 129757943210180) (lf 13087703092)) (node (lf 86321931657363) (lf 139100905971869) (lf 16040911023) (lf 86321931657363)) (node (lf 720662262378037388) (lf 8560262138234951729288) (lf 3416479) (lf 720662262378037388)) (node (lf 15503515811) (lf 122060220711062) (lf 3514795) (lf 15503515811))) (node (node (lf 13490069641) (lf 103366241058964) (lf 1071984270166769830) (lf 1597504)) (node (lf 6641530511650192507012) (lf 140200551833775) (lf 679987) (lf 6641530511650192507012)) (node (lf 14966841503) (lf 1062963875027648652) (lf 3408153) (lf 14966841503)) (node (lf 1044931881714614408) (lf 5973286937) (lf 3252619) (lf 1044931881714614408))) (node (node (lf 3288473609) (lf 12416622745) (lf 1908937) (lf 116561655005256)) (node (lf 118209782145171) (lf 125907840344261) (lf 2089179) (lf 118209782145171)) (node (lf 1335331) (lf 14027399313) (lf 3408183) (lf 1335331)) (node (lf 90673421238059478307602444) (lf 68725718556749) (lf 12214255623) (lf 90673421238059478307602444)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 1013431976446263456) (lf 10469507100)) (node (lf 46730922074131) (lf 68723839311901) (lf 15906676909) (lf 46730922074131)) (node (lf 7969822186296669536392) (lf 57729259987013) (lf 1040449) (lf 7969822186296669536392)) (node (lf 15369347237) (lf 1761367) (lf 3391829) (lf 15369347237))) (node (node (lf 73735) (lf 3959840803) (lf 1062977070777794724) (lf 138550545711156)) (node (lf 117108525670547) (lf 1135011022027194524) (lf 16040927409) (lf 117108525670547)) (node (lf 846764701413179532) (lf 1679555) (lf 3547567) (lf 846764701413179532)) (node (lf 8486322024707295297670) (lf 48934106603545) (lf 3506533) (lf 8486322024707295297670))) (node (node (lf 112711552868493) (lf 11437512784544503578662) (lf 57731273498697) (lf 14227767360)) (node (lf 47830433718291) (lf 565315) (lf 974935) (lf 47830433718291)) (node (lf 35736342732825) (lf 909391) (lf 3277083) (lf 35736342732825)) (node (lf 1400875) (lf 123709622509721) (lf 3449251) (lf 1400875))) (node (node (lf 14026940557) (lf 11584825526706189451290) (lf 16040960235) (lf 16912449615)) (node (lf 7896026205551489900678) (lf 125908377247941) (lf 2072701) (lf 7896026205551489900678)) (node (lf 93469629776035) (lf 5704933395) (lf 3359035) (lf 93469629776035)) (node (lf 6936768500368374268044) (lf 105785658228184424664121374) (lf 1597575) (lf 6936768500368374268044)))) (node (node (node (lf 1597603) (lf 11879702701) (lf 6778806307) (lf 98967589650476)) (node (lf 29139004497941) (lf 68723570745373) (lf 139104127590605) (lf 29139004497941)) (node (lf 10404368998033204142098) (lf 99135754527523827993837576) (lf 3162371) (lf 10404368998033204142098)) (node (lf 8412526040113556504708) (lf 103367511432038939215052822) (lf 3359063) (lf 8412526040113556504708))) (node (node (lf 1237127) (lf 1387141674136125460) (lf 56631493189671) (lf 138550679928886)) (node (lf 117108525703317) (lf 34638576148527) (lf 130857723101360) (lf 117108525703317)) (node (lf 10805829787) (lf 1053962173398220994) (lf 3162383) (lf 10805829787)) (node (lf 15637815463) (lf 5973401625) (lf 3244397) (lf 15637815463))) (node (node (lf 918828891648401540) (lf 855785096552431766) (lf 128108608659657) (lf 15435874368)) (node (lf 47832447049751) (lf 1614019) (lf 7986798647) (lf 47832447049751)) (node (lf 88521357631641) (lf 1712209) (lf 3522861) (lf 88521357631641)) (node (lf 102815948431523) (lf 119311307448473) (lf 3187075) (lf 102815948431523))) (node (node (lf 11879587985) (lf 35738222026797) (lf 68726792478765) (lf 117661971955796)) (node (lf 10330573015638421454868) (lf 7822338331541218279556) (lf 1711436585126035516) (lf 10330573015638421454868)) (node (lf 55528894275619) (lf 51132995625029) (lf 3522881) (lf 55528894275619)) (node (lf 8707709976289488437388) (lf 140202833862871) (lf 16912449543) (lf 8707709976289488437388)))) (node (node (node (lf 2483200005) (lf 11879686289) (lf 13134568226422340206660) (lf 139649520484396)) (node (lf 46731190509573) (lf 139100906021037) (lf 13503584176538449985582) (lf 46731190509573)) (node (lf 981886983952629915) (lf 128106595147973) (lf 3252619) (lf 981886983952629915)) (node (lf 10846928735012479320070) (lf 122060287959238) (lf 3539287) (lf 10846928735012479320070))) (node (node (lf 40133852274697) (lf 103915996881045) (lf 131407277777063) (lf 13893058618)) (node (lf 99516339626117) (lf 105015911309487) (lf 974931) (lf 99516339626117)) (node (lf 10671579287) (lf 15906513101) (lf 3293455) (lf 10671579287)) (node (lf 15637717129) (lf 48933972287513) (lf 3482023) (lf 15637717129))) (node (node (lf 1433745) (lf 104465886920854) (lf 15638257865) (lf 16912449603)) (node (lf 100615985504407) (lf 55531042054213) (lf 2072811) (lf 100615985504407)) (node (lf 123705863938201) (lf 15101206733) (lf 3473717) (lf 123705863938201)) (node (lf 59926403964965) (lf 14967070875) (lf 3441021) (lf 59926403964965))) (node (node (lf 1543675923) (lf 33539064504349) (lf 68726792233005) (lf 139652339056726)) (node (lf 88520954929301) (lf 1630279) (lf 17114718431) (lf 88520954929301)) (node (lf 55528894275589) (lf 12544182333624451366932) (lf 3490121) (lf 55528894275589)) (node (lf 4228243495) (lf 9371954918371161129118) (lf 10201071640) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 11745452199) (lf 1013431976446263456) (lf 94568469331996)) (node (lf 1220629) (lf 68723839311925) (lf 15906726061) (lf 138553901154406)) (node (lf 6789122479188201341064) (lf 8486430125394151096454) (lf 1040509) (lf 6789122479188201341064)) (node (lf 15369281699) (lf 118761551593620) (lf 3342667) (lf 15369281699))) (node (node (lf 13221666949) (lf 3557187603) (lf 129757943210148) (lf 109963242962996)) (node (lf 99516071190675) (lf 139100905906333) (lf 17114718383) (lf 99516071190675)) (node (lf 846764701413228692) (lf 8560262142083443769480) (lf 3449251) (lf 846764701413228692)) (node (lf 12282355879) (lf 1777753) (lf 3391845) (lf 12282355879))) (node (node (lf 13490135177) (lf 846777897163456660) (lf 127558852591782) (lf 13422362688)) (node (lf 7822230220957683957892) (lf 140200551833759) (lf 1666396739890462770) (lf 7822230220957683957892)) (node (lf 1318945) (lf 663631) (lf 3424537) (lf 1318945)) (node (lf 1044936279761125512) (lf 123709622509781) (lf 3375481) (lf 1044936279761125512))) (node (node (lf 5435957257) (lf 1531963) (lf 7449976939) (lf 125357748158536)) (node (lf 118209782210711) (lf 125908377215173) (lf 2089147) (lf 118209782210711)) (node (lf 2617548835) (lf 15101206673) (lf 3473719) (lf 2617548835)) (node (lf 103915728511141) (lf 51132995575837) (lf 12483354682) (lf 103915728511141)))) (node (node (node (lf 1335431) (lf 1450033) (lf 123709555343520) (lf 13087506460)) (node (lf 29139004465171) (lf 33538661785629) (lf 16980484301) (lf 29139004465171)) (node (lf 7969822190145161576584) (lf 40136939708425) (lf 1024097) (lf 7969822190145161576584)) (node (lf 12148056197) (lf 103367511432038939215151174) (lf 3424597) (lf 12148056197))) (node (node (lf 188423) (lf 3959840787) (lf 1892455) (lf 139650057355316)) (node (lf 117110136283283) (lf 1564735) (lf 15906513073) (lf 117110136283283)) (node (lf 4228112407) (lf 1794253) (lf 3383707) (lf 4228112407)) (node (lf 11879637157) (lf 53332287348809) (lf 3359079) (lf 11879637157))) (node (node (lf 95118293049477) (lf 11437512784544503578646) (lf 7047274569) (lf 14362001472)) (node (lf 30238650343447) (lf 581699) (lf 974903) (lf 30238650343447)) (node (lf 53328528777241) (lf 1695943) (lf 3178789) (lf 53328528777241)) (node (lf 32438747504683) (lf 119311441666201) (lf 3473785) (lf 32438747504683))) (node (node (lf 10805715081) (lf 855787295844155546) (lf 1941613) (lf 16913129596)) (node (lf 7896026205551422750854) (lf 117111747289221) (lf 8389500989) (lf 7896026205551422750854)) (node (lf 1351717) (lf 6107619411) (lf 3391803) (lf 1351717)) (node (lf 8707709976289488486564) (lf 123710025195735) (lf 13422362631) (lf 8707709976289488486564)))) (node (node (node (lf 873787397950718084) (lf 1450159) (lf 1876069) (lf 102266124582956)) (node (lf 46731190542357) (lf 103916399665309) (lf 139104127393965) (lf 46731190542357)) (node (lf 87421711769747) (lf 99135754527527676485877768) (lf 3187075) (lf 87421711769747)) (node (lf 1368103) (lf 122610110881991) (lf 3408215) (lf 1368103))) (node (node (lf 1368199) (lf 11363464594523139899412) (lf 108203214782563847118798918) (lf 139650191573046)) (node (lf 99516071190661) (lf 34638576148511) (lf 130857454665904) (lf 99516071190661)) (node (lf 10805829783) (lf 1679437) (lf 3211535) (lf 10805829783)) (node (lf 12416589989) (lf 53332287332425) (lf 3285391) (lf 12416589989))) (node (node (lf 918828892453707908) (lf 104465954168998) (lf 15638257893) (lf 16912449600)) (node (lf 84023517438318590189256710) (lf 1630403) (lf 7986667575) (lf 84023517438318590189256710)) (node (lf 123705863954589) (lf 12396644407632502292496) (lf 3375413) (lf 123705863954589)) (node (lf 1053944579064430763) (lf 123709622395033) (lf 3219847) (lf 1053944579064430763))) (node (node (lf 14027071633) (lf 35738222026781) (lf 68726792429645) (lf 138552693194836)) (node (lf 10330573011789929414664) (lf 8412634141899923931268) (lf 16980484285) (lf 10330573011789929414664)) (node (lf 29140078338053) (lf 46734814781461) (lf 3547567) (lf 29140078338053)) (node (lf 3288719399) (lf 123710025162911) (lf 16912539772) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 1450129) (lf 13134568226422340206628) (lf 100067638165556)) (node (lf 46732801187861) (lf 139100906021021) (lf 16040943847) (lf 46732801187861)) (node (lf 981886983952621714) (lf 128107668906183) (lf 3285391) (lf 981886983952621714)) (node (lf 10847144907794593103878) (lf 999917878962077846) (lf 3211615) (lf 10847144907794593103878))) (node (node (lf 9739988966106397196292) (lf 103366442524836) (lf 131407143297191) (lf 138550948364346)) (node (lf 117108525670533) (lf 105015911309471) (lf 974899) (lf 117108525670533)) (node (lf 12819095707) (lf 15906480325) (lf 3178773) (lf 12819095707)) (node (lf 15637881009) (lf 5973385241) (lf 3359091) (lf 15637881009))) (node (node (lf 1433759) (lf 12416639157) (lf 15638241481) (lf 16913031292)) (node (lf 118208171548823) (lf 55530236715013) (lf 2072795) (lf 118208171548823)) (node (lf 123705863938193) (lf 123709085556881) (lf 3506485) (lf 123705863938193)) (node (lf 59926672416805) (lf 68725718605909) (lf 3383707) (lf 59926672416805))) (node (node (lf 1812111379) (lf 68723570860085) (lf 13429720636300764741676) (lf 138553498501216)) (node (lf 84122774184073) (lf 56630687899719) (lf 17114718399) (lf 84122774184073)) (node (lf 10773132750418740527108) (lf 12544200349672429617172) (lf 3162443) (lf 10773132750418740527108)) (node (lf 7449468967) (lf 9371950412022486253726) (lf 109961363914776) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 123709958062240) (lf 98966515908636)) (node (lf 15944596496403) (lf 35738221912093) (lf 16980484325) (lf 139653412798566)) (node (lf 7969714099905612644488) (lf 8486466157489704943750) (lf 8523849825) (lf 7969714099905612644488)) (node (lf 12148121765) (lf 14295793812) (lf 3178833) (lf 12148121765))) (node (node (lf 13221798021) (lf 3959873587) (lf 127558718357668) (lf 116560312827956)) (node (lf 117108257235091) (lf 851282596235411612) (lf 9372022478413690945710) (lf 117108257235091)) (node (lf 846764701413228684) (lf 8560262142083443753096) (lf 3482023) (lf 846764701413228684)) (node (lf 15503581351) (lf 48934106603593) (lf 3424613) (lf 15503581351))) (node (node (lf 1155085) (lf 1499191) (lf 1908841) (lf 647232)) (node (lf 1237015) (lf 4362592289) (lf 1040503) (lf 1237015)) (node (lf 18144022470681) (lf 647239) (lf 3490073) (lf 18144022470681)) (node (lf 1044936280432230536) (lf 119311441764505) (lf 3408249) (lf 1044936280432230536))) (node (node (lf 5436088337) (lf 11584834534455804051498) (lf 7449960547) (lf 138551887888456)) (node (lf 6715326495144419672198) (lf 117111478853765) (lf 1925307) (lf 6715326495144419672198)) (node (lf 11208532131) (lf 5839167571) (lf 3506487) (lf 11208532131)) (node (lf 103915728511117) (lf 68725718556701) (lf 524295) (lf 103915728511117)))) (node (node (node (lf 1335443) (lf 35737416622125) (lf 6913040483) (lf 138548935098396)) (node (lf 46731190509587) (lf 68723570810925) (lf 16980484269) (lf 46731190509587)) (node (lf 7969822190145161560200) (lf 99135754527527676485877828) (lf 1024065) (lf 7969822190145161560200)) (node (lf 15369412773) (lf 103367511432038939215151126) (lf 3473749) (lf 15369412773))) (node (node (lf 319495) (lf 1482805) (lf 57731273482311) (lf 12214337590)) (node (lf 86321931657349) (lf 35738356244535) (lf 130857723298000) (lf 86321931657349)) (node (lf 6375596055) (lf 1925325) (lf 3178761) (lf 6375596055)) (node (lf 12416589991) (lf 5973401673) (lf 3457383) (lf 12416589991))) (node (node (lf 112711552966797) (lf 11437512780695877238806) (lf 7047258185) (lf 15033172032)) (node (lf 47830836387863) (lf 680003) (lf 8523800631) (lf 47830836387863)) (node (lf 53330676293661) (lf 1827023) (lf 3211559) (lf 53330676293661)) (node (lf 58827831877675) (lf 123709622493385) (lf 3506553) (lf 58827831877675))) (node (node (lf 11879456905) (lf 1548349) (lf 68726792478821) (lf 17046683727)) (node (lf 1253401) (lf 125908377182341) (lf 8389369917) (lf 1253401)) (node (lf 29140078338083) (lf 5839151123) (lf 3277119) (lf 29140078338083)) (node (lf 8707655931444491223180) (lf 140202833862875) (lf 13422878792) (lf 8707655931444491223180)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 57731139264581) (lf 11543248940)) (node (lf 46730922074117) (lf 139100906021045) (lf 9298226494919463764140) (lf 46730922074117)) (node (lf 102815008792731) (lf 99135754527527676485861384) (lf 3195139) (lf 102815008792731)) (node (lf 56628540137507) (lf 122610110881943) (lf 3473751) (lf 56628540137507))) (node (node (lf 1630343) (lf 1387141674136010772) (lf 108203214782563847118798886) (lf 12482773050)) (node (lf 117108257235077) (lf 69823216705591) (lf 129757943038128) (lf 117108257235077)) (node (lf 12819112095) (lf 7315529805) (lf 3244303) (lf 12819112095)) (node (lf 15637815461) (lf 6510288981) (lf 3309935) (lf 15637815461))) (node (node (lf 9961593105864873607174) (lf 104465954168982) (lf 15638257865) (lf 17046683712)) (node (lf 100615582834835) (lf 1613893) (lf 206716105719896) (lf 100615582834835)) (node (lf 123705863954585) (lf 123709085556937) (lf 3391797) (lf 123705863954585)) (node (lf 1053944579064422562) (lf 977398781112287384) (lf 3391869) (lf 1053944579064422562))) (node (node (lf 7674638256168252833928) (lf 68723839311931) (lf 68726792429613) (lf 139652204838996)) (node (lf 10330573015638421454856) (lf 8412670170696942895236) (lf 16980476092) (lf 10330573015638421454856)) (node (lf 55528894341157) (lf 12544200349672429731908) (lf 3342663) (lf 55528894341157)) (node (lf 7449485359) (lf 140202833862815) (lf 17046683655) (lf 7449485359)))) (node (node (node (lf 10000375941) (lf 3691421747) (lf 13134550210374361710628) (lf 102266661453876)) (node (lf 46732801122309) (lf 103915996946589) (lf 17114718443) (lf 46732801122309)) (node (lf 1286173) (lf 8560262142083443769540) (lf 3326211) (lf 1286173)) (node (lf 11745419427) (lf 122060287959190) (lf 3244383) (lf 11745419427))) (node (node (lf 10268778629) (lf 103366442524820) (lf 130857454854342) (lf 139650460008506)) (node (lf 117110136348821) (lf 140200551866551) (lf 811091) (lf 117110136348821)) (node (lf 14966579355) (lf 13758931085) (lf 3211543) (lf 14966579355)) (node (lf 828759099600830600) (lf 6510288969) (lf 3391859) (lf 828759099600830600))) (node (node (lf 927837191354318982) (lf 101717107974297) (lf 1908965) (lf 17046683715)) (node (lf 118209782161559) (lf 55531042021381) (lf 2072763) (lf 118209782161559)) (node (lf 123705863905425) (lf 14027432081) (lf 3522869) (lf 123705863905425)) (node (lf 90671650296583557193433100) (lf 51133398294557) (lf 10470088732) (lf 90671650296583557193433100))) (node (node (lf 10134659219) (lf 33539064438813) (lf 13429788191944845393964) (lf 139653010145376)) (node (lf 119307280507029) (lf 98531217821735768159698950) (lf 17114587327) (lf 119307280507029)) (node (lf 10773348923200854310916) (lf 119311307415701) (lf 3195211) (lf 10773348923200854310916)) (node (lf 11879702699) (lf 1843297) (lf 117657945423896) (lf 11879702699))))) (node (node (node (node (lf 1597573) (lf 16040452263) (lf 123709957996704) (lf 102265050841116)) (node (lf 29138736029715) (lf 68723839311917) (lf 15906676941) (lf 139654889193596)) (node (lf 7969822190145161576596) (lf 1646665) (lf 1040481) (lf 7969822190145161576596)) (node (lf 11611185285) (lf 118761551593620) (lf 3375445) (lf 11611185285))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 129757741613220) (lf 125356405981236)) (node (lf 99516339626131) (lf 1135011022429847708) (lf 16040960177) (lf 99516339626131)) (node (lf 846763051944411276) (lf 12175328519692063703106) (lf 3514795) (lf 846763051944411276)) (node (lf 15503646887) (lf 5973401685) (lf 3457381) (lf 15503646887))) (node (node (lf 95118293082253) (lf 11437260579116744491030) (lf 7047274597) (lf 1695808)) (node (lf 30238247673875) (lf 11806208975238779502624) (lf 974951) (lf 30238247673875)) (node (lf 18143888220177) (lf 778319) (lf 3522841) (lf 18143888220177)) (node (lf 1044936280432214152) (lf 123709622509769) (lf 3424633) (lf 1044936280432214152))) (node (node (lf 10805715085) (lf 11584834534455804051482) (lf 7449960491) (lf 139651399532616)) (node (lf 7895918115861830975622) (lf 125907571875973) (lf 1794235) (lf 7895918115861830975622)) (node (lf 11476983971) (lf 6107603027) (lf 3522871) (lf 11476983971)) (node (lf 130304812884133) (lf 1826911) (lf 1105984) (lf 130304812884133)))) (node (node (node (lf 1597587) (lf 11879702701) (lf 7181475939) (lf 139648446742556)) (node (lf 46732801122323) (lf 68723570810909) (lf 15906480301) (lf 46732801122323)) (node (lf 1269787) (lf 99135164195684672269221896) (lf 794689) (lf 1269787)) (node (lf 15369281669) (lf 103367511405016791359471638) (lf 3490133) (lf 15369281669))) (node (node (lf 581639) (lf 1387141674136125476) (lf 57731273252903) (lf 117659958689846)) (node (lf 99516339658901) (lf 35738356211743) (lf 130857723297968) (lf 99516339658901)) (node (lf 6375858207) (lf 1925339) (lf 3211529) (lf 6375858207)) (node (lf 11879637129) (lf 48934106505241) (lf 3178861) (lf 11879637129))) (node (node (lf 774704907479523460) (lf 11437512784544503480342) (lf 15638257893) (lf 15301640256)) (node (lf 47832447000599) (lf 811075) (lf 7986798679) (lf 47832447000599)) (node (lf 53330676293657) (lf 1958095) (lf 3457325) (lf 53330676293657)) (node (lf 102816082665643) (lf 123709622493337) (lf 3539321) (lf 102816082665643))) (node (node (lf 14026940553) (lf 35738222026805) (lf 59930565189677) (lf 17047347326)) (node (lf 18143619751945) (lf 8412670172896167502018) (lf 68726792364093) (lf 18143619751945)) (node (lf 55528357404707) (lf 1744981) (lf 3440961) (lf 55528357404707)) (node (lf 8707709974640019669132) (lf 123710025195679) (lf 1695879) (lf 8707709974640019669132)))) (node (node (node (lf 1409359877) (lf 1450157) (lf 59930430971973) (lf 138550008840236)) (node (lf 46732801155093) (lf 103916399599773) (lf 1957999) (lf 46732801155093)) (node (lf 102814874558611) (lf 114912455614661) (lf 3227907) (lf 102814874558611)) (node (lf 56628540203047) (lf 119311441649815) (lf 3490135) (lf 56628540203047))) (node (node (lf 1122313) (lf 103916265447573) (lf 108203214755541699262988326) (lf 13087752250)) (node (lf 117110136316053) (lf 96114251527134608856825886) (lf 974947) (lf 117110136316053)) (node (lf 14966595743) (lf 14027432133) (lf 3260687) (lf 14966595743)) (node (lf 15637880997) (lf 5973385289) (lf 3342703) (lf 15637880997))) (node (node (lf 1302673) (lf 101167352037526) (lf 1908967) (lf 13423370312)) (node (lf 118207768879251) (lf 55530505183301) (lf 2089213) (lf 118207768879251)) (node (lf 88521223381137) (lf 14027432137) (lf 3424565) (lf 88521223381137)) (node (lf 1417261) (lf 1794139) (lf 3416479) (lf 1417261))) (node (node (lf 1204243) (lf 33539064504365) (lf 59930162339885) (lf 138552827412566)) (node (lf 10330573015638421438472) (lf 8412670172895966150788) (lf 2089087) (lf 10330573015638421438472)) (node (lf 55528357404677) (lf 12544200349672429731860) (lf 3457353) (lf 55528357404677)) (node (lf 3154468903) (lf 140202699612375) (lf 17046757502) (lf 3154468903)))) (node (node (node (lf 13221601413) (lf 3959857203) (lf 13134568226422339960868) (lf 12080119860)) (node (lf 83418980732527781374738436) (lf 139100905971885) (lf 17114718439) (lf 83418980732527781374738436)) (node (lf 103914654638229) (lf 8560226109437932765320) (lf 3350935) (lf 103914654638229)) (node (lf 12282290339) (lf 118761685827734) (lf 3318163) (lf 12282290339))) (node (node (lf 10268844169) (lf 101167217803412) (lf 130857454854310) (lf 548928)) (node (lf 117110136283269) (lf 140200551866527) (lf 811059) (lf 117110136283269)) (node (lf 12819095703) (lf 15906480269) (lf 3375385) (lf 12819095703)) (node (lf 1044936280432230564) (lf 6510288921) (lf 3539315) (lf 1044936280432230564))) (node (node (lf 1187857) (lf 12416639129) (lf 15638241481) (lf 17047249022)) (node (lf 100615985488019) (lf 117111747322053) (lf 2089195) (lf 100615985488019)) (node (lf 725166411895472272) (lf 15101206729) (lf 3359031) (lf 725166411895472272)) (node (lf 90673421238059478307651620) (lf 53332555767837) (lf 12080701492) (lf 90673421238059478307651620))) (node (node (lf 10403111059) (lf 35738221977645) (lf 15906726117) (lf 138553766936676)) (node (lf 101715631349911) (lf 127008023060679) (lf 140203773386943) (lf 101715631349911)) (node (lf 11611185315) (lf 14497259716) (lf 3244363) (lf 11611185315)) (node (lf 12819243183) (lf 123710025179297) (lf 138548666662936) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c05981810025 0xdfa344c23b047a 0x69c0e2468b85c6 0x62c009468d88ae) (w 0x13fc258468f8302 0x56c0a9805c8d23 0x1a5610b84ae8d27 0x171434bc5d70aa9)) (q (w 0x1a6e2eb85c48d33 0x1a76332850d0c85 0x1476000851f0a39 0x147e1b1821b0965) (w 0x13522abc5230aad 0x1a86290869f8b8a 0xc9c28b85c10afd 0x175c2c445c18002))) (q (q (w 0x1a96062824a8d47 0x8c22b8c5290ae1 0x16e42d346a7843a 0x145a355c5590d53) (w 0x15ba356c0010a32 0x176c2af46af8b92 0x16ae2ed85aa8d63 0x101a359c6b10b85)) (q (w 0x63411f46b586c6 0x17562eb85d48d6f 0x163a35cc21f0461 0x14a42e746bb8a4e) (w 0x6a235ec55d09aa 0x5d411741a982ce 0x1b062dd84c28d7f 0xe02361c15d00b9)))) (q (q (q (w 0x1aec2ad46c5814a 0x15542eb85408d8f 0x1b2e294855c8d93 0x10fa366c5ab0b85) (w 0x14a42b346cf88a6 0x95c09f80e68acf 0x176c29f40e784a6 0x92c07886d18abe)) (q (w 0x1b561da837a8da7 0x178e31b85e30025 0x102a2d2c5c90b49 0x111c20e463786be) (w 0xd9426146d7881a 0x1b6e130861e8db3 0xde436ec6a30b89 0x1b561ef86d48dbf))) (q (q (w 0x1352370c2170c29 0x28c11e46e38dba 0x1b9e1af84b48dcb 0xe9c374c36506f1) (w 0x1bb60c0823a8dd7 0x1b52344c2610d11 0x168a377c3b50dc6 0x1a6c2d146f18bae)) (q (w 0x153e2dc854e8d37 0x7fc379c13500b9 0x169c2dc858c8deb 0x132c10e82488def) (w 0x1bee355841c8df3 0x4c16882d30641 0x1bfe0cf82568dfb 0x193a380c2e30849))))) (q (q (q (q (w 0xe7a381c6510dae 0xab4163470585fe 0x123410b86e68e0f 0x1c2614f823a8dcf) (w 0x71a385c2c304a9 0x57a386c185042e 0x1c3e200840b026e 0x1c4610b848d0969)) (q (w 0x71a389c4850845 0x185a38ac2170312 0x17238bc27f0506 0x5940e347198346) (w 0x9bc309471b838a 0x136c198471d84fe 0x102a390c4d90e3f 0x29c347472386aa))) (q (q (w 0x952392c23d0476 0x83c02e4727857a 0x1cae284860e8e53 0x1a1a396c2bb04a9) (w 0xe02397c4dd09c6 0xad432a47318162 0x1cd6138863a8e67 0xc9a392c2a10e49)) (q (w 0xad4125457d8afa 0x17242c54737899a 0x12ca2e4c5d90b17 0x8ba39cc4a30426) (w 0x13041bc46ab8d56 0xee604b83b90462 0x18e18880630619 0x106239dc3650719)))) (q (q (q (w 0x1c7a231c46308ca 0x13d4232c4810916 0x1cf6206841a8e3f 0x1cfe10f826f045d) (w 0xdc626183710831 0x144e289857b064d 0x1d06038820100b9 0x182428684d70c19)) (q (w 0x1d1616f837e8e87 0x18223a3c4610969 0x1d0e3a1860f0a12 0xe0a3a4c2d50dd5) (w 0x69c221474b816a 0x84c02e474d85fe 0x1d460ae84b50e9f 0x10f23a9c3eb0731))) (q (q (w 0xba419847558936 0x1d5e1bf84d909b6 0x14ea3acc2e906fd 0x404f85110ba2) (w 0x4dc038805c813f 0x14dc2d9856c8a77 0x15b6146822e8a6f 0x8ba2c8c5db0b21)) (q (w 0xef426a45b38d32 0x124427a43bd8996 0x1d7606e82568eb7 0x102a361c1550d85) (w 0x143c33e86c30792 0x1723afc66f0bee 0x70c0df81ff00da 0x1abc2a147618d1e)))))) (q (q (q (q (q (w 0x31415580f1058e 0x1512357c25704a6 0x4e408d47638b42 0x80c0b381d48ecb) (w 0x75602681f082cf 0x7c6193851b0b01 0x1a1431980dd0e09 0x1c8228dc4c70996)) (q (w 0x135c32f866f0e8a 0x186424984f48b03 0x1a023a2c26d04ee 0x105422282d50842) (w 0x163c26184d50dd6 0x148429385bb0b8a 0x154c2aa855b0a56 0xd941d384c90462))) (q (q (w 0x1bae1e98722882b 0x1c843a2821f0829 0x137431e865f0cde 0x19bc390848b09ae) (w 0x119220ac4d70cbe 0x135c232c65f0cde 0x1da622e84228ecf 0x8bc0b581750d02)) (q (w 0x564287867c8ed7 0x108c0d584428edb 0x113422586810d0a 0xd643338301096a) (w 0x1114287867d0dd6 0x155429085c509aa 0x19bc2fb865f0ed6 0x13d415186190eda)))) (q (q (q (w 0x183c30086550ece 0x1d1420a809b012e 0x87c32f866f0e42 0xe2426e84d70c7a) (w 0x9a220ac3a70992 0x49c0f7810f0392 0xb84210410f809a 0x37412f825483df)) (q (w 0x122c23087508edb 0x17dc1aa86eb02aa 0x112c26a476f8cde 0x1dce26383b70ee3) (w 0xb541ab84610649 0x10c3b7867d0daa 0x197c33787210796 0x199c2ad85270b1e))) (q (q (w 0x155429085c50ee6 0x9e404d821f0462 0x19e426e863d0c1e 0x1dd626b862b082a) (w 0x111c340848b03dd 0x18041dd84d5088a 0x131c3b986670eea 0x171432f866f0e42)) (q (w 0x87c11885550a42 0x18f430782790136 0x7be26b862b09ba 0xf1c391853b0801) (w 0x17dc16a86d50cfa 0x52c07b46d58cde 0xc7c1e380370cfa 0xd5c25a86d5063a))))) (q (q (q (q (w 0x110c21e82070916 0x135c32f866f0e42 0x150422c83bb05fe 0x149c2c785550a42) (w 0x105433c82310ab6 0x18f413c809b043e 0x19520a5c4dd09ae 0x374319824b055a)) (q (w 0xf2c382851b018a 0x14ac2af814b0c02 0x105433c82310aa6 0x18f413c809b043e) (w 0xa920a5c4dd09ae 0x12443ad84230312 0x1374222844d0d02 0x135c32f866f0e42))) (q (q (w 0x12442298420863b 0xde416a82d90d02 0xedc18e84d50972 0x7bc342814b0cce) (w 0x148429385c50b1e 0x26c11885550ab6 0x19bc390860f04f2 0x137431e821f0cbe)) (q (w 0x10620a5c4d70c56 0x186416c81750d56 0x124424987450d02 0x197c337872108d6) (w 0x137426b863d043e 0x12b4250875e83df 0x163c1bc80970c02 0xcdc39f855b0a4e)))) (q (q (q (w 0x108c210816b05aa 0x19bc39084dd0c7a 0x135c20a86790cbe 0x146e37d873e863b) (w 0x157e30c82a309e9 0x1a0416c851b02ea 0x18f40f7831d0a37 0xc761db84d709ba)) (q (w 0x163c300809706f1 0x156c12b852704be 0xb54009873f01c2 0x69c0c1818f02d6) (w 0x1a0424884230842 0x18f42fb831d089a 0x197c337872109ba 0xedc26b84150cf2))) (q (q (w 0x7bc229851a863b 0x18cc32a831d088a 0x18f425b84b90996 0xc7626b866709ba) (w 0x108a087c2a3021d 0x18640ba868108a6 0x5ac0418767021e 0x15a42aa873f0462)) (q (w 0x170c2e2852b0a42 0x197c337821f0e42 0x137426b863d04de 0x1741f984068a37) (w 0x12d4250821b0d26 0x19f42458359095a 0x146c26a850f088a 0x197c33787210bee))))))) (q (q (q (q (q (q (w 0x19e418e865509ae 0xedc0a5862b082a 0x1a0218ec4d70cce 0x1c8424881ef081a) (w 0x7be26b865f0cde 0x20c087876b0c31 0x9bc39f823102d6 0x15a42aa81ef0caa)) (q (w 0x170c2e2852b0a42 0xc7434287730896 0x18f410f87210cce 0x19bc0a5862b09ba) (w 0x108a0f7c4d70cbe 0x5d4340831d88be 0x18f439f855f02d6 0x18ca2afc4dd09ae))) (q (q (w 0x131c26586850e9a 0x12d40a987408b1f 0xd5c1e38723095a 0x19bc2fb850f0cfa) (w 0x135426386848d57 0x1714355844508b2 0x1c842af85550a42 0x52c31584150cf2)) (q (w 0x7bc26b865f0cde 0x197c33787210916 0x564205441589ae 0xeec33e860106aa) (w 0x1c8420a83a3076a 0x135c32f866f0296 0x52e26b865503de 0xdea0f7c0dd04a9)))) (q (q (q (w 0xde21d9c3b305b2 0xeca20ac41d097a 0x1d921d9c09b07be 0x43c30743df80fe) (w 0x3741cf410f8c32 0x161c2ed85ba8abf 0xd9426783790db2 0x103420c46ab881a)) (q (w 0x16242d184148dab 0xdc423584f48db3 0x12e4260837b0e0b 0x20c2c48379097a) (w 0x1c8e2d184450b7a 0x5bc39fc46f0b81 0x1c8c14f861902ee 0x13041b3836906e2))) (q (q (w 0xde41bd84b9097a 0x16242d185bd0db2 0xccc32e85f50cda 0x135c32f866f0e42) (w 0x1c8e04184450296 0x131c3a0c4570d09 0x171422284d709aa 0x1352391c7230a42)) (q (w 0x9023a6c6330996 0x1c8c0a5823d036e 0x1c1c0ed84188eb7 0x1a140a4840d0dae) (w 0x98422b86330c02 0x9b40edc44504b6 0x1864150860f0caa 0x148c2b785a3053e))))) (q (q (q (q (w 0x15fc193475f8b8e 0x145c1ee85190aff 0x103c208800106ea 0x107404c808d097a) (w 0x145e2d185890db2 0x1d3228cc4cb0c65 0x5ac11f875f04b6 0x19742fa866d0a2e)) (q (w 0x1c8419984dd0c7a 0x183c222865f0cde 0x1d3626b814b0542 0x14842e287730e81) (w 0xedc391875b0e9a 0xdc2391c2d909ae 0x13041b383690e7e 0x5dc0b784b9097a))) (q (q (w 0x168c28b837906f6 0x14ac29085bb0b12 0x1d821b8c5c30b8a 0x95c12980e101c6) (w 0x1a143198679034e 0x13543b984cb0992 0x183c041861906e2 0x19b4392823f0e12)) (q (w 0xccc2fb865d0bea 0x135c32f866f0e42 0xedc39182d90296 0xdec25e87048e47) (w 0x52c041823706f2 0xdc2382c5a30b12 0xa7c30786190126 0x16ec38282410542)))) (q (q (q (w 0x170c2e2852b0a42 0x180411284cb09aa 0x1c8c12d82610c66 0x18f432e85f50cda) (w 0x19bc390833309ba 0xb640a584d70cbe 0x38412b4371876e 0x19e40d3825b0a57)) (q (w 0x132c26486850c66 0x16ee1db84d50ee6 0x183c23582a109e9 0x14842d18517083e) (w 0x5ac34785bb0b8a 0x19742fa866d06e2 0x19bc39083330bee 0xb640a584d70cbe))) (q (q (w 0x1bdc1bc4333876e 0x135425b84b9083a 0xdc636c85210b8a 0x1da2199c44d0665) (w 0x1a04248814b031a 0x197c33787210666 0x1b741bb433389ae 0x145e264836509aa)) (q (w 0x19bc39083570e21 0xccc33384610cbe 0x1bac30045bb89ae 0x19e22fac1430292) (w 0x94a2c7c4c90b1e 0x18cc32ec25b034e 0xb1c38382ab0cdb 0x1294287867d0bea)))))) (q (q (q (q (q (w 0x12b425a82010416 0x52c26c82a10c1e 0x19bc39083570916 0x16ec30c82710cbe) (w 0x15bc32a84dd0c7a 0x163c26a85c70a46 0x135c199866708c2 0xaac156866c8b1f)) (q (w 0x122c2c784f48cdb 0x135c32f866f0e42 0x1b6628786548b1f 0x69c35746dd89ae) (w 0x19e4067863304b6 0x1c3c04983c701e2 0x148c2a1876f0c02 0x183c2fa82c70ade))) (q (q (w 0x12d4150820b0436 0x19b436e867d09ea 0xd5c2dd861904e2 0x111422386850916) (w 0x1c8426e863d0b1e 0x199c0a5865f0cde 0xd5e26b86550666 0x13522a1c1fd03a5)) (q (w 0xab4124858f8d66 0x18cc2688447044a 0x64c0d0819f0d0a 0x12440c6831c8b77) (w 0x8e406b8080863b 0x70a2fac6890d1e 0xe7c0ce83410632 0x2cc07c8013009e)))) (q (q (q (w 0x4642fa823f0146 0x1bac0aa86c302ba 0x98415084f3053e 0x19e41aa80430d12) (w 0xeec1d3867d0c02 0x136c1ab83a3076a 0xc7434085f709ba 0x1c840a583330cce)) (q (w 0x52e26b865f0cde 0xdfa09ec13d0235 0xf3c0cec40b066e 0xdfc08083848633) (w 0xc760a786548203 0x1134340848b0841 0x197c3378721088a 0x1ae4315433389ae))) (q (q (w 0xd56041826d046e 0x2f430781490ca9 0x13ce35e823086af 0xd5c315821f0e8a) (w 0x199c33c84c90666 0xc7433e83cd0786 0x4041d180830c02 0x137431e837f070a)) (q (w 0x197c0a586750e42 0x18ca080c4d70cde 0x171430083bd04be 0x155433e8521063a) (w 0x50c1be83550816 0x113419d84f5066e 0xba434082df0cce 0x168c0ba86d686ab))))) (q (q (q (q (w 0xa8c29086850c32 0xef430785c50a36 0x1954319867d029a 0xb540a1825f0632) (w 0x199c226833b09ea 0x404174868105be 0x197c0a586750e42 0x43a0a6c4d70cde)) (q (w 0x8bc048816b02ea 0x87c2aa856b0462 0x19540a7867c821f 0x135426486790786) (w 0x180408785210b8a 0xd541c083a3029a 0x13d413684dd0c7a 0xb7c333844d0676))) (q (q (w 0x19d408082e90d02 0x197c33787210296 0x524300414d89ae 0xa8413086550c1e) (w 0xcec27a814d0c56 0x197c33787210202 0xba4340410189ae 0x19bc390844d0666)) (q (w 0x135c0a586750cbe 0xe1416a8310829b 0xbec118808301de 0x149434285550aee) (w 0x17142e5851b0a42 0x18f410f874509aa 0xf0c33c84c90746 0x53432a81490c1e)))) (q (q (q (w 0x19f40ce83cd0cce 0x1c840a184dd063a 0x52c33a865f0cde 0x2f411e40ef89ae) (w 0x183c077862b0542 0x52c33a86550292 0x19f2077c10109ae 0x3bc30083190db2)) (q (w 0x1c840a586750286 0x3be26b865f0cde 0x5d4080c5b309a9 0x19d41e88580829f) (w 0xe7a18ec4d70296 0x1d441fd84570606 0x10041c080f902aa 0x19f41ac83cf0632))) (q (q (w 0x1c842fb84db0a1e 0x19bc32f814b0cea 0x135c232831d09ae 0xc7620684328633) (w 0xc6626b83190ca9 0x151a199c53300a9 0x16ec12b43558a52 0x4c06280cf0c66)) (q (w 0x2ac05f823701e2 0x8de2fb865f0106 0x115c22181ab0969 0xd5e0b586d70d0a) (w 0x12d4319820b0e0d 0xd5c11f81db04b6 0x151411b838505aa 0x148c29385a30ade)))))))) (q (q (q (q (q (q (q (w 0x17142e385cd0a42 0xc040a684c909aa 0xf341e186670cf2 0x137431e85f70746) (w 0xa84307835901de 0x180432a829f0c32 0x1c8424584f50632 0x1b7433e865f0cde)) (q (w 0x3be26b814b0cea 0x12c40b484390949 0x1c400981d3096a 0xbac055823900b2) (w 0xdfc1c0819d0e1e 0x13d4150829f01de 0x17dc26e848b06b2 0x197c0a586750e42))) (q (q (w 0x19f418c866f09b2 0x183a077c4d70dba 0x18641c2827d017a 0x9b427a84930676) (w 0x1c8426e863d01de 0x19bc32f814b0cea 0x132427940ef89ae 0xf0c3338679029a)) (q (w 0x52c33a83a3079a 0x1d1410f86dd0cfa 0x18f432f866f0e42 0x135c077862b09ba) (w 0x186422b871083b7 0x135425b841d02ea 0x148429285c50b4e 0x53411885550ab2)))) (q (q (q (w 0x1d1410f86010782 0x199c31584dd0c7a 0xfec1cf830305aa 0x136c19b8401026e) (w 0xdfc17580c100fa 0x19f40ce811f01de 0x1d9c27a87210dba 0x1604337865f0632)) (q (w 0x52c33a808303b6 0x43a0cec4d70bee 0x19e40a684c90d42 0xe8c1e683c30cce) (w 0x1d143b3819d0702 0x137431e80ef0c56 0x197c0a586750e42 0x19f418c86010cde))) (q (q (w 0x402077c4d70dba 0x19e431584c9043e 0x11140b5826d0472 0x13d41c283a30786) (w 0xba43ab8421084e 0x19f407786810922 0x1c8426e863d0dba 0x19bc32f814b0cea)) (q (w 0x125c25840ef89ae 0xbec21b410f8866 0x33c269824a829b 0x39e0cf80e6833b) (w 0x76e27885c906ed 0x1b5211bc4c106ed 0x9ec35c423985b2 0x95410286f284fb))))) (q (q (q (q (w 0x9e4118431984ae 0x87412643578122 0x87c1378230877b 0x10e623484b2884f) (w 0x1952232c583064d 0x1b1c1bb44698506 0x127c21e44918462 0x174428880008927)) (q (w 0x11c0ab812889e7 0x5fc0e881e8808f 0x18d427186548a23 0x148622d84208a37) (w 0x1932291c365071d 0x16442e145258a16 0x14a606e810a8a4f 0x14ce16082c300b9))) (q (q (w 0x95412980d90e31 0x151e28186548a8b 0x10722aac0d70739 0x1a921b9c4bd06e6) (w 0xf1c1ce456f8556 0x127c259458187e2 0xb4417b458388aa 0x168e24784b085ef)) (q (w 0x169e26484cb0c5d 0x15228cc4c50a31 0x10a215bc2b70a6e 0x135229bc4890312) (w 0x10c08645b3889a 0x171e06e839a8b77 0x8c22e4c4a30961 0x175c2ae8589046e)))) (q (q (q (w 0x8de2e785c50ae6 0x38c12a455d89aa 0x85610a805c8b13 0x1b022fac2190e51) (w 0xf1c200460f8bb6 0x18ce1f8862f86be 0x15ec2e885af08f5 0x38412a4327864e)) (q (w 0x15ee03886f488f7 0x15a22d7c1ad04b1 0x1aa420f45698bb6 0x145400045cb8b96) (w 0xd94067838c8003 0x176e17f843c8a2b 0x10d2336c3f10809 0xb4c181466f881a))) (q (q (w 0xd3e1a784a48607 0xc12180c2d30601 0xd341fd430585a6 0xbd616882f487f7) (w 0xbba179c2d105e5 0xd341fc42ef85a2 0x6a610181a887f3 0x392074c03101d1)) (q (w 0xc407540e58062 0x80e16882f081d7 0x34a178c34d0a75 0xd0c1a940d38056) (w 0xbf601782fc8687 0xfa2014c0290075 0xd2424c403b868e 0x66e016819a868f)))))) (q (q (q (q (q (w 0x1c520ccc02d0331 0x89439b434d88ba 0xfa6223873c86a7 0x1c7a24cc3a90a29) (w 0xe9c28b44a585a2 0x145e12f85448a2b 0x15229ac53500a9 0x14e402a45318a62)) (q (w 0x14e62de84c280ab 0x15da261c5bf0985 0x16e42d6453b8b72 0x15de2d085788a8b) (w 0x15aa2bcc5a10b2d 0x175c29c456b8bae 0x15462b985508a73 0x2298c5d10a61))) (q (q (w 0x174c2be40018ba6 0x1562cf80548ae7 0x4a168c2d10025 0xb4c00943298652) (w 0x15f632b801285a7 0x4a2cbc65f0025 0x1884009459f8c16 0x16b632080128b43)) (q (w 0xcc2009c65b0025 0x1c198400f801e 0x460088330800f 0xbf2198c5e90661) (w 0xc0a165c3450596 0xd2c18042fd8696 0xc0e1a583048603 0xb4a0d4c0330351)))) (q (q (q (w 0x17bc19842d3806a 0xcc62f6857c860b 0x167a1a2c5f70b2d 0x177c2d0434b8bba) (w 0x165e2f385ac8afb 0x1262009c5f30025 0x11cc0be449989a6 0x13cc356854b0afe)) (q (w 0x167e10e824a82fb 0x1ab22d0c33b0709 0x1582110c2210446 0x8742cf82310d2e) (w 0x16b627280108ac3 0x3aa2dcc3630969 0x92203fc13900fe 0xcec1014139899a))) (q (q (w 0xe3a266c4250846 0x178a2dec5650af2 0x7822dfc011001e 0x29c11e41e1808a) (w 0x174e04b82308ba3 0x4400780070b2d 0x177624684f48baf 0xdea2dfc0070b7d)) (q (w 0x164429f45df8d46 0x175e32385d68bd3 0x114617084510841 0x2290c2e10a41) (w 0x109a16ec37905ba 0x42a645ed812e 0x182e15086088bdf 0x101a310c21f0ba5))))) (q (q (q (q (w 0x122c2eb464186b2 0x1c00780128caf 0x92a32dc66b0022 0x127c34142b38566) (w 0x19d601c80f68cbf 0xdd2340c3c70809 0xdd2344c2cd0592 0x9ec30f468f86ce)) (q (w 0xfc434046a184ea 0x15fc20886ac8d03 0x1abe25e84368d4b 0x32e11280cb0565) (w 0x160a159c40f0831 0xda429c46b986be 0x104429c422b8456 0xda41bc42298452))) (q (q (w 0x1ae635c86508d7b 0x1592360c3a90dd1 0x12f41ba46c38af2 0xfc41cc46d58832) (w 0x8641ae85a28db3 0xec42c7824e8433 0xdb42e0435d819e 0x97412b458f86d6)) (q (w 0xe0401182f28b47 0x15142b146dd86fe 0x39609980e48ac7 0xee634b86a30771) (w 0x1262374c21b0e9d 0x8c2361c19d0d86 0x9d430e46c78d8e 0x117438946eb8506)))) (q (q (q (w 0x62c0c085e28de7 0x121425284208deb 0x39e12d80e6894b 0x17a61c685e901e1) (w 0xdd2382c13707f5 0x158237bc4190dee 0x8041a74561812e 0x10ca100c4b5095a)) (q (w 0xb943a547078b56 0x1c4e25e84328e1f 0xe2a38ac0af0479 0x614384471986ca) (w 0x6c01081c28e13 0x1c862a2858c8e3f 0x2391c0b1070d 0xe3a04ac089012a))) (q (q (w 0x12fc21b47258982 0x16542b38545049a 0x10da2ccc4d10b32 0x130425e824d0ac6) (w 0xebc17d8599071e 0xdfa268c4d1019e 0xbec1c8456385aa 0x1ca61aa80f48b33)) (q (w 0x13c239bc21d045d 0x170c3b9473d8baa 0x1d06020831e8e7f 0xfa43a2c69b09a9) (w 0x1d3623084b28e97 0x124a3a7c50d0c69 0x9841214751889e 0x75610b81d48eaf))))))) (q (q (q (q (q (q (w 0x176a3adc49b087d 0x5c4356449b8936 0x8bc25f841c8ebf 0x7d40f984348ec3) (w 0x18ec26b863c83e7 0x4220fac50d0a12 0x42a31ec10d0266 0x106a3b2c25f01b2)) (q (w 0xedc1b847678d36 0x103c352476985b2 0x874145814e881f 0x7d431a414f8996) (w 0x12fc3b384d483eb 0x12f420c44bf8976 0xf3431b46a586f2 0x1d9e04d85148c6f))) (q (q (w 0x1dae10e84cb0201 0x1dbe26e84e70cb5 0x1dd614782810ca5 0x70a0ffc1ff0429) (w 0x42a036c1bf00da 0x71a00dc1070036 0x10c0e342158082 0x1de61d4864a8eef)) (q (w 0xb423bdc29d0485 0x1df61c0837f0156 0x71a3bfc33b0969 0x5b43564781831e) (w 0x1e160d382568f07 0x71a357c6af071d 0xb041294787830e 0xcc12b47898346)))) (q (q (q (w 0x169436a478b8062 0x162e27885d90b16 0x76a2d2c5790b51 0x16a61b283e50126) (w 0x4fe12b813f04a5 0xb5e16b82db0b81 0x536224840d0299 0x1e3614b8117024d)) (q (w 0x94a3c7c0e10741 0xc0215cc1a30572 0x114c2214301806a 0xe8418d839c88a7) (w 0x16ac389838e8637 0x5e420e47138b22 0x18f407542db85b6 0x1e460c5823e81d7))) (q (q (w 0x1c841bc47938166 0xbec1d282d9086e 0x130a1bcc40d06ca 0xbf2261c19d0ace) (w 0xd418142fd806a 0x159e272876e8607 0x126a2dfc6390b7d 0x121c290449b88aa)) (q (w 0x8e622482388c73 0x7521abc21f06ad 0x1e2c18c41d5891e 0xb36166858e8633) (w 0x1c4a073c00d01cd 0x134c1ae458f899e 0xb2616482d686bb 0x138c26f84e10b7d))))) (q (q (q (q (w 0x39e00580e685af 0x16fe24784830cb5 0x196a368c6d10495 0x108a389c48708fe) (w 0xb642c5472188fe 0x1542da458b88ea 0xb641db86a480ab 0xfa2352c44d0b6b)) (q (w 0xbf41d0476f8d52 0x12cc19c84ae8f2b 0x4e615a81388673 0x144415ac04d0b59) (w 0xad2257c4e7052e 0xa5c09242b589ce 0x2c2bd84ae824b 0x4ec0ff8510895f))) (q (q (w 0xa5c00584af024a 0x1a6c36b4125856a 0x2c2fa851083ff 0x16b4135804d022a) (w 0x7442738297024a 0xd94067838e824b 0x9ae36480f083a3 0x91e12784bb048d)) (q (w 0x1562127c50d0c8d 0x96c11d42b58ede 0x12ee28480ee895f 0x135203cc0790499) (w 0x14461db82d90b96 0x16b611a826d09e9 0x19aa09cc2250271 0x93e323824f0976)))) (q (q (q (w 0x1bca12bc0d504ad 0x2cc12145cb831a 0x19ae17d838a8c8f 0x191a2b0c0cf0ac1) (w 0x9417946478316 0x1b261718386804b 0xe023b7c2f90621 0x1a1a3cbc37f0046)) (q (w 0xa0c304446988d2 0x18523ccc7750c1a 0x1e6e38b8653051a 0x1e7631884d30ced) (w 0x172349c24f0d25 0x93c18c405d849e 0x17d612785f48633 0x14ca28bc24f0a2d))) (q (q (w 0x93c2bd4533849e 0x4612780108af7 0x1a007c24f001d 0x93c3744007849e) (w 0x129612784a48dd3 0x196a092c24f0249 0x127c21f424f89be 0xc401982508f3f)) (q (w 0xc401a839e8067 0x195e2408656806b 0xa0c137872f0c75 0x1e8e22a84928f43) (w 0xb423d2c07d0181 0xc143d3c00f0022 0xba617682e9060b 0x19da176c1a300b9)))))) (q (q (q (q (q (w 0x143c33d47a989ae 0x127c0d3843e8f57 0x9e4304443f88ae 0x142c32942798c6a) (w 0x18ea3d7c50f0f5b 0x1a8431a47b184de 0x135c27187a10ca6 0x115c3cf47a1845a)) (q (w 0xa0413786068f67 0x194a13cc2790f6b 0xa0c31a47b18f62 0x8b611687b10d42) (w 0x3ba234c7a108d1 0x143434346a1898a 0x1e8635084c50caa 0x115c3d8c49f0881))) (q (q (w 0x1ee604183808f6f 0x18c221fc43f0f41 0x18b426b87a18a1a 0x10fe21f85190996) (w 0x1a8428cc50d0d05 0x10fe21f84c70ca2 0x6f2350c0a10b2d 0x6c084857b0042)) (q (w 0x97c3c2401b807a 0x125c1f385008f77 0x14cc28b47bd8556 0x14cc2c447bf8f16) (w 0x1ba434647c180ba 0x95427e839c8d1b 0x1f160ab805c8f87 0x1cc2170c2e10849)))) (q (q (q (w 0x69402e4731878a 0x1a5622b8694834b 0xa23d5c50d0f55 0x4a3e3c31100c6) (w 0x18a23e4c0a1015a 0x1842375c6eb045a 0x1c7638e861d04e2 0x1c5c31482870c21)) (q (w 0x1f2e056857c8e2f 0x19f628785090cf9 0xc0422684530c9d 0x141c32a44538c86) (w 0x19f633e864d0f9b 0x1f3e05180b30b2d 0x9423e8c2810c05 0x1f12019c03305da))) (q (q (w 0x40a0a8c10302a2 0x5420abc03f02ae 0x165a0a8c03d015a 0x662176c1810316) (w 0x19323e2c0010a9a 0x6f23e9c5070a12 0x54410781870346 0x1812107c003007a)) (q (w 0x6f23eac27304de 0xc623ebc17f0bea 0x374084810700d6 0x1f6e14a823a8fb3) (w 0x4223eec0b50b2d 0xe023efc0a301aa 0x5d411a47e1816e 0x1f9616c86d68fc7))))) (q (q (q (q (w 0x7fe3b982d903fd 0xbca350c0ad0d41 0xba41c247e7803e 0xe6e06d839a8fd3) (w 0x184a151c2a30bb9 0x1f723f5c61704ea 0xdc3b747dd814a 0x1af20e1c1c30886)) (q (w 0x98438a46bd811e 0x1b9432385968e2b 0x111c18e46478dda 0x1dbe0c28242863b) (w 0x8fa3f6c44d08c5 0x1b1c35e47ef8146 0x13943f446c7811e 0x2bc3bd47e989ce))) (q (q (w 0x1b3e0d386ce8ef7 0x1fc61b383690221 0x1c223f9c3690c1d 0x112c165470984b6) (w 0x8f2165c30f062a 0x1ba40de430f84b6 0x2e4009413f827e 0x386070839c8173)) (q (w 0x18c20dec4890969 0x2e4306431584b6 0xd2e0c5834a8173 0x19aa1bcc44906f1) (w 0x1dea3fac365074a 0x604009477b830a 0x1f2e05087ca8fef 0x99411c81d90839)))) (q (q (q (w 0xb64206856b0de2 0x1ba410a805c8ad7 0x44c040421588c2 0x68c0df40df81be) (w 0x44e23086e9042a 0x2e210ac4e5001d 0x1992053c60d014e 0x8742e940b98bb6)) (q (w 0x181c130877a89cb 0x176e13a86eb0fd6 0x1dee0a4809301e1 0x1fe601880e300b9) (w 0x23c3fdc2230461 0x1f9e19e87e6811f 0x16fa389c4850e25 0x2bc3e5448d891a))) (q (q (w 0x167e21f859e8b7f 0x1f7a3c9c2610f25 0x133c0a6425d84ba 0x1c3e1e8870e829b) (w 0xde23e5c4cf0fe9 0x134c2b04379899e 0x1efe12f87be8ac3 0x5423ebc00b0fad)) (q (w 0x98432341518006 0x88e11186c68c8f 0x6a080c43f0201 0xb3c207401b8006) (w 0x103e14485da859f 0x130a09fc78b027d 0x11242b544c389a6 0x103e143840e8ad7))))))))) (q (q (q (q (q (q (q (q (w 0x1c52288c44d0a21 0x1bd412145db8536 0x1b1e368877a8487 0x1e12368c25b04a9) (w 0x69c12c46f584b6 0x1e2e23984188f0b 0xbe017802d086d 0x198a0c5c18b0fed)) (q (w 0x4823efc44b088e 0x1ba438d47f58fce 0x117c380471b88c2 0x1df63cb877c8e03) (w 0x1ac42c887250339 0x121c2104725819e 0x14c42c283428fef 0xa7e14f85dc8687))) (q (q (w 0xc12298c2250339 0xc163cb837f05be 0xb8c22f818d0849 0x177638385c28b0b) (w 0x1a3a383c0430e19 0xa04314468f87b6 0x181c1a587da8e1b 0x176c05782428697)) (q (w 0x98437286ed0696 0x98423087068487 0x8840b6856c8697 0x5cc11a42218d5a) (w 0xa1c39a456d813a 0xa2438645db8fd6 0x1e3402682148dcb 0x49c0268566842b)))) (q (q (q (w 0x49e277837a809b 0x1e52277c25b0225 0x1ad22c0c3f10b02 0x128c34947078d26) (w 0x1c361ac8501080e 0x1c3424f80310b01 0x9aa018c3f10a02 0x1ba419c426b819e)) (q (w 0x1e36271863a8e6b 0x177c2e2479589ae 0x111c31c867e8bbf 0x17343b984d50cca) (w 0x314263877b0ec6 0x183424f85810d06 0x1eac1f880310a02 0x138426f865b0556))) (q (q (w 0x160628686770a1a 0xdda3edc5090295 0x1f6c2c047eb86ce 0xab43ca45818776) (w 0x1ff628686310a1a 0x3143ffc31504a9 0x2006122850d0556 0x1cd23ffc2450ffd)) (q (w 0x16442e184d5088a 0xfd43ff80c50e76 0x17cc38683e709f2 0x137c270865b0992) (w 0xea415587ab09f3 0x1a0a386c50d0ffa 0x18e433f87a3088e 0x135417c83090cca))))) (q (q (q (q (w 0x1a8c2e685230d82 0x14fc2a087630b22 0x183404988010ef6 0x138426f865b0e1a) (w 0x14343fe84c90752 0x127c33786828613 0x29c11f4541892e 0x91418a80e7031a)) (q (w 0x143418486288cdf 0x18c2184c7db0b02 0x2e43414581855a 0x2e62228447089a) (w 0x12d422384870cfd 0x9640d381ad0d06 0x1354062844504aa 0x1d8c2e2835901e2))) (q (q (w 0x156c34b82c50f56 0x196c15685ed0c62 0xeec27084df0f2a 0x25c21f850d0556) (w 0x6b6284814b0612 0x1a1a162c4bf0201 0x1424184c50d0296 0x16d20d6c1ad0bdb)) (q (w 0x1a6e22684d50d36 0x1c1a386c0c50f09 0x1d3c3ca470787e2 0x15ec258473589c6) (w 0x93a39dc64106b2 0x1a0a018c4e10062 0x13542e2856b0f66 0x111430b867f0ad7)))) (q (q (q (w 0x123c2438665040a 0x18bc349857b0966 0x196c32083590e76 0xc427084df09f6) (w 0x132c11287ab07e2 0x183431886770776 0x1cd40d6850d0be6 0x1d3e230851e8e6b)) (q (w 0x170c26a84450a3d 0xf9c27f838d0b22 0x10b42498682871b 0x1354261844505f2) (w 0x15e42e185230927 0x8940ce85650d62 0x1e74067872f0c76 0xd941d4850d0c62))) (q (q (w 0x6b428487350712 0x12be0c284ae89ff 0xc542e8818b0475 0x13fc122850d0c1a) (w 0x81405c856a89ff 0x18bc349867f0cca 0x196c39d86410e26 0xfc427084df09f6)) (q (w 0x89426585f30062 0xe3a018c6310c76 0x1ac42bc85c30926 0xd94067819d0aca) (w 0x18340d680310cee 0x1eac11284cb0776 0xa7430b86310c76 0xc6286860d0526)))))) (q (q (q (q (q (w 0x1f043d585f30e0d 0x2e62f987890cee 0x1114223865f0a3d 0x25604a82dc840b) (w 0xe343a783d50811 0xccc0cc80cd0a82 0xdbc07680950a9a 0xe2432c86690be2)) (q (w 0x16ac1b1805f06ca 0x13542e286a30b86 0x66626483bb040a 0x106c35a846b0d21) (w 0xb7637883630822 0x1142dc81b900e9 0x72c0ef81dd08d6 0x154416e8199041a))) (q (q (w 0x81426a85cf0b8a 0xb0c29986e906c6 0x17cc3d5869309f2 0x19bc33f84c90f12) (w 0x8fc0c5807702d6 0x2e41c480e7014e 0xa4c31d829d0c2e 0xc54076860d0776)) (q (w 0x13fc018850d048a 0x116096803a8063 0x1a4a05cc3e70f95 0x19941af86810e72) (w 0x17cc3d986830ee6 0x64c1dd84d5088a 0x19dc35885c50df2 0x13942b085530d2e)))) (q (q (q (w 0x18a421f81ad0c62 0x6e610f87948333 0x1a0c33f849f0d9d 0x1d020e5c773089a) (w 0xfd41c5805d05f2 0x1b0416a840707ce 0x1a4c340867706ca 0x72c332835f0e72)) (q (w 0xeec26a84450be6 0x1a5c2c886bb0b8a 0x6e42e985530ab6 0x18a40cc8097087e) (w 0xc4286860d0f56 0x1c92018c5090296 0x15ec203419989a6 0x127c22b83390a02))) (q (q (w 0xf1c17e81b986b2 0x13841d0839d0cb6 0x18ec11286c7018a 0x6b4265850d0be6) (w 0x1e841f884df0776 0x14240a5803109c6 0x10bc3d886828397 0xbe426a8193088a)) (q (w 0x1ac40cc85cd048e 0x33c3bd853f0ec6 0xeec0d686770c62 0xc40a5850d0b4e) (w 0xbf20e5c1cb0a12 0xe820eec3a10636 0x173c1aa877b018a 0x18cc33282fd0ee6))))) (q (q (q (q (w 0x143434183f10776 0x196c2f983f10372 0x77e28684e109be 0x1840f980cd0665) (w 0xb1c3bd80f7012a 0xd5435182290456 0x173c2e285ab0ae2 0x103422384d50b86)) (q (w 0xeec0498149035a 0x1002030c4c906ca 0x1dcc2e185910172 0x19fc31c866507aa) (w 0x17c41b780ed00c2 0x19dc1ac86590cd2 0x1c342f440618a1a 0x24c0a4850107ce))) (q (q (w 0x127c26483650776 0x25427e81b8812b 0x77c33b80610d06 0x138426f87950cb6) (w 0xc428681cb0be6 0x1eaa018c5090296 0xc601885090296 0x1352030c3610e8d)) (q (w 0x89436140958d9a 0x142401883088173 0x13541dc85c48063 0x10fc1dd844d05b2) (w 0x3de28685f2819b 0x6b626a86b30339 0x6e614482750c0d 0x72e136818503a9)))) (q (q (q (w 0x9d416b80310372 0xc427185db0dd6 0x9cc0e5860c8373 0x6e431d865b0062) (w 0x138426f86eb0bb6 0x14240a5803109c6 0xa1413f86048063 0x52c3e886108297)) (q (w 0x6e638486028297 0x1dba0e5c7090c25 0xc42f641d584b6 0x77e0bc875e8063) (w 0x1b620f9c26b0d4d 0x5d439b42058786 0x8a60c181be841b 0x1fda115c1a70f6d))) (q (q (w 0xf0c336426b85d2 0xb1e24384b48513 0xbf41b181a50f65 0xa2431984010266) (w 0xfc41ce8035040a 0x1541a340358786 0x2540a640558692 0x10da04ac3ad098e)) (q (w 0x69626482fb0896 0x1e42102c15d0cf9 0x3ac084428984b6 0x19443a8864e81d7) (w 0x190c180844b089a 0x6f622e81bc85af 0x40216ec19f0fad 0x1352184c44d0782))))))) (q (q (q (q (q (q (w 0x2ac176431b875a 0x13d426d86568693 0xcac19784948717 0x1e6426e8278865f) (w 0x840bf85970152 0x14921c6c3490c3e 0x129432943b9879a 0xee434544098a16)) (q (w 0x192c1d884d505ae 0xe2c3298547006a 0x171421f84090c9a 0x182414582350d2e) (w 0x165c05280a90bf2 0x11740c481830c2a 0x187c010808302d6 0x3bc32943b98692))) (q (q (w 0xfa61f484750813 0x13dc1f487b30ca1 0x106e281865287d3 0xfa432a838b8716) (w 0xa2c11a85590d52 0x18240b2817f0c2a 0x5ac05280b10b2e 0xee432780210106)) (q (w 0xb5a217c3490c3e 0xec426a84470d72 0x102201ac0350c96 0x171401a864d0a16) (w 0x85c1c682350d2e 0x193c21f808302d6 0x17e41a4861f0772 0xb5e1c58655085e)))) (q (q (q (w 0x1114223879f0ca1 0x156435483e8871b 0x594077879b046a 0x195416b86150322) (w 0x84041816b0716 0xd2430f83b90c9e 0x193c01a85468323 0x142c0c481e30c9a)) (q (w 0x17e421f86530552 0x1a5c2e280a9014a 0x644136816b046a 0xd61a4861f0106) (w 0xb5438184590dcd 0x1a520f1c3cd06fe 0x13542238651093e 0x193428383bf0caa))) (q (q (w 0x87c184864303c6 0x79c14c864f0c6a 0x2942fc843f0312 0x1a5c2e285590d52) (w 0x644136816b046a 0xd41a4861f0106 0x79e26e82a483c7 0x165c054803503c6)) (q (w 0xd60c883490042 0x190a0f1c3c10b65 0x1a5c2e281e30c6e 0x17e4060811f046a) (w 0x193c136843f0106 0x79c15440c18c3e 0x3406080b103cf 0x644010816b0c9a))))) (q (q (q (q (w 0xd2401a818302fe 0x19541c684d48183 0x2c42fc8507077e 0x8d434b85c503ce) (w 0x10fc041816b0182 0x5fc0b2819104da 0x187c01a81830c9e 0x1f4c07740358692)) (q (w 0x59612d86b68183 0x87c0ba8277045d 0x64637d823282ff 0x6642c787bd0721) (w 0xc020f3c0cf0b22 0xf9c2cc42a98726 0x18d414d860885af 0x8bc11a821f0122))) (q (q (w 0x9fc3f1434984da 0xb9416f87a68717 0x3e403e80e485cb 0x92409580d280fb) (w 0xb243c540d3849a 0x3961b6836b059a 0xbda06bc0d7073d 0x4f2095c01f067a)) (q (w 0xfdc33e413d87b2 0x165a164c3990ea6 0x4a4091804b022e 0x4943508297024a) (w 0x1fea091c22d0f36 0xbec0f34087810e 0x1a0f3c4c70896 0x1a1217bc47f090e)))) (q (q (q (w 0x146426b86510a12 0xf141c0433d8ca2 0x8a60cf822886d7 0xc221b6c03d0f01) (w 0xc221c6c21f02ea 0x8ba1c9c44d097e 0x14a213dc21f04f6 0x77c2bf43b98796)) (q (w 0x1a8c093869a87d3 0x78c06682d90b8a 0x3361dd8097087e 0x165a093c209069d) (w 0x2400182098a12 0x179a001c5f70016 0xf6c3f5400981ee 0xe26b80028017))) (q (q (w 0x87435f81750569 0xe001800881ef 0xbf2004c44f0679 0x10ac1a742b58856) (w 0xc0e215830285fb 0xcf21a7c49f0679 0x110c19e43f7887a 0x10be220833c8813)) (q (w 0xcf20d4c42b0351 0x115c19e443d88aa 0x69e0d3833c8883 0xcf2221c4a10679) (w 0x68419e42ff85fe 0x10ee21d833c8343 0xcf2227c5830679 0x1d6c19e445188a2)))))) (q (q (q (q (q (w 0x115e24d833c88ab 0xcf2100c42b0401 0x1a3419e44598f76 0x126e34a833c8927) (w 0xcf2229c4530679 0x197419e41c38386 0x128637a833c893f 0xcf225fc7850679)) (q (w 0x8ac19e44e58eaa 0x77621581dc8457 0x76a093c42b024d 0x176427841db8982) (w 0xa3c0ed82330aae 0x1a9a119c3e50136 0x69c204433d851e 0xd843a0442b8882))) (q (q (w 0x1434009436188c2 0x142426b834489f3 0xe3227dc50d0026 0xeec26a438d84ee) (w 0x13fe1d6877089fb 0xbc202ec00300b9 0xc2fa42f18006 0x145e00185168a33)) (q (w 0xca228fc0030af5 0xc37e43298006 0xb4600182d08a4b 0x124a294c0030dd1) (w 0xc08944938006 0x14ce001877c8227 0x13ba29fc0030e35 0xc17244ef8006)))) (q (q (q (w 0x16442d586ae8007 0x148c2d2823885cb 0xdaa2a0c2fb099e 0x2741674547816e) (w 0x36402e45518d7a 0x158614587e28aaf 0x15962e786cb0b59 0x17ba060c0c10cf5)) (q (w 0x4e41a9819b018e 0x107c1d18562818f 0x11042174139858a 0x158e36f84d486a7) (w 0x162a2b5c2ff01ad 0x13a43d5457187ca 0x11d407b45798c9a 0x2941c140f7851a))) (q (q (w 0x1c040c1818f0a4a 0xc02171c2e30086 0x97c11584930086 0x3062bc80c08457) (w 0x13c21c1c45d0999 0x15e62ea829107ca 0x7b22bdc25b047d 0x11843bb416782ce)) (q (w 0x162e10f81008b07 0xe12193c3e9064d 0xfa605d856705d6 0x1dc22b3c3ad0cd5) (w 0xa2c35f45998782 0x142407786688b4b 0x13fa2d6c6450a1a 0xb8a293c5670a4e))))) (q (q (q (q (w 0xbfc20442e387a2 0x136426d830487a3 0xf361e680c0860b 0x3021e7c3cf0181) (w 0x564060415b82b6 0xd661ac80c082b3 0x3021f8c3f10181 0xfbc06043ed87da)) (q (w 0xfd61fa80c087df 0x3021f9c3f30181 0xd8c060435f86be 0xd6e1ad80c086c7) (w 0x3021e9c3d30181 0xf2406043c7878e 0xf0e1e180c08793 0x3021ffc3ff0181))) (q (q (w 0x55406043eb87d6 0x54e0a980c082ab 0x3020aec15d0181 0x1004060440b8816) (w 0x101620280c08803 0x302203c4070181 0xff41fc40c18806 0xff622e853687f3)) (q (w 0x103a182c3cd0609 0x9fc106440389d2 0x103e1e5856a841b 0x13fa04ac4490129) (w 0x133c33544ff899e 0x9ae195826a8a6f 0x149a2b5c02d0f89 0xebc0f34527899e)))) (q (q (q (w 0xc8419b800683cf 0x6841e843218646 0xf462e184fe875f 0x10022d9c35f0969) (w 0x1002039c40500e6 0x16ac1e845b986b2 0x17460c6872087a3 0x6be25981af085d)) (q (w 0x1402217c18d0fdd 0xbc420045d387ea 0x3fc03e823e85e3 0x17662e184fc81ff) (w 0x183c1c784310499 0x132c1dd8365019e 0x174a218c5910d62 0x1c10444a7894e))) (q (q (w 0x1082104c00f0022 0x136c174845d090a 0x136410442e989b2 0x102a2e9c0ef09b6) (w 0xfcc20345db86b2 0x102c1e483fa8bcf 0xd6e02b835b080e 0x14d20bec5ad02f9)) (q (w 0x16b42bf45358b5a 0xcce2d683328aff 0x15ca232c5ad08c9 0x16b40f845738b5a) (w 0x144e2d6851283e3 0xb3215bc5ad056d 0x16b416742cd8b5a 0xd0e2d68342859f)))))))) (q (q (q (q (q (q (q (w 0x3922e0c5ad0b81 0x16b42a840e58b5a 0xc9e2d683268aa3 0x16b602c82fd0961) (w 0x87c1db844b0201 0x185430f864304ee 0x5ac0c4818d0a42 0x3bc10484850de6)) (q (w 0x137431a84d909b6 0x148625d82e90c92 0xa9422981530bcd 0x129428385290356) (w 0x87c19b8101096a 0x185430f842104ee 0x5ac0c4818d0012 0xedc26e86350de6))) (q (q (w 0x3bc10484510c86 0x192424284d909b6 0x2625d852105d2 0x3aa0d5c6ad0a69) (w 0x11f2075c36b0d8a 0xf641fc42e9866a 0xdae14781f2866b 0x3021fcc4610b65)) (q (w 0xd7c191445186c6 0x11f628c84b088a7 0x126a242c3c70801 0xfc41cc44a5869e) (w 0x110410b81be8a43 0x14d60c2825b034e 0x3bc2d9c5090c91 0x19242f4c50d0ce6)))) (q (q (q (w 0x17be1e9840a8bdb 0xcde21083370959 0x40a210c15b00b9 0xbec2ee45f381b2) (w 0x1daa2eec44b09fe 0x3bc34345f582ea 0x2841a245f78a1a 0x9842174345815a)) (q (w 0x55c06f805c885f 0xe0206fc0d50142 0x181e2878603879e 0x183635186f10da9) (w 0xdcc2e0c16f0b81 0xdec1b383690132 0x184635186f106ea 0x115622081a708a9))) (q (q (w 0x14741ee83e308c9 0x104400c808d06ea 0x16d420f82b3097a 0xedc22682d90832) (w 0x11dc23785c087c7 0x374102831888cb 0xd7c19245b58772 0x118c02a45c188c2)) (q (w 0x10cc031812d03f6 0x15dc3e58523029a 0x17342c885ab0de2 0x103416c85c30b8a) (w 0x17dc32a405585f6 0xe141e682f28bef 0x1400680ab0a66 0xeec11b84fc801b))))) (q (q (q (q (w 0x244147843f07ca 0xd7c0ac85ee846f 0x5d422681008a67 0xef621f83bc8bdf) (w 0x14a101c3590405 0xfc03a84b5067e 0x11d41c9433f86c6 0x2fc194461382ea)) (q (w 0xa5431a43298156 0x18ce1af84ac8c5f 0x1b122ddc3d30b75 0x5041fd4637879e) (w 0x18e61958359080e 0x19061e6835f0815 0x101a322c3cf0809 0xd7c1ea43fb87f6))) (q (q (w 0x102a326c407080a 0x47c0af465182ba 0xa960eb82a48caf 0x196e0ae815500b9) (w 0x4a290c3c30a41 0x42a32ec673016a 0x189a32fc04307a6 0x141c1e4466988ba)) (q (w 0x1c840e9466b8216 0x85c06c82510576 0x5a411481fd0a52 0x74e12f819f0306) (w 0x1efc33385090c85 0x143c0ae41fd807e 0x57419f42298206 0x14a411480a10a1e)))) (q (q (q (w 0x1424333870b0f7e 0xd34321800501aa 0x198c12f844503fa 0xbda114c44b088e) (w 0x1424214866709c2 0x143c0aa42518046 0x14a406c82510206 0x8a4198818f06da)) (q (w 0x190c33181d303fa 0x97c222844b088e 0x8a601e878683fb 0x1992128c5090ccd) (w 0x190c27b850d01de 0x37a128c64304a2 0xcc612f875d0346 0x1ea219fc1fb0ad5))) (q (q (w 0xfc02e44f78a1a 0x192c28486788ad7 0x198c27b864a8cc7 0xcec024816689ef) (w 0xaf43434049865a 0x90c36885090c76 0x55c02e416781ba 0x52c15c872d0b7e)) (q (w 0xa1414381670e3a 0x37437f81d704fe 0x55a0a5c26d04be 0xd120abc6050b7e) (w 0x97c06e86ff0a12 0x1c9c10281030e56 0xaec15c805d007e 0x59e12f80dd0eda)))))) (q (q (q (q (q (w 0xa04121c5090c55 0x97c06e872702ce 0xcc410785e282cf 0x59c30e871d0f6a) (w 0x59e12f80dd0dfe 0x1c9c0e584030c75 0x52c0b385090bee 0x7520a5c0dd04be)) (q (w 0x6e2053c617014e 0x15f2053c0a70e2a 0x1f5438e8331041e 0x9cc13a8271014e) (w 0x1bfc0a5826304de 0x29e136825f01ba 0x1854198820f0b2d 0x1bfc131827704f2))) (q (q (w 0x52e053825f01ba 0x17401f82050cd5 0x1c9c15c82bb0caa 0x187c0a586350eda) (w 0x191c05380dd04be 0x462053c26d014e 0x4ec1ec83350e4e 0x37406f80810f1e)) (q (w 0x37e12f87d90792 0xad406f87930b2d 0x1f3c0d187d90796 0x1bfc25085a30da2) (w 0xbba08cc25f01ba 0x5d401386150092 0x103416c819102d6 0x87c32486430c9e)))) (q (q (q (w 0x11741b640278c6a 0x19c0fe8727004e 0xc640d3851f040a 0x40c053875d03de) (w 0x46430f809b0796 0xf408483c50c92 0x54430480dd04be 0x1f32013c25f01ba)) (q (w 0x16402d80330582 0xf408483c9004e 0x37a013c0dd04be 0x68c0d383cb056a) (w 0x165c295847b0fb2 0x97c06e86ff004e 0xba401482ca804f 0x42d885750a5e))) (q (q (w 0x5d40b881df0a3a 0x1b5c20c82db08c6 0x16ac29d86a9086a 0xecc20685870b1a) (w 0x193a014c43f05b2 0x194c01480338012 0x1740fe805f0a16 0xe841d183c90282)) (q (w 0x3b432182b50abe 0x1dc31f85e501ba 0x69c0d1819308f6 0x284304825f0a56) (w 0x187c01380a50c92 0x16d2014c4f70232 0xa402183cb0f86 0xa627b80dd04be))))) (q (q (q (q (w 0x7bc12f851f0b05 0xf41dc80270042 0xad42af404984be 0x1243b6801b034e) (w 0x37437f80290b2e 0x1bba00dc4f704be 0x190c056860905b2 0x192421f804903fa)) (q (w 0x1bfc0148597016a 0x9c041825f01ba 0xcc27b801b0792 0x6c1e4850b0ca6) (w 0x13dc06e845909ee 0x13da013c50f0037 0x57408540298eda 0xad42e34049807e))) (q (q (w 0xc6402e865f0282 0x1d740d181a70092 0x13dc06e825f0792 0x15f2013c0270052) (w 0x14a4014c1d306da 0x97c014405f84be 0x60c03687be8053 0x95c2be866904be)) (q (w 0x1b612f862b0826 0x104c3348529058d 0x29c0298074814f 0x4741b18529069a) (w 0x1efc01f815d02ae 0x67c2be80d50e16 0x143c12f862b00da 0x10c1e9845280a7)))) (q (q (q (w 0x14e284805280db 0x90c21482c3094d 0x3640aa81030046 0x97c334802900be) (w 0xf400284130a1e 0x90a014c053031e 0x17e01f80538f7e 0x97c02483190215)) (q (w 0x12602f850f079e 0x14c1b183cf0815 0x143c303804901f2 0x15f40c982568093) (w 0x3f400e83790dfe 0x17e013825f0106 0x16542358545021d 0x40c062838f0a82))) (q (q (w 0x112417d865100be 0x4ac1b08623074a 0xc0c267840d00ea 0x97c115852906c6) (w 0x18941b286270712 0x124284862b004e 0x57401f80570052 0x1b2014c50f00a6)) (q (w 0x11d42d4404988c2 0x1e941c040538752 0x11cc19340578f2e 0x117c0e3405f88da) (w 0x1d60ac864480db 0xeba053c50d0c2d 0xd7c20040b5887a 0x37e284861881b3))))))) (q (q (q (q (q (q (w 0x25604a833f0bb9 0x1e207ec2270fe5 0x7e40cd4079844e 0x33c0ce81e7077a) (w 0x902084c6b1043a 0x961c285a1004a 0x42e22387450dad 0x46a06fc4d701bd)) (q (w 0x10c036410f800a 0x37c053406d84c2 0x37e157824a814f 0xe0208cc3cd0d15) (w 0x29c30a411b8786 0x39625e80e4814f 0x5d427a846b0271 0x1564354864f014e))) (q (q (w 0x193c053827702fe 0x2f401284f48257 0x193c226812b0c3e 0xc1c26e80090c6a) (w 0x4ae0ba841e804b 0xeac00485ef0c9d 0x4e610f87310c96 0x17e4019c38d0065)) (q (w 0xa6c31a826d0272 0x18d209cc2a10c3e 0xa8430f829b0066 0x180a019c0a7004a) (w 0x4e401985f90162 0x1c8a012c0a7004a 0xf3c31b813d0fea 0xce058807502b2)))) (q (q (q (w 0x3ba012c0250c91 0x190c32483050a0e 0xd41c24025804a 0x34e29e80d280eb) (w 0x108209cc35f0405 0xf741ba413b82a6 0x1a24308413d86ce 0x11bc351844d05b2)) (q (w 0x4b42b3414188ee 0xf0c1cc412d871e 0xbc28480548297 0x54620685c30b56) (w 0x11dc166812d0685 0x10cc20c830d0fda 0x16ac3788577005e 0x170c2e285cd0b22))) (q (q (w 0xeb420684c7089a 0xeb428784d505f6 0x103421981fb02de 0x53417d844d098e) (w 0x15dc2e684fe805f 0xeb4226802f00c6 0x131c08583d105f6 0x5dc085402f875a)) (q (w 0xbe1d684c7005e 0xe4189806501e9 0x17342bb85cf06aa 0x18e1ab81f48073) (w 0x19604483e1059d 0x187a085c65b0181 0x624053412d8a1a 0x17f40188670829b))))) (q (q (q (q (w 0x1c00782d282af 0xea42de41678022 0x6261b280cf033a 0x42a0cdc0290c35) (w 0x131c18e410b86be 0x8ec01a823c8373 0x75624480a68397 0x8220efc29f014d)) (q (w 0x29a0f3c4810916 0x121c19b41ef8432 0xc941e3830283f3 0x83e0c682e08407) (w 0x135c30085090bf1 0x89e29986428433 0xab4399422b8c12 0x90e013862c8477))) (q (q (w 0xb8a0f4c1e9014d 0x73c053424b88be 0xf6c1f0857e839f 0x1ec278809f0442) (w 0x99413381cd03b2 0x8bc0b681730462 0x27e1e787e080f7 0x10fc1ab869909f9)) (q (w 0x170c21684d4839b 0x132c0c484310986 0x9920c4c365074e 0x894158824903ee) (w 0x7de14e80a683b3 0x29a110c297014d 0x85c0534185830a 0x61e0c380a6842f)))) (q (q (q (w 0x29a12bc299014d 0x120c0534263891e 0x9be0eb82a684cf 0x29a0f5c1eb014d) (w 0x75c02841ed83da 0x13e0eb804e80a3 0x1252025c04b014d 0x844053427183ae)) (q (w 0x7960f280a68423 0x29a139c711014d 0x75c2a14047808e 0x9de28c80a684eb) (w 0x29a13cc48d014d 0x75c3cd4125824a 0xa1e0eb8716850b 0x29a14bc34b014d))) (q (q (w 0x13405342998546 0xa6e1fe80a6809b 0x29a14ec4af014d 0xb7405341bd837a) (w 0xa8e0eb832e853f 0x29a153c49b014d 0x14d405342b1894a 0x85610a80a68573)) (q (w 0x9215dc47d014d 0x8a4053402583ae 0x75e2738214814f 0x3e007800709f5) (w 0x2361b4808d06ed 0x1c820d6c4cb0359 0x44007421588ba 0x8a6048836a801f)))))) (q (q (q (q (q (w 0xb2e2fd80310cc1 0xb362ff80310ce5 0x37a119c4750465 0xa4402940d181a2) (w 0x16e4382840a80a7 0x1e5c179832b06b2 0x85c1fc40df86fe 0xb1e1ac82c685a7)) (q (w 0x216064808501e1 0x432064c3590575 0x149216ec0b3007a 0x10f402180b5081e) (w 0x2ac05f84fa816b 0xd3a174c0e705c7 0x14c431d42ef888e 0x155a189c5ff0cee))) (q (q (w 0x196c0868107007e 0x41e22685f4807f 0x1d0a058c0b10e85 0x142420d410d82b2) (w 0x18b417c842a82b3 0x9b429781070f8e 0x27420884f50002 0x4ac20a841d08d6)) (q (w 0x1bc42bb86bd0fca 0x5d42e285cd0d46 0xb6422685e50c7e 0xc66206842a813b) (w 0x190c226809d09a9 0x56421f80ed0a66 0xc8204ec7430a12 0x115c17f80b50592)))) (q (q (q (w 0x2d61e5804308c2 0x2762fb85070139 0x2741da83b7044d 0x2762fb85090e86) (w 0x5d4321844d0ed1 0x17043a4864a844f 0x111c28380b507a6 0x1a5c35d85c509aa)) (q (w 0x10fc02185610ab6 0xb26284809b044e 0x111c20682d50321 0x10c05a821d064a) (w 0xd7c325824308c2 0xb241d183b5074e 0x27404d828b044e 0x2760ba85f70a12))) (q (q (w 0x113a05ac1750465 0x5041f1419186be 0x89e17d82e48283 0x18a205ec0bd0e85) (w 0x143433f412d825a 0x9dc0c381e88467 0x7a6183822a830f 0x1242145c5090bed)) (q (w 0x25c1d4836503b6 0xb2628685fe83b7 0x190a0abc1570c95 0x131c3a542cb8596) (w 0x25c2b242e5888e 0x1a643b9431d89fa 0xf8a190c09b0d4e 0x1a8c378836708ca))))) (q (q (q (w 0x17140bb860f01fa 0x10343b981ff0b86 0xc96284864e81fb 0x2740ba831d0431) (w 0x90a18ec5f7098a 0x73410f82190d56 0x9b412b83210c6a 0x13d404d83b705b2)) (q (w 0x135c18e82990e86 0xe7c17680fe839b 0x6c1e480d70bb6 0x16b40af401b8c96) (w 0x100409b80ff8a52 0xd6424584d70bb6 0x77409980fe84af 0x13d4150820107fe))) (q (w 0x89407e40ff89ae 0x49c10382590c5a 0xe5429484b105fa 0x95c07f840707e6) (w 0xd64262864b0036 0xa840ef85e50c7e 0x17dc27a862f0c16 0xdc48b09ae))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(1,1053962173867958469),(3,128657491853445),(4,2072805),(5,12544348970109601751060),(6,8412674676494519394400),(7,128657491853377),(8,128657491853475),(9,1134996176338190460),(13,2821362805975045583061490141864003293984399424),(18,1139497023025184813),(19,12282175574),(20,824257698123489332),(23,31133566489232894897692717),(24,5704785945),(25,68916630931831453820067936),(26,117109062541376),(28,933438224939442465862746030097),(29,12913288357932669026334),(31,65288783485263500138414176),(34,12913288357932669026327),(35,6936682920978861400108),(36,110514207400032),(37,86321126219820),(38,56826413311320952409129004),(39,702640716170428461),(40,918813498284212269),(41,37782658497119950884544537),(42,513166747051290671220402105835452795265030),(43,7969952805529672941719),(46,11678236816),(47,20771398466877199747995272954974978054),(48,129755862401169),(49,1387210943368503321),(50,20771236202649517957442891528949252100),(54,8449514108801690927257),(57,122060287385696),(58,117111143047232),(60,11437512780695071793171),(61,284378443963218003460043724587975063337800819850543110),(62,100066363891861),(63,117659959255191),(66,84628054391811776824156179),(67,1387141674135920659),(70,12544200349672429297683),(71,1387155418501259283),(74,160630393045894718059925197096458960125956),(78,9371635095718481797165),(79,117110136316000),(83,8560118009299960111148),(88,117108257234972),(90,37782658501623551048917021),(92,28412966877252668214403097),(94,117110136283164),(96,999917878492004448),(99,421971238545365985725408102939545460326404),(100,8781713141308351840300),(101,11437512782895235981337),(102,4612140928723895885849),(104,93696104843584061894443039),(105,7951472123122296508295468504252434),(107,972895730300821651),(108,122060287844448),(111,76775202233721745701404768),(112,999917878961954963),(114,484582861833043451326195039580858118881284),(115,963870937719267480),(116,963870386419859607),(117,65289853400927772966289544),(119,2072702),(123,4612149944718035689517),(128,3837319117087701352484),(131,30528623901022121380716589),(132,8377363152123470751386303740526617),(133,8191327256759149731936),(134,88520954478620),(135,981886983952621701),(137,905324692453490846),(140,125908377215072),(141,118211795386464),(145,76168230300974483495166005),(146,102815277228076),(149,107598382910851808959569965),(150,16912908340),(156,954878033189175392),(157,95668317429856),(158,12544195846072802246685),(159,828762947891527816),(160,4650189992478368913418629255229568959832629254),(165,999917329072046176),(166,15369281580),(167,31435797948630255207292957),(168,62642262883220053145554774862628200513),(169,88521357631584),(170,88521357598816),(171,117661972496470),(172,2064511),(173,88521223315552),(174,88520954880096),(178,125906363785364),(179,128657491853511),(190,170159296342070068353503555246717845684228),(191,1387164214527172653),(194,12148056108),(195,6936741470522259316780),(196,31133049971385583589015577),(197,1135006622973837436),(200,1148528417710063712),(204,124824837894019089818902553),(205,810732049928732724),(206,11437373172956055093273),(208,11208515686),(210,13208332681419566948390),(211,12282290278),(212,100067035111527),(213,163421989087109479419942584324),(214,31435318328784587556536345),(215,8781695128561794490470),(220,1612349146651205702),(222,125908041465900),(225,54503053801821708906128880126399160388),(229,959370087072440384),(230,5132033968858287110918246180061237),(231,102816082649132),(232,846786653429897556466059370521),(233,1044961019913592985),(234,15906676780),(235,842259451914379308),(236,94912114352531835474862127),(237,309517654213067433175907999769),(239,16980025388),(240,90674638939347722522959908),(241,1693418337855938585),(242,103915728248876),(243,139104127500415),(244,905307644183969820),(245,8707709976289287110700),(246,8707655929794820931628),(247,130855642210348),(248,1806001730732261442),(249,217903743264660562530653118484),(250,1523770),(251,103915996815404),(252,130857454837965),(254,900820541056557159),(255,463926292661215268),(256,9372008967614943068263),(257,574467049787523849988632010848),(258,139648782508177),(260,128657491853439),(262,11363649248705267540013),(263,1044961021390299317),(264,11879702572),(266,15772459172),(267,1450028),(268,16979787800),(272,103916399468588),(273,3247009800328629886995),(275,8376927351593282970459234548105238),(276,309511609399357786510797807641),(277,689103524378181660),(278,138550947848245),(281,138553766740033),(283,4612154439521435623449),(284,13134568225872584286281),(285,139642205069367),(289,84118411411510),(291,1396149973036613654),(293,125908377215129),(295,1148556458075979900),(296,1638472),(299,626468390008766638443922776160),(302,7969817698090406273160),(305,15906480172),(307,15906725932),(309,1053969871523193037),(311,1135011022429716525),(312,9298226494919463764013),(313,139103791874092),(314,1053944579265749037),(315,11879563308),(316,130306758639660),(317,1387177408666705956),(318,1387177408666705940),(322,138542559174701),(323,1135006066506440749),(324,100617461858437),(325,2080833),(331,110513066549292),(332,16979828780),(333,15369535532),(334,103366375415852),(335,6789226067477725773868),(337,1135037413527871533),(338,851282596235280429),(339,130857722232876),(340,122610110759111),(344,140203571068972),(345,13134568228071808999492),(346,13423403111),(347,311980235037580650697946431494),(348,100617461481516),(349,1071986467646193708),(354,32644834507274264206811172),(355,1044961021390094432),(356,138548666179608),(357,116561655562312),(358,1135023664531472449),(359,30529029805961730265759748),(360,108312768168068),(361,129755861745708),(363,846818388839539144148914872342),(365,107598235323386771469148165),(366,7969822201690503454853),(368,1044961021390299300),(369,959366237305086017),(370,486445391383560228),(372,64685390486616308928651329),(374,99516876472384),(375,140203772420197),(376,7969930285883476680800),(377,1026932878649892996),(378,1026937276696404100),(379,130307497607301),(382,1144045712696524903),(383,118210990497894),(384,14362935495),(385,14362927207),(386,139102516748384),(388,30528070440149266311970841),(391,103366375415956),(393,767598994579615708725048229943),(394,1135008823070654518),(396,108863932899427),(397,1693418338057379913),(398,628950013222395437627252056109),(400,31132976130364993710759965),(402,15301861476),(404,959379432719794325),(409,1765436344710070278),(412,130857454641328),(414,11363757329598631878676),(415,33550126707739511895506948),(419,1648386740300103726),(420,93096623014043260987670553),(423,17114718310),(425,130855172620390),(426,3547417),(427,1387141124380139545),(428,14027432032),(429,76774833249270984768364640),(430,3837314614587719729177),(431,14027399264),(432,110514207752337),(438,8560320675682781962373),(440,31435797948646748888268820),(441,107598235323379625314517013),(449,1031440876323504260),(453,11363649248705133256724),(457,267425577109543161499457191961),(461,8191327264457341788313),(478,1396146124611698710),(481,119311441764448),(483,119311441666144),(484,119311441272928),(486,119311307448416),(487,119311307055200),(489,119310501748832),(495,119859250946199),(500,959369535504294012),(501,122610245099616),(502,140202699612256),(503,122610244640864),(504,140202699579488),(505,122609976205408),(506,140202699120736),(507,130857454583910),(508,129755862401120),(509,76774833289829770163634272),(512,122060287901792),(514,122060287508576),(515,122059750637664),(516,127556637737062),(517,118761215754336),(525,16912474176),(531,1387144423317872660),(533,13289054310),(535,125906229338259),(540,1067482319874031792),(541,131404995551334),(542,15638012006),(543,119),(544,1908838),(545,16040452198),(552,999917875270656096),(554,15772082278),(562,2211032737889233837254991509766148),(564,138546921316405),(578,999917328736526432),(585,828762947354427494),(588,12617996332616766644249),(591,104465887043686),(592,100617461874790),(605,2072641),(607,104465886789734),(614,8560320691077555454084),(616,31435871731112846156939289),(626,129208187142246),(631,905324142563459230),(633,14351864145614343290884),(636,1134996176338190401),(638,1693418338057363481),(639,206715098947657),(648,4353918045686252249124),(649,1751958535203815490),(650,468424944620576788),(651,104465886814352),(653,8456241210),(654,15089733908562725355524),(655,12819243169),(656,1148536116775272544),(657,103367511405016791560798230),(658,70125667436400930001584260),(659,463922444504809545),(660,1450142),(667,103366958029716727928602697),(668,1878065922376876082),(671,905324691111264392),(675,118211795656857),(679,3481901),(680,462800802524104501441175937416931626360838),(682,999917878961709203),(686,292185284737256998297772924948),(689,35667148997762394196836372),(692,3383611),(693,95668116070537),(694,11363577188362316259333),(695,11437841596249796960306),(696,2535558722513254117163049498812445),(697,1769972933713297474),(699,3514697),(700,15385147566806519881757),(701,100617461989524),(704,9297978736455878959163),(705,905324691983728793),(706,125908377215157),(708,968378385838825631),(709,3837319117088104030244),(711,1022571721747150195846537592854),(712,3383639),(715,89070240825408),(716,1693418337990156313),(719,1396149973036736534),(722,11363649242107862163485),(723,14362787959),(725,3383655),(727,855785646308335766),(729,14228119636),(732,122060287877216),(733,7416419867933875011680),(736,972888033585070176),(740,1148547661311639727),(741,16980418741),(744,129208187396277),(745,2072780),(746,3416445),(747,128657491853376),(748,1855547924642701337),(749,118761014427744),(750,4353927053985891147849),(751,13909259411126936436756),(755,968388279832666208),(756,14227767361),(758,1736788),(761,55617339931267281554931848),(762,31435797948633004120645677),(763,2080894),(769,117108257226848),(774,1032474637598514425730978979908),(777,309515538445246090846027489305),(784,11363577188362718978073),(793,1071986469257158752),(796,9371909872477470457952),(798,7969822189595405746312),(800,117111478550624),(806,8191318255606269411424),(811,6973594426273837523088),(813,95668317397088),(814,76168304069934186304077908),(826,84628054328761381772492817),(839,12544348970109601751108),(843,3416373),(845,841834894010688850359902347284),(846,16913072200),(847,228706338275416),(849,3416405),(850,107606942218116409842016276),(851,1387141674270367764),(852,3481957),(856,3383607),(857,3088695),(859,125906430894228),(861,3514709),(864,12544177830023884120084),(868,1031443076219478164),(869,3547445),(873,2393542229418190908026593388707860),(877,101715093749812),(878,1026939476592132296),(880,11878793260),(881,187474652233816),(882,1135006066506440733),(886,103366442524835),(888,3416421),(891,2190757759251544686370865824809028),(895,101167352012950),(903,117111478493317),(905,130307497607292),(908,103367511432038939215175750),(911,1044936279761002629),(912,129208187396260),(916,15975276702193544249352),(924,140203303501999),(926,1878069771338743868),(927,226506308231241),(929,1277980),(934,130855843995824),(939,846776246755074196),(940,125908578640077),(944,881506399096678750456002289700),(946,7969817686545936883848),(947,3837337146331765317661),(949,3837319117087835594788),(953,206715098931273),(954,138542559174685),(956,963819254229499929),(959,1044949476518174896),(961,982944340424173133789904551940),(966,140204644991034),(969,12147957893),(972,138548934582325),(982,16912228416),(983,2064481),(988,14497259541),(995,6653284013773808845578436851466244),(996,9297888682611179692156),(997,12618036868861838139465),(1006,959355791340642368),(1007,125357748199527),(1008,118761551470745),(1011,125357748953229),(1012,125908377100436),(1016,10404346509172259651611),(1020,968374536876777616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480438,get4 s2480438 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480438 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd6a07ec3d504ad 0xbd41a0804f040a 0x6c1c480fd0f26 0x73430f81df0542) (w 0xdbc28483250c86 0xd6427a87df056a 0x17dc26c82090916 0x5a4194401b89ae)) (q (w 0x6d40d88275047e 0x57c1fd40fd8376 0x37e26b80df079e 0x37c2a383c304ad) (w 0x12c417e805900b6 0x13d40ef82a101fa 0x16cc26e83590402 0x1364104848b0036))) (q (q (w 0x15a07ec4d70bee 0xe7c2ed811f01f2 0x37a02bc3c30236 0x12c417e805900b6) (w 0x13741ac82a5042e 0x6c2d980fd00ae 0x1364104848b09ea 0x15e15a84d70bee)) (q (w 0x9614c85090049 0x135c2fb801b00ae 0x122c23082008037 0xd7c26b85f70412) (w 0x119200dc4d90036 0x2400d405782ee 0x1a8c37881408037 0x7841a04059876e)))) (q (q (q (w 0xe6206fc2d5082e 0x192c17f83c707e6 0x1aec2a780df0d82 0x25c1a4855b0ab2) (w 0x14a422682190c86 0xc740ba809d0416 0x6c2208273096a 0x9b41048359064a)) (q (w 0x142430f84d909ea 0x16cc00484d70bee 0x176a04bc4d70bee 0x1b4a04ec35905e2) (w 0x18b4067823b044a 0x13140a1851f093e 0x8ec05c40df8bee 0x18e41f3849f0c5a))) (q (q (w 0xd6400d80df080e 0x2e632584d70776 0x12d4221809d078e 0xd6400d843d095a) (w 0x1d0c04982950c6a 0x31a06fc4f50542 0x5bc358856903b2 0x78c1b885c302ee)) (q (w 0x57c09984a10c5a 0x77c00d84c500e2 0xeec07685e50c7e 0x1d0c04984d70bee) (w 0x2e2063c2d9089a 0x12d406385290bce 0x24c06f86430882 0x18d413683590036))))) (q (q (q (q (w 0x13d41508743052a 0xd041e982f48173 0x86c109804f013a 0xa840ef83590f26) (w 0x142405c821909ea 0x136410480970bda 0x135c2fb8009064a 0x2e622084b4812f)) (q (w 0x13641048359012e 0x25e26b85f70036 0x4cc03e811b01d1 0xd6400d80b880fb) (w 0x135c2fb81e70ba6 0x113411d835c8173 0x190c31a864b0c5a 0x10240c985090c9e))) (q (q (w 0x12b2063c5f70952 0x86421580c70882 0x101c1e783c30552 0xc14004801b0816) (w 0x25c26e85d306b2 0x2e426b85f703ce 0x14a409984be818f 0x2e4063801b0a3e)) (q (w 0x84405b82a481bf 0xf3c019865b0702 0x137427a83050012 0x135c2fb81e7012e) (w 0x195a019c0c70172 0x3a62008381026e 0xd040f2801d009d 0x6840b4401d86fa)))) (q (q (q (w 0x85c15282750302 0xe1404082eb05a2 0xcb40af8131003a 0x3a4012807109ea) (w 0x1c406f803300fa 0xd6426e80b9018e 0x25c1b785d309ea 0x135c2fb801b03ce)) (q (w 0x762d782548037 0x10c259843b0389 0x96220835f0092 0x6a019c35f0965) (w 0x113418d401b89b6 0x1c61f58484809f 0x1f61fa82c30a01 0x20634e83bf0035))) (q (q (w 0x1d0a04bc01b0cc9 0xfc42fb40b98252 0x37e1498742818f 0x7b2074c2210e85) (w 0xab412440f98352 0xb41de85e081fb 0x1e0c117402b8056 0x9aa016c56d011e)) (q (w 0xd643bf40ff865a 0x2ec0548012823f 0x75c1f480128153 0xa0c16681250152) (w 0x9fc1408743045a 0x4943e480468153 0x12c0e78186808f 0x45c08a801300ba)))))) (q (q (q (q (q (w 0x1f24023804d024a 0x9b411681250152 0xa043a1828304fe 0x9fc14087430532) (w 0x19dc1f880d8808f 0xec4040804b8a1a 0x642026c3a30782 0x78c26a8665088e)) (q (w 0x1b2c27180628153 0x13410b80a90b9e 0x14242fb850d087e 0x14a2026c50f0036) (w 0x2a431882ef00fa 0x12c1d881f309aa 0x17140f18665079a 0x6c026838b0d2e))) (q (q (w 0x143428785090bee 0xc42f48047087e 0x12ec11981490122 0x143c00d867e809b) (w 0x9e42e4407d8a1a 0xfd41f6813b04ee 0xf341af80d90c82 0x19dc08480948123)) (q (w 0x170c20682b50a42 0x153421f866503c6 0x2562f886590002 0x25427082790561) (w 0x5c42e786cb010e 0x199418481e302f2 0x11c21f821f0122 0x1343a180310bd2)))) (q (q (q (w 0x1e34286828b09ae 0x143c286828b09ae 0xfcc1ce408780fa 0x138c2fb409181c6) (w 0x5fc31d8509012b 0x1f4287801b0a1a 0x1ce409d4087810e 0x11142fb835f0c82)) (q (w 0x78c26a85090cca 0x10fc04386970b8a 0x1d0c01885e90a1a 0x1f4287801b009a) (w 0x1994025828a809b 0x1341d183c10762 0x12e286850f0036 0x93a026c3ed0bed))) (q (q (w 0x17a422e84e101fe 0x14242fb804b0062 0x1d0a025c50d0976 0x117c10740878276) (w 0x2ee00d86528153 0x202071c2d50b81 0x2fc14440818782 0x3fe22d82e0817f)) (q (w 0x6f2030c21b00c1 0x11742e84109842e 0x1b60c6806c822b 0xb7208bc45d03a5) (w 0x131c2cc412584c2 0x42e1e9810a824f 0x34201fc25f007d 0x89407e40d189a6))))) (q (q (q (q (w 0x48e091879881fb 0x6ba094c3c10725 0x133c2ee41318882 0x50626782268277) (w 0x1a6a0b4c3b10359 0xa442b8416f876e 0x15626780548303 0x17da0a8c4cf02a1)) (q (w 0x13842fb418789be 0x68615e85f68323 0x17da0d4c34f0bed 0x128c2fb41ad893a) (w 0x6c616185f6835f 0x17da0dac2c10bed 0xfd42fb41bb857e 0x71628085f6837b))) (q (q (w 0x1d0a057c0af0e85 0x2b43a140a18142 0x56e0ad8742815b 0x1d0a0a9c1530e85) (w 0x4843a141cd83ee 0x30e08e80c28243 0x9ba0afc11d02bd 0x87c03d411d823a)) (q (w 0x73e0d484ac80f7 0xf3c32186130bf1 0x74e14683a3079a 0x13429484390005) (w 0x19042308401026e 0x6bc02e41d786be 0x6a4206813a83b3 0x1b8c1ba41dd892e)))) (q (q (q (w 0x78613382ba83bf 0xd820f2c5290e99 0x79e2948461023e 0x79c020811f0405) (w 0x11841af805d0a52 0xf1c0c4864a83cf 0x18b431a80c1044a 0xaac0d881bb026a)) (q (w 0x6260ad8406826b 0x1720ddc35f0909 0x101403981ed82a6 0x2b4050859680e7) (w 0x31c3e5864a8143 0x74432540ad87ce 0xbfc3bc82f905fe 0x7ce24b81c483a3))) (q (q (w 0x192a0fbc0b1070d 0xe8c1d38405018e 0x80e1f287668403 0x140c0d4843d0c65) (w 0xf0c063839c840b 0x8260d48352840f 0x82e283801b0835 0xd437f80fb027d)) (q (w 0xd63ee819f04be 0x6440c3816707ed 0x4fe00785d681f7 0x59e22081a7037d) (w 0x13340cfc0b7047d 0x11740e38583007a 0x5a61128168837f 0x77a0a5c0c70295))))))) (q (q (q (q (q (q (w 0x1bda0e3c4c906ca 0x12dc25c85ed05b2 0x1f603e864e83bf 0x11341db80590d3d) (w 0x83e37682e280b3 0xe0205cc7e70171 0x2e40fb4211817a 0x18ec15686528173)) (q (w 0x160431d42218626 0x125c0dc81a8844f 0x31c0a581c505f2 0x1a8c02b816e8373) (w 0x13542b185c506d2 0xb6422683dd06e2 0x199433f83b700b2 0x19642f88583037e))) (q (q (w 0x2dc33980af0106 0x19da02bc0a30316 0x158c20283650792 0x6fe1db82d9089a) (w 0x19940df83830cfd 0x84c0de81550216 0x2cc04180570a52 0x28c0c580b70ce6)) (q (w 0xf240de839a80af 0x98428780568147 0x9c31840578a12 0x194a059c4c90996) (w 0x94a02bc0b300ae 0x11040e740b3836a 0x6fe0d0825482ab 0xe442c783e703e5)))) (q (q (q (w 0x1acc12641f38556 0x132c1d880cf09aa 0x31c2dc86dc845b 0x2f411e422f8786) (w 0xf3c05880b88467 0x8ee18b80c08173 0x94c06281930281 0x81a0a0c1a1037e)) (q (w 0x6f408540dd81ba 0x75e0eb85c08343 0x101a11ec2d30086 0x152c0bd4249837a) (w 0x6420885510a26 0x1a9420f84190566 0x661db82d9089a 0x134074810f0241))) (q (q (w 0x2e43f382f3037a 0x43432085db080a 0x3a61e781f70162 0x17e432184690251) (w 0xaec13185d6821f 0x17402681af03c2 0xf340a9815b0802 0x712094c64106be)) (q (w 0x8642ff417b836a 0x16e02d81a08433 0x6860f081ef027d 0x61c0f0c191027d) (w 0x7be06383c30b72 0x4fc00182630681 0x13403381a1035a 0x19041af813702be))))) (q (q (q (q (w 0x19e0d7817a8007 0x4de13c804d0801 0x36c064417b8576 0x6441ce8279027e) (w 0x3260c383c9018e 0x19941af805b02f5 0x6c0648677075a 0x36c2c581f481b7)) (q (w 0x1904332417b812a 0x6c0d781dd0cb6 0x93623383468343 0x3a127c3cd0701) (w 0x1cf2007c191030e 0x1a3c378801907c2 0x1d8402f82d90d46 0x1b2c35186f10d1e))) (q (q (w 0x135411185cf0b8a 0x48c100844d05b2 0x18fc2f2810d0456 0x101a02fc43f09d2) (w 0x175c026818903da 0x12cc1338263035e 0x190c230835f05a6 0x17c2fc80cd030f)) (q (w 0x17e37085ed0c3e 0x62057c0af0ead 0x1bc4306868f07c2 0x6616c844d0d46) (w 0x171427e84ed03bd 0x13ac22683bb0032 0x2bc2fc863f0bca 0x6262f68185039a)))) (q (q (q (w 0x49c26582b90c59 0x2242b141df89fa 0x32c13487f10222 0x2261dd84cb044a) (w 0x18d4044829d0c59 0x7ac2a481c9012a 0x11ac236847303e2 0x15a435180190d1e)) (q (w 0x77c2e185c50d62 0x179422682d90312 0x2bc2fc83bb0c7e 0x61c2f68185039a) (w 0x17e03e86e100be 0x10fc22683b70ab9 0x8dc08585f88113 0x6a42eb8447009a))) (q (q (w 0x12cc1338263035e 0x190c1af846105a6 0xa3c04d86e10112 0x17b402f83e500fa) (w 0x15cc0b180d28113 0x130404c837302fa 0x4f4046846d08e6 0x1bc400c837506f6)) (q (w 0x170c2e286b10d46 0x3b412184cb09aa 0xb640e3863f0bca 0x6622683e5076e) (w 0x17e404985df03bd 0x113416c83b70032 0xf1c325401987ca 0x111c02685150802)))))) (q (q (q (q (q (w 0x17e40d485d70126 0xa5c259826704c6 0x190c230835f05a6 0xf9403e86e10032) (w 0x22430f85ed00be 0x132426582428033 0x226074801880bf 0x64c0e282d706a5)) (q (w 0x8b4067808d8556 0x26621f821d033a 0x39416a846d0565 0x14e40b88083070a) (w 0xb6c10f827b04fa 0x18b404a83190c6a 0x192c18081dd0132 0x164436586f1045e))) (q (q (w 0x170c2e785c50d62 0x190c040844d03c6 0x179404485f90252 0x6430f843f00fa) (w 0x2660d180b28113 0x11340d480330c85 0xcf2019c445088e 0x13542e786cb0f72)) (q (w 0xfa057c43f075a 0x97c01a803f8132 0x192c057862d0167 0x641e78307045e) (w 0x187c04486e10066 0x8f432140af80fa 0x2be00c83cf015e 0x173c365809500c5)))) (q (q (q (w 0xcc32583b109aa 0x2bc2fc86e103de 0x1f430f843f0112 0x73412040638032) (w 0x18c0c28019017a 0x2be130819e8113 0x8940ce808d0459 0x164435880cf0a36)) (q (w 0x13241d884d50b86 0xc1c180864b03ba 0x39c0558596811b 0x1002055c0bf0af6) (w 0x190c1e6835f0006 0xcc055862d011a 0x2bc2fc86e103de 0x18c0c2801900fa))) (q (q (w 0x1e2001c0bb0112 0x110416781c30326 0x1a3c11c841907c2 0x1bc4306857702de) (w 0x173436d86b10d46 0x5d40bb85c30b8a 0xedc28884d502d6 0x17c2f2844d05b2)) (q (w 0x66115807d08ea 0x47c0d6827107f1 0x16c2e081e50a52 0xf4c021846106be) (w 0x641f280590c86 0x18fc2f2807d09d2 0x17b405d805f0006 0x69c1a940198c5a))))) (q (q (q (q (w 0x135402a81dd00b3 0x17943218301089a 0x1561d3838900fa 0x97402d82ed0225) (w 0x10c0f480b50c3e 0xc03e805507a6 0x9c1d3825f00be 0x6605d85ed0032)) (q (w 0x6a427283390bad 0x8bc00c405f8882 0x167c15581b880c7 0x16942a986b10b56) (w 0x81c062861f043a 0x27c00c40798c96 0x192a03cc0790113 0x41c30f406380c6))) (q (q (w 0x43405c826d0fc2 0x23632183cf00fa 0x2340a780890c3d 0x190c2268063075a) (w 0x18b400c800300fa 0x43411d81f680c7 0x31c0a58079079e 0x64001807d0c96)) (q (w 0x102a03cc0630c5a 0x1fc090805100d2 0x7dc387810505be 0x10c1e7810d0162) (w 0x11d4071812a80a3 0x1aa402183cf0176 0x18b410e85a50ab2 0x18c03c838900a2)))) (q (q (q (w 0x1f436d80030032 0x1a602d81e480a3 0x1e6223835f0352 0x146031807d00a2) (w 0x3dc02d85290049 0x96316801b0ca6 0x9430f80b701d5 0x18c0288043079e)) (q (w 0x2cc00c800300fa 0x19200cc019079e 0x5bc306841902ee 0xeec23a868f0a22) (w 0x1bc435182d9089a 0x2ec012c1e30b8a 0x31c0dd40518bca 0x164401985d880c7))) (q (q (w 0xf9c0de84990a52 0x7640f240658996 0x194326815302b6 0x190c031864b06be) (w 0x18b426585ed00a2 0x1f400180190bf2 0xc7c19d85d680c7 0x6a415184e50262)) (q (w 0xd7c223820503a2 0x164c2e284fd08c2 0x194c23a80630af2 0x132c2f680510c86) (w 0xc00c85f90c5a 0x792028c01b00fa 0x6a4320835f02a6 0x5d407b810f00c7)))))))) (q (q (q (q (q (q (q (w 0x17a032c65308ea 0x1341c8852905f6 0xd4a02fc3e7037a 0x66412382fb0326) (w 0x164402f81c50556 0x78c0ee85c30d62 0xec426586430602 0x93c02fc64b019e)) (q (w 0x19430f80bd0236 0x18b42fc800300fa 0x19600d80510032 0x57c02081d700c1) (w 0xd7c3208401037a 0x1f40f7805f079a 0x14400c862d0bf2 0x6f4326404180ca))) (q (q (w 0x79c138405182a6 0xfe40d681af0352 0xd7c028852903ca 0xc32584c900aa) (w 0x1462f680410032 0xd4c1cb81b500e5 0x69c250849f0352 0x9406684c70c3e)) (q (w 0x9606385ed0bca 0x31c01281bb0c85 0x17e4001807d00a2 0x9632980410032) (w 0x92028c1b10b11 0xb9403140258036 0x194c23a8175021e 0xd6419d815480ab)))) (q (q (q (w 0x5ac1e682f305ca 0x2fc0558381070a 0xec402a861f017a 0x10400c85f90c96) (w 0xc3298475004a 0x19c039405580fa 0x10402a80c70786 0x192a012c01b004a)) (q (w 0xbb2029c5f900a6 0x190c1e384ef01c2 0x14429480330302 0x187c12d8053018e) (w 0x2ec2fc83bb016a 0x64001807d0bda 0x9c2028c0250082 0xd7c0e78213013a))) (q (q (w 0x190c222803308aa 0x74c30982c505ca 0x10400c85f902ea 0xa4403e847500a2) (w 0xce00180250ca6 0x72c029c0950239 0xec4019861f04b6 0x642fc80030c96)) (q (w 0x7bc02880250082 0x9e2001c01b00a2 0x7740a882a70322 0x113400cc4d5074e) (w 0x4dc1fc40258cca 0xce10b83d306be 0x143433b83a7004a 0x132400c40258b4e))))) (q (q (q (q (w 0xcc332844d074e 0x17b401280270a1a 0x9628682188033 0x64020c5ed0062) (w 0x1460ae84508033 0x6a402e82b50145 0xcc0648051035e 0x6428683c9018e)) (q (w 0xc4012807d0006 0x1a200cc0030bda 0x1434001403186be 0x17d403c866480a3) (w 0x18c40968287020e 0x77422083f680ab 0xc1c16c8301005e 0x6bc0f2405d8cee))) (q (q (w 0x16ec31e865b06be 0x17433283d30086 0xe9c02a826100ae 0xc0402c405d8cee) (w 0x16618381ff03ba 0x12402d83030925 0x5d402c86650086 0xa612f86770052)) (q (w 0xb64180802f0855 0x14fc0094059860e 0x10c092825d0eca 0x196c02c866507a6) (w 0x17412f80290132 0x1f400180510cee 0x62c02b823e8053 0x15541db805504c2)))) (q (q (q (w 0xe2401383c9018e 0x16406c866480b3 0xa406383c900a2 0x642f6800300fa) (w 0x6600d80030082 0x934132402981d2 0x82420681970276 0x18ec11380fd0326)) (q (w 0x22c28e85b7012a 0x1ac42b486cb0462 0x170c2e7817102f2 0xc041d684d50ed6) (w 0x11c26582450cee 0x11342f88659043a 0xad40d440598cca 0xcc02c814b0192))) (q (q (w 0x1f402886290052 0x6e2014c0190006 0x16626582070ade 0x684018c0310cc9) (w 0x15402c8677075a 0x154c35885ab0a1a 0xa4096820d043a 0xc122801900fa)) (q (w 0x15604f80188053 0x97c1e780b1007d 0x4ec045833e807f 0x1b2c0b38427034a) (w 0x5ac0b881790b56 0x13540bd85c30b9e 0x254226831903ea 0x684332830101b6)))))) (q (q (q (q (q (w 0x37401f82170066 0x1964318825f004e 0x10fc1e7807d00a2 0xa40cd80470032) (w 0xc2019c00300aa 0x5fc34b85c5009e 0x9c0d0809503ea 0x66c019850d0c62)) (q (w 0x1f402a843f0052 0xc3a014c0190006 0xb22018c25b041e 0x1002014c0030052) (w 0xd7c0d481e5037a 0x6dc19c800c8067 0x8cc120818b0366 0x170c358822101be))) (q (q (w 0x19dc26581e303ba 0x12c31480bd0236 0x6401480ed00a2 0x1992006c07d0006) (w 0x18a405e800d049e 0xc014804b00a2 0x254110400d8032 0x19940f185c30d62)) (q (w 0x1ca201fc4cb01da 0x135419185cf006e 0xd7c01984470606 0x33c01f83cd08c2) (w 0x5240f786770762 0x642658051001a 0x36001802900fa 0x1282019c2e90af5)))) (q (q (q (w 0xbc090832b07be 0xb543f382f30cca 0x46c1c283cd0cee 0x73410880df010e) (w 0xc405f807d017a 0x1bc03580c0805f 0x2443fc82e3053e 0x15ec06382070786)) (q (w 0x26407681850066 0xc404c802f00a6 0x1443148631062a 0xc014804b001a) (w 0x1eb4001c01b0032 0x342878002801b 0x36283800381de 0x3400185090175))) (q (q (w 0x48a001c0030a06 0x6c314400d821a 0xa60c680028033 0xa017c45d0005) (w 0x10a4001403183aa 0xfe2118002806f 0xa023c4870005 0x116c001404f85ce)) (q (w 0x14e0c7800280a3 0xa02ac1830005 0x11fc0014059884a 0x26004800280b7) (w 0xa02ec5cb0005 0x1c84001405f899a 0x18e2c2800280c3 0xa032c29b0005))))) (q (q (q (q (w 0x59400140698212 0x1be3f4800280d7 0xa039c2f70005 0x92c00140798d92) (w 0x1fe1b6800280fb 0xa044c42f0005 0x464001408b822a 0x2460fc8002811b)) (q (w 0xa036c06d0005 0x2a40014095822e 0x27e0a68002813b 0xa051c2c70005) (w 0x85400140a98d6e 0x2ce3898002815f 0xa05ac7590005 0xb5401b400381fe))) (q (q (w 0x2fe00487ae8173 0x11040d4809101f5 0x24605f801b02b2 0x1e2022c0450a45) (w 0x30a03cc3cd017a 0x51c33a40218042 0x30e00d86768183 0xada022c0450e31)) (q (w 0xe4401c8197025e 0x32606784d10332 0xbec0b480cf03e5 0x2442c8844b098e) (w 0x336284820a8197 0xfa037c0bd00dd 0x34e018802f013e 0x32206cc0090f59)))) (q (q (q (w 0x112c26385e50196 0x49c2e1859105f6 0x1d401b40c98122 0x14a4043824880eb) (w 0xd4425a80cb8426 0x112c03a82d5061a 0xad40a5864b05f6 0x1d6048808d0c86)) (q (w 0x1d4023805b03c1 0x17e40468081005e 0x49c2e68577019a 0x17e406c808d0c86) (w 0xd5c28d40758122 0x24409385cf0d96 0x187c01480aa81b7 0x324316807501b6))) (q (q (w 0x204321814b0c96 0x33406c808d056a 0x193203ac0910bf2 0x6bc0268071010e) (w 0x28c259805b027e 0x3341af80cb096a 0x1b2c310851a809b 0x13416587730b9e)) (q (w 0x17b42fc861f050a 0x13604880cd0036 0x78201fc029007d 0x134045803f008e) (w 0x36403a80d3005e 0x74316403f819a 0x50c09981570452 0x4d42008407078e))))))) (q (q (q (q (q (q (w 0x17b41dd8529037a 0x187c1af80cd0bf2 0x1c40ab401d8122 0x11ac02d813f03b6) (w 0x187c00e84b50146 0x1442f683e50bf2 0xc0f0401d86be 0x33400e808b0052)) (q (w 0x7ec19940038522 0xc2c0a28433086e 0xe8406280f301e2 0x11e423884bd0ae6) (w 0x3041bd800b06ee 0xd543518579018e 0x173c2e281570b56 0x112c3b985150b86))) (q (q (w 0xf9400182cb056a 0x36405d803f0126 0x34c03a85ed0776 0x17e42f2863f019a) (w 0x1434001c091098e 0x7628780028017 0xc10c804b0031 0x66001850d003a)) (q (w 0x18ec318822702d1 0x199433b844b00d6 0x1bc004811b0016 0x7400c80bd00f2) (w 0x6aa01fc0910006 0x65c1578085002e 0x3d40788039032a 0x33c268819906aa)))) (q (q (q (w 0x196431885c30b9e 0x112c09382fb0be2 0x52404b80c30036 0xad40a580330122) (w 0x64066802900c6 0xc01f800b003a 0x2d4007400b8122 0x2c1d18003019a)) (q (w 0xa005c003004a 0x3b4001c00b0082 0x5cc00b82348017 0x3e00583110f8e) (w 0x5e001807d0c85 0x6600182610151 0x2fc301401d816e 0x13fc32540258006))) (q (q (w 0x140c34b814b0b8a 0x2c401a862d067a 0x2fc32980250106 0x1f415a80170c3e) (w 0x5e00480030122 0x13fc33b40338a1a 0x142434b814b0b8a 0x25c04a86310d4e)) (q (w 0x20c1b780330cba 0x2c400b86e5014a 0x2fc04682b5004a 0x6c09680030122) (w 0x5e001801d017e 0x3e40e0401b8bda 0x24404f803d003e 0x4e4034401d8006))))) (q (q (q (q (w 0x1943d7801d003f 0x5c018802f042e 0x29c168401d8012 0x85c032825f012a) (w 0x7600e8003005e 0xf41e9804f0b81 0xbec02240258006 0xf24003864b07ae)) (q (w 0x101c202859d06b2 0x164436580ad005a 0xc842e185cf021a 0x9432183b70ee6) (w 0x131c029850300c2 0x18b410e85e50c7e 0x1e00180910036 0x12420080c70605))) (q (q (w 0xc048835f07a6 0x154281805f0063 0x7401780070b2e 0xa1432980170a16) (w 0x1492003c01d025a 0xc1e98043004a 0x17ac358873e804b 0xae048801b0056)) (q (w 0x4341e480c70809 0x1cc01b40338006 0x3c02282d507ae 0x14b4019867705f6) (w 0xb4047859d09e6 0x5b42c886cb0aee 0x1dac2e185cf0b9a 0xc8410e801500a6)))) (q (q (q (w 0x4c22583b70ee6 0x143404b86590c62 0xa1426380250056 0x24400d802f0a12) (w 0x3c05980b88027 0x13cc01d852d07ae 0xbec06885370b3a 0x19dc016808f06ca)) (q (w 0x1ac42c886cb0aee 0x173c2e6803302e6 0x1dcc190876b0b86 0x25c10e844b076e) (w 0xac28686590c62 0x4c0b080550062 0x2442848285005e 0x4b4003850f0036))) (q (q (w 0x6c428b4013803a 0x165c03f85290436 0xbc12f80950a0a 0x5600186530026) (w 0x84c294865b0be5 0x2542cb803d00fe 0x54001802f04be 0xf427c40158026)) (q (w 0x148c32d80c50206 0x170c1f3859100ce 0x94426a852705f6 0xc41b283a703fa) (w 0x131c013825f012a 0x6c001850f0a12 0x2400980150122 0x12ac32d8248802b)))))) (q (q (q (q (w 0x140c01b81a30a52 0x84011871f00fe 0x97c04a80a10b2e 0x1eb43298015005e) (w 0x1e00b8003000e 0x3600187750019 0x1b2c28684270c75 0x13542e185cf0282)) (q (w 0xc41d381fd04a2 0x6c263802704be 0x142400ec0030122 0x1c2878013025a) (w 0x1e00480150106 0x4e00b801f00c9 0xedc3b5816b00bd 0x140c01886430896))) (q (q (w 0x187c00380050c5a 0x5c048801b005e 0x18d4155807a802b 0x15a436585d504aa) (w 0x170c2e785c5037e 0x131c10184d50a06 0x2c1d385e50c7e 0x7f400980910036)) (q (w 0x97c1c483030092 0x3400a80d5004e 0x187c00380050f5a 0x2e04880030ca6) (w 0x3600183c901ad 0x143c00380050025 0x2cc01b40058016 0x3c02282d507ae)))) (q (q (q (w 0x13cc000852d0b36 0x5cc2c886cb0aee 0x173c2e6816b02da 0x1dcc17d81010b86) (w 0x19dc10e844b076e 0x3432c8631012e 0xc415a850d0056 0x142403b84c7005e)) (q (w 0xa1c09680910036 0x2c2878007000a 0x6c42b581028003 0x26c04c8255021a) (w 0xc00e825f0106 0x35409685090036 0x1c005850f0002 0x17a000c0090006))) (q (q (w 0x2240014005802e 0x263c98002800f 0xa005c06d0005 0x15c001400d8216) (w 0x441f7800c8007 0xb4428582130a52 0x164001800b013a 0x2400c805d000a)) (q (w 0x1c014802f015e 0xd30002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h84 h96 h110 h120 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1165 71),(R (R Z2482 u110 110) u128 128),Z3959⟩,⟨(R (R Z436 u89 89) u105 105),Z1512,(R u120 Z2781 120),Z4157⟩,⟨Z588,Z1813,(R (R Z3262 u123 123) u128 128),Z588⟩,⟨(R u84 Z892 84),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3666,(R u84 Z892 84)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1244 57),(R (R Z2588 u113 113) u122 122),Z4021⟩,⟨Z467,Z1545,(R u120 Z2839 120),Z467⟩,⟨(R Z700 u110 110),Z1868,Z3331,(R Z700 u110 110)⟩,⟨(R u84 Z947 84),(R (R Z2222 u105 105) u123 123),Z3763,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1339 u89 89) u122 122),(R Z2643 u113 113),(R Z4066 u96 96)⟩,⟨Z487,Z1597,(R u57 Z2928 57),Z487⟩,⟨(R u71 Z751 71),(R Z1957 u110 110),Z3433,(R u71 Z751 71)⟩,⟨(R u84 Z1019 84),(R u60 Z2243 60),Z3854,(R u84 Z1019 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u84 Z1434 84),(R u120 (R u84 Z2692 84) 120),Z4105⟩,⟨Z535,Z1750,(R u125 (R u121 Z3143 121) 125),Z535⟩,⟨Z811,(R u120 Z2056 120),Z3574,Z811⟩,⟨Z1102,Z2346,Z3905,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1175 71),(R Z2486 u128 128),(R Z3965 u96 96)⟩,⟨Z444,Z1516,(R u120 Z2792 120),Z444⟩,⟨Z596,Z1821,(R u64 (R u60 Z3271 60) 64),Z596⟩,⟨(R u84 Z903 84),Z2170,Z3708,(R u84 Z903 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1253 57),(R Z2593 u122 122),Z4032⟩,⟨Z473,(R Z1552 u96 96),(R u120 Z2892 120),Z473⟩,⟨(R Z704 u110 110),(R u101 Z1890 101),Z3339,(R Z704 u110 110)⟩,⟨Z969,Z2227,Z3782,Z969⟩⟩,⟨⟨Z289,(R Z1363 u28 28),Z2650,(R Z4070 u96 96)⟩,⟨Z497,(R u37 (R u1 Z1666 1) 37),(R u60 (R u57 Z3002 57) 60),Z497⟩,⟨Z770,(R u37 (R u7 Z1974 7) 37),Z3446,Z770⟩,⟨Z1023,Z2256,Z3861,Z1023⟩⟩,⟨⟨(R u71 Z364 71),(R Z1472 u61 61),(R u101 Z2729 101),Z4128⟩,⟨Z544,Z1755,Z3158,Z544⟩,⟨(R (R Z859 u89 89) u113 113),(R u57 Z2074 57),Z3589,(R (R Z859 u89 89) u113 113)⟩,⟨Z1123,Z2406,Z3914,Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1212 120),(R u57 Z2497 57),Z3999⟩,⟨Z452,Z1520,Z2796,Z452⟩,⟨(R Z621 u5 5),Z1842,Z3317,(R Z621 u5 5)⟩,⟨Z915,Z2195,Z3716,Z915⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1311 u28 28) u58 58),Z2610,Z4048⟩,⟨Z479,Z1564,(R (R u120 Z2909 120) u128 128),Z479⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),Z3382,(R u71 Z733 71)⟩,⟨(R u84 Z1003 84),(R u60 Z2233 60),Z3813,(R u84 Z1003 84)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1388 u89 89),Z2676,(R Z4074 u96 96)⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R u57 Z3014 57),Z512⟩,⟨Z785,Z2011,Z3534,Z785⟩,⟨Z1054,Z2264,Z3866,Z1054⟩⟩,⟨⟨(R u71 Z368 71),Z1502,Z2762,Z4132⟩,⟨(R Z569 u28 28),Z1760,(R (R Z3183 u58 58) u61 61),(R Z569 u28 28)⟩,⟨Z873,Z2122,Z3619,Z873⟩,⟨Z1128,Z2414,Z3935,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1224 120),(R Z2562 u58 58),Z4016⟩,⟨Z458,Z1535,(R Z2830 u56 56),Z458⟩,⟨(R Z649 u69 69),Z1847,Z3322,(R Z649 u69 69)⟩,⟨(R Z938 u20 20),(R (R Z2217 u105 105) u123 123),Z3724,(R Z938 u20 20)⟩⟩,⟨⟨Z159,Z1331,Z2627,Z4055⟩,⟨Z483,Z1590,(R u57 Z2921 57),Z483⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),Z3388,(R u71 Z742 71)⟩,⟨(R u84 Z1012 84),Z2238,Z3830,(R u84 Z1012 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1393 u89 89) u123 123),(R u84 Z2683 84),Z4099⟩,⟨Z525,Z1726,(R u125 (R u121 Z3136 121) 125),Z525⟩,⟨Z797,(R u120 Z2051 120),Z3568,Z797⟩,⟨Z1083,(R u101 Z2317 101),Z3876,Z1083⟩⟩,⟨⟨(R u1 Z389 1),Z1506,Z2773,Z4146⟩,⟨Z573,Z1765,(R u125 Z3251 125),Z573⟩,⟨Z884,(R Z2141 u58 58),Z3658,Z884⟩,⟨(R u7 Z1146 7),Z2432,(R Z3945 u96 96),(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1167 71),(R Z2483 u110 110),Z3961⟩,⟨Z440,Z1513,(R u120 Z2783 120),Z4160⟩,⟨Z593,Z1814,(R u64 (R u60 Z3265 60) 64),Z593⟩,⟨(R u84 Z894 84),(R (R Z2167 u105 105) u122 122),Z3670,(R u84 Z894 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),(R (R Z2589 u113 113) u122 122),Z4022⟩,⟨Z469,Z1546,(R u120 Z2841 120),Z469⟩,⟨(R Z701 u110 110),Z1869,Z3333,(R Z701 u110 110)⟩,⟨(R u84 Z948 84),Z2223,Z3776,(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1340 u122 122),(R (R Z2644 u113 113) u123 123),(R Z4067 u96 96)⟩,⟨Z491,Z1598,(R (R (R u57 Z2929 57) u58 58) u61 61),Z491⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),Z3434,Z758⟩,⟨(R u84 Z1020 84),Z2250,Z3858,(R u84 Z1020 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1447,(R u37 Z2703 37),Z4108⟩,⟨Z538,Z1752,(R u125 (R u121 Z3144 121) 125),Z538⟩,⟨(R u1 Z814 1),(R u120 Z2057 120),Z3577,(R u1 Z814 1)⟩,⟨Z1113,Z2347,Z3908,Z1113⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,(R (R Z2487 u110 110) u128 128),Z3967⟩,⟨Z446,Z1517,(R u120 Z2793 120),Z446⟩,⟨Z597,Z1822,(R u64 (R u60 Z3276 60) 64),Z597⟩,⟨(R u84 Z904 84),Z2191,Z3710,(R u84 Z904 84)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1254 57),Z2594,Z4033⟩,⟨Z476,Z1553,(R u120 Z2901 120),Z476⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),Z3341,(R u7 Z722 7)⟩,⟨(R u84 Z997 84),Z2228,Z3784,(R u84 Z997 84)⟩⟩,⟨⟨Z290,(R Z1364 u28 28),(R u60 Z2655 60),(R Z4071 u96 96)⟩,⟨Z499,(R u37 (R u1 Z1672 1) 37),(R u60 (R u57 Z3003 57) 60),Z499⟩,⟨Z771,(R u101 (R u71 Z1997 71) 101),Z3488,Z771⟩,⟨Z1025,Z2258,Z3862,Z1025⟩⟩,⟨⟨(R u71 Z365 71),(R Z1494 u89 89),Z2753,Z4129⟩,⟨Z545,Z1756,(R u64 Z3173 64),Z545⟩,⟨Z864,(R u57 Z2076 57),Z3591,Z864⟩,⟨Z1124,Z2409,Z3915,Z1124⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 (R u84 Z1215 84) 120),Z2541,Z4001⟩,⟨Z453,Z1532,Z2799,Z453⟩,⟨Z626,Z1843,Z3318,Z626⟩,⟨Z917,Z2201,Z3718,Z917⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1313 u58 58),Z2615,Z4049⟩,⟨Z480,Z1565,(R (R u120 Z2910 120) u128 128),Z480⟩,⟨(R u71 Z736 71),Z1905,Z3384,(R u71 Z736 71)⟩,⟨(R u84 Z1007 84),Z2234,Z3823,(R u84 Z1007 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1389 u89 89) u123 123),(R u84 Z2677 84),(R Z4077 u96 96)⟩,⟨Z515,(R u101 (R u65 Z1698 65) 101),(R u57 Z3015 57),Z515⟩,⟨Z788,(R Z2035 u56 56),Z3563,Z788⟩,⟨(R Z1073 u69 69),Z2267,Z3868,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),Z1503,Z2770,Z4138⟩,⟨(R Z570 u28 28),Z1761,(R u125 Z3193 125),(R Z570 u28 28)⟩,⟨Z881,Z2126,Z3620,Z881⟩,⟨(R u7 Z1135 7),Z2415,Z3936,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 (R u84 Z1227 84) 120),(R Z2563 u58 58),Z4017⟩,⟨Z459,Z1536,(R u120 Z2833 120),Z459⟩,⟨(R Z651 u69 69),Z1852,Z3324,(R Z651 u69 69)⟩,⟨(R Z940 u20 20),(R Z2218 u105 105),Z3752,(R Z940 u20 20)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1336 u89 89) u122 122),Z2639,Z4063⟩,⟨Z484,Z1591,(R u57 Z2922 57),Z484⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),Z3412,(R u71 Z745 71)⟩,⟨(R u84 Z1014 84),(R u60 Z2239 60),Z3833,(R u84 Z1014 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1422 84),(R u120 Z2685 120),Z4100⟩,⟨Z526,Z1728,(R u125 (R u121 Z3137 121) 125),Z526⟩,⟨Z799,Z2052,Z3569,Z799⟩,⟨Z1089,Z2335,Z3881,Z1089⟩⟩,⟨⟨(R u1 Z392 1),Z1507,(R Z2776 u56 56),Z4151⟩,⟨Z574,Z1773,(R u125 Z3252 125),Z574⟩,⟨(R Z885 u20 20),(R Z2143 u58 58),Z3661,(R Z885 u20 20)⟩,⟨(R u7 Z1148 7),Z2434,Z3948,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1172 71),(R (R Z2484 u110 110) u128 128),Z3962⟩,⟨Z441,Z1514,(R u120 Z2790 120),Z4161⟩,⟨Z594,Z1817,(R u64 Z3267 64),Z594⟩,⟨(R u84 Z901 84),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3689,(R u84 Z901 84)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),(R (R Z2591 u113 113) u122 122),Z4025⟩,⟨Z470,(R Z1547 u96 96),Z2858,Z470⟩,⟨(R Z702 u110 110),Z1870,Z3335,(R Z702 u110 110)⟩,⟨(R u84 Z950 84),Z2225,Z3778,(R u84 Z950 84)⟩⟩,⟨⟨Z247,Z1341,Z2647,(R Z4068 u96 96)⟩,⟨Z493,(R u64 Z1616 64),(R u60 (R u57 Z3000 57) 60),Z493⟩,⟨Z759,(R u37 (R u7 Z1971 7) 37),Z3437,Z759⟩,⟨(R u84 Z1021 84),Z2253,Z3859,(R u84 Z1021 84)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1469 u61 61),(R u37 Z2712 37),Z4112⟩,⟨Z540,Z1753,(R u125 (R u121 Z3149 121) 125),Z540⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),Z3578,(R u65 Z840 65)⟩,⟨Z1116,Z2348,(R Z3909 u96 96),Z1116⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,(R u57 Z2490 57),Z3978⟩,⟨Z447,Z1518,(R u120 Z2794 120),Z447⟩,⟨Z598,Z1839,(R u64 (R u60 Z3277 60) 64),Z598⟩,⟨(R u84 Z905 84),Z2193,Z3712,(R u84 Z905 84)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1288,Z2597,(R Z4035 u96 96)⟩,⟨Z477,Z1554,(R (R u120 Z2906 120) u128 128),Z477⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),Z3351,(R u7 Z723 7)⟩,⟨(R u84 Z1001 84),(R u60 Z2231 60),Z3789,(R u84 Z1001 84)⟩⟩,⟨⟨Z293,(R Z1365 u28 28),(R u60 Z2661 60),(R Z4072 u96 96)⟩,⟨Z500,(R u37 (R u1 Z1677 1) 37),(R u57 Z3012 57),Z500⟩,⟨Z774,(R u101 (R u71 Z1999 71) 101),Z3500,Z774⟩,⟨Z1032,Z2260,Z3863,Z1032⟩⟩,⟨⟨(R u71 Z366 71),Z1500,Z2758,Z4130⟩,⟨Z546,Z1758,(R u64 Z3174 64),Z546⟩,⟨Z869,(R u57 Z2080 57),Z3610,Z869⟩,⟨Z1125,Z2411,Z3916,Z1125⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1220 84),Z2544,(R Z4002 u96 96)⟩,⟨Z455,Z1533,Z2804,Z455⟩,⟨Z628,Z1844,Z3319,Z628⟩,⟨Z932,Z2203,Z3721,Z932⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1314 u28 28) u58 58),Z2616,(R Z4050 u96 96)⟩,⟨Z481,Z1566,(R (R u120 Z2911 120) u128 128),Z481⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),Z3385,(R u71 Z739 71)⟩,⟨(R u84 Z1009 84),(R u60 Z2235 60),Z3824,(R u84 Z1009 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1390 u89 89) u123 123),(R u120 Z2679 120),(R Z4078 u96 96)⟩,⟨Z522,Z1712,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z522⟩,⟨Z791,Z2048,Z3564,Z791⟩,⟨(R Z1075 u69 69),(R Z2273 u124 124),Z3874,(R Z1075 u69 69)⟩⟩,⟨⟨Z386,Z1504,Z2771,Z4139⟩,⟨(R Z571 u28 28),Z1762,(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z571 u28 28)⟩,⟨Z882,(R Z2138 u58 58),Z3651,Z882⟩,⟨(R u7 Z1139 7),Z2418,Z3937,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1239 57),(R Z2565 u58 58),Z4018⟩,⟨Z460,Z1543,(R u120 Z2834 120),Z460⟩,⟨Z652,Z1865,Z3327,Z652⟩,⟨(R u84 Z944 84),(R (R Z2219 u105 105) u123 123),Z3753,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1337 u89 89) u122 122),(R (R Z2641 u113 113) u123 123),Z4064⟩,⟨Z485,Z1592,(R u57 Z2926 57),Z485⟩,⟨(R u71 Z746 71),(R u101 Z1938 101),Z3424,(R u71 Z746 71)⟩,⟨(R u84 Z1017 84),(R u60 Z2240 60),Z3835,(R u84 Z1017 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1423,(R u120 (R u84 Z2686 84) 120),Z4101⟩,⟨Z529,Z1732,(R u125 (R u121 Z3138 121) 125),Z529⟩,⟨Z802,(R u120 Z2053 120),Z3570,Z802⟩,⟨Z1097,Z2336,Z3898,Z1097⟩⟩,⟨⟨(R u65 Z415 65),Z1508,(R Z2777 u56 56),Z4152⟩,⟨Z576,Z1791,(R u125 Z3253 125),Z576⟩,⟨(R Z887 u20 20),Z2158,Z3663,(R Z887 u20 20)⟩,⟨(R u71 Z1158 71),Z2435,Z3952,(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u71 Z1174 71),(R (R Z2485 u110 110) u128 128),Z3964⟩,⟨Z443,Z1515,(R u120 Z2791 120),Z4167⟩,⟨Z595,Z1818,(R u64 (R u60 Z3270 60) 64),Z595⟩,⟨(R u84 Z902 84),(R (R Z2169 u110 110) u122 122),Z3707,(R u84 Z902 84)⟩⟩,⟨⟨Z87,(R u57 Z1251 57),(R (R Z2592 u113 113) u122 122),Z4028⟩,⟨Z472,(R Z1550 u96 96),(R u120 Z2889 120),Z472⟩,⟨(R Z703 u110 110),(R u37 (R Z1888 u5 5) 37),Z3337,(R Z703 u110 110)⟩,⟨(R u84 Z952 84),(R u60 Z2226 60),Z3780,(R u84 Z952 84)⟩⟩,⟨⟨Z287,(R Z1362 u28 28),(R u60 Z2649 60),(R Z4069 u96 96)⟩,⟨Z496,(R Z1627 u28 28),(R u60 (R u57 Z3001 57) 60),Z496⟩,⟨Z769,(R u37 (R u7 Z1973 7) 37),Z3439,Z769⟩,⟨(R u84 Z1022 84),Z2254,Z3860,(R u84 Z1022 84)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1470 u61 61),(R u37 Z2716 37),Z4113⟩,⟨Z541,Z1754,(R u125 (R u121 Z3150 121) 125),Z541⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),Z3579,(R u65 Z849 65)⟩,⟨Z1120,Z2382,(R Z3910 u96 96),Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1209 84),(R u57 Z2493 57),Z3979⟩,⟨Z450,Z1519,(R u120 Z2795 120),Z450⟩,⟨Z599,Z1840,(R u64 (R u60 Z3283 60) 64),Z599⟩,⟨(R u84 Z906 84),Z2194,Z3713,(R u84 Z906 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1310 u28 28) u58 58),Z2604,Z4042⟩,⟨Z478,Z1559,(R (R u120 Z2907 120) u128 128),Z478⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),Z3352,(R u7 Z725 7)⟩,⟨(R u84 Z1002 84),Z2232,Z3810,(R u84 Z1002 84)⟩⟩,⟨⟨(R Z294 u69 69),(R Z1366 u28 28),(R u120 Z2674 120),(R Z4073 u96 96)⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),(R u57 Z3013 57),Z503⟩,⟨Z777,(R u101 (R u71 Z2000 71) 101),Z3531,Z777⟩,⟨Z1051,Z2262,Z3864,Z1051⟩⟩,⟨⟨(R u71 Z367 71),Z1501,Z2760,Z4131⟩,⟨Z557,Z1759,Z3178,Z557⟩,⟨Z871,Z2117,Z3616,Z871⟩,⟨Z1127,Z2412,Z3920,Z1127⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 (R u84 Z1221 84) 120),Z2553,Z4015⟩,⟨Z456,Z1534,Z2806,Z456⟩,⟨Z631,Z1845,Z3321,Z631⟩,⟨Z935,Z2205,Z3722,Z935⟩⟩,⟨⟨Z141,Z1326,Z2618,Z4052⟩,⟨Z482,Z1577,(R u57 Z2920 57),Z482⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),Z3386,(R u71 Z740 71)⟩,⟨(R u84 Z1011 84),(R u60 Z2237 60),Z3825,(R u84 Z1011 84)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1391 u89 89) u123 123),(R u120 (R u84 Z2680 84) 120),Z4080⟩,⟨Z523,Z1724,(R u125 (R u121 Z3132 121) 125),Z523⟩,⟨Z795,(R u120 Z2049 120),Z3566,Z795⟩,⟨Z1076,Z2276,Z3875,Z1076⟩⟩,⟨⟨Z387,Z1505,Z2772,Z4145⟩,⟨(R Z572 u28 28),Z1763,Z3211,(R Z572 u28 28)⟩,⟨Z883,(R Z2140 u58 58),Z3656,Z883⟩,⟨(R u7 Z1141 7),Z2420,Z3938,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R Z2567 u58 58),(R Z4019 u96 96)⟩,⟨Z462,Z1544,(R u120 Z2837 120),Z462⟩,⟨Z690,Z1867,Z3328,Z690⟩,⟨(R u84 Z945 84),(R (R Z2220 u105 105) u123 123),Z3756,(R u84 Z945 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1338 u89 89) u122 122),(R (R Z2642 u113 113) u123 123),(R Z4065 u96 96)⟩,⟨Z486,Z1595,(R u57 Z2927 57),Z486⟩,⟨(R u71 Z748 71),(R u101 Z1941 101),Z3432,(R u71 Z748 71)⟩,⟨(R u84 Z1018 84),(R u60 Z2242 60),Z3841,(R u84 Z1018 84)⟩⟩,⟨⟨Z334,(R u84 Z1428 84),(R u84 Z2689 84),Z4102⟩,⟨Z531,Z1749,(R u125 (R u121 Z3142 121) 125),Z531⟩,⟨(R Z805 u96 96),(R u120 Z2054 120),Z3572,(R Z805 u96 96)⟩,⟨Z1098,Z2342,Z3904,Z1098⟩⟩,⟨⟨(R u65 Z424 65),Z1511,(R u120 Z2780 120),Z4156⟩,⟨Z578,Z1799,Z3257,Z578⟩,⟨(R u84 Z891 84),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3665,(R u84 Z891 84)⟩,⟨(R u71 Z1163 71),Z2468,Z3958,(R u71 Z1163 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
