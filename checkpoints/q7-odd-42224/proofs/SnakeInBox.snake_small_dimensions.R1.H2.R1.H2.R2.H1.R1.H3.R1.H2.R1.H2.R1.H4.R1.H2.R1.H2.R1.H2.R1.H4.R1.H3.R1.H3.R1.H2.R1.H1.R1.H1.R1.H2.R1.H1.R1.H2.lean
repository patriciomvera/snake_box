import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (lf 286725) (lf 7084346957107568115856) (lf 1585320401457250336) (lf 3178785)) (node (lf 10256777044239291965458) (lf 69823216672815) (lf 7315742819) (lf 3162463)) (node (lf 53330676293649) (lf 5167947789) (lf 62129856946281) (lf 139648178307096)) (node (lf 837765199746654370) (lf 104576584825608357357961242) (lf 1720444884832075870) (lf 131955623329876))) (node (node (lf 11342651529) (lf 106115288719529) (lf 6778806307) (lf 3522863)) (node (lf 7969822190145161576584) (lf 9371810785588751483038) (lf 62129722662957) (lf 3424615)) (node (lf 7084274890716363292816) (lf 132506252353741) (lf 9445818464106941382832) (lf 117659019165736)) (node (lf 7449468971) (lf 68725987057693) (lf 141304224751809) (lf 139653278580836))) (node (node (lf 1140957193) (lf 94905178124557991190806554) (lf 13208364209916567142438) (lf 3440961)) (node (lf 1810589) (lf 55531042021381) (lf 132507057823949) (lf 3391859)) (node (lf 56627600613411) (lf 1531274456545771588) (lf 1892567) (lf 1736788)) (node (lf 35737416622125) (lf 139103322218653) (lf 3293443) (lf 35737416622125))) (node (node (lf 1237139) (lf 138551351410844) (lf 16175145191) (lf 3293515)) (node (lf 14966579351) (lf 1044949476048404616) (lf 69826572574767) (lf 3473789)) (node (lf 10920940892388331929608) (lf 16711885015) (lf 8523833451) (lf 117660227125306)) (node (lf 91882494649641645491191824) (lf 12913288357382577635358) (lf 3293455) (lf 91882494649641645491191824)))) (node (node (node (lf 1327250) (lf 3959840803) (lf 123710025212065) (lf 3227943)) (node (lf 118209782161559) (lf 96114251522628260181950494) (lf 109412288176133265261609002) (lf 3318163)) (node (lf 123705863954589) (lf 14832771277) (lf 62129722499121) (lf 100066027552796)) (node (lf 1351139265060642858) (lf 1810525) (lf 140203773386943) (lf 125358687682646))) (node (node (lf 42334217805837) (lf 136901614297257) (lf 13134568226422340206660) (lf 3408183)) (node (lf 50031738724379) (lf 175926223028272) (lf 68726792429645) (lf 3309933)) (node (lf 1368227) (lf 16174948497) (lf 1007667) (lf 1409068)) (node (lf 91277957943850287122169894) (lf 68725718491165) (lf 141303956250849) (lf 136355548954736))) (node (node (lf 5435957257) (lf 12953542813) (lf 66527500755045) (lf 3195205)) (node (lf 4228128799) (lf 15369609413) (lf 132507057627309) (lf 3408249)) (node (lf 56628540137507) (lf 1761367) (lf 2039929) (lf 1884262)) (node (lf 62126769446959) (lf 9298167940976811278492) (lf 3449251) (lf 62126769446959))) (node (node (lf 14295474329) (lf 35738356244511) (lf 136905372803301) (lf 3342673)) (node (lf 35736342749209) (lf 876635) (lf 13503521126143666995246) (lf 3383707)) (node (lf 12416589993) (lf 16711885013) (lf 8255135803) (lf 116561118134336)) (node (lf 106114751783081) (lf 140202833862871) (lf 3326231) (lf 106114751783081)))) (node (node (node (lf 1122313) (lf 1396149973036711974) (lf 9445746397716005191888) (lf 3408169)) (node (lf 153933305790472) (lf 106115691372703) (lf 62129722712165) (lf 3490145)) (node (lf 88521223381137) (lf 15906611405) (lf 13577312605488242360368) (lf 117658213859356)) (node (lf 1450157) (lf 68725718605909) (lf 141304359002337) (lf 138552827412566))) (node (node (lf 253969) (lf 136902151184537) (lf 129757943210180) (lf 3522871)) (node (lf 837756402579759250) (lf 12953575609) (lf 110016382146554406048989228) (lf 3309935)) (node (lf 15369314467) (lf 6107603027) (lf 1666398938913718322) (lf 117659287601196)) (node (lf 11745452199) (lf 139103322218715) (lf 9482770506747171700960) (lf 11745452199))) (node (node (lf 10805715085) (lf 16980074653) (lf 66527500754985) (lf 3227975)) (node (lf 6375596059) (lf 1630279) (lf 9298240007368016167084) (lf 3506553)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 25233924200) (lf 2080894)) (node (lf 35737416605713) (lf 69825498701915) (lf 3211529) (lf 35737416605713))) (node (node (lf 1237015) (lf 69823350956087) (lf 136904835899561) (lf 3359063)) (node (lf 35736342732825) (lf 1925339) (lf 140203907735787) (lf 3506559)) (node (lf 8560118009301034123400) (lf 15101272217) (lf 208915598884956) (lf 126456722931776)) (node (lf 132503030833321) (lf 1144036915530088606) (lf 3490073) (lf 132503030833321)))) (node (node (node (lf 1188972292932182020) (lf 11437260579116744491030) (lf 9445746397715736690848) (lf 3195179)) (node (lf 10268893321) (lf 105015911309487) (lf 59930565189677) (lf 3424613)) (node (lf 106113677861009) (lf 53331750395921) (lf 9445818464107210014928) (lf 139648446742556)) (node (lf 3288719403) (lf 68725987057749) (lf 141304358904001) (lf 126459138850916))) (node (node (lf 1433745) (lf 11585104751532957909034) (lf 61029808136231) (lf 3277119)) (node (lf 1279072873855819802) (lf 12953526433) (lf 132507057873069) (lf 3441009)) (node (lf 15302230178) (lf 1744981) (lf 2039991) (lf 139649520484396)) (node (lf 16040583343) (lf 139103322218709) (lf 3195139) (lf 16040583343))) (node (node (lf 11879587985) (lf 16979959965) (lf 66528037642281) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 15436792007) (lf 62129856929895) (lf 3375485)) (node (lf 1384489) (lf 14564384981) (lf 8523849851) (lf 131953610063926)) (node (lf 62126769446953) (lf 69825364451415) (lf 3162383) (lf 62126769446953))) (node (node (lf 30238650327059) (lf 34638576148511) (lf 16175145129) (lf 3539287)) (node (lf 53330676293661) (lf 7315529805) (lf 140203773452463) (lf 116558433779736)) (node (lf 58827831877675) (lf 6376104027) (lf 16980484317) (lf 139650862661696)) (node (lf 106114751733905) (lf 1585320401457348688) (lf 3326235) (lf 106114751733905))))) (node (node (node (node (lf 286739) (lf 3959873587) (lf 1585320401323032608) (lf 3211553)) (node (lf 100615582834835) (lf 69823216672799) (lf 7315742763) (lf 3211615)) (node (lf 87046200935750735069642768) (lf 7315628109) (lf 62129856946225) (lf 92369446043676)) (node (lf 1417261) (lf 14967087323) (lf 1720444884832075838) (lf 136353669906516))) (node (node (lf 92369178460297) (lf 106115288719513) (lf 7181492323) (lf 3178801)) (node (lf 1269787) (lf 1581121) (lf 68727060930637) (lf 3457383)) (node (lf 8265006124671624773776) (lf 132505178579089) (lf 9445818463007429755056) (lf 125355600674856)) (node (lf 4228243495) (lf 68725718556749) (lf 141304224686305) (lf 131956831289446))) (node (node (lf 3288473613) (lf 12819325099) (lf 1071984270166769830) (lf 3522881)) (node (lf 1302559) (lf 1459212463857246212) (lf 132507057823917) (lf 3539315)) (node (lf 30239724216359) (lf 186923151433796) (lf 1892535) (lf 1753174)) (node (lf 62125695688749) (lf 139103053717709) (lf 3326211) (lf 62125695688749))) (node (node (lf 10537345171) (lf 1564735) (lf 132506789404841) (lf 3342667)) (node (lf 1318945) (lf 1044953874094915720) (lf 69826438324327) (lf 3506557)) (node (lf 1333122667527872520) (lf 14564384921) (lf 8523833435) (lf 125356808634426)) (node (lf 97318524526761) (lf 123710025195735) (lf 3326223) (lf 97318524526761)))) (node (node (node (lf 872488965) (lf 3959840787) (lf 123710025113761) (lf 3309863)) (node (lf 963870386419851410) (lf 106115691405495) (lf 16040960235) (lf 3342687)) (node (lf 106113677910169) (lf 15906513101) (lf 13577312605488510992464) (lf 102265050841116)) (node (lf 1351139264859291660) (lf 53332555817045) (lf 1153061708313116862) (lf 126458199326806))) (node (node (lf 9887797112474236461060) (lf 136901614297241) (lf 1603340847951945826) (lf 3424567)) (node (lf 10404368998033204142098) (lf 175926223028256) (lf 68726792429613) (lf 3211631)) (node (lf 1400995) (lf 132506252353681) (lf 811091) (lf 100067101294636)) (node (lf 11879702699) (lf 105180088500219139439820828) (lf 141303956250817) (lf 139654083887216))) (node (node (lf 3288604689) (lf 16980123835) (lf 57731273498665) (lf 3227973)) (node (lf 6375612447) (lf 15369674949) (lf 139104127590605) (lf 3424633)) (node (lf 10847144907794660253730) (lf 52232641372183) (lf 25233924200) (lf 1966192)) (node (lf 35737416605737) (lf 9298154428528259072156) (lf 3482023) (lf 35737416605737))) (node (node (lf 10470228114) (lf 69823350956091) (lf 16175145189) (lf 3375445)) (node (lf 53328528793625) (lf 181426532859980) (lf 13503584177088541573166) (lf 3408255)) (node (lf 15637815465) (lf 14564368537) (lf 2072701) (lf 117660629778496)) (node (lf 132503030849705) (lf 123710025162911) (lf 3375385) (lf 132503030849705)))) (node (node (node (lf 22541666164741) (lf 1396149973036711958) (lf 8302034753247350751392) (lf 3424553)) (node (lf 1261025489527685128) (lf 140200686117047) (lf 68727060930667) (lf 3514795)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 1417357) (lf 51133398294557) (lf 141304359002305) (lf 139652339056726))) (node (node (lf 385041) (lf 136901614182553) (lf 1892455) (lf 3359035)) (node (lf 1286173) (lf 12953575601) (lf 110016824881924623630434348) (lf 3342703)) (node (lf 15369347235) (lf 5704933395) (lf 2089209) (lf 126455380754476)) (node (lf 12819226795) (lf 123709890977949) (lf 9482770506747171569856) (lf 12819226795))) (node (node (lf 10805715081) (lf 12953428125) (lf 66528037642341) (lf 3260743)) (node (lf 4228112407) (lf 21878194247) (lf 8855504637150434525356) (lf 3539321)) (node (lf 127005875314855) (lf 14967038151) (lf 25233924200) (lf 102266795671606)) (node (lf 62126769446957) (lf 69825498701911) (lf 3227913) (lf 62126769446957))) (node (node (lf 30238247673875) (lf 69823350956079) (lf 15638241449) (lf 3408215)) (node (lf 53328528777241) (lf 15705260236) (lf 140203907735783) (lf 3539327)) (node (lf 1400875) (lf 136904298930329) (lf 1711436586065690716) (lf 131954281152576)) (node (lf 106114751766673) (lf 1843297) (lf 3522841) (lf 106114751766673)))) (node (node (node (lf 92919001391241) (lf 12819292311) (lf 9445746396616225063072) (lf 3309867)) (node (lf 119307817394327) (lf 105015911309471) (lf 68726792478765) (lf 3457381)) (node (lf 123705863905425) (lf 62128917192721) (lf 9445818464107210014896) (lf 1376296)) (node (lf 3288719399) (lf 53332555767837) (lf 141304358772929) (lf 131956697071716))) (node (node (lf 1433759) (lf 11585104751532957909018) (lf 13208364209916567371846) (lf 3350935)) (node (lf 1279072873654468620) (lf 9445602264933327044768) (lf 139104127639781) (lf 3457393)) (node (lf 15302230184) (lf 1531274456545771588) (lf 2089191) (lf 1490998)) (node (lf 8781505959783715651750) (lf 123709890928797) (lf 3227907) (lf 8781505959783715651750))) (node (node (lf 14027202705) (lf 105565599924380) (lf 132506789404901) (lf 3195211)) (node (lf 12819112095) (lf 15638143185) (lf 69826572574827) (lf 3391869)) (node (lf 57727649128487) (lf 119311441764505) (lf 8389615723) (lf 138550679928886)) (node (lf 62125695639569) (lf 69825364418591) (lf 3211535) (lf 62125695639569))) (node (node (lf 47832446984211) (lf 69823216705591) (lf 16712016041) (lf 3359067)) (node (lf 35736342700049) (lf 5436448781) (lf 1080995317913796782) (lf 117657945423896)) (node (lf 10994736874783114616866) (lf 8255152219) (lf 140754468831452) (lf 117661971955796)) (node (lf 132504104607913) (lf 12986944728738600452128) (lf 3490077) (lf 132504104607913))))) (node (node (node (node (lf 141839281831940) (lf 3691405347) (lf 123710025212121) (lf 3359011)) (node (lf 100615985504407) (lf 96111964126363120197550110) (lf 7449960547) (lf 3244383)) (node (lf 87046201075363972919820304) (lf 6241755149) (lf 62129856913457) (lf 94568469331996)) (node (lf 59926672416811) (lf 14967070875) (lf 1720444884831944766) (lf 138552693194836))) (node (node (lf 24740957921293) (lf 136902151184567) (lf 6913024035) (lf 3309873)) (node (lf 32437673631771) (lf 35738356162593) (lf 68727060930605) (lf 3539303)) (node (lf 2886000675) (lf 16175079633) (lf 1007715) (lf 136350717116456)) (node (lf 7449468967) (lf 51132995575837) (lf 141304224686273) (lf 136354877866086))) (node (node (lf 2214731785) (lf 104466155389082) (lf 1908841) (lf 3547567)) (node (lf 2214846491) (lf 1459221259950268420) (lf 139104396091597) (lf 3252619)) (node (lf 56628003282983) (lf 14832804037) (lf 1761463) (lf 1835104)) (node (lf 35737416622121) (lf 139103053717661) (lf 3350935) (lf 35737416622121))) (node (node (lf 14295441555) (lf 35738356244535) (lf 16712016103) (lf 3178833)) (node (lf 18144022470681) (lf 1044953874766020744) (lf 69826438324271) (lf 3539325)) (node (lf 11879653543) (lf 15101272277) (lf 8523833403) (lf 126456320278586)) (node (lf 106114751783085) (lf 140202833862875) (lf 3227927) (lf 106114751783085)))) (node (node (node (lf 4630585349) (lf 1499191) (lf 123709890961617) (lf 3326247)) (node (lf 1253401) (lf 140200686117051) (lf 130857723322538) (lf 3408225)) (node (lf 123705863954585) (lf 14832738501) (lf 13577312605488510992432) (lf 105563585773596)) (node (lf 1351139265060642828) (lf 68725987057755) (lf 141304359002361) (lf 131955757547606))) (node (node (lf 9887797121270329483268) (lf 106115288604825) (lf 1603338648727339076) (lf 3473719)) (node (lf 10404369013426501148690) (lf 1441187619047604256) (lf 59930162339885) (lf 3244399)) (node (lf 11476983971) (lf 1080987069898653840) (lf 811059) (lf 102266124582956)) (node (lf 12819243183) (lf 105181121531399715726917660) (lf 141303956119745) (lf 138555109113976))) (node (node (lf 5436088337) (lf 12550774941) (lf 66528037642343) (lf 3293509)) (node (lf 2080595991) (lf 125908377247941) (lf 139104127590573) (lf 3449251)) (node (lf 10847144912193109418018) (lf 1540282755446358086) (lf 25233924200) (lf 2031736)) (node (lf 26941055115281) (lf 1826911) (lf 3514795) (lf 26941055115281))) (node (node (lf 14228357266) (lf 35738356211759) (lf 132506789388457) (lf 3391829)) (node (lf 53330676293663) (lf 1794253) (lf 13503584176538450182190) (lf 3441023)) (node (lf 12416524425) (lf 136903762026649) (lf 1711436586065690716) (lf 123158187999296)) (node (lf 132504104607919) (lf 140202833862815) (lf 3408153) (lf 132504104607919)))) (node (node (node (lf 22541666230281) (lf 1396146124410372118) (lf 9445746397716005191840) (lf 3457321)) (node (lf 153933775577096) (lf 140200686117039) (lf 62129722712109) (lf 3539297)) (node (lf 123705863938193) (lf 1712209) (lf 132507192107217) (lf 126454307012636)) (node (lf 1941677) (lf 68725718605853) (lf 141304358969537) (lf 126458870415456))) (node (node (lf 148437157003280) (lf 1116994424628641944) (lf 57731273252903) (lf 3391803)) (node (lf 51129505521691) (lf 12953575585) (lf 132507057873125) (lf 3375473)) (node (lf 15369347241) (lf 6107619411) (lf 2040039) (lf 131952938975276)) (node (lf 12819226791) (lf 139103053766869) (lf 9482770504547611443392) (lf 12819226791))) (node (node (lf 11879456905) (lf 16980123821) (lf 62129454227497) (lf 3293511)) (node (lf 6375596055) (lf 21878325319) (lf 9298240007367613317292) (lf 3187075)) (node (lf 100617059360931) (lf 999917878962077846) (lf 17249018041) (lf 116560447045686)) (node (lf 62125695672337) (lf 53332690001951) (lf 3326217) (lf 62125695672337))) (node (node (lf 30238650343447) (lf 69823350956063) (lf 16712081641) (lf 3424599)) (node (lf 35736342732817) (lf 5436448837) (lf 132507192058031) (lf 85772107743256)) (node (lf 32438747504683) (lf 16711884953) (lf 208915598770268) (lf 136352327729216)) (node (lf 132504104607917) (lf 53332690051105) (lf 3195163) (lf 132504104607917)))) (node (node (node (lf 10268844169) (lf 12282290327) (lf 6913040483) (lf 3522861)) (node (lf 12416458905) (lf 140200551833775) (lf 68727060930661) (lf 3539301)) (node (lf 123708011454617) (lf 1513262256791060496) (lf 8892402629997261095088) (lf 102265856147496)) (node (lf 4228259887) (lf 68725987057741) (lf 141304224751857) (lf 136354743648356))) (node (node (lf 11678236816) (lf 11585104751532957843482) (lf 13208364209916567371814) (lf 3375425)) (node (lf 1279072873855819788) (lf 1613893) (lf 139104127639725) (lf 3482023)) (node (lf 1368103) (lf 186923151433810) (lf 2089175) (lf 1523770)) (node (lf 1450033) (lf 139103322218701) (lf 3252619) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 138551351525548) (lf 15638257893) (lf 3244363)) (node (lf 14966595743) (lf 1044953874766020804) (lf 69826572574823) (lf 3416479)) (node (lf 1333122667527872550) (lf 15101272279) (lf 8389615707) (lf 105565599039546)) (node (lf 62126769446929) (lf 12913153249393756520478) (lf 3244303) (lf 62126769446929))) (node (node (lf 47832447049751) (lf 69823216705583) (lf 1925227) (lf 3178845)) (node (lf 53328528744465) (lf 6241755205) (lf 1144045712696983726) (lf 125354526933016)) (node (lf 10994736881380318601250) (lf 6241869851) (lf 2089087) (lf 125358553464916)) (node (lf 132503030800529) (lf 1585320401457348640) (lf 3522845) (lf 132503030800529))))) (node (node (node (node (lf 1335443) (lf 3691405331) (lf 123710025212113) (lf 3457315)) (node (lf 118208171548823) (lf 96114251527134608856825886) (lf 7449960491) (lf 3277151)) (node (lf 88521357631641) (lf 14027432133) (lf 62129722695729) (lf 1277980)) (node (lf 59926672416781) (lf 122060556427418) (lf 1720444884026638398) (lf 139652204838996))) (node (node (lf 24740957888517) (lf 101717107875993) (lf 1876069) (lf 3359031)) (node (lf 32437539397651) (lf 1441187619047604256) (lf 62129722466349) (lf 3441003)) (node (lf 10699552943005631823907) (lf 15101206673) (lf 1007699) (lf 138549740404776)) (node (lf 7449600047) (lf 68725718556701) (lf 141304224555201) (lf 138553901154406))) (node (node (lf 3288473609) (lf 12953542829) (lf 62129454243941) (lf 3178821)) (node (lf 2214846487) (lf 14295867589) (lf 139104396091565) (lf 3375481)) (node (lf 56628540153895) (lf 120960776315076) (lf 1144050660230742198) (lf 1867876)) (node (lf 62125695688745) (lf 8265136760400524181660) (lf 3416479) (lf 62125695688745))) (node (node (lf 14295474323) (lf 35738356244527) (lf 15638257833) (lf 3244369)) (node (lf 35736342749213) (lf 1044953874766004360) (lf 69826438291503) (lf 3359103)) (node (lf 11342766217) (lf 123709622493337) (lf 8255266875) (lf 131953878499386)) (node (lf 132503030849709) (lf 123710025195679) (lf 3277079) (lf 132503030849709)))) (node (node (node (lf 4630618117) (lf 34638307680279) (lf 141302345474257) (lf 3375401)) (node (lf 153933775577110) (lf 106115691372719) (lf 1941613) (lf 3440993)) (node (lf 123708011454623) (lf 15906480325) (lf 111225344864161882050265136) (lf 116558702215196)) (node (lf 11879686315) (lf 53332555816989) (lf 141304359002353) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 136902151184553) (lf 1603340847951945796) (lf 3506487)) (node (lf 120409073885339) (lf 175926222913568) (lf 68726792233005) (lf 3285391)) (node (lf 11611218083) (lf 5839167571) (lf 679987) (lf 116559775957036)) (node (lf 16040468655) (lf 123709890978005) (lf 141303419248833) (lf 139654620758136))) (node (node (lf 5436219409) (lf 16980074669) (lf 62129454243881) (lf 3211591)) (node (lf 4228112411) (lf 125358554316997) (lf 139104127393965) (lf 3473785)) (node (lf 100616656707747) (lf 1540282755446358038) (lf 3080313) (lf 2064508)) (node (lf 62125695672361) (lf 53332690034775) (lf 3547567) (lf 62125695672361))) (node (node (lf 14228357272) (lf 35738356211743) (lf 16712016101) (lf 3424597)) (node (lf 18143888220177) (lf 1925325) (lf 132507192090855) (lf 3473791)) (node (lf 101716705222793) (lf 16711950553) (lf 208915598884972) (lf 125357211287616)) (node (lf 97318390276241) (lf 1008928926708973726) (lf 3424537) (lf 97318390276241)))) (node (node (node (lf 1188963496839159812) (lf 1396149973036613654) (lf 9445746397716005126304) (lf 3522857)) (node (lf 10805780631) (lf 140200686117023) (lf 68726792478821) (lf 3391845)) (node (lf 123708011454621) (lf 62128917192781) (lf 141303419117745) (lf 136349911810076)) (node (lf 1433647) (lf 53332555767885) (lf 141304358904033) (lf 139653010145376))) (node (node (lf 1302673) (lf 1531963) (lf 61029808365639) (lf 3522875)) (node (lf 1279039888305635340) (lf 17248559295) (lf 139104396091627) (lf 3408241)) (node (lf 11544101026) (lf 5839151123) (lf 2040023) (lf 136350985551916)) (node (lf 16040452263) (lf 123709890928845) (lf 3187075) (lf 16040452263))) (node (node (lf 14026940553) (lf 16980123805) (lf 66527500738601) (lf 3342663)) (node (lf 6375858207) (lf 15503909063) (lf 1957999) (lf 3219847)) (node (lf 1035927981531652258) (lf 123709622509781) (lf 1153058409375531192) (lf 117659958689846)) (node (lf 35737416572945) (lf 69825498701855) (lf 3178765) (lf 35737416572945))) (node (node (lf 47832447000599) (lf 34638576148527) (lf 136905372803241) (lf 3490135)) (node (lf 53328528777233) (lf 6241787981) (lf 140203907735727) (lf 1245208)) (node (lf 32438613270563) (lf 1794139) (lf 17249050845) (lf 138551351017536)) (node (lf 132503030833297) (lf 53332555735073) (lf 3277083) (lf 132503030833297)))) (node (node (node (lf 11342585993) (lf 855785096552431766) (lf 7181475939) (lf 3359023)) (node (lf 101715631349897) (lf 7084410014100092207262) (lf 62129722662989) (lf 3359079)) (node (lf 123708011454609) (lf 1513271052884082704) (lf 9445818464107209818288) (lf 116559507521576)) (node (lf 7449485359) (lf 53332555702301) (lf 141304224751841) (lf 138553766936676))) (node (node (lf 1187857) (lf 11585104749883086422042) (lf 13208337187768711561254) (lf 3408193)) (node (lf 1319069) (lf 55531042086981) (lf 139104396091621) (lf 3359091)) (node (lf 30239321546787) (lf 186922681647172) (lf 2089143) (lf 1572928)) (node (lf 26941189365801) (lf 123709890863261) (lf 3285391) (lf 26941189365801))) (node (node (lf 1812127763) (lf 138550948757660) (lf 136905372803303) (lf 3260747)) (node (lf 14966579355) (lf 972891882010476680) (lf 62129856897071) (lf 3441021)) (node (lf 1333122667058085896) (lf 123709622509721) (lf 8389615675) (lf 116560715481146)) (node (lf 91882494582086001678942224) (lf 12913288357932669026334) (lf 3260687) (lf 91882494582086001678942224))) (node (node (lf 10256777031044749778962) (lf 69823216705567) (lf 7449976939) (lf 3277149)) (node (lf 53330676293657) (lf 7315497029) (lf 1974385) (lf 138548666662936)) (node (lf 129204361715875) (lf 6376087579) (lf 69827243663455) (lf 126458065109076)) (node (lf 132504104607889) (lf 12986944728738600452128) (lf 3522847) (lf 132504104607889))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ffa49bc1f703ce00f211fc0ab047d24561cc89148cb70bac274865b0dae1aaa49ac371064a104a499c8170d8d24c627b851e925f1564489c54d0f8215b20c9c19312250f661ed83d9103d180601a85d90daa1802357c6590c8d0a1e14386398c7200d22efc6af0bbd24b61a5843e9257132428f492988c213cc29043cb81660f2a33ac32f0cea153a485c5590ae11b36485854c8d97152c336c6cb0d921b3436e86df0cda22c42b849278a42148c492c31109160bca491c30d06120b72490c32f06792166148828f007907e60fc8858923f0c9c20c491d8112028248dc6710d8d246625289178fa215d248ac54f0f8221b2489c01b00b9244636586c90d9a1b7436f866d121f15c4293833a921b0cbc1a8490b8f8215d2484c4590a99241e2ac89058fa215c2481c5590b091a5e36586c90d9a1b7436f86971185192e362864a9203038c201415382a623fe010817090831b2c36686b88ba71b142e9467590820cea2e4c07701e60d3c1fe85c90ce923f6262857a90bb088442e48fb88ee16742ab48f98fba0aaa47bc55f11eb0e842b846638cc60baa479c48b0a41184620e844b1182184421548f1876a0e1a3f1c7e30a9d213e42786ca91df0dd423d802105c523b621184250fa923ae1cc833c91cf11d41b785568023004447348e980ea01cc2de48a18a5e0cf22b9c57311420cf2473c13d02c107ce03b821283cb07cc0f2803c90bf03cc20145f190be17c22f9c49d0add17be36685ee8b9f173c2f948e583a6190a2edc5db0069238e20e843a90e3190431588c48c2b21c430a45cb8b961852470c0350cca1b542ec48df8fce154246ec0f90c85236e295842a91af0cbc2a888410679184e36686128b8f171c46b465d8cba0baa46cc0f10555235e336869711a52016402866c8c23215c30848d581fe023a469c42d0a560cfa468c1d9055d233e15e8342919b11e4291465f8cfe16fe17585bf0cbd232e0a18277042123262a9808f118f1b443efc6930be10a9e04782a70fbe17ba400c10d100123160a38210918710ac292856e9183112c0a3815c900f14a440346718dd219c245fc11903f208b415d45b7806a17642db866506390a2601a82890c73177c3578638859b0b3417948bd89e222ee25b85189173038c15548b784e20aa20f5c1eb007922d625a8430916707fc0f6803c9163149c19e46598b6e196417548af89ba0f4c2c348ad8ab215ba455c32f069d22a62b28238914f14a42c248a589ee07ac29048a3836e06bc0b848a18dbe19be366866e913f09ec109489d89c6160244dc5290ae106d60da81709133137428548978cb60baa2fdc20304ca08ea2e6c5cd0bf521be437854e912b09443bb489384f61de2448c24d0e51223e1e98584911b054414c821e911708cc23d887a911302fc050488780d21d02442c3c10226220e19283710835210e19788430a9d220640b86d890ff0a5414b803c825304a40b8487d82a200f243dc3750aad21e6031885290ef07c4263852290eb104420d80dd024121ce187830d0af520de1b988368ca71abc32948718b961b3a2e3c5c70fa521be3f082ae8c87190c157486d8abe15c2435c5270ae121a629a88678a6e0b62432c41d089210b2431c41d089210b43dfc7bf0a9521760a8885c90c3053c10f485f8d261b8a0d6c1ad01b600f242ec28f043d042e085803c90b707a40a881708bfb173c2fe47bf8f7e1a5a42cc1e900791ade35b88578dba1a5a42ac06510a704c4004485182e204a409c484f880617262e4868e909b0e8405e484b8ab2160a3f9c32f067d190e32187f30a992126229854c908f0e6c1a1484586d602822fac6d70be9047608e87448c331b5c30c4843867e21063ec86c8907f1d1c41ec1350e5120ee224854c90730c9417248378b3e155a41ac37506d61e0a419c44d0a9920c61658430905f0c9420d482d80ca002234cc6cd0d3120ae2c8876c90531d1c235874a904f1cfc3a785a10e9920960fd8520900f201c154482384f61612410c4df09b2207e01a82eb0bb61b5c32d481d8fd60aba348c6930d211b6e1fe86db0dba1a3240dc8170d69201e2c186e7900e1b9a350c6cd0d4118c62e7863090330e6c07c83fc902f1ba437348158d9a1b2a409c69f0d8d20461e983fc901f03c4157480d879a1602405c6ed0c571b343154809828e10f2403c6e90c79201636e85ec8d7f14c42b886bf0dd21b62401c3a70ae1200608d803c8fff1afc29847fd837a05723fdc01101251fe621e852d0429178e32b85c5806a17142f147f787420ff2096c12d02ad1fd624785728fe7173c36947f181fe0aaa3f7c7eb05551fb607f82ab0ae21fae31f87e98dba1b6a3f3c6270d8d1a7e374869e8c4f1ba431347e58aa21f8e15587e18d961f7e36686408b7b001401a85b90dae176a2ddc0050b7a16ea34dc6bd0d351f762e786428fb70ed41e182f28fb31b7433647d7883a10aa3eac00505d616ec362865c8fa71b242a847d18db6171c364854e8f9f157c2b747cd88921f2e20e87c98a9a1f1e36485c70d2e10aa3e2c56f0f8715343e0c6db0f7f1b7436446238096077e01a81df0bb21b5431147bd822a042401e47bb828e10f43dcc52d04211ede03e83d504de0d3c2978212873f0c5c1cf8402879f0e3c1e783fc8f6b0b2c1a347a38f461e64226879a8f47114c22487a28f6709943d8c1d30551) (ReplayFast.packedGroup 6 0x439e49ab85060a042ed49a9802a03ec04a400180021bda4d3c0f70805252628989490636176a4d2c0f90555268e22c81d913431534369899f8fba0aa21d6c97f075920ae13586d48b4f164c2d387968ef320ac3bc499d85ee0bd41a1499b838e068c0ae4999834a057231dc6630cb2170c32382090c760b124cbc01302c5263e324897f867a0bf419f43ad8b7e19fc1d6467d931a17642ef867d0d0e0f7419787f3067a0bf41d6497d8a9e1b4c2e78015012a012c30b845902c525ee24c864887030cc40548393131a0e02361c98d07b917be04a80130bb2191c2ed84590c4e25fc361897d11ae25ec3f94001848200042f787510b22163c3a2874b130f03fc22c81d90c8525a60748269055523560e28267055117be3a885930e7d0006120898f0a9e1b4c2e78001002a17bc04a80fb0e7e05ee2d387448003153c36388170da6173c36285650d921f643ee81ad0c4e000413588d911aa1b542c285830406227c4628211131a01cc0a1813f02f6176c26d85f501560682362c565131625a404740018a9e1b4c2e785650d8e205c36786070d921f640d686270e761cfc101827b113e1b0c2d385a50b0a160c108807300021d143a5898d09b6050c362845902f6261c2ed498f8482153c36987dd131e09ac46c86d5132b1c1c4c9c2590e5123562a786d30fba09ac4c985650d8e205c2c285cf132223524c9c1d701f60ab24c8c0e901aa023a46ac54f0d921f642b286c7102e09ac2c2898d0da6160c2e787dd0a9223543a285a30e9611644c184db0bb6177c324868707ba235c17e87f2931b0cc41bc833c91ab09ac1518565102e06b42be83f301fe254c46a85b5012a0ab427f8013038a177c2f380810006082c199805f131a1ffc20e81a092ff25ac4bf498f841a090439f85a70b4a1d2c2a786c7102e260c22c874513121b2442b87d90da6173c12b870701e60e6c46b897c92d3159406a8968931b17642ed86470b720ccc19e833f05fa0b124c5c0c9019616124bec08f012a25ac2f780130bb6177c322897f0bce25f404049898aca0f5c4b44987839e25244c2c495094e19224a4c5130a1a0c5c4a449838aca09f4270858292ff12444bf88d293031244217897f857e19224bec333067a0cfc4bdc39705890906120871a92f3123c2bd497784d6252a4bac60902990906120874c92e70f344b8c4dd0b0125be18a8400892312444b6c41f085525ae198838b067925a613f858485930b2422e843092cf0e6c05c83fd0147028c1e6838692cb09ac46c49638d5e0b0a015c18d031200ac0bc85d78cb2175a4b0c27304ea17024afc41d089610aa4aec31f0cb219924adc36f0e89090612089598a721cea4abc4cb09760bca4aac26b0b09254e2b2826b111d25461b7841a89f7122c27d46b78d6e14324a7c39b067925362b2888e929715944a346e78aca09ac15486e7128d252626d8648928f13742c1424184821d3a4a2c5c10ca20b5221fc147089610fa30dc147087f107421f424184821cf22c6c3150a2509062c6874c82f700d42ef861b0bee05ec055824092870f441eb881e8bdf005407e80948b1b17bc2c686f6824f05dc21281269283004c0af4025839a00940c647358e6a131417946c581e61b12349c333067916362c6827b0b91163639f858d0b9314cc3a8458d8e82163410185650d261d142e481f30d45172631586ed0b0a0f3420a82570b911a4e2b282030d261b0646286dc8d2718ac37685850b430f4c351459d84ae1c1a2c6c2030b421b042c6859d0ee61de42b289410c561bb42c2858307a613743494941918a14d43b845ef8e9a17bc3a741a18aca160c12081a1090e1b5e01a86b109d117be36b82590bdd225e18b881e8edb0f3416883548dd307cc3a146dd8a6a1d2236bc7290e7a072c1018265055214d431e87490c4e231236ac1cb05511b0e13d82030d86227a2f7c6f70e7a1c1c078826511b219042f782030c7a189c362c095011e004c00a86c384221aee0a186ba8b931c1c1b783610e860cbc29987450ea20e6c1e985c88d8316842cf876c8d7b05d42de46bb827e23a2353c1cf0a251a8e29b87428d2714d429b878a8d130e8407c80b88d030724249881e8cf7156436386d30d92205c3ee87e912060aac154857101960de41ee804b0cef17143454661883e1ffa31dc4210ffd170e31d85c28c1b18ec30645f98c7617e22f4c63b0bd1175631d85d485d71a2417540358d1200d2002c68900091936344864c8cab1a2432a46098d8a18222f2c6c50bc9194636286508c931b5c44b45b98dae16e2322c6d70c91176636a85d88c6b1b5434041a98c8a06a206cc64501b1185e32286168c3b191430e45ff8dba17fa310c6dd0c69187e34986768bbb1af42ee46078d7a1aea302c6bd0d450e0637483808bc31ba42f041278dd2049a298c6c30a6117fe360853089131a9c24443818cf60e02175c66105d506a631081a88bc3187c0d441278c0a049a2eec607024d03662ff80d8806b178401a45d98bb200d22e0c5dd006900162e080048b87170c00248bd8b1e22f2473c4490fad227e101889e90b7088442d41b18b52239a096c1b1025924fe18a8510927b137449dc41d087918e61978077069d177e2ef8034850b18e414245b98b72001231bc6350dba1baa319c6450c6d06b6374863280b301640d649398ab21f442b647ff8dd2)) (q (ReplayFast.packedGroup 6 0x50c09f85bc94471f6447545ed8bda1f644904a21840a176a029c36f0b520c94172802300a6015434584190706249a50fc52f06a1287637588570851286e17a881e94330e3450bc55d0ae127c615482af13b209b4080881e90e3075c4f8480784e221c426e81d9100d28562928428942712942ba4a11832a148a507c6990dbe22b2506c4750aad1f5e22387d6941711540ae4a0984e609d440f449389262822340c1c90d02207c504c55b0add281e27084db103d1b6e36d85708fef03cc3fb49e193c21a3249ec447127928161c48570922714944894a0380e2038c0504a01915a09c43f749ff8b021bac3f488ac861b0c3416749fd928e149421d49498c821a3c35c86ed055a161c44780ed0202138426d8563103e252444b830307f127ee030808a93f3077415749ef8ac227ba4fbc1d902b927d6197834c93e709cc0e482ac93e3040415749ef8ac6207a1aac07106a927b6295843a93d7158c2c048978636225a4f4c07703e614bc1a749e788d210c418385230a3206bc27e49e58fe218f43388817069e149c44749e3894214324f0c7d90679277e1e983f8900b03c419e8805011d21c60ec827110e222da4eec0f3011d276e099800893b309bc4ebc0ed0555275632782d283d707f40f549d383a61adc21449d1879a038c20a49cf80ee023a4dac2d30ca219724d4c43d087605142f1c5e305a525b619282e692a3004c04a492b8a52160a48ac49912d920860e784a10c21081610282070b710c8e03b88df042d07de0fb83231255207640e85748dc3051c0b0469b8d361b842b747ed87a61602345c5a9064a25422fcc23b00be120e11c823b090602ac2fc866288cb076440742778a26143418d8317104109762328748847f0e643f6423d84f209dc2e041058e7a041400087410dee157c22c8451088a1d2c48a823f08ae114422c874b122a273c2af856b04ba060c2a786c70da61b240d68671102e1f743f4856f0ae21d1439f8303072226ec46a8969047a12c211fc54f0d8e1b2440b87e90ade1d243a2848f064a16bc28c84170a76135c1e685810ea108f62e285db08fe120c32b868b0bea26d411f82d507be1d441a6823d13521d0a4e7c7d1067d27361d389068f2f24cc2a7479587322412240c7970f260c941ae841a847b165c29d8794820b1cf437b8741000208f415185530d921fa419f87070902154c36487e90abe15c41d18391073215bc19f84ab09360412240c2530e5108f63a0855f0aa61b1c36986c90fba185c2e787e9067e15c42b7873f07220e8c4dd88d512d2207c24084830479272e49985849393031c06a83fc818b09a406282aa8bd3082421085fe820b154c36487d90da6173c30b86c7035a189c2f48105009600540b1420b84160ccc2ff4603834a067c0ae433f8abe200a082c6490bd22724301833f020a14bc06480c5818a08ea4e4c6490c0617a44e48013020a031c04849c98cb2191c16248cb833e196a3ffc20311951cbe10180750e5d17a604a85e9011d08f60d685c10bbe17dc11f87ff0412082c2dd80ab0026265c11e82a5012908fe2978333047d26a61f489a8938f071413982a88c3318642ed49c58582234a4e1c47f103d270639489bf84a61c1a354c2031189189613d858283c318940f044b189620bae17586a8937b012c04a44e589ca160a4ddc1d7137303ec15749b584d6160a32fc65f075517a600986630cb217a432382c5067e1fcc2978333136a020406989b7819a08ea4dac01500261aec13c8277103d26ce1d184a30ad926c604a834300260b124d7c42108550006000871a93530d7420a499989b210ea4c7c98f132e16ea4c7c13f02b91aee10886bb0425261e07d85c0930b149c2b3856912fe198a4c0c7e10a9d0006000874e92f703a4155472f84f2084a24fc4911302127c324400180021d022f7c3cd0b09090612a872e8057076415440018dee0004120802b0e79068625f857a805717bc015898f034118ee0e681628343153c36987dd130a1c1c4b2873f04aa1ca44c3854f0da6173c07785650d8e1b243ec8381102e1b1442b86170c3a234c31d82bf0582176c4bd81a081df005407780948c77159413e81bf1332160a0d0c565102e06b4473842b004a14b4295841f0c9218ec2ed80a704fa0682015c5ef0056263e22b89878af6259e3a584bf0e8d00ae2f787510af6154c369874b0da21a4436488570fb217f425b84c5097e0bcc01589670e8a0f9419284168057154c36487d910ae1b4c2e786170c3a123c4d4874b0e8e12dc26284c705e61ca41bb81cb0c86058c0c688d301e2004c180802a8bdf17bc4d7498584ae096439f897d90561ca22f7c4590aa61b1c40b856513061b3c30386c90fb21b4c2e7897d0d8a176c2e2868b0bde263c135873f04aa095c3948707039e26122f7c4590aa61b1c40b89830da6173c362897d0d921f6442b85ef01e6261c3834985870226144d8498f8b0a160c4c683dd09b60cbc4c749b18b8a19a4289899d0639261e12b89870e7d26be22c85530d9e181c36987dd0d8e19c44d887510af61d1424789b30e7e095439481cf0a260c5420b853f135d26ce0ec82a90a7e099439d49b188b2154c36986d10d221b2442b87d90bfa261c4b3c57b091e1cfc12b8707136203cc4b3895693631d1c38388db129d26be1e687450e760fa431c8742935b133c25e82f28003) (q (ReplayFast.packedGroup 6 0x18e3a280630e7d1d762a5844910f21dba1adc94d120622543ae406380c620d4031835b0a861d7c2d9836306d61dec3bf878507a615642a789070d8e1b4c36486d1073a0e3440b87dd0fd21a44538897114d22bfc45684d709c61e04247881f08f204044b785188ebf018c2a1836306d61dec3bf83d30a9e1b1c36986d1102e1f7434889530ebe094438780f9142e21bc155840115b62bfc44ec273009e27bc44e881e962328b43d3406380c60d8c4e54b05945a1e424e5cb050e85246e2a584490e8d1e2e45587659236153a031c74d06c6150c031868d01f21c1a346c743065e0f4c3a4870707360ff4346868f0fb2205419d854b10660af422284490e8e259c218406386c6150c031878b07a609443b2406386b60d8c0318251001204c439e87430e8e254c2248b1090fb21f410f457f8a4a15fc21e47658f4a1d942b2826b1396153a4aac56512a92c4654a86ec93c30fd4155435b86b62782582c4d50e9d0d6e1ad87448e3f0aa415581d702050d6e38f85430ea21d2438d874f08a20d6c3a18b050732235a1adc74f06b628b43a04a339466058a38fc71f0e7d1c861cd88d68e3f1c7c3a24045808a040a38fc75106c61c84588836b0e3d2c463908543161b2c442a786d30fba093c5864b118e921ca43838b0f88a2072c46e47318da21a4436987dd161d1c861b182510e621c74390879712a51cc62a786c7102e2c4412c87309623153c36987dd10561cf2587c2ad15b610040eb895c9293076422c8948961b1c1c57e89a49617115c2a54b098f222b1c3c24b0783960aba582c36b0e812c0e3a584530e8d25860eb89608cab039c07a85c08c1719543054b018cd20c7a57fc27513ad2bf6135873c95f717044b081c505591cc639889530e5925f612c82510ea2153c36987dd0e3625f439e4af981da0ff2516c5590f2927861ba874c936f1e2456187128e3f1c8438f8ac30e051e0e549865b0b0117e63c1832f13c104664db85f882170464085446388c628b257bc26d03920aa257ac0690f052bce00e803c95e311fc4654aef80c600223b6c0710ed92bb618f83f880c301840354aeb8b1e0682574c071027a098c10f4ae783a628a2572c40306f20f82571c2510e112b8602b805b02e12b7e1ac87b495bb11542154adb87fa0bdc2004ad984d60aaa56bc26505512b56024851093f304044fc49a78636269a569c7e91215290e2298a428a0f141c1544ad1835a1f743f4823b055203142b8837d0d011a6e2af869a959f128c2ba4acd89460ea42ba4acb894a15ba564c14712792b1e1e988aa958b0e244854ac3865e2b061e989e0957f038c0004abd84961cf255dc57b0712235a55cc26513492ade08085c4956b051c10b4ab38742241a54dc20315351a5e34b854c9563074440f4aaf8c9207040e885da8fd722dc3f588ac955b081c0398214955711343df8a769553074c35bc4a114ee111c35b4aa78e8e1c6c22b874c952f034c04747d7952e1f5a4bac97512c12a9624e892e95471d2c550c1d90e352a7e2ac888e953b1d2c4a38748953709ec1084a9986d21ed254bc4dd0d6d2a5640a854a952716140d38580812703f400a8092952300d43584a8f8bbe179c0404a8589520e742ba4a598ab2292c456857109520e3440f49e7896a0bca300c0170baa195a081c601020526b645388c4849b093439e438786e608cc54240af815e0e1a4cdc3b50af5266626089e689ab0e642ac85710db2205c3f68671065e0f4c1a686df0cde0cec3718691111e069c45580d307fa0fe402685c10ca20b5417a85d90cca137418f44d189a20bbc26a494987a62522340c1dd0d011de622a899a870315a41c0405388ea014a093c209024d1cd64d687348b4f14e452c41b98b4e1de20d9c1b3037212324b6c37112d9233e0d084bf0712233c21845c386620ccc2e186570cc60b4c4cc4a21802a004c510453183e618c42984805874e2012546c38307e12a2e03080a0951311dc2ab4a8788de0b2c16e82e300ae008a4eec07713b92a1623b85a90aad27b6338869f13da0d424dac3d307a226d2541c2cb150311cc2184a7f893a128453c874e94fb092c0004a7b8d421bb44a5424184821e1253cc2550e5129de25087d694eb129441e4a738fd215d2033c067001129c62ac858094df148c52f8520891313640bc8488921f1f643f4890e8d37127434d8a66907f129424e883e94db09443834a6b894a22b2534c27309ce160a4f0c0f907362782187c30f059d1cce3b881d30e65283e24e8a0f14cf12743eb4a659356176c1eb858493c327841fe4a638252055a52dc49d0ab2296a530c7e9067d296e52d856c94bf122c27e4a5b89ba1b6434f8a5a94bb080c13d821894b71074223843c94b314fc2a287af07a61e3a52bc3a7124129561cd892094a703e4528c55907421b6a47ac55911e927961e989e4949f153c13889ca949b131425b82f2905f0d944174a4b8ab6125c2b74a498a5a1f2250bc38f07a20ff21cac395142d291e0ae8a458c2a1542521c49d148315343e0c7c1115928fe250872c947b089c04280a0947718242e04a39833e066c21e48778b4621da51bc4c704b528d602380490a25285650a856e946701240228400946311442a64a2f8c2a057a516c1f10a3528ae2ad849b0add28a607f82ae944f1274456486b8fd21f641cc886b11d5289634183de8b7b) (ReplayFast.packedGroup 6 0xc1a3dbc36d046614d447d886900b708cc1b6802108f623bc17282c700b50c1e18387408e271c4c2a743078f6e0c1c3a784d50d451ede18385e78e9e28b43a64307860e0dd42f3430785c6179c119806311f614d43db82d9004211ec47782e5060e016e196803900b6298c57047b78a6e179e3a085e70e7d1c5e22488e28bcf1c5c138808d0e9a153c3f186c70d9203b408080f90c4e205c3ec870704a21cf42b28203149e0fd410885e704251c361eb8af88d6f0404156804f0805179e19e852700fe160c2f381a50bbd196e26e86b685c70b8c3a245a184e2114451886c70da61c3430b812285c71cfc38d87b705c6168403187430e760f4c13880690cb61ee431e47b78a6e0b8a32dc9a50e0d0b8e171871a8bf30f4c138854f149e1b1c36885290a4e15842b186270ce2205c34882110f6e0d342c38401034a10e418c42e385c61d3218cc89709d2196c35983190b890b8e38b87e1011a0b8c13887430a9e0f4c2fc47e18e361d34031873b011a1eb4171c27105c628c438686c68ea72b8c3a947138ab209c436987dd120e278452745a18b421cfa083c4dd020d16862d0871a8d2b23e434a407f865e0ccc03f46c18bca1a4c490807e8b431c4c36085a10e2d1ea63a485410e8516862d082710f521ee62d386dc8f5303e431e82aa8d831c1c3a087130b421c5c36082710f521d3a360c7130e2e094439e820304e21b04313863d16411eb62a087488e6b12dc39a47a98732240c56986ea86ab051c22884410ff20b441aa47a5828e24ea389c7130e7d1e760a38a9a8f33066c0cf878f92560842389c7130e991dfe1e988188e271c4c38b82710ef703e43f147138e261c1a3b8c1d105590b8e1718a308ed3072c39445f98d8e20543138671102e25243db888f114e15842b185f904211d7e0eb80f505591d762538a068e6f03b455b47318fde242a38bc0630e7517e60a185f902021cc2389c7410e9a25f453b470f809a040a386c69f0c4e051c22885a7156a1ee449641238d3e189c1388147118a169c55a87bb040e035427381228dc7012c58645bd8422084c03d85bc8daf135c09e84428bf3293c2c385610dad16d6160842c8b4f189c40b89ac85c7114413882e287ff09c4135875285c71b4c30b86c7102e1a7c3138147118a2ad43dd8207114e139c1eb812380fe179c2ef81d702b9044621c851080c7018c3a841078d3e205c21e852512e1018e29c87450222048c3ba85430eee15640318771020e1c3447a83a10db21b7c3718817102a1a442a282d90ed60f4c26a855112e20fe43b484490ee60c544e5876e820f1dc42ac889d044e018c2a282d90ed60f4c0838083010a008426a876905c61c3c3d1877306b7152c49989708247044444e80630246150c3d685590f4a151416c878f07a60d6c38b80f911ea0e8436c86e3102e1a444b883ff00421ea418a847905c90d6e3d684d515e9048e2a18122843b1b1c2a7412382221514091821d07a61c1c529874e843b1e445598710824701a444e802102221514091821d00e21dfc2a786c70ce229c4584421d913a089c031888882472c143bd411182461dd42a1889d044e018c3b8854505b21dac1e9802102221c341ad876905c61dbc224854b0d8e19c440b821d0042089c05080650012218413180db115e1c3c3b9435b87362954335866f0ce21a3c4558a0307f908760388083010a0d3c387852712e21dca088c22707a600840348769020e01c4042821d115619c4363854b106611145968772820f089c1e980210eba02843638111020e205c43e826306b50f3e3f088488247150c44e822700c6151416c8879079e16d43d2878f0b4e17e40918083010a1c3c3d484dd001204bc55487368e1f00843cc41238042089c03280a10012218406d812f02461cdc40987a909ba2aa22dac3cf10f2151416c889d00c62c4c1e987490e0e107422480f90042152c36486d110ae1a4420083fd062a0e2417282df08f20af42da897908510f3e43c854505b2227403183cf0f3a1e3c2d385f90d1b008417143cf90f2151416c889d00c60f3c010871305c70b2c23982e2879f21e42a2889d044e018c3a187490ebe0084098800901060284071868d079e1c3a43cc8790e9a15143a484490a961b1c40b8251163d2cb60f58170965311e43a5481388f22ca23ccc47903d604a400447899026152a389c7990e260f3c3c44879913a21e43a3489d8a722272595c0690e0d2ca619482e4964f094438a46e783b21b9a588c0d3069d221e44387068eff2c443bf489d913a2c962a187489647159439e4b219056264a58fc73d12a61d0a58ec1d7020221ba44ec89d0e8925864e38655055625841574a33839a28ca58dc1cb0e592c665838b17849e1ca24e5c2cb08d60b7244ec73f0e9a272c3a08069113a1c1a58ac7e911e922762a28743079f03e41e9854f10de1b1c36986d1102e1f743488aff0556100456d83cf113929c62ac83d30a9e241c36386d30da20e741c688170fba1a445348a7115fe138c40f8101055e2c36027840093971cfc3a6854f0d8e205c4e5873d12a62c4a4e5cb0d13962c4e2a28742961b094453bca2d0e9d17e62fc871693970f4c1a484330a9e272c368869110322c343814a73862a100a031c0630ea126de364849d14e525be3e18570912b1aac27548358f5629dc39c406386ea018a3afc9b70ef9)))) (q (q (ReplayFast.packedGroup 6 0x170a2fcc1c10bf1122624a8488875b15641d646e788961f2a244c567091104160ac81048d17112c3d2467b82361dfa311c01f102514c611982a7013e14c43a64153844e11140a987a28be306f411381530e6514c62a786d30fba14c41544233854e09ac13885f10ea62bf42f8816d054e08cc2268543164d08ce2a686cf0c0e09d4139808107e6150c12782510e0a1c540e984dd046517c630d816d04d60a9c39e85430e92153c36987dd0a0e153c3678607089a09d4139808107e6188c15285f08c47176433284dd0c27143428882f9063917c62a786d30fba0abc298c1d3162d141e0ee850181ea0aba26dc58513221402238c0f1011d0a9e153874e846708cc32142a7854e1d2a1edc5590d8e205c2c186c90fd21b4c3ee808107e60f6c154819f0cf50f6e4858391074615642a786c70da6205c3ee89030b060aa415583db033e17e431142a78ab20a9c238816d0a9e1b1c36986c9102e1f742e787d90fd2240c2c189b309b613841568991131a207a156c0fb03ba0ab2282c947083a2872238c26b0e7a05b42a786c90fd229ac4e685e6854f156404f82a70e9a14c4282856f08e2141a282c6d90dca205c3ee85830a0a0aa22f3c8910e0d14c62ac854d0d8e205c2c1854d0da61f7444487c4854f09c4139827502da1cec2a7890707221b243f4855913661a041538b24875b15842b183ac8a03160c2c284e10cf90eb629383ac88e318f43208817102a160c280854c854f156404083f309ba11342a686d30d921b3c3ee87e90c0e0abc40182338e1e1442114c6c70da6205c3ee86130b0905b63a6809f8dba027c0408229086614dc16c836f036205b434a4229813e08a404085310a6e14e43a182330e961cec1388077054e1cf44058976846711c411988370ded14c604f8229086614e439d82710e9e1d2c2ac8a9d0dd61fa4535883c845308a43a344778b3e222a114c2290db90a9e1288b170e0e074c07882a684530204114859f013e0ce421985e70a6211dc29b82d906de0c943f782dc8a6314dc29c8743065e1074219874b0e76137422382710a6214a42b281f30e7a189c58b863d0f6114c6138874b153a14c437782030c0e1f5c39e45e78102027c114859f11161bda114c74f0bce08a404085a9013e1cec345827110021c1c2ac8477064a17c431e863f102e1fa42c188ad09ae123c28c468b813e02041c386f68453020404f82290361179e3a585e70e8d08fe074823e8c3709c439d423384661bda2f3c74f141e1b72115c3c1157d027e38d822b0102167c1b785350546027c23788690c360c9402984bf05ca1464291801d032206bc100409f81020ce42f3805310d2027a2f3c22b0bce1cf43a586e70db9179e12787470e962a8c39484550bce1b72115c22b0e9d0b3e1778998813f0c941b7847503620b74172809f059e248c345422b84561c6a029c86900a5202e405889e845714d4115808d010220e443380528be30aac2ea80e307661a2a2eac32508ea16a415482ab037a038c493868a849b09ac126445f81e217c4401422b907208ac23488e30ba908ae41c88e30456117c2eac081064a1bdc2d483f30baa1c1c446811312160e2434545d58ab20e9c40185d50dca06f44cf422b9072238c04085a904561d2439d87470896048c15482ab037a038c3458475064a0e242ea48f98196040a471c2710e7608ae040822b036122760748986911b1b6437288170fba184c48148898a060aa2440c239024b04940a5422b84561bda41cc535107121e6041800890731c6c30dc5390e961d24403873a8c27271c15580cb0e3d048e138863d0c82189c34f85a70c262ad430d834b024517c62f8808e900303c428b47ef90e60b3a3f0c2d90d29021e0f58801010e02823ebcb170f73074c4f147b7911a096a3bfc371123d1dc64a3893310650e961d282bf06751c3607a87708d2b11e441c4619872215c22f3c4a10fad05f648a89af031218640be408181021d1211fc0fb0bb502062be82a3010208fc2f345d58ab2148429184d7091e1a542c1423f8baa1d3c2ac805b047e1bda2f3c0810bcd1a56440856c8d2729cc28f43ad875a22c21a1c4bf08da1472040c7b70e8a02041a185d584e225621a1c0ff06861c1c34a85d48687094407f8343055517563bf86a2810302043db874501fe1d342a786d30d921b442e785fd0fb21a443f1886f04d61cf4128824f0e0e1ca41cd8847017a074c00785d481031d1404086930e0e14dc56187428d2709444c9873d04d61b541a1c63d102e14dc58f40818f6e1d1407f874d0a9e1b4c3ee80810e0e2c1c4c940818a9e1b4434886c90fb21b4c2e787dd0d8e1a7c07f839b01de2b0c04783430d261c342018afb0e860bd432586510bca15044d882d301021d2422b861a8f6f016c37b47318b8a250c3348aec8e27068c21e45d588060254024899d063e00642ea86688bf328ac5584517874e1cc2199c331066602aa1b6c56307a2161202dc05b0ea10c1e4ec8aaf13e10b8e4ec8a2b156227c202dc05b0e89018e26e869f102e27f202dc73f060e0b8c03185f906da08cc29a853705b2222c010847b00b60b9428b8129105917e603185f90e9e1cec389874c8bf30c1c17180630f6e018c17183070e761d3413887b90e0e03e42fc82ab0e86190440a85410e9220ec3a382cb15be2a041da89568bf317e43a647b980d2) (ReplayFast.packedGroup 6 0x14c2a686c90fd202ec3a740d58a4a27bc15f84ad085101e6130873a800b1bdc02982c707e6115c2a686c70da6189c40b87dd08ee001428281350eb2081c3844005858e014c22b854d0d8e205c36488570da61f7431383f30ebe1cec28b80050b06161c29485250ac6084c10885b501aa050c2ef86870b7a0f72002c2e900a6115c2a686c70c4e1b4c3ee875f0d92215c09a85290a4a158410982110b6a050c09f84e90d661ac42e2807900090ba602984570a9a1b1c40b83f30b0a014c22b854d0d8e189c36987dd0ebe1b2442b8135138e0aac07385df006a176c34386b109d20ba420f83dd0b6a0f6a23bc4770962014c22b854d0d8e205c31383f30da61f7428245178b42014a282c9c705561e3c38f44b188ee014c22b854d07e608a43ad447780a6115c2a686c90fd202ec36388170eb616843d386d30fba1d7c15387d9026a271c15580e301ce00d41b883250d6211dc1e685850b0e158427444778a82104c3c8838912410f6e10285bc8177156440140af871202ba007c55900a604d440183db0db2153422480bb001d098637b826100a605b4163854f085a12c438d822706e20c9423c802110ee11dc241813889631b4c3ee86c7102e04d436a832506e2168c15482ab037a038c441841907620f342c384d70e6a147a216c1350e950b3e23c852084c309840b682ce86df067c39942cf80a60b1c1f9854f04521d3a130c053139a1d3a114c55900a604d411483da82db1d04138873b04d61cf43a382c704c21bdc0b68a6c840f168c442416d826a014c2a4874b055a1c6c5538b1700a6153436987dd12c2174c1a0861702da072c160801702c505b6029854d0da61f741a089610ba6014c2a686c910ae1b4c30b82710396081c216815d084205b2130c261058f15f4151805b01021be2130c7470dee1d04138873b054e09843a7826b0e7a0ab42ac80530a92179c55387c31005098602982a70e9e15242ac84ab0f8a0ab4553417d888e05f212cc3a30961014e029874c849b0da454341b1868e065616382f28087010c05e417d89ba1ee20b7c5c508022b6c580412380862132029c0530a6e048c29c85f6813f111c282405386de048c04682a3013e05bc2cf83b902fa1d2c192805310d220bc31180bf10e905f604f816f0a6a1d24167874707720dbc09184dd088e14dc29c87430e7609c431e82590e7a1ad43eb416f813e05bc237817d054609841658195086105f61dd8a9882df1d3c1b78123011a05f43a5832508ea16a40d8805310d214dc17285390e8605bc39d85230a4209c424784d7115a096436c417d8e9e1d1c2ac81230be61b643728627035a1f740be81590a72283c39d82710c6e2bdc28b85310e7905f62ac87470be61b7c34c86e50c3a1f7424e84ff02461c6c551846508aa26ec4e382a90e0e09ac13a824d02fa1ca2374c565014a0f5c453823a8c7b167c31e82030dd118f62b286270c5618f4376858513a22b623a9c8ad12160c0c1bc8af08e2b0e3438a472b915a242c51583030cbd1c56257849b0cc51b5e26084308d7f108c21d463784e218da306c0770c1918de45b82ab03a603c42f3460d8c4e19c450f81f28bef1d0c39d874504e201dc4f245d58952282228bc49d0fd628040e4889c890b01dc31382590dae085a04fc09f0e81048e091874c890711e40f5812888ef043451e415582aa087a234c5a303410d060eb8500855b0dc401085450a861f820b6c27312e9048e2be82a30dee0d040b68123055a21a434642ad824605b415686f6859f0ee454c42ad8dba10cc2be82a300b61c6c23b874b0b5211a41678a99075e0ab41794477900e2562091c16d02461bda1c3c8171525048e151857d0e8e016c1c3874f08ee15f4151812300b50e1e09183870dba0dce507874a82471b7438d85390e7609c4403844b02461d2c2d482ab01c6220c1d785d482db05b43a0434186e6016a156c4b5106108ce1818482840f28c4364885708a210742da86d30c2e1f740e58b0702c603d400b40bb8406189c0d68817153622a42c181a5090e1e8c27480ad8c1a1aca007c55901020fcc09a8517074e200c07380f50db21b9436f88170fba17f433785830b0a22dc0cf85df006a176c34385f70d6213a4174848507ba0cbc35f8207040a02b41a0800f017504d631b8233026a1cf40b6854f0da61f744b282ac8c6f2bf4119c63714da08ca066c0cd00be2a3a31bc135067202342f8c0b300dd136e1c980ac855b04d42a786d30fba0ab436388170d921f642e7808107e608cc2b583ad09b514c630487a284b3189c40b892b03e508ce27f82a683bb2bcc16f41358c6e1c543a9813501020fcc27f8233054e1c1c3d8825905520aac396872b03ba07241018565020614c42f8478f818e262c29482128ea705b44c087530e2a13fc11982ab15ee1cf43c7875302da13fc119821d0c4e06b440b86550c1225dc3d1c2030aca220454d478f82da13fc11989a28ea704d439d44e1902e189c27081430f1d190640b862701a2033445382128c6f190440a809f02a517c639685650ea514c631b80c4826b027c09a8641102a054e2a7874c826b1bdc3d184ff0a6208cc15182a9037a05b43d28445089a054c09a85f08f4b1534363881709fe1cf42b2854315391e8e27f823302da2a843bfc98105511d4e2c2873385560aa402588f88e2b13fc29845c3865e)) (q (ReplayFast.packedGroup 6 0x3fc1d08981145206742a786c90da21fa434883950aea15c43fb840305f2156c06b804f103d0cce22b854d0d921fa436987dd0ab20d041ca85d50f890ba625587ce85af12ac46142cd84ca1aa2163c55f0a9a1b1c3698ad10d9106162af86c70da61b240d687dd0fd208e406282a9030a15ba0ccc55f0a9a1f1436386d3035a1f7411c80c5055206160cc818503bd016e08d810b00b50ab654884ea853f074c3a5426184de25ea127c6d30b9e273a10bc26d03820aa20f9c2cd0dad064617b865e80e715443f381f280030004039875082d3277439d40fb8bda2772039c0010b9201ca043c329119901ce03980f10e9a021c3f140ab82ea1782039c53f01561c1c128873d0e760644039874c81d3036c14f40ab81561d3a05dc8ed087a121c2ee401f803e0b82055c0ab010e1d1407f8169055502ae10b853904c202ac2cb80870e9a0c9449481bd0efd02ae05d80870e9a1d243a580ab106502ee192859709fe021c3a687490a9e1b1c36986c90d3e1f743f482ab055203a407d81bd049e0964156856f091e148c222846b147202ea156c55f015d02ae36986c90fba1fa4055425980f2149420e84230ae209642b742178322085c1564261810e1d342a786d30fba0aac0748260855b1d341568744842f1d3439d80870a9e1b4c3ee82ab01f603a436487e900f20aa436383f30002085c0b64261810e0aa43a6854f0d921fa4130874a855b021c15342178ce2189c03b8639042e0f7c0cd867681570aac15480e904c101ce10180870a9e1b1c36986c90c4e06b43ee87d90426084439782ab055201cc0cd80fb047e17142fa8985047602ac199837d06790a9e07f87e284c3020403c8680849f040c03c85f8810f021c0008750845721cc265843084531ae43dc4087810e081e29f873a810f05b4043826500ee1cf4299874d04a21c1c23887df0da2153a100c331067906be0a08126810f021c3a741778b9e050a0b6c53d0e85021e00080870ea105a6435863e82870a24066c0c9152d02be2f3873c810f14fc0bb80870e7609b4137854f02d21d12043c73b07e605dc131800104ca09b4137854f0d921fa403c873d02861d2c2cb853d0e8601dc3c580cd079a0f7c383858b0d0e05b42788087015e0bca0c8c0010b9105de00085c90e9902ee05d874682db0c841df858b082e13dc3de416981fe0e64368869108061b243f486d30fba28a403c85711222013c2ad8a1a82871b4c36487dd0fd201e42498081103e1a044dc413f8eca27d2081c3a301ab12bc2ba40cd88be149c40240bb80f2292c40f83a3095215d2043c7e900f215c42ba890f0ab60bfc2df408187462b3a03cc55d0c310006029854f0d8e1b4c36488170fba1fa403c82a90556012c0748081000101e657e800100a6153c36987dd00f20aac07482a900961b1c40b86c90fd202062ac8907115a160c1c883a3033e270a03cc0530002273403c800180021d3a03cc27304ea014c2a786c90fd2241c1c883a30bce28ac03c80fb103d01e6029890707460e442a786c90fd21b4c3ee85f9055d0006029854f0d921f6436987dd0d8e205c04083f30ad60004043873d04d615944b482a90556160c025819f00f1021e0008086816f08240bb88a8800329b411b800102b2014c2a786c90fb21b4c2fe85cf0fba0204078847101760aac157809504e209d41398047085a186c2a180b700be176c06685f509b6248205bc0b70172061c1c484690e8e1f343a440bb80a6153c36985cf0fba04d407882ab055e025413a8273008e077a03cc3ad0cfa1612000c0530a9e1b4c3ee8081067201e40008183132a021e029854f0da61f744b2873c800315ac046808701761c0c38e83c104d622e400040bb8ad602ec135882b055608ac38240bb8ad61c2c39683c1157e2c1a043c0f112ca0abc58d871c80f329b4127871b00a6153c36980f10fba1da41574037816a0cf200ec08702b202ec37b8135000a0b1c2be82a30e960dc425f85a300f20c9423585230a3206440d78201006e007433d82e506a60fc2043c6f7026a0b1c00280bb0e9612fc2d1832508d614642918431035e0af42d1837100a615ec1c486750e361d0c0108169010d02ee3a782a70dee0b1c05d80530a9e241c36386d30712205c3ee890305560f3407189348177014c4e68afd0bce0b1c1f980d504e21bdc16380bb0e76014c2a786c90fd228ac2ac890707460e441c489cd054e2c4c029854f0d8e205c36986170fba19c41398275026a0fcc38d870703962c1c0898045126a0f344fa85810f0610e42288160817702ec3a740d58ab2014c2a789cd0d8e1b4c40b87dd05520aac0e881c11316040a05dc2c707e602ec029854f139a08a205dc2710dee0b1c39d82ad054d01e61d88468801f014c22981d3134100163a08747000a003c37b82c7085a081c383400580f205b4130800500a604d405d854f0d8e1b4c31388170fba04fa05dc42d001e05b437b82c70b46014c1b88325017611142a786d30fba0aa415581bd01c6220c1d889268177014c2a686c70da61b2440b87dd10ae0aa4155870d0382038c073841901aa17ba007c07902da098400286f7058e0a9c007874f07e6014c2a785590d8e1b4c40b87dd1206160c1b782a8801f014c05d84450892014c00787270f4e0dc4010869512da0b5c15e88430f2104fe15482ab01ea039c3cc81de8177) (q (ReplayFast.packedGroup 6 0x14340b18603122a10bc18b800d09da0b0c32686b08153073c22984a10a2e15341ee86c70da61b2435c86ed06fa185c42b851302c610ac21783170636003429282c30c8a2992053c0a701521f523c1c55f0f89145e229854d07ba1b4c36486b90c2e215c25081cf02c610bc2898a35001a145a007c26b001d1dfe13489d68ef718143454769926e147a3b2c10f023e00f23afc9330b011d4e2de88488e930f8c208474589561f3239ac32505c915b6195841880470b942b680228333080c2a682650d8e1b4c02f86270fba231456b82ab00960662396c7c311ed1af623c86bc8e3f15643b8471d87621c561de82f28d670ec4179417f82fe1232343c5af023e043c3594653875e1ed231ac6530d0d13be277863483230abc06484a50d921b3c3f486070a1a06440d385008e1b0edc385c3af05e500b600582fb00591c2639f8137803a1d02003c007026d0f66197897f07b11a1634286830ca2192416984768d970e643654705864e047c20c47039166249a37cc321076e1042374c32b10fd1b5e22e8830836306c425b857a8d7f0c9420846bd864a148a359c03d116613d627a852081770dc408e841a8007000c05d42c581e60b12340c49d0d011a5e13d87a284ff156413f40d18aca0342176c0c90f1d07ce17681f283630d940d845a1889e16822f9c4790d2d177e2cc85f28b6316ac2ef405b8072016a1f9c3f30b6116ce1f985b287930fcc1e443c787e60f1a196c3f306590fbe1f983ee883310643a2441388261d1220bc4170e89105620a8744882310443a2441b88361d1208dc11b0e89047e08f8744821304243a2410d821a1d12087c10f0e890f8e1f1874487670ecc3a243b187621d121d7c3af0e890d5e1ab874486bf0d7c3a2435d86ba1d121b8c3710e89103e2078744881b10343a2432b86561d12205c40b0e890c9e1938744864b0c943a2440988121d12203c4070e890fae1f5874487db0fb43a243e787ce1d121f2c3e50e890fa61f4874486430c843a243b7876e1d121dfc3bf0e890ef61de87448b2f165c3a243bb87761d12089c1130e89045608a874487830f043a24405880a1d122d7c5af0e890d9e1b3874487730ee43a245a38b461d122c8c5910e8916b62d687448b37166c3a24117822e1d121b2c3650e891aa627788ba8d2f07ec33e46958a9e241c36986c9071a0e743ee87e915fe17e20f7c3890fe9078e0f781e3007906de0db81568d1f263c0b080150b81145e17a82c30a2e0c72346c5250f911a0622986968233153c36487e90d8e06b43138559040609ec4e6889f115a01e408181188cfb08b447f42c989960b220d8c7db036119ee0de82ba814b02dc052467782160282337c5a511f919b613480e70555199e2b287708cb3073c0ae4647810a087a044c22d011118fe03b889e8c7b1f042a7454187a61502268c18309a118de1eb898b07f9007e23c8329003d17ce27b82950b1515ce294852f0ae510ce21985f28adb10cc2b644fb886613ea242c4850e91118e231874885930b243a444f589ea1d2227cc4f90e9113be27787488a7714ec3a4446788ce1d2222ec45d0e9111862308748825b10cc09641578866055a221c4430e9113ce279874885b310cc16c44fd886613f222dc45b0e91151e21985468c6b12d428c460b8722080220fc41f148d052e16a860b029518ce22687c4815b02b4276462585ba0af433a40458fba0114157461b8abe2b2a2fac8db069d022601080890bea2174085461989762a0a30ac39910d9026e085809b10b917de1b5868c8beb0d8c48e45df8462177a2f9c329007211e42908a5f010d17be0bc81888b7b1b243f486d30fba16f22f6c58f0af5156e235883089cb129435344e1839e265a1bec28109c103962b28822811f01d4072808e858b0e6c2a786c70da61b2436888170b9e1f643488095011e211c4b588b107fa0df40248075001a0bd416286470c6a176432c83e1050213921fbc3a715490df61cd885e867b19bc2ad427f89561f12119c4ab1429066e19e877a82b7115c092c5ed0fa5031613f86e8816b01944ed405f8abe099410186c70da61b2431381ad0fba04943f482130476031415587c50ae2017c1be80b50465049613282030fba18c43198ad70556084411c80c50336012c0ad8a3b02490076000801c8323153436786070d921fa425284930f8a15d4289855d07ee06421c3c55912160e1c36c41a38ae21c542b740458c2e1f74154815d02c603240d180448bdb215c3f482d68bc319b42a740a58aca08ec45480a5014e1af22efc47510f5177654f8b150dd51756123873c8b7b2bdc566850104de11c2280c493072a2b3440f86810a0116a60e985531082144a180c4ad031a0c0421745a189be0514220459f83b605822c2c5650c4915b602a8039065229ba2adc68f1021150e1e9832f0c72288c339454181e6294229ac1db038e207a298c55b092e15b228bc64b0ccd141613584ea80d7001c03544eb8ab21b1c36986c9102e1f743f489030b060aa445685030ea5136e064804481a309fc11d80d10b0912c6286851309be1c3a23bc4d90d7d11c61ca82a90556039c340446981f20aba22fc77b00a510f630a815c885b21a4126441f808e057a1eec455152901f61a7834d00fa25121edc1cf14150eb634f862709ba113c0a387f886df16042c3819d13dd0d4e1d0896e867b) (ReplayFast.packedGroup 6 0xb0e1b28652856f01d432083d701b10a86161800d012906662af8265040606643e284a3058d0a6e19284188517000435b89c90d821702120c0010009089e3638627059a017a10dc3cd0825078e2288808837716bc35e41938b32177c3b2841682d7139c0a2827314d215fc2c3416784d61f920b2c22f1511053e11786448237051c24e84550ab22b2452d869f0d420e2435a86ed0f61042e173835905b1026e2d78765057502160f885af1421020e23c808280b70f941d884168037026c046801b000a036a00dc09b0e8e016c1b380650012042c04b812f0e520214592841d1046112400d83270a7e1d440b2874f0772106c1a385a3057a1d2c25084dd13a5006e5898349164a0b64042806500350216592805b01361d1c01080650012042c042812f0e5214fc3a8803d00a6046c0b2874f0772053c1b3821b068e0af4222812b02d621940dd869909ae1ae43dc8b2882170084032800900d2016c1b38089044e042c050810d007a04bc3db416588f20dcc233415192fe263409cc6491449026e06d81310012019409b408380420dc439a405b80b6020c429805b010a04e401e815101362c920a8cb130a7e1d441e985390e9a016c038815082732c4c29f875107a61d1c29c874d00b60214038813902a311142a586c70ce2205c1a785270fda2c9426e8b288273008408dc151044e05c40de81eb03c61d2c394865b1649026e589809b00b6020c1a482d90037006c113836b05ca00240a78ae081b714fc3a8409b80b62c4c03887410a7214fc3a6875107a61e2a02dc22700b6218404d8b1301b61d04197853f15821d4206dc05b044e2184416406780ce1c1a02dcb130692089c046815900b600ec14c829d0e7a00743a889530672014c376881500ca002459282d9034a008424188490e95016e113853f003a036c14d803d0036016c42240db8112089c15080db0042211200ec741003a1d42085c01b0236028204dcaef0e0d02660c181388113022404c81668113022404d8677010600240858227065a07e40b88479026204bc41182410326026c33b808300e2111419c8b2500da0594124826305261efc33388350a961a34363878d0ce22b1a10fc32b0835064e04d86770106090419c819300da087c08e881310b203043f5421f9046042c113832d03f205c423c8131088a2c942a4817b0b361d1c20e87af0e95064e04d88790ced026e0858227043e0024041832d10ba00f404d81f902e211cc16d81930271087e08585f3026204bc0858227065a07e40b8844510460904592837102ca098c149828b0cce1efc2a586c7102e204441a894d115e1d9a0b2c21f00e214fc2a586c70ce21d0c56387508217042c0a788788217042c145829310b2098c0b28823164a0adc3a8873d0aca1dc4219874a821714fc0a8810b044e059415d814f027a09044118b250a8a1d0c40d875106721354403874f0b4a1d2a120c24106121d02196c2910c8d0c26032885b0216089c1b58a3d001207e40944241964a1114044847908e60b64120836b00ca1e0416f8315081e14fc184800910462c94097832d04c60a2c3df83f30cce1d2c25087390d1b137434646678f421e6c333876287e7239c3d0879b0c9a1d8a196c8230a9222fc1f98577068d0c261968309068d103e592808905b20dac16f811d064e2164409840f068d19de11386768f0311cc22282bd10462c942a586c910ae21943a3424188f211cc3c0877d10462c9442486c910ae239c53384a10481208e29c874c8cef217433b4167844e059c00d8859043d11b63a5846d0e8d206e01083710141201e226854b0d8e1b243ec881b15de201c3c3481b87a6041a409c227057628f40fc48118f1a1e4c4a5876090170e842ba480794aa1c62402c38307dd1a362a586c7102e160c3468565147d1ebe3a7849d08561a6442b86df0d92289c2a587ae9003046c086803c8feb0c9c01e47ef82360c9c20c47eb864e106a3e3c1d103821702356c3650bef0c9420d44e984e213aa19bc3250a310c6619b807b069d00c618c874f006209c439f827b0e7a13a42a7456384921c1a274c6c90fd2092447a870688870dac3da44398b3a1cfa026c04d07f90c66018827b04e206da10ecb170e79083e297820f069d06de39e824b0e7d06963a086f70e3617dc3a34179825206da018c031043901f60bc8175103d00c61e986270ce2205c4478587114e149c108834d034a10e403e83d3102e223c31386710b0e229c10881a50a4e0d3421c813d09ae0b4422184450061013602683f8806300c41e985530d8e1b443678671102e1a44303888f0b0e1b8429385630ac20d3418c82d507f2193c32886490d5a0c0c28984e88dc716bc08e82ba8dc30f4c371450f83ae1b82276c4ed0a1d167e227841d09421f1c5854015802a167a3f1c32502260dc420d47e1895615d23ebc7d10f9d1f4e23c832505cd1f2e13287e28f93192444a47c3877215ea3e0c4dd0d3e27b40318ae90881096e0c1825a8f7b153436987dd03220aa23d8c4dd12e2142c1e6831508211e9e08a803c8023110c00882e48f4b0e741c682e28f47072c21ec451028e10f4518479992ba100a1f5c10f07d610623c8c479114906ae0d5848c8f1f11e40fd89268d630ef42bd464d9132206c4a5464588f6256c2ab437d9042073c22984a10a9a0f7428b86d30d921ae430b88570a26))))) (q (q (q (ReplayFast.packedGroup 6 0x6c61dc81b087bb11442a686c70d3e1a2c3a343d9839e1ca21ebc4a10d4d0d6e22683d30aca0d6a1d6c1d308a6190a1d5c32508c21a1a1bfc4610d510dee2d182fb83f61af20c2c6d30da21f7434882af037a0bea025c20304ca26041558ad7009606142a74105940a04120fbc1f70e510a2e2cb83e90b1508a61ee822884e70a2c10941a380a6153c13986c90fd21b4c3ee85590d2a068c39b82ae84e71b1c40b855914d209cc275437986ca1ed21bac5590f8a014a1b4c3790cbd0bee1c485770d2501062618728805b03cc3ef85cd0d22025405e80b907fa100c020802d05f60dfc2eb431b88a21cb43a742ed88921f92126c32504990a0e00d873a842f1d7c2a5405f8332113402f4107889e137418d83170ce21a7c40b83d10506041c2c38581028a1494293856113de10ec324821713a90a0e22784dd06360c5c1e983d71352108c4a189b50b41036640b862707ae0a0c4e4864105da03621b0c3b705e50d3e19283710d0e0cd41c18418869b014c39f4335864a02ea099c1330e510c8618882f28613008c3a6430580021bf20abc14708aa250400a849d135e23a40e384df0a1904a6094815685c7129428642d587da1062124c61b0e9d091e44b850a847f108c244421b8baa1ca2107c707041e270210bc3d5162105fe011874d0a9e1b243f48a2b120a15bc1c4848f095e207c01f817f0e820e9c3f1870682ff0d9c20d841500ca0c841f683e500120bcc01e84f102fd031e011874d0fa2031a06ac0e30435031e011874d0a9e008c3a6873f14560b8c06a83490ad61b4c3ee8217018e242c2ba82470ea21294257855d0e96192419a823f0a76092437b40c78da6187439f80230e9a03541c482d5018e0e8c1d484af060a1c1c395830903a60632184c7510e7e008c3a680d506321d2c1928597083614ec23387a30f221c6a16ac07906f61d042b780cb891e12ac2528747105220c2063c3890e7e008c3a686d30fba085c363867114560b8c06a86490b7e1a0c33f8335047e1bdc063881f0bf203d445b87070ea20f7c16a83090e95031e06580c701ce22ac1d5433585560abc13785f885ab28ac324864f0da61f7410b86c70ce2035425281d30b7a15bc15482af0a4e09bc11f834d0e1e0b5422685a886330dc41b281f485c71cfc3a181530da61b243ee87e9042e0b8c3d286c90fd20b8c1c48319115a0972181c32506050c661ae84ab094a1d1c3a58adf064a00741f483038b2e1042171c90b04bb14f43a8424d90021062124c2d90f46020c38d41538046054a06ac54f065a1b4c36487dd0fd2085c171839d01a9091e2b8874e8463080c13d88a883630c943a481b08047091c3a7802306d21d041b08743065e256c299875107a608c437b854900a61cfc29c873b0c7219cc3ec894f0b39091e01183610e860da43a082310dee256c29987510a862562118c37500450896383820f8492186c39e420592ae1f0a0fac74103df000437b41a583ea1ca20b2c3c30cdd046e1238728814b0e8459540238046029439f409187420242052c54900a61722048c0f91039008e011811a809b013454987308047170c112873b0b56059438d85b10dee11d429b86dd0a6617244348743004601dc18a832507a606940528747049a19e42e78631012102960f7862d014a1dea0f7c44b07a601dc0a38215156a083c33c85cf0c2e024c4a0820513550296271844b07a601dc0a386290c5a18bc315862110ae172c3ef861f0d221bb44a08093069e0c642978335014a0a0c4d5881f0b720fe418189ae814b240c3a7825504ae1ca438380a51579069637b80770e360a042738ab50c5a18bc302861f0d1609343a3411b8e9614e439d81a5046208bc37b871b0dba051c227811b0e8e172426e8537085a21a43a1874100ee0eb42f5860f0cd60054048862d0c5e181430f8809049a108c1ec81c702b902460a38215156a0a041418a210121046e0d2822f0e361d2c36e85390e76046c3a7825510421ca208dc6dd034a08bc38d85390e761d2c2aa85370b92046c3a141a58dba1d2c12e85950ea213741518549104e15642d685390e761a8c1a483d30fda110c16c86f30dd61bc439e86310fb2187c13d81ef0d3606944f486f688871d2c12e85950ea213741518549104e15642d685390e760d243f682d90dd61bc43ec88570d2207bc53385ad0b2a1d441e982a30a92209c0d286f70fee158a0d2c71b011a23bc0d282bd065e0e6419d41ef89ba15643f686ef0c0a11bc378861f0dd61fa43ec834905b20f4c0ac8ac9089e20243a3852b049a07bc475874083df110c0f78830849b1bdc12686390e8111be23d846f0e362b243a3425d8a721cec3a5855704ba14dc2ab847b0e3611bc3a387430b92046c3a78ac90d4a18c4125879d0e79046e56486a10dda13742ac87ed0235170e2d58a0c8aff107415f85c2836f06dc3a74529893212b432443d187a227aa241c1a70e25119e08487a6815302a41be443392661fb2207c6e70e350fce253850a870b1cec15bc0310e85018e22688170c4e13743b8852900c6084c3b68586847707e433e40eb81d60a0c15b40a3840609ec2b2823b014603921b9c3a110bd0c8e19186270ce2083c10a40df870a037c1f7436b8eca105420d83ed0fe90cb62ae838d12090c262cb87e285cf26dc42442e581ce207a16dc6f90e161042163c5bd1211) (ReplayFast.packedGroup 6 0x1cfa074c58b0a2a15ea02ac5a309e212dc02a857b01d2103409540e989e2168c02a858b01d20cf443f40e98b4612dc27880550b16123412181b30a7e03a414d405587da168c27884b70302147c0d588bd007a01540c784050a7614f416c846b0515063e25b85ec830312dc20385ec8257168c25b851f0356162c2468243031e04ac0c0428b85160b7a1ecc73b018e1d3a185c0530ee9078e18581e2879f168c51b87c2877714ec3a8411382261c1a1bec41b151a106211ec47904790d7e0788a6c829b0eec3834117822e1c1a056c4a10da61b2430b885707b6180c48a89af015a05321aac0e50e790d16116871a867b047c2b6433182f61f0a18dc2a110c90bf617e865e861f11340e987bc861b16443e141918da61f7436a81cb08b2064217fc3cf15ad0bae25687d48413159c330414182de1af2093c5af0669000e20e86c910ae16d43ec86c70d3e1b3c2f489af0412050419888d305fe049c00182eb09650c1610186ba85bb0b6416e82bd10c50bde0208430854b06e417941718dfe00043c2412987ca0bca043c12902e1007e043830f003d0a2e1a2830c84bf0cf4490425584aa1df212cc2c10afd0956182876e810b021439441838ed21ca205ac0b50e51001e0c1800684a7118c39441e583ca1ca2124c9370e5108f60c18850805f00bc394418f831e1ca20f3c1e70e5107c625e872883c7060c2694181830606020edc4cf0e5104ee0c1813a83af060c12f41c789721ca20dcc4c90e51062e263872882ff1334394416f83e21ca2055c69f0c0606fc0a2848301550576485838906f104e639980d7027104be53d893c820704bc394407b89ba113410b401589ba004a005c4510a9a1b243f48015001601ec2ce81030c2a1d3a081c103110e002e00a831b0016095403dc6c70c4e0b3439f400b8d8e005418d8627059a1ca439f816f08a2051c36380150406189c462827904c6085454d87ff0da21a4436986170c3a004c26b85930b1614f41e6874300f605740af8127146601d411e848708fe16ec005818a820705bc10186c70c4e051c10a853d0dee01dc3a140158d8e189c0a38a9b002a1d4203ac1cf0491005600a874f0d8e189c16681471536080c00a88c504c6004c26b81030b160f9403a83e908a21d0c55d848f12ae055e3e6874680eb040c3a080750e9e1d2c52687c2820706e42cd877680eb1cfc2cd87410e9e08143a3825506fa1ca200ac6c70c4e051c54d87ff0d921fa43698617002611442af8103002a221c0f1856f0a06057200ac1030d8e080c31388c504f2051c10a8a9b0ffe1b3c30386c90fd2215c3698617002611440bf870100ea1e1c0ab8719072a078c2498015038d055e03b87930776075c3d5815715be1e820ebc11700ee16bc240417f8d8e051c1018627042a231413c826315361ffc16686c90fd21b4c30b84d703b6078c37b8aad00ee05fc0eb872914561a3c124c1cd0559078e2af83950ade15c423f83a90f91076e26b814709b21bdc30d872900ee00540bf81d7072a071e566881e82ff14f43b541038abe1b1c1018627118a09e41318147042a2a6c3ff82cd0d921fa436986710026135c19f817f020626cc30d8729038e075c39f41c7802613643ec8617028e114438080150c16207a081c7e9067e157c131820302061ca40e3807504a61c620e3c4d703ae071c3b941d78b36162c1f482530dea01dc3884103820628ac03c87c882ff1b1c1018627118a09e43ff82cd02fe05ba0e3c4d70b2e0a2c2c5876b079a0cbc4fa84370bfd05fe36487e90e7e0cfc08e859b137e157c2b58729049201e40bf874a82df1b1c313814715361d4203ac2651125004e0b781c704ba004c03a81c706be28c4363869f102e078c1aa85251019071e21e825903b21cfc12c81cf0e52071c12a874e838f096415283d903ae05bc0a3845112121b1c34f87f901a61b3c30381db00ea1b4c30b815d038e171433481cf03c6108c36487e905ee142c2518535072a270217bc509063a0bdc48941db83b62b521ecc451028e09645178908854b11440a3825912121b4c30b89f70e7d09661ee874b07b20a9416c807500261144063854d06e20c9436386c913961a7c3f4874104b2078a1ecc74305b201d400983dd084e1d2c2d7882906e20c9419a82dd13960e2415e86750e810c0e192846b0a450a963a7874b08a20a943c4868a854b1d1c03a814708a20ff41ef41e187620f9418141d782de11443c487ba82df114446f4075828e11441fe8a310d8e1b44313869f0d221fe422087bb01a601d413681e1069605740ec81d7054a05ba0f0ca310d8e189c228869f0f7601d40a387f901a61104368869107fa09b4138814703c20a940ae41e18bc6143c02481e10c6a0b4a0f0cae5080101d651886c70d3e078c2928451002601d43ca8353110d01d63a783dd14621b1c34f862708a21eec0a384410d161b3c30386c90fb20ff4009873f0496095439e872903c201d44b341e1811a051c228815d02be107c0e7823d0e9619442e9801705a6156c00687f30e8101d624784cd07b21432009c6f70026051c22880770f12237c3fc401388a2153437b814708a21b1c36986270d3e2ab43fc81e308821eec2128451028e185c0ae819d00ea173c169864f0cae16e42e28013137900d601a81e0885b08d415d43fd88a229121efc5a3097e11ac19287fd0a45)) (q (ReplayFast.packedGroup 6 0x8463b2828b04210a6618889e6842316bc20482990ec900e62a886c70d92189c3ec8039028e2284108435f840601ca1abc48f0712245a1a7c28d051600f214dc479064a16bc4124299849a0a5a148c0030e9d03062d7811d000621641958419070603041e58367023a16bc128885905220cac20c854505310a3e42c828f05660cac14d8520812f0eec001809706110cf6427854e86771e5c2c14337964a1cea19ac5a503410cce48d830883e70c3c0f98a6d0e9d0c8e3b980030eed0c7e2308336862f0e9c46b42cf89ae0a5a02ec32f067500be017805c83d707ac167430d838e060a183c24d0079096e19286ad08f2104406e80a703d623cc0ca40b38166096a17dc0b3078d0bae05983c8824302cc090406d816601b2058c0b3016104260848706822b045438342e187821c1a16fc3bf0e0d0b561d98706805f00bc38340c181821c1a166c3c50e0d0a762be85b2853715f427e42998afa0fc214bc58b0ea10a561f687508527166c3a8428d852e1d42145c2950ea109ce14e875084cf13e43a84257851a1d42128c2930ea1093627b8750848713c43a8424189e61d4211ec5890ea108ae2cc87508427163c3a8420b8b261d420c2c185000507f61998052803f07f400f406980d20c220cfc5af069d01d60cf8074840f11643c141f381e223920f6c4570e35078622a83d683af0dc412641bb83f606ea0d9c3710fdd06ae22d84ee8327008c553418f80ee0c8a080c4bb091903b6001874a8173107425081d3075a10a428980e7057e16da053c3e50ea101fe2c88750804f02e405e8027014d007605981d6800b063c3a0800102a61bdc3a786d30fba001439e807f003a006c39d8ab91329007638d80050e7a00740a986c70c4e14ec166820680ff001439e874102a61b3c30386c90fb21b4c30e87dd00021bdc03f87b303a61cec00d871b08b203b425383170a2503b64b581d30552099c4fc877f103e1254076407f8e82054c36987dd000a1cf43bf801d0d92215c3638627031e1d3c00086f70a921d2c0d5838907160e5c5758747032604040d9801b0e762b5c1018265060e1f1c10982090bca01fa0d9c7470e362a9c46a8915103d06ae39e853f02a61b4434886c90fb21b4c3ee86c70c4e1cec56b820304ca0704139419382a61b4c3ee80010dee1f2c583816d8e76006c38d40058e82054c36886910da61f7400081930e0e0e6c07c8819080606ac00287470ea206cc23489a503a2074c0e080d70bb2199418f82bf02d906ce0c781b1962e1d3a0d5c74102a61b4434881930e0e0e6c07c8403062a1b4c3ee818f0e9e109c58b801d055e2c1c0de81d30e361d2c4b3846d0b1e148a0c9c18f04a21d3a0b6c67502d9063e3a083990bc1063622881cb0c8503b615780ed10e223542f7881e83131b4c2a6415587ea0da2094c5970ea1043e16182cb08d622d40f982f282170fa43a840bf804208b40fd823c8147153c24286c6813b238418f409986ba0f8c20c407d82160b82014c18d031200a403e40978f5a2c941c2406f87361672035c5590866153a030c1031545016e0b8877680731d5452b87568007016c01c800300dd016e12b805a8007168c00183b1066a016a01cc05b0b46000c1d8833500c200e418440618b460d5c0d840398b46008c00183b10342016c01c82570662123c03086ad021e047c15c82b50756151c43e8069881e1d1a02dc02300060ec401c8751061601a439f873b04e2016c37b854f0d8e1b4c0d688170fba028c155835f0e79016e39f80390ea201a439d82710b46008c00183b103421d1c185809d00b60c9435680e31002025c3f240698b46000c1d881a100721d4400383650b46000c1d881a100d2023404e87c303161ab405f806b0131027601c87510b46000c1d881a1000d025e222844909e901a601c85a300060ec40d086f7012e01a409440978006063c1f386f70a8a00e42d183b103420c941be8801025201941e78299012e02740aa8008825304a43a8418f8b46000c1d886be81d30c94290405b8072168c00183b1034203a402d412b84821d02074c5a300060ec407486ac8253001439f40e980721d44011830b01c606f4437873e800700e400185a301d206841dc801d0e7d03a600185a3025212dc07441298006168c17984c501d31f0c01c805b8ea2001e3a082410e7d000e1848003000e016c228871a80b7000c22285a301d208ac02d82f281d3001c0118aa70005015622484510e45001e526837a8007168c02a84b704ae1c1c00382fb00721d4402d8a790496095c38384b7066211f42b584ff0e361d0439e85510aca1b1c36487d90702000c2d184b706621d0427f87471052233a001c5510d92215c3ec841d0dce2714001820b05d5016e2d1805a800f168c02a84b70046001c17d8724800f02cc25b833102b229e4003806c80b70c941bf40558b46063c179403980aa00e4262812900b604ac2d181930dd203a202dc5790073015438e85a302560cd40958039064a016c0c983ed116606ec38d405b864a168c09581b30eca016c02a871480730c942d1812b03661d940ac830d0ad600e40d5840514f906ae09580550e3a064a01cc5a302560c940d98039035506ce0f68930835700f43b282d4807304ac2d1805500721c741b5412b8b4604ac0c7c3bd11f9060637b874100021cfa095c12b00aa0784179412b8632) (q (ReplayFast.packedGroup 6 0x2a20ccc73b033202ba0ebc49d03da21220dcc67100ee17d2058c3b906ce019405841958482094a00bc0170e3500be1b2832505b6029c1b08050802f1d1c184873f005e005c0ca81b185221d2a0cac3391212145c36987dd02c6076456b81b10e79048646a881e822b0ea425486cc805f1cfc184802f0e8e04543a3812102c7036c39d412188ae153436487e914961b4c3ee8341024207141dd8013055a039c13787e482430d0432182a901ce09b415680130775045622b854d0d921fa452583950da61f741a0861700562344566877905c9005e39f87410002005c37b40dd864a0904230831f0a42123c02c81bd103a038c05440178e8e005c03f874f02520c24019c6810e95005e12e873f0e8200043a3802f00660c243a7800301da153c551801701b61b4c3ee800315461cec56b821c80671d041d38371061200cc22b84ab0d9900ce3a083a70612115c3a186750d9a1a0415e848f0e9600cc192803b079a060c09f824d05a20772022c1d7049a0112019c3250076075c1268182802f128422b85510dce1b4c36486cf0c2e1f6442b860702c62454217800d002e127c1c98200802f174435580170066012427640518d5a0c9406e8121014e0144084824305e606540dc831282130c340fb82f2815b090c14a8407061900ee01d82ee81530dc42fb402f8e361d1c084830902b60a4439f802f02120c2437b80010e8e115c3a58153094208a405480690159042601783090e7e2654124874f02521d1c0f78741029a115c2a986c90fd2179c39e87cf091e1ab41928109022a0c1c0c14249932a1d3c3a3830908ae1d2c24e855303db1b243f487cf015d01161398296805f00bc148804506121d1c3a584a10631011601789950e9d00be046874706121cfc01781ed0e36072c022869d0dca0b5a017c113064204a41b883250836106402d82950492060c1268af3005e00f202fc05f015d0c86184874b0e8e127418cc7cd07750c4624781ba829f16b40a741a9864a0e241d7890b0352249a17dc0590821096e0a0802100b2096c3e942f1876e17da111c2230dc5079e0f3824905df0a540eb42ed829a1ab2086cb2b000902c620a810d016101b6545806c85d7051c32c417982f2146a159c41700b2147a14fc4d70026090206fc29704ba037a145c44d09ba20cc42082e284fb1c8416241bf80ee15443f38214835f03fc15387d7065a21bc0ce8269093612bc55841a98dbe111454a4185907a1c6a074c297052a22cc0748297052a22cc0878479064a118428f848f00d1051605a8740818b04742d78418809b1b1c40b86d10d2218dc026402785e20bbc1758185012e092c39e829f051629e427f838908fa1d1c19986c70da61b2436881ad102e06bc2fe88570d2203144af84ad004e03dc3988175028a09f427381bf03510a8640b81ad018a11440558731039a03dc0b1804906790a7e17882ef05d6061404b8451096e169453c847d0486036c39d8013028e0a6414b825d07de01d60618075148d0a661a782b30652147a145c2f105de0bec17584b70ab5061617882ef05d612dc17d855b05e20bbc17584b70ad61cfc07c8153001e090c0c2425580021f1c113c64b024b1f34092886284232544463855283ff016c268419382a61b4c3ee880e82fb0b4c38b405f8612089c02f804a801f003c3a7409d84e20cda029c0530e96153436987dd0d8e205c0d686270e7a09ac4c1897712ca1f9415486550dee2a8c0ec860900361a5c39d406196561bda007c09d001e000c3a58747162e014c229854d0d9e181c36987dd02fa074c45b8336801f000c3a580610e8e003c39e406182561d1c02980030e96114c2a686d30fba1cf413580610dee25944ca406180060194004806105510276095805303261bdc07f854f0e8e1b4c3ee809d15b21cf204ec0530a9e1b4434886d30fba027458b80530a9e1b4434886d30fba03fc0ff838907860ed416684030f5a0bcc50b846908be1f3423e804f095a28220ffc359068e0af443187ac813b03fc3a183d308022b6c58b8a6d00a60eb404e41938256014c0c98b2b01f21d1c0ff87430062153c39d86d3003608420ffc3490f5a2c4c0ff42118fba2c6438d41ff8256014c39d8271165603e417641938e8e04ac02981ff0422064c2a6421182561cf413586d30fba269459541ff80361cec595805300620ffc07c87e508921ea20b8c9a50552000c14f41579302014a04ec469134a1b840e082750139049625682a08133016c0dd4083884e04ea02dc29100b30154184848f071224e202ac309000604a402a824d00b20e0c1d781d700b60d5c0b8405b8252015412680590706075c16a83af0612000c12083250e7e084406d80990e821d3c24783890e861cec37b807711ae295c33586270ce2243421a857304290166492805584ba01541d7812907060a5c3a1830900b61d0419283890e7e235c222852100b20c6420c405b80aa04a41dd8383052e0c94247829b051a22cc290846b00d1015614c832502520c840ab852100aa07fc459834f052a0a5a02ac1c70612000c24780550776016c3e6879e80b70c24228848f07121b3202ac3bb064a04a42908309091e0e2400182d900b6020c02a812480b7000c1928129051607ac14a829700b210641b2825500b61124366428b80aa1b34393415788c20c2414c848f02ad049639381250e45) (ReplayFast.packedGroup 6 0x1cec3a1824f0aa1000601e801f002e000c000829300660cc401a82bb03f207a414a829709f60eea01ac001002e00fc06d825d04961cf4001826300720c22019c001002e007c01e80db007e1d1c001874b052600d412e82bb03f207a414a82970776111c27d8033061100d6125829304c60d3c1848549006e042c01a403f807a007c00b800105261bdc044811d00a20d9c1dc803f08290146000803d002e1bdc00f830900062c0c149811d00a2097415d81f903d20a5414b83bb09f600ce019857a80a30974000801f007a0a3437b811d0112066201fc81b052a042c4fd403d81b600f400080170612000c581825d04961cf439d82030e8606fc38d8147077500f60008293003e00f400b86f7023a0aec0de80030e8e1cec1dd871b0e9629fc308403d802e0004125873d14f2007c001826304a20a341a782b5007e0c24581803d0aa21b1c36986270c2e1c6c39d874b09c20c1201ccb03007100f614986f7007a042c0d9403d8dee0a4c01e83670772019420d808b00ae028201ec6f705260144019c38901621d0200fc017000600041498747003e1d2c11682210dee00cc15882b904ba00f419883b906122c0c39d87430aa21b1c364885700aa0f3414b84170916078a02ac4a1037100f6000801704ba092c3a3801f0e7a08b437b8221045e000c01b83091606154436386c90e761d0c3a086710fb2080c13c8077065e22ac1048150806f1d3401b873d00731cec1af8742803f036c00f80230469007e00b800100661d1c1dd801f0e7500ce00b8a790001007e07688210689005e3a78033002e000401c874b03f6020c00b80390e96000415c825d000207ec149801f0d7a0c9402a8416803f000402c829500020eec16c8293007a02641b2801e81330eec16c86228107016404d403980be00e2019c03300020d3c08f80170526020c1958099082d020e01c874b00bf1a043a340338002095c02f801d047a029c01c80010e8e00cc146834f05260cac084405f800200e412b8747138212ac3eb873c80b3093414d40398002005c0a7874c802f005c3a7403788920eea00bc747002e0c242558318802f005c38d403586ba1c1200bc309006e017c06d8747011a15240008293002e00d414b80390eca02e4216403989ae093413380130eb100d6046854905260a5405381e5085a1d9420580350eb209340c1830d054900d622b89c102161d0c07483170e81005e3a3845700020a4c131828d069e079408f8017006a1d6419580590566106420b82410712071c3a0835d0071016619580a7047a042201ac34f023e00fc14681e504ae098c22b8293054601642a886c70da6189c30b8083006a1d9a041c29f06560aca02cc26308ae154436386d30c4e19c430b8059006b080c39787ff006a265c35d405f86121d1c22b8001093a017c2a94059879a042c4f48760806f1d1c041803700b2036c3ad4059806e1bdc18480010e8e016408981418e7605043a541c78eb2090c3864141834a088a089c49d0e76046c39e855f0c662c9202cc2510e7500de09d874f0e361d1c0008309006e044c02c80e985261d2c14f80e880b30a4c146834f03ca047c02c41139212127402fc6c90fd21f3c10d40378e360c2400b80010e8e017c01b40b9834a1d2a01bc0370e82115c14983a70e960a7c14b810b0163235c3a14037823600da02fc0010526095c146834f03ca047c01b80598e960a7c19581f7061a0acc05382f280a30c9c05d403792121b243a08a610e79006e0a88638802f2704000c7470e7e0004184801700fe000c3e1874b091e006c01b81d300a2064c37b405180061d2c1dc836703a6114c42483ad0d9e038c303858d083500de58b802f0dee03c439e81530da61f74155826502c500be03f87c303b607c458b80368037000c3a5899514da074c39e82ff02c5005e3a7802f0e7e0c2402c87470002005c028801b0956064c0a981c103a21b1c36986c90ce21f743f4825d11b20ba42b787430512149c06b8b1080370234340874b0252006a028c0b106121d1c0008339002e054c364805108a611243a5836500bd02c63a38017015a123c24e874b02520502056c1ed02a500be3a783090e7e01643a38001002e031c017405f864a04a4120831f03d607fc14a841080a312ac3f4856f0aba1f84515885705fa08ca017c08d06ca017c340874b02de04a406e802f015a014202fc05f02a5016637b873f002e0a0c10683d90e9e1cfc184874700b202c409487530e9502c639f805906121d1c00080170ea61d2c1b3825a80b32cac000403785e6029c05888f0803700bc0e381408003005c02c87470612006c39f874100021bdc14180030e96114c0e984a100021bdc03f88490d9e181c289831506e200dc08982e1083500de22988490d9e181c36488570da61f7457b850701720eea00dc0170e7e1d0400086f70036097439d8059132a1cfc3a080590e8e000c3a583090e86114c2a586c7065e1b243ec83a50da61f740d68af70a0e2c5c39e820304ca19b410487e5103e00dc2b485fa80b31cfc3a080010dee016439f801703af006c1ec419993f6206a02cc747002e016439f40dd864a0bec35e40598e820164094874b06121d3c0eb83a705cd01660fa874100360c243a78059074e0b9c3a58199089203720ccc2e70e9605bc366848f0d79016608981d70e960664224819500b2)))) (q (q (ReplayFast.packedGroup 6 0x16bc006816f000201542ac836503760a6c06e848f09ae0f344ff40558e96000c000800f06461c9c006832508f20212024c049061228b40004049800204ac39f80258e9e003453c401793820036012800d09fe0c245818016808f183416880a2804b000400780570e9e1cfc023800d039e1d1c000830909fe2c0c250859d04961cf458586c70da61b2436781ad102e187442b860713060c040128add03c20c74296866501a21762023c001001e015c006830909fe2c0c3a384a1008e1d0402c873f0e9e092c39e856507720d9438d817b040609ec02486f700e61dc43d4404984f608341a28021023a02ec0508415062a038432687ad0331011e02c8001001e1d3c02b80470dee0154184800d00021d1c42486c910ae1b1c33884ff16061284524842b08421eb43a18073037e01dc140814b1219011e38d873f001a000418484ff16060d140108371023a092c050873d00e209ec02387ad0e860cbc2a580490d8d015e02b80598e760c24006874709421f34592405780020c2401887430f5a0156006830915561d1a028c001009f003c39f404b9356240a023c00104f6011a024c627035a19c452e8231016e0d440ba814a808f1d1c0068447083a080c00085650942252c097809f0dd61bbc0a485ff0c0a0962019c02100d900662d7811705d9005e000827f0e8d00360008747061200343a58003008e1d3a006c00106121d1c02383090e8e00043a5874f012e112400c854d0d921b4442b8691001a1bdc0798a17002e1c6c0348033122a0844256896310c5005e3a380010e9e025c224854d0da21a440798a170e8e0004007873f0e9e025c224854d0d92215c36985cf0f9a245400b8125095a1aba006c74706120004007873f0e961d3c04b84490a9a1b2442b841d0032012439d80890e36092c4af89150e7a218c256854d0d8e205c4c486d30c2e02ac368869105420e3c1cd8963103e003431d4049811a1d1c18480010e961d3c04b84490a9a1b4c30b86c70d3e00c4024871b028e10fc460886302be0b4c0e6800d0c01012600083090e8e003c39f874b0e9e025c224854d0d8e189c0db8a9b027a17ca00cc309000200643a38047895618f2021c7d700790066000800f08721d3a00bc1fb00021d1c04b84490006152c36886910d92215c363869f0b4a1f3448a848f095a01bc23c85230a360c5426b83f9136a1c5a000c01700320004021804706121d1c1dd84490e5a086a023c74f003229e400b40438032270400b40378d921fa4112401987761d1c184804306121d1c00b80010032167c3a5804702c50066184874700322aac3a5401981b6000418480370e8e005c2ce86f70e76012455e848f0892154436886910d921f6436985cf0d8e189c38d81fb04161cbc00c874102ca11e401f401981e60e6c4ee8847070202541608529003101263a387cd061100fe28d899b04860bca01ec5630e7900de3a38309155600fc184803d01b61d1c224801700021d2c39d80470e9e12ac01b4047828e004c14f844904161f34247849905320a5c12e857b00ea201201ec03d0e3500fe1848747007e010e3a2874e807f167400b403d8e8e00f43a58aab061100f605f801680331744341801907c201241fd4017802e1cfa01bc3a10d9900d615e805c803f06d40434017802e00d400083090e8e00dc00b80f9003e1bdc0c98153016607040e886d3046e1f742e781710776050c1308254803f0eec184801f050600043a38037002e03e422487e50c8609b413781d10bb620ec36985fd01f21f340c38529071e02f201bc73f0612000401e8747006e005c002833914da1bdc39e80ff02a61b4c3ee85cf12d20abc3e38227077500f639f8309021a000201bc017006b1d3c0638162805b04f410c4017803e05640008747002e1cfc016874b0316084c0ca899501f20c24224883b162e1b4c2bd873d0fba0e243f286430cda06740ef804f067900b639f8017003e00043a38037006a0c24141845301f21bdc0a986d30d921b443ee88570d220e7c58b86430a0e0aac39e81c904d217142488663071e00b201bc73f0002005c3a3803501f22c5c39e82650612114c3f24035932a005e3a7873f002e000400f80350612066c01b81628073011c04a403782b2012c05740358e7e00043a38017093a0c240cd80ac802f1d3c39f801f00021d1c01a8017006e0c2437b8449088a2cac141874b048205bc0ac8039091e147418a83a101f20cf201cc09110161b943ee85fd134a27640ce81df01f2048a01bc0170dee0c240ac8b2b050603e40c487dd055e26940ce85fd0742276402181de806b1cfc000874706121bdc0028b2b07420b9a00fc01f0e3500ce22b85c7057e0e6c07985530da61b2436885cf0fb2215c34880ef12d624543cc40278e96062c109899b0af6009c4ca401f827600cc00f87410e7e00044ca8309006a1d2c0c58213133615ec013c3c3004e0bca01ac74708ae00040ec88dc803f0ce400f40338e361d3c019873f006a00040cd8308806b00cc39f80010e8e0c2422b85530da61b243f487dd02b6179c39e89bb1432292c5428969024100ce38d874f0e7e007c37b80010e8e0c2422b854d0da61b243ee85fd0fd22cac1d080f9134a0e5429882af10e22a140e2881f019e1a2200fc0010e7e005e00283088003005c001874b007e000407180db04ba0eec3a384470612) (q (ReplayFast.packedGroup 6 0x158c03383090e9e1e542af873c80cf1d043a7830900ce020c06580428017003439d871b00161cf2034c00d0c4e1cec37b871b0e8611440058147002601dc0c78093156a0f540d3828680af01a403340298a9e1b1c36986c90d9e205c2e7861d0fb2181c07780ed0e7a073c22c898307021b142ec866500521d74309400d964a0032012c0a705aa1052006c00d0611004602b86b0801b0eec00680250022000c04a87410e9604d439f4095804a004404a86f7023a02641b8873b02f6092c2a786c70e7a205c0d6820304f615942c280e50472135c1e68173082a02bc35940958a9e1b1c39d862704961cf431f87a880230eec008874f001a27343a0401180220eea01ec4a5040e00f2023c56301650046008800d0e1100464e08025022e025405e800d0e821d3c38d804706e2026c3a584a5121211640e7892f0d8e1b4c36783890ce2185c30382e30a26135c18a87ad0022104c3a182d1079a27d204dc0950b5e049c192819f01360b7c1794047812a158c39d86f70e7a153c13d86c7008e1ea205ec3bb017a0f6400740bd8ac60034059800e804b0094184409793ba025a05cc0050e7d02ce3a0874f0e76046439e409f8166029c1d78414801b2c941dd8309001a02e404f809d013201ae03582f281731eb41c240b7803a08dc1424001828a000205ac3350001001e003827c8167081400040b1821e0002057c101000102b617b80008157186400040a582fe0002051c303000102861bc8000813f1b5c000409d8586000204dc1ab000102661648000812f001c162409588ba0002048c4310001022e1a18000810b2b7c00040838266000203aca81000101ce0d0800080e3255c000406f800e259a036c4b5000101ae25d800080d304c4000406188d6000202fc4c10001015e2658000808301040004051897e0002027c2cb0001012e2398000801b2c940064049800204cc033403990aa000200cc0b5000100363a7800d07761cfc39d84e902a5003e41e8000801b0c24007800d00321d2c01289090d921fa41dd803182ba0002012c73b0f5200c41dd4019800200941dd400d801a1d2c01c8908801b1cec1dd800d0031003e184800f0776000438d8a750c7900e636487e9041d003e0078308804b2acc087400f8e76003c1dd4017830a0002007c0010e96043c006c7ad056d001e2138001861200340038001002e2acc007400d8e7e003453c874f002e001c1d089070001005e0008017069a00344ca8049002e0144034805700d20094106816d002e014402580690002156437b854f0d8e205c5348747000e00042a786c90fd21b4c2e787dd01fe28a457f803914b1012e034801700a21d1c02784570a9a1b4c36487dd0fd2001c0008747138e21c4025405780021d1c22b854d0da6001c36487e90fba271c58e804b95fe2962012c00d132a01843a380570892000400b8051000e00943a0804b00be1bda025c05700c201a400b80510002153c49c86c7102e1cec138804b09c6212a030c74700ae005c02884970952018439f8b0b0d8e1cec34f8001000e1d1c138843f136a169a030c0250e8201843a3801700a2125c24e805700021564003800d0a9e1b1c36986d1102e1f74348806914d21cec138804b01d60aa435b81de80d3005c39f40578002005c028874700ae115c39f8375002e01443a384a9092e127402b8001000e115c2a686d30fba1b1c40b873f0ab21cec13882a906760db4465405f814a24ba02bc04f0093005c0248050809f005c02885490002001c14e8747093a013c3a540518002003c3bb404f891e1c6c0008007001a094c26b806b0f51012e003839d071a153c36388170cba1924325804b0e8e153c36488570da6173c012831a8097001c00080fd07ea012a024c63d0001009619c8049000f0c24000804f02561cfc00b8007009e1d02003c74700ae001c01280510e960e9c000893906221c6a028c74708a6014202bc457004a001c006854d0d921fa408d8055867e1cf2012c025000d014600083f70e8d001e0008007009f000402a834d00be2cac3a3804f00be014403483390dee115c2a686c90fd21b4c3ee86c7102e00342f38a4b00ae1cf2034c0550e7d017e028804f00aa00043a384570e7e153452081150da61b2424b87dd0fd2271c1a083950e8e115c000881f03fa039c3f2405180a20156184806d00aa003402f8367023a08343a581410b5e0bc4034406d8002009402a804f0e8e115c2a686c70d921cec40b87e90e962b142d7800d00be0d9c08e8001082a046c1e6835480bf0c240128055002e1d2c37b804f0e8e115c000854d0d921fa436985cf0d8e205c2d7800d034a03bc08d873d072a1b1408a8a4b0352207c35681970ec90156012804f0e8e127400084571481013e000805f069a01543a3806d0002013c02fc309004a017c02a406d9486000202ac0550e3501a642c80c1043d015e00087470f9e09ac4aa8965120e12a40aa87e480ab003402a8103105901563a5847906ca0c9400080570dee008c185800d00aa01a4037854f00da141439e85e70002153c36987dd013a2362037c0570e7d01b616e874680d31d1c3d68449069211e41b28325000200340b7873f02a61b1c364869f102e1fa456280690bce00043a38449115a0e545258115091e197428e865109ae05f2034c73d00b203544aa40598e7e059c39e40578e96) (ReplayFast.packedGroup 6 0x54c36987dd132a259410e40138dee007c3a780030036054c36886910da61f74363881701fe004c00785450e860f4c2008adb062a2bfc15781bd03a20dbc26b808a803f02c40068001069a1bdc00f800f003603fc0cd871b08a2179c02c401f8346006a009c0010302004c3a780030dee006c39d827102ae1fc2009c0b100020d3400983848037000439f4013802600dc0244013800215ac1ec401186ce027a003c263059d000601183090026001c08e8371000205ec53c80110112092c07680db0e361cf40e7800d089a159426e807b10660f3436784190c0e24fa008c00d0002004c53c80ed089a1cec2a886d30c2e0bac0098001000e04741b880110b3a0d14019871a80270c2400980db0036001c0098001001a022438d844d106629e436386cf0c0e00e200dc0070026036c006801b011200043a0871b0b3a0e6c228824b0e7a00ec589401b804a1d2a009c0070002006c009800d000200c4105824b004208b402580290b3a113453c87410e761cf41cd88330d8e1b2436886cf102a189c3ec86910c0e08fc016801f04ba01d401a8742805b080c0618279139200b4049401f801a123c038837704ee06f40e1801f112e240415d4031801a00c4023802910661b1c36986d10d9e1a44303800d09ba205c1e8844d0d3e0e143a0873b06920d8c1cd8063134e036414085c10ca20b4c23b8247094e207a01cc00d09ba00f2014c74b0002092c005800d00c2000402885a5045a00840fd81790be5006e00380010072004e125800a800f0c2400d80db000e1bdc00d800d000229e42ce801101da113426e874110661b243ec86cf0c0e013c363869f0da6173c40b817b049600a438d822116461dc403d801304c6235c3e08389069615ec464848f01c619ec286404f933a0fca00dc00d0002001c37b80110006013c3a5844d0aa21b1c36986c9102a19c42e787d90e82097439d800d0b3a29e4047824b0e7a1d0c11f801a809f0034076844d0a9a1b1c40b824b0e76003426e85850e790046000817b002202740358330802b041c288400786121bdc00a80db000200542ce804f000e1d2c05a825d07121d0c3a080fb0e75001e006844d0e82001c39d404f86121bdc00a80db001a013c000859d004a1d2c22685530da6173c0b4404f802a09743a1403d820e073c2884015802a00f2023ca79000100f62f880318b3a000200ac001004a00542a28309007a1d2a00ac02500621d2c184801500190096027800100c20092018c04f0002012c012874b00621d3401ec24b001a1d0c1ad873c806302ac3ed8084804b0144048401b865e006a000c0010e9d004e006844d0ee225c4066898d0d0a1b0a000c03d00620c240068001008e11342a686c901b61fa4023802500261d041d38a130236002a009c013023a0dc4012822d0065011e006825d00b50006006801301621d2c226854d06720a4c02180010d9e181c36487e90026284c2728389008d010e01c871a806300f41848025008600c400688330d921fa4535811b00aa1d0200ac71b002a1cea018c00d0086004c41986c90fd200c2021c00d00260134021805b85b21d2c0098371004a049c1928061124603141c183ca8087004c1b8874b024e0c942d78042809b02c43a5404387d6016c021403d804a00f42f840439166028a01ec013016200f40218389001a0c243a58a310d921fa44368a130435010e00980a0807b004c058874b01420e2400683090e36113441f86cc807700341e9856506b6152c10b86c90da2138c3ec8691009a017417a89de80271d3c0098308803b013c0214013804a004c00e800d08a21b2c3a0401d801a11441d083530d9a157c065821a802700f400980890e35004e012801d001a114439683a105461cec0068147002611442a686c90fd21b4c30b86c70c4e242c44d88c5042a069c069841f050d007638d800d004a00f40078021045a012c1d0803b070a24643a585f303f608ac096801f010e007445180df0489010e03080ac807b1d3c01d8025007a0c24151854f0da21a4402186f70fee1d0c1e980da8087153c36985cf0d8e0e14034403d804a00ec18480430e8200f403386fb09aa036a033c3a101e61d0c12f80da807b1d042a786d30dee00f439d40438096009401d8043041a003c03386fb01b60e841518559121617741e986d90db60e1c40b898b01ee02da033c7430a82036a021c54f0da61b442e786910dee003402780f306e61d0c39d831500ee1fec03e403b80761d3a01ec5cf012d00ee012803786122acc12e402586121d3c033803d13820034021811706e20a4c012803b006e1d2a01dc293024e0c94030803b0e05010e021806d001a1d2c0e7828a80db00342ac804308a20dc409383250b5e0184062805b0a320f3426b8216808f0c5405d40439382011c0214037806e20ca023c127064a16bc16a878f0e3500f6184874f001a019c02389c108a2045c2a886c90fd200f43a580b10ac61cf42af810480bf003416c86250e85015e0278365029a0d1a023c00d00ce045c151871b1382015c3a08047041a036c2ac805f0e961134252828b00f61dc4419892f03aa070c06b8285102a0e441d1823f103d017e0068221009606ec2d781fb00da0a3c15d404780ce1c6c4e0804700871d2c2528042808f015c08b81bb064a16bc02d806d00be105c1798047014d024e025823a80cf))) (q (ReplayFast.packedGroup 5 0x4609a8010801b235c0084007889a0032000c009001a005c00d8003089a153436786070da61f7400284ff0e9e000438d8aa30026001c252818d002a1b52003c01b000613fc551871b000e1d0c2f380090022005c006801b000611342a686cf0c0e1b243f486d30c2e1f7409a80050e7a020403c802b0926234446a813904d2136c09f870f02220582009c00d0022000438d874f0036000c226854d0d921fa436987dd0d8e1a7c09a82c710062b34238850711a2039c00940078022006c001813504b9000600080070036075c0074003801200043a580190172000a00cc01b003e007400c401f80020f6400cc009003600143a5813700310076004800d026e00143a5801f08a2072c32180e3000e0044094832506e2018402280a902160e2402f4019800e04a402081e7014500463a0800986120034003801900120ee400d8021004611445958909004a1b1c367818d0d3e205c30380e301ce03d40088007001a076400c836709ba05ac288850d062a0be420989ef12e5002600380650012008c00d802106720074041401180fe0042012c0070032000c58b8053005d008600c804c803b24240c8874e80330c24006802308a200740108019039e237400d40198032001a00ec00d0046006c00e8b0f0041008e021800680432cac003401f8002001c00f873e803b00743a5401f83ae1c6a00bc08d000d005606484b080270034292855f09060a22003c0010302007c0068017002a0c2400d80130e9e01fc0a981b10f861b4c367844d03a6123c03887dd0c0e0aa428680a7000d007e006801b0612005400b8339061e013200bc015002e1d3c01086f70036004c0c981bd0396074c38d874b00de2ca4109801f078600fa010c0170e9e006c00a8013059a007c3a586f702a61b4c3ee8ae6803f084c03940178dee000400a801b0612004c07f82a702a6031c43781af0da607040e88176802b004c00a80170e9e01fc05287c2802f1bdc00d8309009203c40a9886f0da61b243ee85cf0fd223640ce8017019a140200bc04d002b012400d80150e9e1bdc0a986d30fba005c00784650e35005e1848013004e005a00ac3090092006c0cd86f68027004c37b8015003e1d2c00d81d30325007e009874b0002003400a86f7003603c41a681530d8e1b4c36488170fba1fa44bb89f30e7a2c5c3a7850104ea1c7a00ac00103020004006834d00261d2c22680150dee0ce400d85530d8e205c4bb81f30e7900560008181001a0004009834d0e961134007854d0d8e1b3c3038057000200341a6874b09ba113439f8aa3002a1c6a009c00103021bdc00f874f0006006c07f81530da61f74009871b160e) (q (ReplayFast.packedGroup 1 0x153436987dd0552098c12e86cf0c0e1d0c005857b07120032005c07f091e01c428680a7059d0026001801b0002004458b800f01b6002a002c0090009) (ReplayFast.packedGroup 0 0x3090006006c0088005000201fc00481d3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h44 h58 h59 h64 h74 h82 h94 h100 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1229,(R (R Z2460 u44 44) u64 64),Z3469⟩,⟨(R Z519 u3 3),Z1571,(R u37 Z2706 37),Z3750⟩,⟨Z778,(R u37 Z1912 37),Z2860,Z3959⟩,⟨(R Z1070 u69 69),Z2299,(R (R Z3232 u59 59) u64 64),Z4136⟩⟩,⟨⟨(R u100 Z187 100),Z1425,(R u57 Z2497 57),Z3543⟩,⟨Z597,Z1603,Z2766,Z3787⟩,⟨Z805,Z2051,Z2910,Z3991⟩,⟨(R u7 Z1145 7),Z2345,Z3303,Z4157⟩⟩,⟨⟨(R u7 Z335 7),Z1473,(R Z2619 u59 59),Z3616⟩,⟨(R u94 (R u74 Z697 74) 94),Z1732,Z2791,Z3835⟩,⟨Z921,(R (R Z2142 u10 10) u58 58),(R u123 (R u121 Z3039 121) 123),(R (R Z4025 u26 26) u90 90)⟩,⟨Z1184,Z2371,Z3325,Z1184⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u94 (R Z1552 u90 90) 94),(R u100 Z2679 100),Z3668⟩,⟨(R u71 Z749 71),(R u100 Z1867 100),Z2815,Z3877⟩,⟨(R Z995 u28 28),(R u100 Z2257 100),(R u57 Z3116 57),Z4057⟩,⟨Z1206,(R Z2408 u39 39),Z3388,Z1206⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u57 Z1253 57),Z2465,Z3501⟩,⟨Z529,Z1579,Z2722,Z3756⟩,⟨Z788,(R u101 Z1933 101),Z2875,Z3963⟩,⟨(R (R Z1098 u18 18) u30 30),Z2329,Z3257,Z4141⟩⟩,⟨⟨Z267,Z1429,(R Z2562 u58 58),Z3574⟩,⟨Z609,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2770,Z3816⟩,⟨(R u82 (R u65 Z840 65) 82),(R u100 Z2056 100),(R u57 Z2925 57),(R (R Z3999 u26 26) u90 90)⟩,⟨Z1151,Z2349,Z3307,Z4162⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1529 94),Z2649,Z3633⟩,⟨(R u7 Z713 7),(R u100 Z1750 100),Z2795,Z3859⟩,⟨Z932,Z2170,Z3052,(R (R Z4029 u26 26) u90 90)⟩,⟨Z1191,Z2379,Z3333,Z1191⟩⟩,⟨⟨(R u74 Z479 74),Z1556,Z2684,Z3696⟩,⟨Z764,(R u37 Z1885 37),(R Z2829 u39 39),Z3881⟩,⟨(R u82 Z1007 82),(R u100 Z2263 100),(R u57 Z3124 57),Z4070⟩,⟨Z1213,Z2414,Z3430,Z1213⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1363 u28 28) u59 59),Z2482,Z3509⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1585,Z2754,Z3762⟩,⟨Z795,(R u101 Z1939 101),(R Z2884 u64 64),Z3972⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2335,Z3293,Z4145⟩⟩,⟨⟨(R u7 Z304 7),Z1439,(R (R Z2588 u113 113) u122 122),Z3579⟩,⟨(R Z646 u69 69),(R u94 Z1633 94),Z2776,Z3824⟩,⟨(R u82 Z894 82),(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4009⟩,⟨(R u71 Z1167 71),Z2358,Z3311,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z362 71),(R u94 Z1536 94),Z2656,Z3645⟩,⟨(R u7 Z720 7),Z1765,Z2801,Z3863⟩,⟨Z948,(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4033 u26 26) u90 90)⟩,⟨Z1196,Z2385,Z3352,Z1196⟩⟩,⟨⟨Z493,Z1560,Z2688,Z3716⟩,⟨Z770,(R u101 Z1901 101),Z2834,Z3885⟩,⟨Z1021,(R u100 Z2267 100),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4074⟩,⟨Z1221,(R Z2434 u103 103),Z3437,Z1221⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z1367 u59 59),Z2486,Z3519⟩,⟨(R u74 Z574 74),Z1590,Z2760,Z3778⟩,⟨Z801,Z2026,Z2906,Z3979⟩,⟨(R u7 Z1132 7),Z2341,Z3299,Z4153⟩⟩,⟨⟨(R u71 Z321 71),(R Z1469 u30 30),Z2613,Z3610⟩,⟨(R (R Z675 u10 10) u30 30),(R u94 Z1644 94),Z2783,Z3828⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2117,(R u123 (R u121 Z3029 121) 123),Z4016⟩,⟨(R u71 Z1175 71),Z2367,Z3319,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1546 94),Z2665,Z3661⟩,⟨Z728,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2807,Z3873⟩,⟨Z970,(R u100 Z2251 100),(R u57 Z3106 57),Z4046⟩,⟨Z1200,Z2394,Z3382,Z1200⟩⟩,⟨⟨Z505,Z1565,(R u100 Z2692 100),Z3724⟩,⟨Z774,(R u37 Z1908 37),Z2850,Z3951⟩,⟨Z1032,(R u37 Z2278 37),(R u94 Z3204 94),Z4078⟩,⟨Z1225,(R (R Z2456 u44 44) u64 64),Z3449,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1248 57),(R (R Z2461 u44 44) u64 64),Z3470⟩,⟨Z522,Z1572,(R u37 Z2710 37),Z3752⟩,⟨Z780,(R u37 Z1913 37),Z2863,Z3960⟩,⟨Z1076,(R u101 Z2304 101),(R (R Z3233 u59 59) u64 64),Z4137⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1426,(R u57 Z2499 57),Z3545⟩,⟨Z599,Z1606,Z2767,Z3789⟩,⟨Z808,Z2053,Z2911,Z3993⟩,⟨(R u7 Z1146 7),Z2346,Z3304,Z4158⟩⟩,⟨⟨(R u7 Z337 7),(R u94 Z1475 94),(R Z2643 u113 113),Z3619⟩,⟨Z705,(R (R Z1734 u33 33) u36 36),Z2792,Z3841⟩,⟨Z922,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u123 (R u121 Z3040 121) 123),(R (R Z4026 u26 26) u90 90)⟩,⟨Z1186,Z2372,Z3327,Z1186⟩⟩,⟨⟨(R u74 Z467 74),Z1553,Z2680,Z3670⟩,⟨Z758,(R u100 Z1868 100),Z2817,Z3878⟩,⟨(R (R Z996 u18 18) u28 28),(R u100 Z2258 100),(R u57 Z3117 57),Z4059⟩,⟨Z1209,Z2409,Z3390,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1254 57),Z2470,Z3505⟩,⟨(R Z545 u67 67),Z1580,(R u101 Z2729 101),Z3757⟩,⟨Z790,(R u101 Z1934 101),(R Z2880 u64 64),Z3964⟩,⟨(R (R Z1101 u18 18) u30 30),Z2330,(R Z3261 u125 125),Z4142⟩⟩,⟨⟨(R Z269 u5 5),Z1430,(R (R Z2563 u18 18) u58 58),Z3575⟩,⟨(R Z621 u5 5),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2771,Z3820⟩,⟨(R u82 (R u65 Z843 65) 82),Z2057,(R u57 Z2926 57),Z4000⟩,⟨(R u71 Z1158 71),Z2351,Z3308,Z4164⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1530 94),Z2651,Z3635⟩,⟨(R u7 Z714 7),(R u100 Z1752 100),Z2796,Z3860⟩,⟨(R Z940 u3 3),Z2188,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z4030 u26 26) u90 90)⟩,⟨Z1193,Z2380,Z3335,Z1193⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1557,(R u100 Z2685 100),Z3707⟩,⟨Z765,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2830 u39 39),Z3882⟩,⟨(R u82 Z1009 82),(R u100 Z2264 100),Z3158,Z4071⟩,⟨Z1215,Z2415,Z3432,Z1215⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1364 u28 28) u59 59),Z2483,Z3510⟩,⟨(R (R Z571 u28 28) u44 44),Z1586,Z2755,Z3763⟩,⟨Z797,Z1957,(R Z2885 u64 64),Z3974⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2336,Z3294,Z4146⟩⟩,⟨⟨(R u7 Z305 7),Z1440,Z2594,Z3589⟩,⟨Z652,(R u94 Z1634 94),Z2777,Z3825⟩,⟨(R u82 Z897 82),(R u57 Z2074 57),(R u123 (R u121 Z3026 121) 123),Z4012⟩,⟨(R u71 Z1169 71),Z2359,Z3313,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1540 94),Z2658,Z3647⟩,⟨(R u7 Z722 7),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2802,Z3864⟩,⟨Z952,(R u123 Z2213 123),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4034⟩,⟨Z1197,Z2388,Z3353,Z1197⟩⟩,⟨⟨Z496,Z1562,(R u100 Z2689 100),Z3718⟩,⟨Z771,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2837,Z3886⟩,⟨Z1023,Z2268,(R (R Z3183 u30 30) u58 58),Z4075⟩,⟨Z1222,Z2435,Z3439,Z1222⟩⟩⟩,⟨⟨⟨Z184,(R u123 Z1386 123),Z2487,Z3524⟩,⟨Z579,Z1591,Z2762,Z3780⟩,⟨Z802,Z2031,Z2907,(R (R Z3981 u26 26) u90 90)⟩,⟨(R u7 Z1135 7),Z2342,Z3300,Z4154⟩⟩,⟨⟨(R u71 Z330 71),(R Z1470 u30 30),(R Z2615 u59 59),Z3613⟩,⟨(R (R Z677 u10 10) u30 30),Z1657,Z2784,Z3829⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3036 121) 123),(R (R Z4017 u26 26) u90 90)⟩,⟨Z1177,Z2368,Z3321,Z1177⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1547 u90 90) 94),Z2674,Z3663⟩,⟨(R u71 Z739 71),(R u100 Z1861 100),Z2808,Z3874⟩,⟨Z977,Z2253,(R u57 Z3110 57),Z4048⟩,⟨Z1201,Z2401,Z3384,Z1201⟩⟩,⟨⟨Z509,Z1566,(R u100 Z2693 100),Z3733⟩,⟨Z775,(R u37 Z1909 37),(R Z2855 u103 103),Z3952⟩,⟨(R Z1046 u5 5),(R u37 Z2284 37),(R (R Z3205 u122 122) u125 125),Z4132⟩,⟨Z1226,(R Z2457 u44 44),Z3456,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1250 57),Z2462,Z3477⟩,⟨Z525,Z1574,(R u37 Z2712 37),Z3753⟩,⟨Z782,(R u37 Z1914 37),Z2866,Z3961⟩,⟨Z1080,(R u101 Z2317 101),(R (R Z3234 u59 59) u64 64),Z4138⟩⟩,⟨⟨Z261,Z1427,(R u57 Z2503 57),Z3550⟩,⟨Z602,Z1614,Z2768,Z3792⟩,⟨(R u1 Z823 1),(R u100 Z2054 100),(R u57 Z2923 57),Z3996⟩,⟨(R u7 Z1148 7),Z2347,Z3305,Z4159⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1499 u89 89) u125 125),Z2647,Z3620⟩,⟨(R u7 Z707 7),(R (R Z1735 u33 33) u36 36),Z2793,Z3854⟩,⟨Z924,(R u74 Z2161 74),(R u123 (R u121 Z3041 121) 123),(R (R Z4027 u26 26) u90 90)⟩,⟨Z1187,Z2374,Z3328,Z1187⟩⟩,⟨⟨(R u74 Z470 74),Z1554,(R u100 Z2681 100),Z3689⟩,⟨Z759,(R u100 Z1869 100),Z2821,Z3879⟩,⟨(R u82 Z997 82),(R u100 Z2260 100),(R u57 Z3118 57),Z4060⟩,⟨Z1210,Z2411,Z3425,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1341,Z2472,Z3506⟩,⟨Z546,Z1583,(R (R Z2748 u113 113) u125 125),Z3759⟩,⟨Z791,(R u101 Z1936 101),(R Z2881 u64 64),Z3965⟩,⟨(R (R Z1102 u18 18) u30 30),Z2332,Z3291,Z4143⟩⟩,⟨⟨(R Z270 u5 5),Z1437,(R (R Z2565 u18 18) u58 58),Z3577⟩,⟨(R Z625 u5 5),(R (R Z1631 u28 28) u64 64),Z2772,Z3821⟩,⟨(R u65 Z849 65),(R Z2061 u103 103),(R u57 Z2927 57),Z4001⟩,⟨(R u71 Z1163 71),Z2353,Z3309,Z4165⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1534 94),Z2652,Z3639⟩,⟨(R u7 Z716 7),Z1755,Z2797,Z3861⟩,⟨(R Z943 u3 3),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R Z4031 u26 26) u90 90)⟩,⟨Z1194,Z2382,Z3337,Z1194⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1558,Z2686,Z3708⟩,⟨Z768,(R u101 Z1891 101),(R Z2832 u39 39),Z3883⟩,⟨(R u82 Z1010 82),Z2265,(R (R Z3179 u58 58) u64 64),Z4072⟩,⟨Z1217,Z2418,Z3433,Z1217⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1365 u28 28) u59 59),Z2484,Z3512⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1588,Z2757,Z3764⟩,⟨Z799,Z2011,Z2888,Z3975⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2339,Z3297,Z4148⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1444 u90 90),Z2604,Z3591⟩,⟨Z656,(R u94 Z1635 94),Z2780,Z3826⟩,⟨(R u82 Z903 82),(R u57 Z2076 57),(R u123 (R u121 Z3027 121) 123),Z4013⟩,⟨(R u71 Z1172 71),Z2361,Z3315,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1541 94),Z2660,Z3649⟩,⟨(R u7 Z723 7),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2805,Z3866⟩,⟨Z954,(R Z2218 u105 105),(R u123 Z3085 123),Z4041⟩,⟨Z1198,Z2389,Z3359,Z1198⟩⟩,⟨⟨Z499,Z1563,(R u100 Z2690 100),Z3719⟩,⟨Z772,(R u37 Z1906 37),Z2839,Z3939⟩,⟨Z1025,(R u100 Z2269 100),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4076⟩,⟨Z1223,Z2439,Z3443,Z1223⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R u123 Z1387 123),(R u57 Z2490 57),Z3534⟩,⟨(R u74 Z584 74),Z1597,Z2764,Z3783⟩,⟨Z803,(R (R Z2033 u36 36) u39 39),Z2908,Z3983⟩,⟨(R u7 Z1137 7),Z2343,Z3301,Z4155⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1471 u30 30),(R Z2616 u59 59),Z3614⟩,⟨(R (R Z678 u10 10) u30 30),Z1712,Z2788,Z3830⟩,⟨Z917,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u123 (R u121 Z3037 121) 123),(R (R Z4018 u26 26) u90 90)⟩,⟨Z1182,Z2369,Z3322,Z1182⟩⟩,⟨⟨Z386,(R u94 (R Z1548 u90 90) 94),(R u100 Z2676 100),Z3665⟩,⟨(R u71 Z740 71),(R u100 Z1865 100),Z2811,Z3875⟩,⟨(R (R Z992 u18 18) u28 28),(R u100 Z2254 100),(R u57 Z3111 57),Z4050⟩,⟨Z1202,(R Z2404 u39 39),Z3385,Z1202⟩⟩,⟨⟨Z512,Z1568,Z2700,Z3742⟩,⟨Z776,(R u37 Z1910 37),(R Z2858 u103 103),Z3954⟩,⟨(R Z1049 u5 5),(R u37 Z2285 37),Z3211,Z4134⟩,⟨Z1227,(R (R Z2458 u44 44) u64 64),Z3458,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),Z2463,Z3483⟩,⟨Z526,Z1577,(R u37 Z2716 37),Z3754⟩,⟨Z785,(R u101 Z1932 101),Z2872,(R (R Z3962 u26 26) u90 90)⟩,⟨Z1092,(R (R Z2325 u105 105) u125 125),(R (R Z3236 u59 59) u64 64),Z4139⟩⟩,⟨⟨Z264,Z1428,Z2541,Z3572⟩,⟨Z605,(R (R Z1627 u28 28) u30 30),Z2769,Z3805⟩,⟨(R Z833 u18 18),(R u100 Z2055 100),(R u57 Z2924 57),Z3997⟩,⟨(R u7 Z1149 7),Z2348,Z3306,Z4160⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1528 94),Z2648,Z3632⟩,⟨(R u7 Z710 7),(R u100 Z1749 100),Z2794,Z3858⟩,⟨Z926,(R (R Z2164 u105 105) u122 122),(R u123 Z3050 123),(R (R Z4028 u26 26) u90 90)⟩,⟨Z1189,Z2377,Z3331,Z1189⟩⟩,⟨⟨(R u74 Z473 74),Z1555,(R u100 Z2683 100),Z3691⟩,⟨Z761,(R u100 Z1870 100),Z2824,Z3880⟩,⟨(R u82 Z999 82),Z2262,(R u57 Z3123 57),Z4061⟩,⟨Z1212,Z2412,Z3427,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1353,Z2475,Z3508⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1584,Z2753,Z3760⟩,⟨Z794,(R u101 Z1937 101),Z2882,Z3971⟩,⟨(R u94 Z1104 94),Z2333,Z3292,Z4144⟩⟩,⟨⟨Z287,Z1438,(R (R Z2567 u18 18) u58 58),Z3578⟩,⟨Z635,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2773,Z3823⟩,⟨(R u82 Z891 82),(R u57 Z2067 57),(R u57 Z2928 57),Z4008⟩,⟨(R u71 Z1165 71),Z2356,Z3310,Z4166⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1535 94),Z2654,Z3644⟩,⟨(R u7 Z719 7),(R (R Z1763 u66 66) u97 97),Z2799,Z3862⟩,⟨Z945,(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4032 u26 26) u90 90)⟩,⟨Z1195,Z2383,Z3339,Z1195⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1559,(R u100 Z2687 100),Z3710⟩,⟨Z769,(R u101 Z1892 101),Z2833,Z3884⟩,⟨Z1013,(R u100 Z2266 100),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4073⟩,⟨Z1220,(R Z2430 u103 103),Z3434,Z1220⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z1366 u28 28) u59 59),Z2485,Z3515⟩,⟨(R u74 Z573 74),Z1589,Z2758,Z3776⟩,⟨Z800,Z2025,Z2905,Z3977⟩,⟨Z1129,Z2340,Z3298,Z4152⟩⟩,⟨⟨(R u71 Z320 71),Z1447,Z2606,Z3596⟩,⟨(R (R Z673 u10 10) u30 30),(R u94 Z1636 94),Z2781,Z3827⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u57 Z2080 57),(R u123 (R u121 Z3028 121) 123),Z4014⟩,⟨(R u71 Z1174 71),Z2366,Z3318,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1542 94),Z2662,Z3651⟩,⟨(R u7 Z725 7),(R u100 Z1799 100),Z2806,Z3868⟩,⟨(R Z969 u67 67),Z2250,(R Z3104 u122 122),Z4042⟩,⟨Z1199,Z2392,Z3372,Z1199⟩⟩,⟨⟨Z503,Z1564,Z2691,Z3722⟩,⟨Z773,(R u37 Z1907 37),Z2841,(R (R Z3942 u26 26) u90 90)⟩,⟨Z1028,Z2276,(R u94 Z3200 94),Z4077⟩,⟨Z1224,Z2450,Z3446,Z1224⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z1388 u89 89),(R u57 Z2493 57),Z3536⟩,⟨Z589,Z1600,Z2765,Z3784⟩,⟨Z804,(R (R Z2034 u36 36) u39 39),Z2909,Z3990⟩,⟨(R u7 Z1139 7),Z2344,Z3302,Z4156⟩⟩,⟨⟨Z334,(R Z1472 u30 30),(R Z2618 u59 59),Z3615⟩,⟨(R u94 (R u74 Z690 74) 94),Z1729,Z2790,Z3833⟩,⟨Z919,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u123 (R u121 Z3038 121) 123),(R (R Z4019 u26 26) u90 90)⟩,⟨Z1183,Z2370,Z3324,Z1183⟩⟩,⟨⟨(R u1 Z398 1),(R u94 (R Z1551 u90 90) 94),Z2678,Z3666⟩,⟨(R u71 Z746 71),(R u100 Z1866 100),Z2813,Z3876⟩,⟨(R (R Z994 u18 18) u28 28),Z2256,(R u57 Z3112 57),Z4056⟩,⟨Z1205,(R Z2406 u39 39),Z3386,Z1205⟩⟩,⟨⟨(R Z515 u3 3),Z1569,(R u37 Z2703 37),Z3746⟩,⟨Z777,(R u37 Z1911 37),Z2859,Z3958⟩,⟨Z1062,(R u37 Z2291 37),Z3225,Z4135⟩,⟨Z1228,(R Z2459 u64 64),Z3467,Z1228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
