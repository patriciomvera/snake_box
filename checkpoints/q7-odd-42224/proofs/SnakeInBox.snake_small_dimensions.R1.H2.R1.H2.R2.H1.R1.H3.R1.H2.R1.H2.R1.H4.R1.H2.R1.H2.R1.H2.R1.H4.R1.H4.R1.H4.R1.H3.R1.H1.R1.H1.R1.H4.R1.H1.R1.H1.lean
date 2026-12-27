import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 102266124582956) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 12913288357382577635358)) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 1908901) (lf 12953575585) (lf 56631493189671)) (node (node (lf 117108525670533) (lf 3244337) (lf 117108525670533) (lf 117108525670533)) (lf 16040452267) (lf 5436448781) (lf 68726792429645)) (node (node (lf 85837127663780156267462668) (lf 3342687) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 34638307680279) (lf 52232641470487) (lf 132507057856721))) (node (node (node (lf 78582687194285503361908741) (lf 140754468831420) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12013838499) (lf 131953610063926) (lf 12013838499) (lf 12013838499)) (lf 139100905906333) (lf 6510338081)) (node (node (lf 5436219409) (lf 3293455) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 55531042021381) (lf 9076870068535266394278)) (node (node (lf 118207768879251) (lf 3522875) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 2214846487) (lf 3342697) (lf 2214846487) (lf 2214846487)) (lf 12953510041) (lf 5839069209) (lf 811091))) (node (node (node (lf 84122371432581) (lf 140203773386943) (lf 84122371432581) (lf 84122371432581)) (node (lf 15369281699) (lf 1736788) (lf 15369281699) (lf 15369281699)) (lf 34638576148511) (lf 7181492323)) (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (lf 90671650296583557193433100) (lf 1026937276964839556) (lf 16175145191)) (node (node (lf 10330320810210796666888) (lf 3211591) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691421747) (lf 132505178546321) (lf 13503521126143666995246)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 16846151899) (lf 8523800679))) (node (node (node (lf 24740957888517) (lf 141303419248833) (lf 24740957888517) (lf 24740957888517)) (lf 56628540203047) (lf 140200551866527) (lf 59930162274341)) (node (node (lf 29138736029701) (lf 3195173) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488437388) (lf 936859236700815496) (lf 16040943787)) (node (node (lf 120407060603027) (lf 3277139) (lf 120407060603027) (lf 120407060603027)) (lf 12550824083) (lf 14430134419) (lf 1144045712696983726)) (node (node (lf 53328528744465) (lf 3383707) (lf 53328528744465) (lf 53328528744465)) (lf 33539064504349) (lf 68725987057693) (lf 8389615675)))) (node (node (node (node (lf 1204357) (lf 1711436586065559612) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 131952938975276) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021045) (lf 140202833862871)) (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 106115557105825) (lf 108203214755541699262988326)) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715651750) (lf 6241755149) (lf 132507057873125)) (node (node (lf 103914654638235) (lf 3342691) (lf 103914654638235) (lf 103914654638235)) (lf 11437260579116744491030) (lf 122609976533143) (lf 9445818464107210014896))) (node (node (node (lf 10000375941) (lf 14093884496544902398014) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 117660227125306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 123710025113761)) (node (node (lf 10805715081) (lf 3358995) (lf 10805715081) (lf 10805715081)) (lf 129205167055019) (lf 125907840344261) (lf 9076870067985174806694)) (node (node (lf 118209782210711) (lf 3326271) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607919) (lf 62127843385361) (lf 9298240007368016167116)) (node (node (lf 4228112411) (lf 3539307) (lf 4228112411) (lf 4228112411)) (lf 1581209) (lf 6510157849) (lf 2056439))) (node (node (node (lf 13490004101) (lf 9445881521099197104318) (lf 13490004101) (lf 13490004101)) (node (lf 12148121765) (lf 125359358771296) (lf 12148121765) (lf 12148121765)) (lf 69823216672799) (lf 15504023779)) (node (node (lf 12013723795) (lf 3375389) (lf 12013723795) (lf 12013723795)) (lf 90673421238059478307602444) (lf 179227241136199) (lf 15638241481)) (node (node (lf 10805780629) (lf 3424585) (lf 10805780629) (lf 10805780629)) (lf 3959873587) (lf 1080987069898653840) (lf 132507192090855)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7010609527555859234970) (lf 1126021967331868826) (lf 7986798647))) (node (node (node (lf 9887797121270329483268) (lf 3162371) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282290339) (lf 9371810785588751483038) (lf 13134568224772871192612)) (node (node (lf 46732801187861) (lf 3260711) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 1044949476249731208) (lf 62129722712165)) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (lf 1387141674136125476) (lf 5704933445) (lf 62129856946225)) (node (node (lf 88521357631641) (lf 3539327) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860061) (lf 68725718491165) (lf 8255266875)))) (node (node (node (node (lf 1089541) (lf 141304224768237) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 100067638165556) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 122610245099679)) (node (node (lf 1187857) (lf 3326217) (lf 1187857) (lf 1187857)) (lf 58827831894059) (lf 1613893) (lf 128108608643271)) (node (node (lf 47830433718291) (lf 3359031) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446959) (lf 15906513101) (lf 130307900350637)) (node (node (lf 6936696433977169445004) (lf 3457381) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11437512784544503480342) (lf 1108003719927611542) (lf 9445818463007429755056))) (node (node (node (lf 13221666949) (lf 141304358985967) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 117660629778496) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 140752589668512)) (node (node (lf 7674638256168252833928) (lf 3227927) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064422562) (lf 125907571875973) (lf 62129454243913)) (node (node (lf 963870386419851410) (lf 3440961) (lf 963870386419851410) (lf 963870386419851410)) (lf 106114751766673) (lf 12396716473473078722576) (lf 1957999)) (node (node (lf 6375858207) (lf 3309935) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665770) (lf 6376104027) (lf 2056419))) (node (node (node (lf 13490135177) (lf 141304359002337) (lf 13490135177) (lf 13490135177)) (node (lf 15369412773) (lf 1867876) (lf 15369412773) (lf 15369412773)) (lf 140200686117051) (lf 15504007331)) (node (node (lf 15944596496403) (lf 3522845) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125901) (lf 15436792007) (lf 7315742819)) (node (node (lf 32437673631771) (lf 3260747) (lf 32437673631771) (lf 32437673631771)) (lf 3959840787) (lf 5704933395) (lf 132507192058031)) (node (node (lf 53328528793625) (lf 3375485) (lf 53328528793625) (lf 53328528793625)) (lf 9224218816401005428890) (lf 68725718605909) (lf 17114783927))) (node (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (lf 15503646887) (lf 35738356260913) (lf 1062977070778040484)) (node (node (lf 117108257235091) (lf 3244331) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 181426532859980) (lf 59930565189677)) (node (node (lf 981886983952621714) (lf 3490139) (lf 981886983952621714) (lf 981886983952621714)) (lf 1387141674136010772) (lf 12544200348022960848916) (lf 13577312605488510992464)) (node (node (lf 123708011454623) (lf 102265050841116) (lf 123708011454623) (lf 123708011454623)) (lf 35738221912093) (lf 69825498701915) (lf 16980599003)))) (node (node (node (node (lf 2483134469) (lf 140754468946156) (lf 2483134469) (lf 2483134469)) (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 139101174472861) (lf 1144037465621479582)) (node (node (lf 5435957261) (lf 3162383) (lf 5435957261) (lf 5435957261)) (lf 10994736881380318601250) (lf 46734143692805) (lf 127008828350631)) (node (node (lf 47832446984211) (lf 3522871) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446929) (lf 15906480269) (lf 132507057823917)) (node (node (lf 846763051944411276) (lf 3424615) (lf 846763051944411276) (lf 846763051944411276)) (lf 9076653868811560468630) (lf 5839167561) (lf 974899))) (node (node (node (lf 40133315338245) (lf 141304358756543) (lf 40133315338245) (lf 40133315338245)) (node (lf 55528894275589) (lf 116561655005256) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956087) (lf 1859683)) (node (node (lf 5570207763) (lf 3408153) (lf 5570207763) (lf 5570207763)) (lf 59926672416811) (lf 125908377182341) (lf 132506789404901)) (node (node (lf 2214797335) (lf 3547567) (lf 2214797335) (lf 2214797335)) (lf 16174817457) (lf 123709085556881) (lf 62129856897071)) (node (node (lf 12819112095) (lf 3441009) (lf 12819112095) (lf 12819112095)) (lf 94905178124557991190806554) (lf 6376087579) (lf 1859763))) (node (node (node (lf 24740152582149) (lf 141304358772929) (lf 24740152582149) (lf 24740152582149)) (node (lf 125905692565637) (lf 2064508) (lf 125905692565637) (lf 125905692565637)) (lf 105015911309487) (lf 57731139264549)) (node (node (lf 46732801122323) (lf 3244321) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486564) (lf 114912455614661) (lf 16040960235)) (node (node (lf 10404369013426501148690) (lf 3178833) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550856883) (lf 14430150867) (lf 140203773485231)) (node (node (lf 53328528777241) (lf 3473789) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 68725987057749) (lf 2056315))) (node (node (node (lf 112710479093893) (lf 3318163) (lf 112710479093893) (lf 112710479093893)) (lf 1368229) (lf 1441187619047702560) (lf 1062977070777794724)) (node (node (lf 86321931657349) (lf 3440941) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 15705260236) (lf 62129722662957)) (node (node (lf 51129505521685) (lf 3244383) (lf 51129505521685) (lf 51129505521685)) (lf 12148056213) (lf 117112082825364) (lf 13577312605488242360368)) (node (node (lf 106113677893777) (lf 131951865233436) (lf 106113677893777) (lf 106113677893777)) (lf 68723570810925) (lf 69825364451359) (lf 17114816699))))) (node (node (node (node (node (lf 286725) (lf 68727732019293) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 105564659515436) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472891) (lf 123710025195735)) (node (node (lf 385041) (lf 3457285) (lf 385041) (lf 385041)) (lf 1908913) (lf 17248559295) (lf 61029808136231)) (node (node (lf 117110136348821) (lf 3326257) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 6241755205) (lf 68726792429613)) (node (node (lf 85837127663781805736230924) (lf 3408225) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 30239992635415) (lf 52232641372183) (lf 141303419347121))) (node (node (node (lf 9463472261) (lf 2089087) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 1490998) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 6510321745)) (node (node (lf 82209907429036952849055752) (lf 3326223) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129204227498147) (lf 11953868503918762827780) (lf 8781695141208057757862)) (node (node (lf 118208171548823) (lf 3244351) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 62127843418129) (lf 139104127590573)) (node (node (lf 4228128799) (lf 3359083) (lf 4228128799) (lf 4228128799)) (lf 1499289) (lf 6510256201) (lf 811059))) (node (node (node (lf 9731907717) (lf 9445881521099734106334) (lf 9731907717) (lf 9731907717)) (node (lf 99517413499043) (lf 138552693194836) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 6913024035)) (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307651620) (lf 1630279) (lf 15638257865)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 132506252353681) (lf 13503584177088541573166)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 14967070875) (lf 8523800663))) (node (node (node (lf 42334217674757) (lf 1157564759124213952) (lf 42334217674757) (lf 42334217674757)) (lf 1324087980348203042) (lf 140200551833775) (lf 13134568226422340206660)) (node (node (lf 46730922074117) (lf 3227941) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 8560226109437932765320) (lf 15772442795)) (node (node (lf 120409073885339) (lf 3342675) (lf 120409073885339) (lf 120409073885339)) (lf 6863008549520194945170) (lf 14698569875) (lf 1974385)) (node (node (lf 53330676293657) (lf 3408255) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860085) (lf 68725718556749) (lf 8523833451)))) (node (node (node (node (lf 1335429) (lf 14020088513050138345532) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 1409068) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399599773) (lf 123710025162911)) (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 12953460897) (lf 108203214782563847118569510)) (node (node (lf 7822230218758660702340) (lf 3473717) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450033) (lf 7315496973) (lf 139104396091627)) (node (node (lf 86322065875085) (lf 3375461) (lf 86322065875085) (lf 86322065875085)) (lf 11437512784544503578662) (lf 1108007568553951430) (lf 8892402629997261095088))) (node (node (node (lf 11074117765) (lf 14093884496544365527102) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 1523770) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 141302345490593)) (node (node (lf 11879587985) (lf 3178773) (lf 11879587985) (lf 11879587985)) (lf 129205167022243) (lf 112713432342661) (lf 1908841)) (node (node (lf 819742003801809042) (lf 3350935) (lf 819742003801809042) (lf 819742003801809042)) (lf 12953460909) (lf 62128917192721) (lf 8855504637150434525356)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 105565331554456) (lf 1549291054145634376) (lf 2023651))) (node (node (node (lf 10268844169) (lf 9445881518900173848766) (lf 10268844169) (lf 10268844169)) (node (lf 11611185285) (lf 1835104) (lf 11611185285) (lf 11611185285)) (lf 96114251522628260181950494) (lf 15772459235)) (node (node (lf 12013756563) (lf 3391773) (lf 12013756563) (lf 12013756563)) (lf 130304007577771) (lf 127008023060679) (lf 16175145161)) (node (node (lf 10268876937) (lf 3162443) (lf 10268876937) (lf 10268876937)) (lf 3691405347) (lf 1728595) (lf 140203907735787)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 9224227824150620029098) (lf 53332555817045) (lf 7986667575))) (node (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15503515811) (lf 9371810785588483047582) (lf 13134568226422339960868)) (node (node (lf 46732801122309) (lf 3309863) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 745549) (lf 68727060930667)) (node (node (lf 120409073868947) (lf 3359063) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136125460) (lf 51132995624981) (lf 62129856913457)) (node (node (lf 106113677910173) (lf 105563317338136) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 105180088500219139439820828) (lf 8255135803)))) (node (node (node (node (lf 872488965) (lf 141304224768189) (lf 872488965) (lf 872488965)) (node (lf 3422855203) (lf 105565196386356) (lf 3422855203) (lf 3422855203)) (lf 139101174472885) (lf 140202699612319)) (node (node (lf 1140957193) (lf 3178765) (lf 1140957193) (lf 1140957193)) (lf 58827831861283) (lf 46734412161093) (lf 131407277777095)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 14027432077) (lf 139104127639725)) (node (node (lf 720662262378037388) (lf 3539301) (lf 720662262378037388) (lf 720662262378037388)) (lf 93696104730988573316399126) (lf 1108007568553853078) (lf 1007735))) (node (node (node (lf 13221798021) (lf 141304358985919) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 131954281152576) (lf 29140078338053) (lf 29140078338053)) (lf 69823350956091) (lf 1153045214564843680)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 125908377247941) (lf 62129454227529)) (node (node (lf 1253401) (lf 3473729) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 123709085556937) (lf 62129856929895)) (node (node (lf 86441664369572614550798358) (lf 3342703) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665754) (lf 6241869907) (lf 2056403))) (node (node (node (lf 900803498022609028) (lf 141304359002305) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15369281669) (lf 139653278580836) (lf 15369281669) (lf 15369281669)) (lf 140200686117047) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3359007) (lf 29138736029715) (lf 29138736029715)) (lf 103915728511141) (lf 1646665) (lf 7315742763)) (node (node (lf 32437539397651) (lf 3293515) (lf 32437539397651) (lf 32437539397651)) (lf 12550840499) (lf 6107619411) (lf 140203907735727)) (node (node (lf 53330676293663) (lf 3391869) (lf 53330676293663) (lf 53330676293663)) (lf 9224227823600260169882) (lf 51133398294557) (lf 16577781975))) (node (node (node (lf 112710479126669) (lf 3260675) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298467) (lf 35738356162593) (lf 8707908163813707907236)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 1794253) (lf 68726792478765)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 103915996995733) (lf 14295908548) (lf 13577312605488510992432)) (node (node (lf 88521223381137) (lf 105563585773596) (lf 88521223381137) (lf 88521223381137)) (lf 68723839311917) (lf 69825498701911) (lf 16980598971)))) (node (node (node (node (lf 4630618117) (lf 1153060609606910140) (lf 4630618117) (lf 4630618117)) (node (lf 6644129827) (lf 116560447045686) (lf 6644129827) (lf 6644129827)) (lf 103915996946589) (lf 1144036915530088606)) (node (node (lf 3288473609) (lf 3211535) (lf 3288473609) (lf 3288473609)) (lf 96218878664867) (lf 55530236715013) (lf 135805726941383)) (node (node (lf 47832447049751) (lf 3359035) (lf 47832447049751) (lf 47832447049751)) (lf 11215908654132681342992) (lf 1062963875027648652) (lf 139104396091597)) (node (node (lf 846764701413179532) (lf 3457383) (lf 846764701413179532) (lf 846764701413179532)) (lf 1499317) (lf 5839167513) (lf 1007715))) (node (node (node (lf 40133852209157) (lf 140204578824415) (lf 40133852209157) (lf 40133852209157)) (node (lf 10773348923200854310916) (lf 117661166649416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 69823350956079) (lf 6913040483)) (node (node (lf 1812127763) (lf 3424537) (lf 1812127763) (lf 1812127763)) (lf 59926403964965) (lf 954875284611965060) (lf 128108608659657)) (node (node (lf 1677910025) (lf 3178821) (lf 1677910025) (lf 1677910025)) (lf 16174686353) (lf 132505178579089) (lf 69826572574767)) (node (node (lf 14966595743) (lf 3457393) (lf 14966595743) (lf 14966595743)) (lf 105016045559987) (lf 6107586587) (lf 1728691))) (node (node (node (lf 24740957921293) (lf 141304224686305) (lf 24740957921293) (lf 24740957921293)) (node (lf 125906229436549) (lf 2080894) (lf 125906229436549) (lf 125906229436549)) (lf 105015911309471) (lf 59930162520101)) (node (node (lf 15944596496389) (lf 3359011) (lf 15944596496389) (lf 15944596496389)) (lf 8707655931444491223180) (lf 128107132035271) (lf 15906726115)) (node (node (lf 102815008792731) (lf 3211601) (lf 102815008792731) (lf 102815008792731)) (lf 12282388643) (lf 14698586323) (lf 140203773452463)) (node (node (lf 35736342732817) (lf 3506557) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026781) (lf 53332555767837) (lf 8523849851))) (node (node (node (lf 112711552966797) (lf 3326211) (lf 112711552966797) (lf 112711552966797)) (lf 1450151) (lf 1441187619047604256) (lf 1892455)) (node (node (lf 117108525703317) (lf 3457325) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 1679437) (lf 68727060930637)) (node (node (lf 85835946946058649289785356) (lf 3277151) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103915996881045) (lf 14295793812) (lf 13577312604388730732592)) (node (node (lf 123705863938193) (lf 1277980) (lf 123705863938193) (lf 123705863938193)) (lf 68723570810909) (lf 12913153249393756520478) (lf 16846250171))))) (node (node (node (node (node (lf 286739) (lf 1711436586065690716) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 117659287601196) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665325) (lf 140202833862875)) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 1908873) (lf 141300197744801) (lf 108203214782563847118798918)) (node (node (lf 117110136283269) (lf 3375413) (lf 117110136283269) (lf 117110136283269)) (lf 16040452263) (lf 5167947789) (lf 68726792233005)) (node (node (lf 88521223397525) (lf 3490145) (lf 88521223397525) (lf 88521223397525)) (lf 34638307581975) (lf 103367511432038389123694614) (lf 132507057660081))) (node (node (node (lf 10000343173) (lf 14093884496544902529118) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 139650191573046) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401697964) (lf 6510321697)) (node (node (lf 9731940489) (lf 3457297) (lf 9731940489) (lf 9731940489)) (lf 129205167038635) (lf 11953940561512800755716) (lf 9076843046387410583718)) (node (node (lf 118209782161559) (lf 3277119) (lf 118209782161559) (lf 118209782161559)) (lf 12953460911) (lf 62128917192777) (lf 130307497500845)) (node (node (lf 6375612447) (lf 3441003) (lf 6375612447) (lf 6375612447)) (lf 1581237) (lf 6510256153) (lf 679987))) (node (node (node (lf 10268778629) (lf 9445881521099734106302) (lf 10268778629) (lf 10268778629)) (node (lf 125905692565667) (lf 125358687682646) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 7181459491)) (node (node (lf 12013707411) (lf 3277083) (lf 12013707411) (lf 12013707411)) (lf 90673421238059478307651596) (lf 56630687899719) (lf 132506789388489)) (node (node (lf 10805780631) (lf 3260743) (lf 10805780631) (lf 10805780631)) (lf 3557187619) (lf 1008921229187940496) (lf 13503584177088541540398)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 14698569883) (lf 8523800631))) (node (node (node (lf 42334217805837) (lf 1157564758318907584) (lf 42334217805837) (lf 42334217805837)) (lf 1324114368627269666) (lf 140200551833759) (lf 13134568226422340206628)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 1044945627757707400) (lf 9224444023324234498218)) (node (node (lf 102815008776339) (lf 3391829) (lf 102815008776339) (lf 102815008776339)) (lf 1482805) (lf 1744981) (lf 62129856946281)) (node (node (lf 53330676293649) (lf 3441023) (lf 53330676293649) (lf 53330676293649)) (lf 33539064438813) (lf 51132995575837) (lf 8523833435)))) (node (node (node (node (lf 1335443) (lf 14020088513050138345532) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 138550008840236) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 140202833862815)) (node (node (lf 1433759) (lf 3211529) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 17248559265) (lf 108203214782563297027211302)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 100344827939109294114897932) (lf 132507057873069)) (node (node (lf 103914386186381) (lf 3391845) (lf 103914386186381) (lf 103914386186381)) (lf 11437512784544503578646) (lf 999917328870719638) (lf 9445818464107209818288))) (node (node (node (lf 13221601413) (lf 14093884494345342271550) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 138550948364346) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244535) (lf 140752589668560)) (node (node (lf 14027071633) (lf 3227925) (lf 14027071633) (lf 14027071633)) (lf 837765199746654370) (lf 125908377215173) (lf 62129454243941)) (node (node (lf 963857191877664914) (lf 3375425) (lf 963857191877664914) (lf 963857191877664914)) (lf 11879686289) (lf 12396644407632368042000) (lf 9298240007368015970476)) (node (node (lf 4228112407) (lf 3211631) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 1549285556453179416) (lf 2023635))) (node (node (node (lf 110511187435657) (lf 9408965512754617893054) (lf 110511187435657) (lf 110511187435657)) (node (lf 15369347237) (lf 139653010145376) (lf 15369347237) (lf 15369347237)) (lf 106115691405487) (lf 15369789603)) (node (node (lf 7748434236364146507923) (lf 3440925) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125925) (lf 14362935495) (lf 1925227)) (node (node (lf 720660063086346376) (lf 3195211) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691405331) (lf 5839167571) (lf 132507192090799)) (node (node (lf 35736342749213) (lf 3187075) (lf 35736342749213) (lf 35736342749213)) (lf 9224227824150620029082) (lf 68725987057755) (lf 17114783975))) (node (node (node (lf 86321394720901) (lf 3195139) (lf 86321394720901) (lf 86321394720901)) (lf 12282355879) (lf 9371806279240076607646) (lf 130307497435301)) (node (node (lf 83418980732527781374738436) (lf 3326247) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3154468903) (lf 876621) (lf 62129722712109)) (node (node (lf 837756402579759250) (lf 3227993) (lf 837756402579759250) (lf 837756402579759250)) (lf 1387137825643986964) (lf 6241820741) (lf 62129856716849)) (node (node (lf 123705863954589) (lf 1245208) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 1826911) (lf 17114833147)))) (node (node (node (node (lf 2483101701) (lf 139105067180221) (lf 2483101701) (lf 2483101701)) (node (lf 6644080675) (lf 116560312827956) (lf 6644080675) (lf 6644080675)) (lf 106115557073053) (lf 140202699579551)) (node (node (lf 2214731789) (lf 3195149) (lf 2214731789) (lf 2214731789)) (lf 10994520702001000833058) (lf 55530505183301) (lf 131407277777063)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446957) (lf 15906480325) (lf 139104396091621)) (node (node (lf 846764701413228692) (lf 3359079) (lf 846764701413228692) (lf 846764701413228692)) (lf 12819292311) (lf 9076798001593970114710) (lf 974947))) (node (node (node (lf 7231862348606289805445) (lf 141304358887647) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 1572928) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211759) (lf 1153045214564843680)) (node (node (lf 1543675923) (lf 3293463) (lf 1543675923) (lf 1543675923)) (lf 33538393350187) (lf 117111747289221) (lf 1621357445551800392)) (node (node (lf 18143619768341) (lf 3506497) (lf 18143619768341) (lf 18143619768341)) (lf 132503030833297) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 10805829787) (lf 3375473) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550600218) (lf 6241869851) (lf 2056371))) (node (node (node (lf 1155085) (lf 141304358904033) (lf 1155085) (lf 1155085)) (node (lf 99517413499013) (lf 1884262) (lf 99517413499013) (lf 99517413499013)) (lf 140200686117039) (lf 1053968771944571042)) (node (node (lf 46730922074131) (lf 3522847) (lf 46730922074131) (lf 46730922074131)) (lf 130303739076749) (lf 5436416009) (lf 7449960491)) (node (node (lf 50031738724379) (lf 3342667) (lf 50031738724379) (lf 50031738724379)) (lf 12148170915) (lf 5839151123) (lf 140203773485287)) (node (node (lf 18143888220177) (lf 3416479) (lf 18143888220177) (lf 18143888220177)) (lf 1548349) (lf 68725718605853) (lf 16577781943))) (node (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (lf 127005875364007) (lf 11806208975238779502624) (lf 1044961022799544484)) (node (node (lf 117108525670547) (lf 3326251) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 1925325) (lf 68727060930661)) (node (node (lf 18143888236565) (lf 3342685) (lf 18143888236565) (lf 18143888236565)) (lf 99517816152213) (lf 14295908500) (lf 111225344864161882050265136)) (node (node (lf 106113677893785) (lf 117658213859356) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 69825498701855) (lf 17114816747)))) (node (node (node (node (lf 2483200005) (lf 140754468946108) (lf 2483200005) (lf 2483200005)) (node (lf 87650737709102135901454371) (lf 117659958689846) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 1843297)) (node (node (lf 3288604689) (lf 3244303) (lf 3288604689) (lf 3288604689)) (lf 102816082665643) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 10256777031044749778962) (lf 3391803) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11216124826914795126800) (lf 1712209) (lf 139104396091565)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (lf 12282405017) (lf 6510272585) (lf 1007699))) (node (node (node (lf 40133852274697) (lf 140204578824383) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611185315) (lf 1638472) (lf 11611185315) (lf 11611185315)) (lf 69823350956063) (lf 7181475939)) (node (node (lf 5570224147) (lf 3490073) (lf 5570224147) (lf 5570224147)) (lf 26941055082509) (lf 1026932878649892996) (lf 15638257893)) (node (node (lf 2214797333) (lf 3227973) (lf 2214797333) (lf 2214797333)) (lf 132504104607889) (lf 132506252353737) (lf 69826438324327)) (node (node (lf 10671579287) (lf 3482023) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 8255135771) (lf 1126035161941164210))) (node (node (node (lf 42333143965709) (lf 141304224686273) (lf 42333143965709) (lf 42333143965709)) (lf 1368103) (lf 140200551866551) (lf 59930430971973)) (node (node (lf 29139004497941) (lf 3522851) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486540) (lf 114912455614601) (lf 15906726059)) (node (node (lf 120407194837147) (lf 3342673) (lf 120407194837147) (lf 120407194837147)) (lf 12282388627) (lf 14295916691) (lf 1080995317913796782)) (node (node (lf 53330676293661) (lf 3539325) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 68725987057741) (lf 8389615723))) (node (node (node (lf 918820095555379332) (lf 3350935) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368201) (lf 1441187618913386528) (lf 61029942616103)) (node (node (lf 117108257235077) (lf 3522861) (lf 117108257235077) (lf 117108257235077)) (lf 11745452199) (lf 5436448837) (lf 68727060930605)) (node (node (lf 85837127663781805736280084) (lf 3293535) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 846776247694688404) (lf 1761367) (lf 132507192107241)) (node (node (lf 123708011454621) (lf 138548935098396) (lf 123708011454621) (lf 123708011454621)) (lf 68723570745373) (lf 12913288357932669026334) (lf 16846119099))))) (node (node (node (node (node (lf 141839281831940) (lf 1711436586065690684) (lf 141839281831940) (lf 141839281831940)) (node (lf 8265006124671624773784) (lf 123156845821996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 103916399665309) (lf 123710025195679)) (node (node (lf 148437157003280) (lf 3547567) (lf 148437157003280) (lf 148437157003280)) (lf 1044931881714614408) (lf 12953559201) (lf 108203214782563847118798886)) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 88521223397517) (lf 3514795) (lf 88521223397517) (lf 88521223397517)) (lf 65425170161687) (lf 122609976631495) (lf 9445818464107210014928))) (node (node (node (lf 13221568645) (lf 14093884496544902529086) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 105565599039546) (lf 15235113123) (lf 15235113123)) (lf 9298010295745849426076) (lf 12986944728738600452128)) (node (node (lf 10805715085) (lf 3490065) (lf 10805715085) (lf 10805715085)) (lf 102816082649251) (lf 117111747322053) (lf 9076870068535266164902)) (node (node (lf 118209782145171) (lf 3309887) (lf 118209782145171) (lf 118209782145171)) (lf 16174686383) (lf 53331750363153) (lf 139104127393965)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (lf 1482905) (lf 5704851481) (lf 13651140118577370775602))) (node (node (node (lf 110511187370117) (lf 9445881521099733975230) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229436579) (lf 1753174) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 13060772241828668530722)) (node (node (lf 10403111059) (lf 3326235) (lf 10403111059) (lf 10403111059)) (lf 90673421238057828838834188) (lf 179226167279687) (lf 16175145189)) (node (node (lf 88520954912905) (lf 3342663) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 1080978823225868432) (lf 13503584176538450182190)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 16846119067) (lf 7986798679))) (node (node (node (lf 9887797112474236461060) (lf 1157563658807279808) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745419427) (lf 7084410014100092207262) (lf 13134550210374361710628)) (node (node (lf 29139004465157) (lf 3227943) (lf 29139004465157) (lf 29139004465157)) (lf 3288719399) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 120407194820755) (lf 3424597) (lf 120407194820755) (lf 120407194820755)) (lf 33538661720085) (lf 6241820755) (lf 62129856946257)) (node (node (lf 87046200935750735069642768) (lf 3473791) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 68725718556701) (lf 8523833403)))) (node (node (node (node (lf 10872832132) (lf 1711436585126035516) (lf 10872832132) (lf 10872832132)) (node (lf 2617548835) (lf 139649520484396) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 140202699612375)) (node (node (lf 11678236816) (lf 3227913) (lf 11678236816) (lf 11678236816)) (lf 58827831877675) (lf 9445602264933595480224) (lf 131407277777123)) (node (node (lf 30238247673875) (lf 3522869) (lf 30238247673875) (lf 30238247673875)) (lf 62125695688749) (lf 14027432133) (lf 139104127639781)) (node (node (lf 103914654638229) (lf 3424613) (lf 103914654638229) (lf 103914654638229)) (lf 11437512780695877238806) (lf 1108007568553951382) (lf 9445818464106941382832))) (node (node (node (lf 11074183301) (lf 115457101795695841518534718) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 116561118134336) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244527) (lf 123709957996704)) (node (node (lf 14027202705) (lf 3211543) (lf 14027202705) (lf 14027202705)) (lf 1053937981860438178) (lf 117111478853765) (lf 57731273498697)) (node (node (lf 963870386419859607) (lf 3408193) (lf 963870386419859607) (lf 963870386419859607)) (lf 16174686381) (lf 12396716465226405969936) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 3285391) (lf 6375596055) (lf 6375596055)) (lf 94902964506261946789871642) (lf 1794139) (lf 2023603))) (node (node (node (lf 13490069641) (lf 141304359002353) (lf 13490069641) (lf 13490069641)) (node (lf 12148056197) (lf 131956697071716) (lf 12148056197) (lf 12148056197)) (lf 106115691405471) (lf 15772475619)) (node (node (lf 1220629) (lf 3490077) (lf 1220629) (lf 1220629)) (lf 130304812884139) (lf 15436677319) (lf 7449976939)) (node (node (lf 1269787) (lf 3244363) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 6107603027) (lf 140203907735783)) (node (node (lf 35736342749209) (lf 3219847) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150619963546) (lf 53332555816989) (lf 17114783959))) (node (node (node (lf 95117487743109) (lf 3227907) (lf 95117487743109) (lf 95117487743109)) (lf 15503581351) (lf 1581121) (lf 1062977070778040516)) (node (node (lf 86321931657363) (lf 3195179) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 876635) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 3342681) (lf 981871590655615122) (lf 981871590655615122)) (lf 11363464594523139899412) (lf 6241820693) (lf 62129722499121)) (node (node (lf 123705863954585) (lf 94568469331996) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 53332690034775) (lf 16980599019)))) (node (node (node (node (lf 4630585349) (lf 141304224653501) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 1474612) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 1008928926708973726)) (node (node (lf 3288473613) (lf 3326221) (lf 3288473613) (lf 3288473613)) (lf 10994736874783114616866) (lf 55531042054213) (lf 131407143526599)) (node (node (lf 47832447000599) (lf 3473719) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672337) (lf 13758931085) (lf 132507057823949)) (node (node (lf 846764701413228684) (lf 3408231) (lf 846764701413228684) (lf 846764701413228684)) (lf 12282290327) (lf 6510272597) (lf 974931))) (node (node (node (lf 1122313) (lf 141304358887615) (lf 1122313) (lf 1122313)) (node (lf 55528357404677) (lf 138551351017536) (lf 55528357404677) (lf 55528357404677)) (lf 35738356211743) (lf 140752589553824)) (node (node (lf 1812111379) (lf 3326231) (lf 1812111379) (lf 1812111379)) (lf 26941055131661) (lf 125907840311429) (lf 1621357445551784008)) (node (node (lf 1677910037) (lf 3522881) (lf 1677910037) (lf 1677910037)) (lf 12953460881) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 10805829783) (lf 3408241) (lf 10805829783) (lf 10805829783)) (lf 94905178115550791936065562) (lf 8255168603) (lf 1859795))) (node (node (node (lf 15944059559941) (lf 141304358904001) (lf 15944059559941) (lf 15944059559941)) (node (lf 125906229502117) (lf 1966192) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 1876069)) (node (node (lf 29139004465171) (lf 3178785) (lf 29139004465171) (lf 29139004465171)) (lf 6936768500368374268044) (lf 99135754491495030974873608) (lf 109412288176133265261609002)) (node (node (lf 10404368998033204142098) (lf 3490125) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170899) (lf 12470404365078758055954) (lf 131407411994799)) (node (node (lf 35736342732825) (lf 3441021) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 53332555767885) (lf 16577650871))) (node (node (node (lf 95118293049477) (lf 3293443) (lf 95118293049477) (lf 95118293049477)) (lf 1035927981531652258) (lf 1441187619047702576) (lf 1062975421309026468)) (node (node (lf 117110136283283) (lf 3391789) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1925339) (lf 62129722662989)) (node (node (lf 51129237069845) (lf 3211615) (lf 51129237069845) (lf 51129237069845)) (lf 12685058197) (lf 117112082825364) (lf 13577312605488510795824)) (node (node (lf 123705863938201) (lf 123155772080156) (lf 123705863938201) (lf 123705863938201)) (lf 33538661785629) (lf 69825364451415) (lf 17114816731)))) (node (node (node (node (lf 4630814725) (lf 139105000063164) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 6510338141)) (node (node (lf 5436088337) (lf 3260687) (lf 5436088337) (lf 5436088337)) (lf 129204361732267) (lf 46734412128261) (lf 9076870068535266394310)) (node (node (lf 10256777044239291965458) (lf 3440955) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11879702701) (lf 62127843418185) (lf 132507057627309)) (node (node (lf 2214846491) (lf 3228009) (lf 2214846491) (lf 2214846491)) (lf 1581239) (lf 6510272537) (lf 1007667))) (node (node (node (lf 1188989885118226436) (lf 140204578693311) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12148056227) (lf 117661971955796) (lf 12148056227) (lf 12148056227)) (lf 34638576148527) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3522841) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926672416781) (lf 1026937276696404100) (lf 132506789404873)) (node (node (lf 1677893641) (lf 3342661) (lf 1677893641) (lf 1677893641)) (lf 1466419) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 12819095707) (lf 3539313) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 104576584825608357357961242) (lf 2023543))) (node (node (node (lf 42334217707533) (lf 141304224555201) (lf 42334217707533) (lf 42334217707533)) (lf 56628540137507) (lf 140200551866543) (lf 59930430971941)) (node (node (lf 46731190542357) (lf 3178789) (lf 46731190542357) (lf 46731190542357)) (lf 8707709974640019669132) (lf 1044949476249747652) (lf 16040943843)) (node (node (lf 102814874558611) (lf 3227987) (lf 102814874558611) (lf 102814874558611)) (lf 12550824099) (lf 14698602707) (lf 1144046262788374702)) (node (node (lf 35736342700049) (lf 3359103) (lf 35736342700049) (lf 35736342700049)) (lf 33539064504365) (lf 53332555702301) (lf 8389615707))) (node (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (lf 1908903) (lf 12953575613) (lf 61029808365607)) (node (node (lf 99516339626117) (lf 3178801) (lf 99516339626117) (lf 99516339626117)) (lf 12819226795) (lf 6241787981) (lf 62129722466349)) (node (node (lf 85837127663781805736280076) (lf 3318163) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1499191) (lf 6376054807) (lf 132507192107217)) (node (node (lf 123705863905425) (lf 139648446742556) (lf 123705863905425) (lf 123705863905425)) (lf 106115557187757) (lf 12913288357932668993566) (lf 9372081034554964132026))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53c0e58196984b1b243384c238d7a19c2610c3390f21307e60d8b7e92e712cc33b495192e621d6278887512a1307603d82e098371ecc5eb4c1985fa088c1584c17837a05c245ec987117930563d88818982712c433a4c11881a0a9416f4be18c921af45f04abf83de2afa607c6490fa6132c35d86a4981b0c5437e8c0a96ef2ddc4034c0b8fc210b44038c09952a11da603c665180b1e6c4034ae18f3e1e645704a8d86820fac5464c0383c62bac4034c0181ca0dc24b5c9e112d52ffe1fc836897fb021c225889f135e24925fdc1bb0156023a455c00701da21a44e688aa97e31ecc5f84bf9896615ca5fbc55b0af12fd6209881c97e7192425686bb0ce92fc62b987ef0fe22fbe25984f897db094c25c867497d7180c3164be98c06157c2c54be7839611e25f2c43908ed2b16562891a97c7156c2b94be1848219c24efc9df13c22412193c327011d2f7e384864b0cdd2f7607e857697b7011c25784e497b31ec44224b5b8fda2d6a2c4c6cb0f211386014802d029a16242704bd7894e15ca19ec33d0652023a5eac541011d2f4e05582fb011d252e252894b139a24ea435c86b129613c25e8c34307ae0da25e7c3190a561dea5e6c4d10d8613325e5c7db100d2f2654f8806978f272c4eb4bc5837e05b25e1c6d90ebe0c1c18083ca8417132c57487b70d49081e1038089041520b60e085c30c3120ae416879310552f063f383b0977f1e643cf8828977b1e6c3cf8667169b2a141b449698ea60c9c3c749678bb222041b7879f0f4a20242b889d7110b272c4b3488192122434440888513ae25a45a64bbb8f8a110c1c64bb98f3e20225dbcba1176b023c5d9c15b08b60f325d0c29d17412ec6256866e975f153c2e88570975b1cdc3b84bab899616525d4c64d0ce12e9e4a684f0974b0d2421683b2974710141e64ba188b20f2a467c885119d2e7e1ec8a2c96b30f5c5ac4b9d88be11840474b9b90a22e6630487cf108d2e5e11e8228972b222448d83b297270a841e84b9181f62e3e2ac857490fb21f44aa4b39889a2ce25c6c5f310512e2e0da8b6f879a0f440dc8b6e97130c7c0474b87881e20725c2c0fb02992e0e3db8574970314cc31b4b7f8fde2df63f884f896f7106440e4b798b7216d43134b7790522b7c4e84af588aa115c047499595ea26525bacb0913d92dce15082d896e30fac1f78a0c96df0bfc0474b6d8c9219ba5b5c7230ce1232e4ea88ca96d32c5c1b84b678dce1e2a5b2c7150ce12d8e197871d0f212d863168637037608125afc51510312d763f6881896b71d3c422490786e221fe43f8906928b26bc4a24b59885a11d25abc7f907a52ba626587d30b2121fe43f8ae896ab1f6c5a9c703100d2d46078855d0aed2d3e3f08808969b15c43ce880896971ea41e64b49937a27625a3c4ad0ce92d1611e831f1687099c1434b4186820db259fc36d167b2a143334b3b85ae0b6428c807c9673113c0474b3785f206e40474b35848219d2468c88711a123ee4de88fa96670c940474b31936e26364ea898c965f0a241e84b2d931a21fc4db877a916b156c2ba487990f222d2595c4e709ca143c2604b2987f617840c14b038f6e19345818576964f1824592c7cf0b1d2c8e1fd85e710192c864578b1f939e230258ec92f11ef275447b48f99212272c47c4a33963a0cac1978a32963b280c19c8a0896371c8c40d4b19849a1b241434b1794d624ba58ac9cf11dd2c4e30385c8962312a433b4b0f8f6a207a586c53d09cd2c2e1d38a1696130ea451a4b07895a19bc3db8572960b14f431b4b0381e2003a580c55d01992bfe25686c909c9263e4e5898e95fb0ce43c44afb8cfa209a57cc3390f1d19fe33f882691d326bc4744ae195c211da57bc1c102dd2bd64f089b495e7110c4144af18e721ccc577c08709e2226c4e7894c95db11e4545838c95d72a5423e4a8d88722a3423b4985930e2612574c92f08f92b9e2ac859095cb274c4db4ae395be26d2570c827159b2b344ef49999396266248cc88712312b7e4f089de95bb26644e589e495b71fcc3de4ad98aba1ef256bc6490d7a1a8256ac1bd018e04aa569c5ed10492b462ac858e959f279448ac9cb12292b364f0892c921f221c4874acb8ab2162a564c90713aa22e2563c6e7100d27063d3880913822b164f089d0958703c42ae85749583179c4044abf83fe023a55ec8890a962aee4e087a69573021c01f8899139a222a55bc10306f92ad603882e09147021c43e88a2956701c40584ab187f22abe11a8368955b088c13b4aab83e2080c0474aa98762201c15c8476954f1c6412b8670954b1c643384aa383c611e2550c343101a0dac54fca7313ad2a76442896895370d0c1b54a9783c62a5a54cca9508f12a5e23c8809152b24bc4e9c9d513a52a4e2a186329523158c3de4a8f93c22652546c38b151724b4544c9e112212a1e003808710da273c44d4871800e21be438886e950b242c541c9bd13212a061a0836a926f221c49b4a7f821a0e3253ec45308ba108a4b2c9d512c929ee044808b08cd29e600384f110de27244a74a778826206a53ac93106820da4539c881121129c63f0880694df150c19d878e94db001c43e887a94d727544834a69865e1e22533c087063a299644c89cd11fd07b60fd81ed011d298e13087390d0d2986256857294bf28ac5058a5707b210b452ec31508ed) (ReplayFast.packedGroup 6 0xa3c53c4d0982ae2c8408e4d078f6e162a682c91d125d340e40e88210fde1fc4680c72709f133fe4bd85fa99fb16e44374cfb85162a1a67cc3150ef533de33a86710a2a12ea67ac7c5071533ce3e687550d3d33c62f081dd02f933be0de80c7026133b6205807105ad052e0a5828699d7150c42a8636996b0c443758aee978f150c42a8790976f09741c7810d174f09f40a64ab588162ad25abc8a313012d2e3aa864f0dc92c4e0868cb495670a8455984f893c30d845e384f893ab0d044c3836b139f29ac48949cd8ffa17224e5c7fd02d6180c2e449c98b1a163c3e984ce938f192c3de49c586b211745ab497186c225c24e1c4a70a66146a4dec345068e21c24ddc5150af126be3fe897d079926a61ac845d0ff20f2a4d3c043016105a62ad87fd02d22c4a4d2c7af1695268e2f885f312aa21d44528a6d0c7e26224cfc80f100e17542f487dd129d266e1af83d0930f0d041c6497f86820e2a351c6a30f561a9a4bec16b001d25c61af800e91bf31f443888df129e1c0411d496d88162eda495c7f119d524a64958928920724ac48148f5925623d2476c92b11d9231e49588c6916f24ac45b48979256225a448c92b112113c64bf84f0810f25fc043400792fe001a4b1c97f12f921ce4d788728aaf27242ab49619392267a4afc9c912d9239e4e488e691c7272447148b1939222c2456c9c91159250e4e489429273273c5d3486d939e21b244ac9cf1129220e4e68882843b24e410e41b3927206ca47ec93911f923764e588dc9293272c4a448db93aa236a48ec9d5123916fe4c385be8a1b261c2864899930e2262454c9bd1151028e4de80a2804326f40104957937a26ea4a9c9bd133523564f088d491432784450489d93c2227205fc9e1017d1e9e4e387a691bb27143d348db93861e9a36bc9a50dad23564d186d691a726a436b48a9934e1b5a2dfc9710b7d155e4af8556914f258c2ab48a592c2155a286c9570a1913c64a984f0843b237410e48a191b608720d9c8d50365227646981b2817f22a405f40a3914a028a44cc8a70145021e4508086910722640434877913a021a010c8830041001e43b800690e721cc00344e180461382546c7c515192ede1ac8bb6981b0fcc606420b8fa6082a531c7c914c532663e68c988ce71af43394ceb8ab61722608c71318212e861ac8ba097770d245dd4aad85fa2ab2644c301191133a629f808e99cf1cdc31d868699cb2164671c6090c6133863e984cb0d3d31562658c5499bf22cc44fc89f010d164e2f3859299bb09bc184486d90da001a66dc9df1535336648e89d513c5335e15182d8924324e44904cd5920a246e4f0891a966f02ac59b4b89865a2e22669c7b10d4133463d1866490d3001c11d8869139a237a667c609157714f4316498993c22aea43dc5110c6d0c8e19a8323011d191e003864710f624ac4c44ccd85420f2a559c7fb079501360268ab299970a8c1144cc9865a023a437c157000e21bc46149ad8a7e18ba4a6c4f10e8225344e789ac998f163c3db86a091df0a5c43ec4f110fa23d2460c9cf118223bc0ab8005052d33164048a9f06e1330e304884c99830d642058bc6997f0d645e3c7fb054a0f2a484cbc7121132f63a5884499771c6433c4cb98ff61b6436e8cb91089089611287bc99731ebc1e54cb78d8e1e4246bc8d7010d32d6067814c91af22644e688d699671f4c56b4cb18e32093433c4c958eaa21122c9c3fb01d232522c6c58d0f5a164a657c7db101123864e788e097b31f4c26585929297252c278489f935e227a1e7c74f17b231ea1e4c3cf0f6a0f225e3cbc7169d2ace2a08ab2995b01c40c84cab8e3e1e32654c6bf0e9e1e3a653c04f016132963a5870d0f19328e265858a994304842c74c8f8dce19e2339c24d0c9219ca599c7db191d2b4e3988ad2866f0cdc599446588c611940474c9f8a7e18d2425c0cf06d5212642587a91091327629e86090c6932366468668993714943bd4c9984de1d6c3504c978d8a19ba64acc8f06d5324e086858e9923192463d4c8f92122f1c4044c8d892213a2645c10d0bda163a644c6e1055d321e1298670990b08f415082d699070a841144c8182be065263fc7db105131f64e68869000d24f64e4893c911f27244474c7b8f9a1d3c34f4c798f9a19443de4c778f5231d638d881898e70d0406e8c6c98e31f84637c5e1101125564aa84f098db0dac564cac9028131ae1a9840506f931a615783d298cf0d0c1eb836a98cb0d041c74c63868610b45324c618f5a15ca62fc27d07312d3e1f18b4e98bb1eec1be4c5b87ba29c262cc7bb0aed315e4c8866498ab01442724c538c82190c53c4c51885a0d2423a8a8b14c9313e1a08bfe989b044c0878a8698170f746054a9b87c62a6a619c49718652d264038ae50ef5299608b87cb07190cc6262868886430cc4190808e86370c6c532808693232d244c849118dea201a45dc9cb117522fe28a8572910f221c45f489b9136021a444c911111224b423c4c4b8c761a12624c7b30ae9311e542836e988b030c0b84c438f6615ca620c7b30c6e143c2b94c3f838205c261ec07b05bd30ee12b837c9873145c33b4c378d7219c261ac3db1869253e4a784f0986b075c23c4c338c76198a618c7ed14b530be24b86b30cd5305e0638c16985b0ae41d84c2b862a11f2614c1f5033530963d88c24984f)) (q (ReplayFast.packedGroup 6 0x3a961a083689d47243c7354ea192262a244e9892d11fe11e265ac22d1cd523fe21a84371146220c47f8cb50b9a17747338955063a3a7e3ee86f3100d32d644188ff1012203c3ee87df196a2bbc382831c9d3b078c23e4e9b8dea2f2a4c8c99117953a661a087c50fb6045c53289d51226245406e89d313ca2f2c4048c7f104e16c428386cf12a13a5e04580529d2b31fc749cacd15453a4644d89dd10da3a3e4878e8d84620da2745c319196b1bec65a4e89838a04aa6f8cdf10d113a1e304858b0b1a1ecc2b0812b0386211a68cc4cb1a313a1672385749d07209c56783909d03040c2ba4e7f81aa038c4364e7d8ba22bba73dc41b18bb040c62e85749a471f14352869f04ba1cc4691897e9cf303ec2bd4e778b9a39d63ef88089ce71bec4074e719012201c28385cd129d39be23b847d1c1610d40f28aee95bb1cdc56e4ac995920dc2736c37106d203844de4e6b913621dc43689bd01a60daa668ccd106d139a621d843d15dd39963758e649ccf0c4465a8aef1ccb1f744034e6386320c4408a8bfc9cc31cec39a8aee9cbf14943588bac8563092c03b82e105ae1b7415847ff89e613d432887ff0f792d2637a86b3169139762ac8a6095bb34b456e868a98971ab43e087371895339e3568ce69cb70dac72cc0cf0ae9395e53583709cab2f2c21c8a989ca712443314e518bb2203a727c3f308ed09ce1ad87d504e60e62726c4bb0e42392e40f87b10ce1392632686750ce21c8425d4e478b22162c0e280c1025538ae7158aa29c8b34b43cd8684806700cc3374e439106224c0334e3b8fc638ea720c43b062211ea6b1c6e91ac538fe24d89bc9c7b15642b94d278e6e34b441587e31a4d38ee3f28aee9c7304342c64e378fca209271ac4af17b934562958d149c670bbc5fe4e318f221e1c17d8760806700cc25d4e2f83ba189a716c1dd01d211f4715cb1706d538a637c87729c4f1fc440e4e259a062802711c4630eb9388639888429c3f1b644224e1d81ca275270dc1bb0c3538664c489049c2f19243524e15821a17b44e44e138f7615d2708cc311b11383e3f787bc96cb12e45fb4ae58d8e2d92405c80b15ca1dda706c8dd13ad382e21b8e0983a611e2703c303060a2112702c5350a3537fe17e8dfe9c0708e41b64ccd86be3332700c36102be0f326fec7c501d237f26ffc223055d0c9e19d83269bfb0fb421c89d49bf70d0421c838c9bf305f40c181a900d2225444d4df7898e250c4a74df5836e04aa6f9c53d09d137c64a989169bdf15cc2ba8ded806212f26f5c5370c6d33a631886370c1a33a26f4c6050c61379e3cf88269bcb154c2aa8a789bc70aac1144de186b60d740074ddf86960d344364cab866a14ec6554ddd895a375c33a4ddb8c122b2a6ecc7fb10aa11743e88cbc9baf1edc2bb4aeb95d6203a6eac7591089374e5e58dd195ca1dca6e7ca8313b2201a6e6c80715ca1dc26e5c8071b932a7c1b44dc78c9a2a9a6e2c3b30176370e1d883b30da6055c6e0c8c712a936fe093856115d136f620d80f306f936ee1ab8355001d2bc63bd87730a5614845784db988860d2469a8acf14c92a5e2ec8a968883110421f88769b6f158c1ab87bc9b6b19245534db38bda31fa6d7c4311b5e11e21a8c3510aa2236a6d8c7e107d22b026d7c19f076536b631e86629ad30d240898d689b571d2c3fa88429b53253c31f88709b4f01dc0cd4da5962a226a509c3dd07c6284a4d5c443104d1c1e38384f11355368e0ef847c949f293c524885514a525464a885ea9b43069c1d94d9f81fe003a6cec5e30df620126cdc9590a59366632486bb0ce1365e2af87bc97571f4c5d54d9583be21da6c9c64d0ced36460e784789b1f1b5414b4d6988820e326abcd571ad21bdc49c4d8d8bda20a26c5c73119c1362638a88189b0f14dc3194d858e4213e26c1c3431a3d360621588449aff26f44a74d7d91e20a626bdc3db1af3077423c4d778486307427c4d7590da23926b9c1cf086211e26b8c723103d35be0728c66888f1f9c0d784468347068c0d288289adb1f9c2fa84469ad71f9c222873b104d35a66ab866b093a24e26b3c7310d4123a63f387c5085a0d2423c892d1512246c56f8bbb07162f041d98d611052209c087811305ea085c2dc815704ca23a44624d6581ca350e1eb8d429ac71bdc4a74d61886634ca6afcacd08f135762f68d5b8e6e1f044124d598186042a6abc6e90c7a1992223c4471051325e2548c9696fb208440e870b0e362df26aac4910a35354e25486bb0cdd35463e18a469a9f053c2f685c89a9b1fbc387881e9a972c5c1b44d49886630d26a3c41f103931160cd8c45032d350e63384331a8521fe63383d710fd351663383d703c6350e58b84789a6f34dc2c84d4192a6242a69fc43b087a21da69ec7e708662e3269dc0c1025934e659887729a6f04a430c858a9a6b1f9c5c64d338fce34b2698c4190335175e24b86668b97172c2eb89549a5f1f9c2198477159a34b25c6c7c3171934b63e08737104d34ae08683889a53105c38e88208773021c44f88f3118a0a5c0ab83b89a4f17c42fa8aee9a4b1e8445040bf8aa2043c05f4d23959e209a690c0ff01e6003a68fc0e506d5347637c8c2e9a3316342c888351a31346e4d887409a331edc34f4d1795aa163a68ac52115dd344e2c78d118abe13e2687c6d51a1b001c47982969a17) (ReplayFast.packedGroup 6 0x20827efc24918d53f762168d7a9af30fb46bc4fdb84fe0e627ecc25718d53f5e68386a89fab072c3194fd383ca228a7e8c2491db93dd61258f749f9f092c7e6c02905c13e461a48f909d0f1f3c7434fcb87de2f2a7e4c7d715953f1e05a838e9f8b0c4c5774cf5868210e467a4fc392720c34189889a9f83075c6284b4d969a199247cc8f905853efe5f28a9517953ef61b580cf0af52cb6359852516593eee18a8d389f730fac1a08e2a9f6f0fac1a08fb59e5208d45a64d398df23ca43568d389f670fcc2ec8aea9f630fcc7278a9516a93ebe0ad81969f5b2c5c540439187221e641c44c07921629cc54189d7180d09ce0068273028a04b27d5c9e3104d3ea64eb87a3131e19927d3c7a30f2a0e2a645ca8915be37ec64588289b370bec3af4c8381ca27b25c9c86b1b352ace1358c8285ab0a840058b9308160b5455983c900f6056c5c48c849f4b0b7416b86e7045619927d0ca5114ae1bd452c4f9b8fe620724b9c2450e4a25ca16ac2d51f422cdc17c8f9b037e33227d1c7db17193e6e20581969dc31c447cd499b8682299216ac2a100162e4c205835f00f601c427c8b39173a194c4cd87fb037e25b42358ee1060e0b543724fa18542002c5c9840b06be08f46428ced00f613e4329899b1dc206fc0474f9f8e4e3e7638984f89f371c9427c4f99895e04042bb4ecf9d9e0daa7cbc0dd03ae241a7cac3411a962f92587cb0f06f93e4e52d8a4b10aa295a7c8c44319e93e3e53589d31f1b2ee41b54f8b81ce26f27c4c4210e461fc440f4b938816058c3fe897117253e1e618881c9f0b12e462c4f838f1e14443c44e678d8a399a7c0c2ff05ad3dfe11989bc9efb0aac4cd4f7b846a0dc4784ca731e113de60b181969eef0ce42474f7580ee0b827b9c82905ee20927b8c44d05520f2a5cac14f172932f63fa8cbc93371fec4cd4f6f8e1219c27b6c29d05ad3dae3fe816307993da63048ca18ac232827b3c89f1ecb22cc08f4e6d87de39b27b1c7011ec317744074f5f8b9a2bba46bc8d703cd3d76215842d108e3d6e3fc8a2a99070d7c328823d19053d6648c89929bf71f146fd4d6784ba359a7a1c71f0e1a13e2796c7fb0dba0f4a75ac1631399399e3db866e9c9b30c440c40d590aa3d0a05fc0d5017d36f63298dbc91ff0c64733447188e223fa569c7d315a538b61f68e2c897f393425f4d77883635da724c7b71e5934de0058e489a331f3468c42b180160ac2638c7d71a6d2ace1af8ab287d30fa46384eaf8e3e3ad21e7c7cd079d02fe1a680be99e30fd46784cd78e22335a4d7c7fd135d30ce3578c329bc71f3c7574c378c9230da6dec35f1bc50d5e1ab8dbc9aa719246a94c978e2e325a4e5c56113952e2e0448b8a9e4b1f5c7924eb98d7e3ae25a5c7f5169534a642e8d2899e7193c6794ee38ff63b8a66bc24519ad3d5e3d487ab05fe0c1c3724f558816066c0ca80770da3057c00746478da2191a7a9c47708fa10bc0f28876932b26543454f4f87ae3d3a7a8c4ad0aed3d3e21689d4911322244bf4f4d9ca615ca7a5ca9f101d3d2624d82390ccd3d1e00a86668bfb26042fe476d8ede1db27a2c53f0c593d0e2a1862c9e8329042ac8a469e0f18ec3578664935f05ac1b0800d001213dc4d78f0707a13cfe04f809d0eed3cf63d586709e77295479cc2710faa385a79bc5a914793cd6080800e9e67167c5234f31824e15842c74df78be617c46fb4f2f8d9219ba70bc6bd1c2d28c62ce8a3096631be47948b3117593cb62b98575006203040074f2b88322082794c2350df23c02793c65104d61a82792c561024e16522ebc6af0c76175a791c40b02be0662790c6af0c760cc2399cedb1ce1125624a849b14f11b5e399828f0dad311e37c8235188e3c0278fc3f9046a0dba78ec06d03213c6e3c988069e3312e478c4f039df227126e7c6f51b9e3c0a78ccbed0202375a78bc32d15693c5611688709e271bf45e54ef9818e3be2569c4cb19c22b4c2c5473f8f8210ec39f88269e231ab47884d35888634d2788c6f51ba53c3e1f98b5493231bd44c88f029e1b110c6994f0b8aea03dc0074f0993ae2d52783c2ff055d3c163a988449e071bd4780c63b0d5a1992343c63b0d5a1a1a77fcdc317951db668a876d11a93bf62048413145610cc51a4efb8fa21f5c52d85f3148d3be60de812c8523253c14888769def18143fb88469deb17644044ef3804e1302778c3fb07da28da777c7db18dd3bb61298eeb8482003a5d1c35317453ba62ac8dee9dcf1c3c6c24ee58e361c2c27c46a78fa61b0c26586a69dc71ff427c4ee185fe0c0c1144d978fee1f3c6cb4c398a3230e276fc3e50765158e2b180c30b913b7620d8ab69db71f7437788069db31e843314ed7929e22943f189889b5318f46d44ed5892215ea769cc5716a939d62ea8e749da308d43818bff1d9f1e7c403493b98fa24ec2514ecd8aea15cc0678491167a0dc2765c6090f9e162a764c2eb05ce1a1a5adc84f0f9a2d6a763c05109cd3b1642d8b629d8708c411c89bd10da035c1b54ec186d21e8c3334ebf846221c275ec235063936d635c8db49d771c6c40f4eb383f23aca75cc7490c9e338275bc7490c9e1a8275ac32f18393ace0f5808e9d6314f43c74bd599523ab45ea4c918d723242757c60910aa210a756c74f0f9a210c0e388449d5705742e44ea98d961e3a753c04f09c5))) (q (q (ReplayFast.packedGroup 6 0x1734458895511ea240c494831d0102026c2258141023e2c840028feaa11f28d4525908907de423c0679090a12b1fdc849cbef0ce942465c78f32a11f20043c9879906d629cc4eb88071f42372c79b508da0fe292c799908d0d821d3c847855902661efc2d48a3d099633847238b82a11f09c43538f369d1f3a3c4ee508da0fe28d452590891e66295c79b8fbd8ab20fbc3cc87bf1b96132c361858b14a233cc307904f09f22774253890f1f7942265258a5920fe1fb42e08a550f8e291c2b28a351e8242348448a57109e1efc3e48a2320a63cdc19d87950f323974365804f0a822944813879109d22d8c1b586e70922282c4858235150619a2844d07f0aca296452a87c7148e3d0484687ed14963cdc2b287c71e82291c52c81e302660d943ca87930f32397452890270d5a421c1b58a0b120a242c539891b150624c423e8fff062215cc2ba90291d9a124411882390cc61b9c40f8421081a041c51580b31b5e2a1a2e0ca4b02661efc84485c11d0a3cda846ca590fda0f541f683eb07ae27ec5058a2b103e1c9c38984f90c1e3ad22e0d07f0f7e1704815508b8d7a19245f68de10f7917062ac84cb0d8636fc2c58cf30b8142267998a4aa10f08d418a9012a10b06540cc81b7014e0822841c40f07994206361864917e62fb47768de115b141fe17c8a5a97af15645eb507d97de38f2555c859173211545558ce4a0f7132c74350158ab21ef480a8e3ca0f3214c5bd50778c9a1ef283ac4b30e4a19e2839cdcb095a0fec1f183f90aee27ec5158a0b020203d4838c2d5001d41be3a584f8a0db3bc4007506b8e9e378a834c5330c59419e4289062a0cb301c1b450638fda18242ac8b8f164a40a440e86310182063c08350618182041a821c7bf14aa133c3e38a471e82410a82fca4120bb3d0472c505b895e15ea82cc7f906b21ef26e5c5651b9629543e38f4114c1372e3c987990d7619245f98bb104561b9c6e55057884235c282ac84f1b11414e2328847108a1854828c753011d09f613e84e6a09f1e4c488504d83da33a2825c649049a19d2824c3151d39411e3a786a0a08b0bb45774b1b88422c6a821c6090b153a26744858a9d0b15642658e84a0831edc3738670a07f033c624503d95aa1722552c24d0c922a92637c79318dd40ee4eb8ac6946f0d943f687f9142728ac1eb8a13146d40e62af85c896e3183c8114a0396e228dc1fc8a029de3040425a857a93fb3bc44fe83ef13e540de76a8668a06b08c446f50338e022542013c24b050e009c012857aa063169c520502b947a0e5e2d48a4a85f31efc3e08a550f86291c3e28a23072e2e5c51e85a705f229643e28a23073e28d41f787bf0f8229543e18a47072e2e5c3c9879914823d0472c836b120a29cc815891b1262275c51590051ae632bc7e5843303be141c1d883b308ee1b4c2da82e515dd40ae3e28a2306b229643e08a5504e21f0c52387bf120a29cc56f89d71f961b9c2b99029167e294425e8fa11e1e143c3608a0b15660cbc007878b024e1cc42c783990bda10ac415502594d6396a1cbca4b0f8a288c3e18a470f8229543df85a5072e290259fc64909663b8c3de4397949616a451e86c3072d0be63e28a230f8229543e18a470f7e0be459f901f972e405a80ecd03141531c62af8ee6972f09c43618dbf09962fa4352864f0ca213e480f800e967f0be4234c5a514950be63e18a47148240ac81387bf10461f043e2880118e2134c7a08a2314aa04cc1b287930f320e7c51a8b3f14ae216c803902506d628ac482843312360ec414482f90f6a36246f642f990b62df481286c1205215cc5c78271172e049c07a858f0732108c30584690e3a0c1c17c8788972f003c80e86511dda08a259fc7c514460e7c51a8a410f863d045239029204e2e3c3df88230f8220046388a5504e21e4c3cc8b3f145610cc1eb8c671a86241453981d7123624c44fd83b114ba03d41448a0b001e0d6c3288b96967f15cc26987bf06b21fcc3de86491dd2294428a86b3167e207c11a902f881a282a816c40f1f3540ae52587c314821f143df88230f8220042d48c70a05315cc0188574a04f033c5c7502586b21fcc3de86491bdb15cc2ba8b5f1bd9383e54f8fca8b8315d42b98031094e378400784f90ca217043de4b3f8f2a1e642b98b3f0ae931c652c85651e82288c5238a55147a31c4707857296672ccc1b44b3f819e124459f4397a016132c57383970d49408e2af8eb4964302ec0ab8b21023d40864eb8fcaa03f12ac29984dea03b2e3c77480310a2a2d7c6208107031e2082707cb8f006236fc26584a7001e2fa427c835b0ca2383a80dc4b1001d40661ea83d707d628ac50587f31ae1405e2d38a3c98e329545238a231e82290451e84cb20162b2c63885c10f7a15cc80ac57500623782809c7991a97352c23e501194aa291c51e8c0f14a1403e256857aa01b29645058a570fe61c7440f500588664012805c6510f6e392457450098b4a2902803c3d507de0f5c52c8f9b145540161eb8478a007103440f500191ce34fa52ec3eb14b93ffe0f28ffd863211f27fdc63b0d5a198a7fcc1171c393fd67fa88089fef0c5437e8dd29feb0ecc23b8ff38b6a3a2a7f8c5cd1d153fbe1078a869fdb01dc0cc4feb852e0eda7f4c6fb1fcf17a44074fe5885633327c5cf8b06e118fe31f88a09fc71eac1144fe1881e) (ReplayFast.packedGroup 6 0x13e240bc5a3147912fe51a84bf14b20fbc75880d513da33a451187c914aa1f2c5238c0f0d7a192441183650f261e643df881714963e4c3048f69211e201c4ee8937121e3a941b5822b019e19c433a85151a56290425d8593001627ec69b8ee109f2282c3fa87552122297269bc6090abe42746cb4d2b971e291a40bca35097e29641f78eb101aa27b46748a230f9229543e58a47181e1e4c3cc87bf0c3a3d1443388090e9e27444ee8ad71512243c12e8ea5045630dc38b870909f21fdc307855f109a34ac4e444bfa04a3ac44278a57146a33a451187c914aa192435e8b6b14160c544288a4b203203544f687cb148e303c1b28799148238b44fd90b3125e29ac752822b0ce219d469b8ee7102e42c425f8d9700120d8a859c6490d7a2dac505884f14ae1fb452f8a5d081e10ac70090b117c2321c00750b196e23b9a812ceb1109e295c51a8ce914461f2452a86490d7a2dac505831510a2292c80c87cb148e03544f687990ab22e444fd81dd08fa406e812892e96d709345b54c0f8d7a132c0288c0f1a3213941358121203542ae2168a2aa13b3ad41b1509b886a0c4423b508983e6023a7afc7930f320da47af8a731262275c70588071fe2202283fc2a516953d7e3c9879906d2404c53981d303ca24c44eb8477100e202473284350df63d7a83dc40d103541ce00389b09deb1e4c77a506381f203bc00742918f261e641d983b102a605540a888710521417e2cb8a40a087141400d8e42809b07cc0264feb8f0e02be05787889e8b15f42ec8f1794823d045554ed58cee1c943888be309f128fe58b84749477271c5f74a399472165c2d18a3a947328fc2ce8a389ba337444034eb199d2296c3e28a2299d30354672c3a313d92bd648d8bc095571784513c57505f303ec4fd412b8e3e0b6a08fc60f108d035606a909d01aa047c17c8a5b10b204cc0958a411fd60e7c83d90168257035408f82f914b6216409983650f321efc7f590630c1229645659089099628f4513839f155627ec06e836b02561b043a78a6f15ea2122095ca5114ae3e84359812a955707f4672412b8f7e18242ac858f0f2a242c5418663092215ec67280c103e204aa513d0ab1555035608f82f919d2296c84d8609144e18743cc8f1714a23d1452c80d51482347c53989d70b4e413c51e8a571f262aea06aceb11e8a3c5c6748a550f92288c08f82f914b6426c3048a270f7e15642c78ed502521d4c06a808e9d633d1452c8f1714a233a452a87c91446047c17c8a5b21361824513861d0f323ac45208d1f14e6275c2d3904f147a295c7c986cb20fd3ac67a28f1719d229543e48a23023e0be452d909b0c12289c3df85650ab2410c2c781291daa215419386cb1d613b5652c8a510f2a1e6452b8fa10d5a413c4ee89d7121e263c1b58663019e3b527a2cce914aa1f24511811f05f2296c84d860902660d943f6885120ce2e6452084650b4e3d1451e4f1799d2047c17c8a5b2136182430e905f14b241cc5208f1714ae3e4c55d9016a15f3bdc27c4f178f32289c08f8ce905f2296c51a905f14b241cc5208d1f14e6275c49889051236039452a87c914461e4c6ce85931e3620244fd86e70dfa174450590af049a28ac3fc8f1712d942be3c987991b5e3c6c7328e8b10fe11dc0ef842f15dd41ce84d85650ab241cc82150ad8fea13e283fc84914de119282fcce914aa1f24511811f05f2296c84d86090f7e1fb4428901f1732118c82f870f16b9417e708875ca03f1fb4428884299a71d3c6694ce999d20d9409983aa99a71b046694bcd8d522f343504ce9a0fe33a4513905f1482047c3df901f20d3166c523505f94b241a42be8565023e1e6482f836b14e6275c85786c10d7a42b452b50af84e21efc8578a51209e295c3a78cd399a6378a857c559211642ae3fa87f720f941a652c9069215328f4840c5a1148d41a6138811f05f21e643df86c321520dac53989d721021ec43fa87f70d4213e4418883b20d142063df90ab210242b68278a50a1531b0c13890a8a1571b0c30e8a571f261d3c29e8ead14de25a404750a9819e39643db855b0af61a84253875509f1341e36184cb1a0e1a92674c11f20fe04cc1b287bf19d2419c5cb90a7a02e2902674d07f144e33a2852c59b148133a6523811f06ca42946748f9d8b4228f279ac0f51e6933a623284630fda214440e88190d86013c29f8ce90c5a13a40fd860516be3e7453e50a590a21fb440c86e70f2a1e643df8b5b108e211477b8a570c1a1d543ad84f91dce023c2888b5f0e4e2944505823506d2242c54186650d561acc51e804f09d1289e5138a3521470fbc52c4a27823e0be452d88511427401c51a49f386ca284a4f8c9f307da0f5c4f849f3944e0f844f9411f823e42868048a4a9a5710ac695509f95621c0c5e445c18e2e13e208fc11f0b82427652a87c91b95426e52387c714a942668138a80a12f183c27c509188562132847c6e70dfa19c4846c24d141542261ea83fb07c60fe44fd8a2b14161fe42288ab31c020cac0078101049601dc16b829d1d66066a7f5ca470f96372e1cf8a229643173446f4903909e207218ec45d06b20e6208fca35149642248468a550f92423c79b87631e6615f41f78dcb14a2409c1f781e305f21e4c3cc836b120a2434539891b117a24c44eb8e9d08f2201c4048c6f0e663b6c17485070e06)) (q (ReplayFast.packedGroup 6 0x42c600e820f11553d163f08f449f771cdc7dd4aff80a22bfa84fc0fb0ae94276505840d103941fe365907ea12f03f40074f4586863d125a6c79f0f362d32848c64b0dc942262ad8deea10f11e4496892f15be29ac5df8368a03703ec80d507f8a82139a83dc289045133ce07d842120363124679504fa0be291a821c73110553c5e0ad8f16a04b12b436284dea0371084809cc49103d3ef625780349f57188423c4ee39dc62dba7c5cb1720093dce23c8477013a0c3446b4f6983d24222127c35d049d3d7e320873d11b63eaa7a2ce1917a13d0e3f9907a9e2f07a40c84ef5903e207438a886499e733cc40e4cad82be32b40474eb18e2a1b143384e2182ea0eca6e2c4211f0d369648d898907660edc31e842f1b4a0a5a6d0c0b5115535ee0e681db10ed35462068d709a6f3e2c1b44d07903a207c679c71d10c933a603c819a992b3dcc4a68824962f2c5c5e84bb59af62b3469e44b7896e00d213acbb50faa09d422c8398905b3b9440f424f8ac2049c066882d1e4908fe11f824f001d315e6d08dc4981f040c5c74bdd81ee04140074b4b9aa2296a595c23110d92c6e0af80cc955701cc0cd4a7b89722f7251bc5411951047e3fb811e91c33e0c27c47998fea325231ac597148d12fe62b880681ab1fdc307884c809b013406a838993da11bc584429f8972096433b404d809a33a451187cb148e1f2452a8eb10f7e0a7c52584bf0712295a25fc6090e9e378c3cb87f509f214dc3164389897e29443df8eb101aa27b46748a230f9229543e58a47009a0a7c52588e114b228d41c486091eba1e6437a904f13ba275c49b890f131e11e41b581cb019e18d45558a3d1a0e2f6429f8f68897f3ac406a89ed19d2288c3e48a550f96291c026829f149612fc3df8eb101aa27b46748a230f9229543e58a47009a0a7c5258609108621243d987f90b1e29ec091808f06062b5a470c609203e12fe3ad8abf19c50e261f689fb03ee338a14fceb119d2288c3e48a550712295c3a7829f14b212fc02687cb01aa27b43cc88e114a228dc58d89dd121e2ac45348a0a96371e4c4048ef51e2d29a63608a68946f1efc7588ce914461f2c523804d0f9229543a787970f261e64373880713ba243c5588a139e86282a470c7bf1d6233a451187cb148e01343e48a550e9e1e5c06a89ed0f263d1440489dd121e3a941158c37102f1c5c38484f88f2f1fdc3078842871328d425f829f14b233a45118f5f0ec61f2c52387c914aa3ac43cc838914a23e848278239046227744eb8937121e263c7ff909b1c160dac44d80cf10da2aac06c8a3d1f7a29021c4ca35097e0a7c52c8ce914463d7c115804d0f96291c3e48a5501aa27b475887930f321efc3248f451012277449b890f1ffe426c705836b11361e5c1c48c228f2f0074324822b0ec6282c52f8a5d045a1fe42158f5d10da211430786bd01b21d5433a8bef14810e2651a829f14b233a451184bf0f2603544f687cb148e3d1440489dd126e426c7058fff113623847af8799121e0dac00e89d11512195c0268eb10f7e0acc770860f0abe3d742c7810d0476083c1c4429f9d621fb40268ce914461f2c52387c914aa1efc14f8a570e9e210c3078ee516b90a7e25f804d19d2288c3e58a470f92295451a8eb10f7e1e5c5288d3714160a7c5098a41102e2d72509c7ed0ab237b42b984cb16be425c565429f8fda1d543898b4b20fe2114421829f038e119a3cbca35097e01346748a230f96291c3e48a551d621e643df8649142629043cb8a0b062a38b44fd86bd193228dc7738b5c946f1fb4307855f0b92211c75a858f037a119a3cbca351d621fb402682b316361e5c4fd4a1399d2288c3e48a550c9228d475887ed097e01343e58a4701aa27b43df8b911cba27ec51e81dd0a4a1af45b58a0b062a404c23e822b126619c44ab86e71dce1ddc3078e20897f284c026c4bf14a233a451187cb146a3ac44118799009a292c7c9885110aa29647d083ef209e27744eb890f131e0dac0678a37155628f251bcce914461f2452a86c3146d2aae3ca86b30cc6124424b8a411e8215da51bceb1009a292c4288a5910463e4c25f8ce914461f2c52387c914aa28d406a89ed0f7e132c0288fbd18aa2fa46798b2b095712ac27c404d981e3ac46748a230f96291c51b84bf14a21e4c3cc8a59009a427c505404d99d2288c3e48a550c3a219c3608eb10e9e29643e58a4701aa27b43c98799065e2aac2c985a313f628f468c804d0d4e3da6091826f011d2aae6748a231d6229643e58a47146e03544f687930f3229047a08aab101227744878e5a981f3ac46748a230f96291c51b84bf14a228d44278a571a6e303c5054d378f2a1e6411a86f9210e0c541b481d303ca07744858a7311f62a0c49882c90cd2426c8214c0f981e3ac44278a570fda33a451187c914aa1f2c5238a37146a0acc40b879713f6108440f47978f2e1e640ee8e2d01d2176c18c831106d6243453988cf153a24c40c1857108f2141400d8df8902f1efc393871309f2183c2af858b0996205a607ceb1109e295c6748a230f9229543e58a47146e12fc5288a3501aa27b43cc87bf14823d045c889fb03ba421c5058573181e34dc515842d203611e269bc7ed2005303e3938713205213e425e860f194528de51a83d5146e0fbc1f683eb07ae29644fd8a0b1456207c393871316e2) (q (ReplayFast.packedGroup 6 0x292a87ec1df1135359e5448adf1f22359c41343b98daa16e41dc4ba9848e2ea287dc02d097543e669089faa1eb282c87a89faa1a3208c23790d09d070b9c1758e82a1ef1c643c8469d8d3a1e2a5b3c7db125a24bc56f89d3104e20143988b66a1eb0b5469050f38d961e1a878c5fb12c623aa5abcb570bf543462d290d0a1db004c7214e25903a1fcc712482d8fe6408c4164b1b86a62c6c875c23f06f9434602e89ec9cc31bec73050cb8e42207a7e2ce9f1f8942fe4e98e9f1afd42ee1f787db125a24bc56f89d31f1e209c7e585d10bc61cf438382391afd42de2f390be956b25b419a8ab49aff29ac7c7836b0ba235fa858c3ef0fb60394600890714e6077c4eb8caf1b3a399473e50a19ade10cc539893114b93dfe68f8f7f1801426638982a505b1401e1738a669fdf192c3384fc38e4e207a7d5c54d13113e8e3ea827115ad3dce02e90a113d93d7e46181589e1305fc06b81589d87382c761405d80ba296a761cfc31cdd391655887031e952f9e00e8987016a2f9a6afc4fb0a5d33ce07e8b0298a72cf47524be788ee11e44bf809d05ce3fba5dac7031ca916063ed843915122b7c33f89870b0231fa5c6ccd917812b3e3ed83410b260fbc21c8f5f0cfe241449689d11d4a2a045678fcb195e007406c85d10bc6237c629820f0f4e246467a467f868210e45448adf131219fc67a456f920a2744540856f195d2bee21c8a8915be2bec67a4acf887211e47b981a103462b3c6fd4a4387da11dc23c909b013a28be0e6863493e71cdc5478adf1c8927c611e826b050d017602e8a4a914f3c2455848638d7a19d202ec05d1469188653688a680bb0e9c02e86210746218c4f88a170aca04cc511843914b2401c5238fd71f4627a4487891913e63a924f8c6210ab20e8c02e8a23087229647eb8a2680bb0e9c50b862121d210e44f88a2f148e17cc2ce8a3d148607745da8d79111224b44978a8915be232c5358dfb171a20ac08c811b0fc61f9417a90871502083c073886d10e2226c461894f02b2177c02e817e948727ec07d8e7919e6312486584ad1416103c5288a2b046a43c2517c9f121d210e43108b9113f635e44978a6b213127ce67a8dfb13e62a024f8c62107da0fac4f88cf3141527c61ea89ef13e2286e3f98d0693e702d48584635913621dc7618d368c4b08b443646218746188431a8a1b145e290c31283ef074e2852312c7db08723eac404861f0c4a357c63f463597ce18841d18a35161604cc1b285971446296421c85d90c6a42dc85d89f3219f102c50550b783ba43325f3c621074628d4511843917ce07748668b0a97cf288c21c81330b2e29644fd8a470bb242ec5058b0b07de27cc65790b717ce277285dc43907e632bc7d5c9d113ba2b7c49b8fab18fd2f9e07c8da7126e2f9a684c3410b2527ce4f98a590fb617644048a2b1a12274285bd0bb20e133e635986f90a4a33e27f6c955002a29b2310c6211481337e0b18fec8c4328d41d386208c6b433c4fd4621942e18d48748439219e27ec2be862114160fac66f856f0c4a3eb2310c5a3147a27ec1a08439074604cc87684ab14a228ac1eb8d09120a24b47528a81182211dc23c8e0b0462036443681e50c42226c17390d09a130f5c3f3834108722a2448d8adf1bf60ecc6b68829017616e46844cdf88720fac66f8905125a2a0470580d921d5337e1f585a3087204cc5448adf1bf642dc52882351d4a24345398a9d126211dc23c8e0b19be0c4c186862101b215444148571093a38ea85bca8919ea09746fd810d15be0fac51e8051087204cc32b86c9202242dc12f8ea5150208ac11980cf01b20a1c436814d115e07a408e83270bea295c645c73710552af61a08abd1915337e23b8e0b06260c3466f811c982303ac70144ab8842014416a90b9001e092c03b8c111fda058c07c84ab006943c65e889df1a7943b612690eca19f077486750ed8e46108487650ef84960a1a876ce4b10421b1c43250eb87d624144968a811d4a11dc075822d06260c3454350b787d610e44828a73151224c46fd8cf51c1611dc12e826106160c4c43b82871162094c120811d0166003a69cc40f216d347639b8d38965b08d437c8315165a3472874c3a314453db618f8f6ca1cf07741f88478a1cb1a8c3e984cca1c70d843de4e159c2a20a2870c2d508161eec3d9855b0aba003c1e58ef1054a13e2869c3cb21a60f4284fd09f2036156c7cf4c8b8872322a86fc65106be2b6a86ec1dd07ea11e2865c575103a207c2ad90caa1b72a2456f838d1c2a31fa7ebc1dd0bc242fa506cae909963f5a500ca0d07ba280286cc4b10cf1331e48989e3130e25fc413810d04ba1cc466350d78a9a154408e50d586822a244c48cf504c238ea869c1bf02dd43463f38f91159e20a2548c361152142e63f9840f01de0d840af8e0107a20a7485c81949c73130c71c4b7384862dca867ca41142e43361f680e91f5b3eb423c50cb9dca2192863c7af218d4326123825b001d431656f8a892189431e19f87bb19260e32862c4cb17b23f5e0868fd6a18709541be4fd78fa60e441c6825d0f3e2efc41385ed0e623f5a7f6c0f91fd942ee07790baa17f0fd485f50c181d22a027e9c1d31fa542fe54c8caea17b00b425e50bb86c2048458d50b9837211aa85bc1630329027e04f88d6a16b0d4c56d4b1b8ac22c6a859c0771b75) (ReplayFast.packedGroup 6 0x734188831907da03a467290d10c3a1d8c89f83b91446282c1a08dfd150235ec44d88a3120a242c48788b111ce26045448adf1506435c67a8d570ed620ac41387e50afe17ea6abcadf034a29541328b6b041e08645288d570fca1e9a2fcc5f9035e0e341c8879f0696209c6968735200116fe2a785be9b3b127437b8ed8834b2a2439b81a51a5933f68a38a2b0fce0d0c6338bd110520ec41d980eb042233f25b5c6bd16d5336623c8a2b11ae2f9c3f38343105233646d74cfd835633f25f3c47908ee02746ce436786ce2f9a663c7c5198d3f161868fc4a17f0fe485f4a2f87da28ba7a2c04d1e8940563eb90149da30fe476846d78dda1b5a62ac6c318a941e63f69078a27714444104cc78fa6331a7e2c3f31f893a667fc8e989c731f0471c4abd809a2af215dc6af057543163e290c4a1db102c89d467f809a19fa416c40f10592b763e08adc95f7013457d427586b209d2444c04d111127ce3e089f29c8b0fe47224093812643b22c0c7c30b0132b62058caca1171f5484550538fa2414a5cbc7d5172d3e5e1f68f969eab0b547aa46d78fd21b5a598c6ad1661275602689d4a29f102c640514d90b62df284cc4211a05337e2058cde99a71f3c6694ff98f963fe27e0c3db1f813d3e0268f4e9c3b013470e4fc388423f0a7bcc40f1ef141fe206909890c719244314bb386b22eca790c04f20fd1f1e3e38f2096e710145b949038fda240a841c7f3210531be1fa8c6e954b1ae455250598fa24162825c6bd209525ce3268972930f01344c3497f809a25fa798c7d71e6103563e780d48f2f1f3c3cb431d8fa20c723ccc7cd0f3142f628b90bc96d719245b54fa394ba0c54496892f15be29ac1b8836b046a1e7c5708a511a5a3e8a8a5c6030c5d45263ea8a54a28f03648a2c34706d5450e00d8068a28304a4047513f887244ce87489eca1633b9c40f4d378632339e0ed847c8b07243c4688d3706d605ec00c89bc8773000452c42959bbe0e320d2c82b13e61e7c3f2838d0b0617ea000ca5707720fbc89980e5000242c4511400180020ee4899829514aa09c40d28fcb0dea44fa0d2c29507de1f6c4e889dd15be24dc63f882708f2069439d8ce6a26700041dc83ef0fb6434430e8ce514460d042c9880b1f9632bc7d0913322822952899d0d10c3a2b3c2b5912a9f4729543988fa2800310f421d843907720fbc868861d144644cc4f6800114aa09c46738fcb1f42450635e8649211d339e4ee8937121e347c6008ce7047244fe2d3859b2021339e1a28ce6a26710e48744e7d83be0c6423d43b9a26e44cc85b8c09142e44fc51583dd0736288c1a488e9039e077c73e8a8912360ee47c88217178139f649689d11cf90ee61a487db1512246c56f8bbb07662f0463f88271ad6043c1dc513fa26630245058a17226e42dc89ec24921ea31aa89dc2d50796380414e800f03da369a89cc9d113ba2b7c49b88270ed611da604c3f3062a30248875137942e44d61d389eca26710e450b91318736288a7ecc3f51fb144be0cd912d80ee003a7ecca17141628ac87a8fd8a25710e43ed83ef1a5a277c5405127920a2a0287ec71d1e853dee1f78f7a9cd31c0c73481cf1ca90a561f787db052a34b44ef8d82a1632a04539893113ae39f214ac0e507de1f6c39b8d2d13d2278c49b89d31f1e11dc14a84789727198c3b98771093a0c645c94e39951227cc71c838ca00324e447282649ffb073c87e4f118682347a673c9bd1cd636547fe4a2f926e243c23b847906320c4451749918e6e1bd43ed8bcb13223c444e8831906222a3c56f8ce7104e083c21c900084c7239c1314f6583be299a020c041016139a608b84390fb63ec47878e830626274443b8a8911ce29941c8834b04c9374e3738bca9b3b069446b4d95839e3652662c3b116af085c132480b8fb627444ee8adf126e209c63f847708f21cec0d2831911ad0a566ce85d10622073c14a40018fb610ec21e8001063234fc451898109d63a2c7e589d115be166c2fd8d5a852b3a2c18c889b162a0c5447f893913a2277432088d5121e0a541a28d1e89d703942e891271989000621e843b01ca1cdc3ed800109d6178c37d8f8f1016166c4f1852316ae356a000c43d087642c40728dd303be11f4497893113a635fc7c788bb1cca000400a85d110ea166c7b281409ba710f421d90b10e6e1f6c69f88a312ba449c73486eb1cca374c4ec86b112ae44a62968776a24f03942e8880913ba275c48788851a3e2ebc00f89bc9cfb1f6c6ce843917ca426c23c88091cca0c640e78e7c9aff274c7328d7ea16f075c85b4ff787e63fda892ca95158140068008262a247380411f5121812e299a88fc7d5172e41a2885c2510ccd0aee24b863b123a263415d83b09db33b642b8466790b6442a15dcc330576199a88ecf0f0e06275c4c78c329c530c54714511b94aa134c35586af0d62294452b885b0e2a446460a8c87097613d429b8e30a233216c3638715182a19ba88bc2550486003a88ac85b0fce28ac2048b7ca22716645234b0d8d962c32888c80713ae263c6198a50a21f0fcc7894ac187ea2b02886c5e31271442e38a8c1515c944262e88808a20f030c1e94f118e6e3c42882c5991479440e01280311be516ee2dd855102b14406727847921fe244c09cc139177543fe3ed891d13a62f0415c8806943f0e6c50f50d1a1a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8e53a8a5c8fab1fec1e9476b86820fbc48289d11d4a396c7e5822b20811a6645a885b1dca312440c46918f8226422f2c5071b85161e44f8087116623ac86b82650432237223dc3491512246c56f8f911782209c17a86d5198a1d0447689b2873b453c88b40578e02198a012c025009a11ec02b839d145635bc6b287e707ae42841a1890503ae073c48d8adf17820ecc6b58827105216e47fe8735118100960128a1688f7015c2198a2a86f31f54138839880af009467e847b00ae00943b5839d0266208c2b2846f21a2285c4fd80e506f2282c52e83eb125e3e8c53585239502288a1bcc40f0fe60b541bc8583001e01dc291832d063e023c0f68fae8b070d840af8e0107a20bfc15281ed08d6065c8a781c700f6158c27c4523881e092c03b907f05ae0b8414e872703da3de427c4379881e1fcc4b6837903f601c419681970336057c1e2810b005e33b223dc02519fa10e421580570ed61fcc012839d21a2285c4fd8a2301ca103c1ac83cb21620a24528847b06f2282c1f582350df223e41b84379881e0d647b587f31c0225b416a90ed197e0cb41bc447b881e0d647b587f31c020c2c18a8a0b05aa43b465f8379801e34047e74057873a037c01288230aca11bc50b804d1ee60fb402b892d125e2b7c535836b15021e7c51183791a5a29542d3911f14790de60128a17073a037c1f68057125e29ac1b583450f461e7c19f91471802232c49b81d70ed61fcc1d6842b0272282c20683cb079a0a240a7817b02fa00642f285d314da35c44aa8a510e6a1ba44694139887a0fb48a380df03ae3dfc4618d3f00b605ec0c185d302b1015e0128a1707da0e740eb8479004a33f41ce81d7004a285c1f6847d063234fc1ce80df004a285c1f681d70ed61fcc21c8a2306b210ac18a8a0b081a0f340a78583133a250c868840d0fe6169c2cd8a3d098e291c5cb852314a900963b5839d02661d8c411839b14461f14868915900ae1f4c01289fb083e04e418a8a0b1a061a4440887130e4e13e430186988273208c3b1839d02661dac1cd8a230f8a43448ac8057004a0de451584390b0e27a449b8919027211ea348c249083e207c58786910fde1fc46908d9b1aed161e4118763073a04cc3b5839b14461f14868915900ae00944fd841f06f228ac3f387d30cf610e46b5882710521cc42f685871416340c34888110e261c9c27c86998abe345c2e446918492107c40f8b0f0fde1fc469087e51e4d161e51584390ec60acc1ec8a5f11d224b46ca8a891236239c662437993f6107c1a987f30276207c1598bc306f207ec5b78ad5030a2c6a1bcc41f0b0e08fc1bc8c808b0f107c3f9881f0d220d4c3e9837d1a42194413590b50d5236f42c3872b0a2218ba012c0570cf645642be839b14461f14868861d08720e740128a2b06921f9c61a83db125a2a2448d8adf1ad20ecc6b5882902aa43c46624025873a075c02b91590736288c3e290d108721dac099802508f624b45448adf0b4e28f436190c5141a17b43db8d8b10551a463e986490d7a094485a8c710ce1009618583151416092483f8c6b156610243f987d3103e1c9c27c89cb0c06157c2e4800f216a2b5401285950d321a441434057a2b215f41cd8a230f8a434421c839d0ed61d8c52a805713f6169c3f18a2b1ac227a44f389371232254c73e8a5f177635a47c8824906ae097c1308c4d114600444a3800f098e245c6258a508fc727ec20f873708721fcc09d881f062a45444a089e913ce24dc4ab847b0ee61ddc0e586ad0a3a1f8c52849418e6e10e4696882b0f3e17b48118ee714a21ab47148e391369245e124841f1a9a1c8c7c48e4b0fcb0a0c6bb47e3a2963b9a09dd13d1415015e1cd8a55144610e41ce8057145635845668c3480af0e7406f81d70736295439b91590afa288c3e284390ed61fcc20485a700ae27a44f189e7126e221c48c898d12a639f423d8e4106160c5450582490276044c4518947098e148e6258d7114a104ee51e838d02820e443d1834b069a00dc12e828716321aac5288685098e250443680171e8d015e1ce85a703ae1cdc8ac857d0736288c3e290d10c3a10e43b58d2d10561e7c3cd87e30fca245c1c6838b0226043c09d825f04c217ec4bc897712f621c449c889f00ae148c18c8e7d113224d248bc4090fe618744898917151226344ab892d08f60c54505881f1ae21b9c52886ad17254566834839c9bcf1f145448adf1bce2992858c7f320033dac858476b8ec60ee40268a170ec60ee43e29130873b27b43b587c5009a0e7450b4cfd809a285a1cec39d14451dae89f876b20024564496892f12362b7c5358a2b13da0e9c50b83d719f94566800876b19ca434430e913f22a5455e56f8a8908ee11e418c9155a25e235a8a9ca23145644dc1eb900508ee426c04e8cd8a0031dac6728763227e0ee4868882320014546373881ea00311bc51189ed13f607dc89b9001141629744978a6b07d60d0420787f31d4a0dac11a80cf14a234e48585001881e4002897c1a1034642e63cf838ca00342e416a8879a0c644ba223c3490fce2eec6b58cc5088e23ac43c83b30176047276cca8912362b7c6bd88e71ac233161a487e7198a3e423b5c76b125e29ac6728a23226e37f607483ed1501355e56f8a890356069c5df838c89db13b437f806505320b123b5d13f226e0fb452e847708f2) (ReplayFast.packedGroup 6 0x282c0ed8667203627ec1f688c3145610cc1d18a23145e27a46b08d6b11b22a2448d8bbb088e23b666281191ae92366482892d1485230e3f990028ccf1c9c389908909f1076e89a8a1714a21d8c4f6804d104611bc02e861d14b206967d08fcb21d22774487893707de013421c8a43101505264f69135142e0134411846f00ba02140ed866711b2069452b885b0d32052458241a5a26a285c6728a2308720134411846f13da017430e88c3226a285c6728a230872199c52887e3141627b40428ac311b21a7400781a515661ab452a47e387d61f8a333d135142e33945118341087227b4042804d104611bc02e81db1586406424b800f0482199c52b88ed14162dac39188ef14aa406c5158d6113f61f9c4f48937121e248423c8e2106e123be3f98d5091db076c89a8a17009a208c23789ed00ba02145618497001e09043338a572032339451183151f29236651e9135142e33945118341087227b4042804d104611bc02e81db1586294446c8a570d3223e48a6856f01f603f475287b30fe6205400789050ae628ac211823d123642f41978bc105120b6a46cd135142e33945118439009a208c23789ed00ba187435981a5118728ac1eb8bd11f1624145398adf126235ac76c9152834b02140ed89ed226a285c0d283eb118506960ed87f3226a285c6728a2308720134411846f13da017430e8ea5120a242c5398a8915be2a0c498897f17ca426c52e847922ae0c6450581cd1af6228c20688e71302207c0d286e704ca086433246478b0e1fcc32348c387da282c84f89fa8d3b03f482d46479586125c0078699229a161c07d84230fde1fc4461458790b6362224bc4b9092d15be42d8ded1032156c77241dba26a285c52c83ef009a208c23789ed00ba187489f81db0746288c7528a6b0981076e89f8a590fb644d450b83ef009a339451183411d4a2ccc4828a730baa17a45448adf1262275c4bf8dfb18fe209c23c8fcb05ea06bc36781db15dd125e07e857a83cf2cfc2674085892e29640428a41004a295c89a8a17009a208c23789ed00ba216c38a81e70d8a14f43c8878705f62afc58241e7892e29640428a41004a295c89a8a17009a208c23789ed00ba216c38a8c150d8e446464384bb09ea14dc3c381e71c61125e0428657148244d450b804d104611bc4f6805d0c3a0fbc3ed8497227e0e8c51183410b26130453589d31502451c7e588090ad603ac46d8acf042a191a260c3ef009a24bc48989e317ca11e44bf809d05ce4552023c6c5008e12c46f94497a26a285c520804d104611bc4f6805d0c3a44cc3ed83ef009a10e41a08ea50b2624145398a8915be24c44bf8829104e0bd45f340859482009452b9135142e0134411846f13da01740428a550d82130442d84970a7a079c3c7832703de2c1224bd135142e0134411846f13da0174520802514ae130442d808514aa1b045288497046a282c38e8b6314d2150c29b87490ea2023c27c8abf0c0e18c224bc9ed226a285c026882308de0174520802514ae02141d18a230872130447c885b14aa1b04476890515122b7c4bf825d092e18e43cd856f0fa61a843988751105e2afc2f686308adf444c51e4497a26a285c4f6804d104611bc02e8a41004a295c26088f911da241454480850746288c6fd810d087225fc12e890b15062b7c1a08a51147a125c42d8a550d8219a4373856f148e1f4c75b858713121f6440c45878a961e744e485ed0c06182c41784f9064e1cc47c1456fa20a2902260ca41004a295c0428a550d82294489a8a17009a208c23789ed00ba29641d18a23098208ac11a8a0b065e161c373865b0ade28f4028853d161a1a741434587868210e43ed83ef009a3f2c7df8e5513a2275c04e8a8915be25fc6fd912f05ce161a2b7ca41010a29644f69135142e0e8c51187db07de29542cc8a470fa62af42b744c18fb60fbc012804d08720d047528b33120a29cc2e885e315122b7c49889d712fe209c5f28edb05ce25320f3c85b0ea22afc31b408594a229040128a57226a285c026882308de27b402e867b0c7623bc52c885b19ca288c47c808500a21b2c29e8df316c6124450582351d4a24144858a89150637ec334810d0dce1e1c71884f50e9a130455f9103029902164119135142e27b40268a41004a295c33d863b08de017447c8a3d099e446c24b859918a6291c89a8a17046a282c1188239009a208c23789ed00ba29040128a5711f210e430e8917120a24b4540914708ee11e40748871013a23644808ebd010a079a48bc71d087244d450b804d104611bc4f6805d10b62a2456f8dfb021a16342f688290fce3d0c51548f990b60f5c1f583ed1456282c4fd871d1fc123be5288a41004a295c89a8a17009a208c23789ed00ba0fbc3ed8ce5144610e447780510d962c346f984c3092223e457d890513a23a9432f8fca91f318ec0268c53045608d4505832f050e09746f8897e91df44d450b804d104611bc4f6805d0c3a2b3c2a68a470aa2153c2a5834108721f6c1f78a510c7628f486d86af092e444488e890518a61bbc608903491db216c5e883711456033c07489fb03ee3f8469c8ee491d31cdc7fb87db07de10cc1a18d6113e62b744f489d112423f2c7328caf07660ec437d85b5042e0bb447748d38ab62fbc2bd80fd001e230e4b984f891831ecc3fd87fd17de15ca3f2c0cf1169)) (q (ReplayFast.packedGroup 6 0x27ec2058afb1d5e0ee47788a40804f00440238acd141610ec21e83ef03ae03742d38a41004e08c433f892f117211f40a0803d11d2299c53986f52041009e023814b1f2e295c18586c1004d05260238a5914a20e6c50b8acd141610ac36887d70afa187451e867b099e2af45208f410b220434093814913f60b548368afa82930fbc0268991159a10ec21e81d701ba202c06e81d707de052456446d1a152011a22dc2d508160cbc56e8afb08b61164047854300e2269c368819695f7102c1ac8cc11ed613e256ec2d5081601ec757819704961b42348c3ef0d22192a042c23501092b3e00780f51e452b3621d843d07de3c3c11a89dd11b224dc487847d157f39b46ca4abd8b4e011a52fca0b13f643d452f4a8d880e2ada53aca0b0396075c4fd90f5073a3b7252fc40b1ed613e4635807b1e46445a4a6c8c11299290e21c83ef1d3127ce38b866e835717940d549538ffa2fba2f2c1d701ba350a0d5c34308660fbc02687db125a24bc48d8adf14d6274c1d98c7f15363f2c5a781ab0b72034c2f2494d8ab22fa44e3907c92831f146b34917887229d4551490181ba2752476c1d701ba0fb47d6451b8a76146a2c0c42b0866160451548e987de10f421d8e6a91b33c3c18989dd10ee243c736480b8cfe24bc45c847d02821ffe01e8a668cff08c411c823507de19fa3c1c71f0f211a461188239046a0fbc0eb80dd08f224bc33fca6b13a60dac7e58edb1cea0d1c46f4667863214a45a4414b87de1bd43598fcb1f5241920a4c6af07de18ec0428691087610f43ed803b007a299c69f8f971cda052c0a48c0682f30fbc02681788b0343842c0464b83ae03745b484788c8f2b7c54487e71c2a2eea2d9d0bd0af5160616a847a898340a4785447b8aea40a407a800e834715642ba8e3d205203d400784bd1bc20b543ff41798be63a520bac7db009a24145358adf1b66331a0a4c7010291052e0268e6d137a38620a4c7a520ca2ccc37785b312a102761f98bb4810b1c0c7694047904611bc89a8a1713da013402e8085029205d452b80470c8e294404e82350a7a282c3658ec4813b1a640d280fd10b608ac50b8a510ade08d43d987ef0fe2282c2b984f9065e3104333829b157d011e0ba8a57029208ac4f69135142e0134411846f00ba02140a5809d095a1b140238b030ce902760a58a590fb644d450b83ef02ea295c0a4822b009a27b4528823514160144365832f050e0e8c12e8a23087233d44448913151224544e9892d13ca3f2c4048edb17ca31fc41381a30e0202742d882eb15dd052e52c817514ae052411589ed226a285c026882308de017404281790d8e111c24b864d0cea19c45f786e70ab63f2c2ba89d1151211ec0a587830f0a0c9c0f7863688f744d450b825d04d233d451144478c963dba0bcca590fb644d450b83ef02ea05244f6804d104611bc02e80850aca18745288447145610cc6728a2302f22a2456f847b177631fc2c0810d0bda291c7a089c882f30d0c219823104721f6c1f7804d120a24b44e88a9b08f23f2c404865b02f21304455851f8172236a223d135142e05245288235141627b489f83a3088e29544f68085156606940ba8a570d8244d45118a590fb6285c5c185750f5a15642668d22888f44d44f68a17009a208c237805d029208ac5288235141605d452b832f0746288c89f8a590c3a18ec223854b0a3e002c15086670cfd1a0612e8a8912fd19fe2b980848ccf42f425e851505b5147e89a8a17009a208c23789ed00ba187452c913f010a29441d18a230c76111c2a584ab834a15d2223c3410fb60fbc026867f1382236c482892d09822a040bc8478834b03c484b4175829208ac4f69135142e0134411846f00ba02140ba81a515861a74007805103b6294411a8ce51416288c21c844714560f5c2558a550d8627c45a2830b157e2f94496892f151229ac5dd8b13150112ae89a8a17104627b40428175034a0524026846f00ba08ac0ed8a5119ca08d45058a230872111c51583d70c3a358469789e906320c4449b8a2f19b1111e237869d1586003c55984ab118629544fd86e71f3e18ec3568a2f0ab6264c7a641a582ea1d8c0a4822b13da44d450b804d104611bc02e80850c3a29640ed81a514a1076e25686c9168e33cc6ee417593da44d450b808503b6199c80c851f1456339421987e70686288c2238b6b0e46295480d8d6113f627a449b890f124211e41d981751501111e89a8085142e076c333901913da013424b851f19ca288c5158433041a1d8c0a48a0b14be08cc18a892d1a5e2a2448d8adf088e2eec6b588ec8a3f076c4f68085226a285c4118667092e193480c8a3d0ec6052411588ef06be282c18a913f0746288c546825d1b7a08a4153875f0a3e295435e90e51e4d147e5f2892d151237ec499895715be013439b86b113e634b441587790d021e740d7851f0a524352333c667145610cc89a8a1714b20fbc04281db13da0134411846f00ba187424b864d19ca288c46c8a550d7a1dac8478adf1f9639546b58ed91015236689a8a1714b2199c0428ce5144628ac51e856522561ac406788e90aea13147a0466783b644fc52c87db226a285c0a4822b13da021424b864d06be33945118c0914162acc1508a55045234b412e89e9123225fa24bc4971586003a0edc14913da44d450b804d010a294411a82390462) (ReplayFast.packedGroup 6 0x13415c8a5086e7011c51e839706e6011c013840f13f6075c2068a0b0fe61b4444c855907aa02ac0998b8f0b0e40a408380c114ae0d844e48315029617b423e87d70fa624b45118a5515be10e464543738156285c0238027081e27ec2068a0b0fe6226451e8a5100d6295c2b78396815728f402380ab072d0a4641688648157009c368857d008e04cc055914d14ae00945208f41098215cc1488d4d17e219345f790150c0624ac16fcad513910a4602380ab004e453452b802514821b442be8f411d0227ec2b984c110463ba485e84f50a2a207c3d887a90fe628ac2198c35125a2b7c6998a550522282c12182df05c2088c6cd82830d410a46368857d004e02ac8a68a57004a3d045208e8113f615cc7748515103e1fcc5158433008e30d44998957125e2634496891b07b613ec51e8a510d661244260820d052102ae013841f13f610245158efd0da215f402380ab186a24b44a48a411e822e3c2608bf106e6193480a87bd14461efc32349498156009c3b4c0250ed102ae013841f13f610245158efd0da2011c099846f14a230d44968adf1132156477484c10ae613ec28784910a2a252452b885b1bd62d8431680ab0bda410c3c64949841a009c20f89fb081228ac77e8047186a24cc4ab892f131a24b448d841d14160f543688a3d0d660a4637c83150ef619ac294823707360a443238a229133429c02344c9886613223b5cbf11ae11da68858a568ecf34b452a476587d608d484346dd88661b7215cc76506860f5c3f38433008e28f401385e513f6108450582351f162f440e781df120a242c539891b15be2a0c49883b1104e11dc147828b0572021c7838d1a8ecb10cc02380270bca27ec2108a0b0dbb08d458b8a5c8d9f3cd47aa45f98206278c0ca815f047d141e36e83d089af2b7c6c689c889933a4c69e426986c2003a035c315046a3e5a013c047147a2964013880b04d2288c21c86d10afa01ac50b85a714823d041a087c50aea436c067912680d709a4511843914b21f6c3e280271016011c368876b14160004520857d1e8229d44968adf104e31fc4988949117624bc4e98a89126a195c51e8bcb195e1b3c28385b10e0e21ac4a789390e7617e469687691cc21d943b3889312863ff452a803d113213243e989a309ae006c035400194b2011c85b800113f61b1c6e38aa7083634843dc8c3a8ed71b442be8269144610e452c8027147a2af45208f41159e285c6048a570d8e0d043e2843921b61daa567c269144610e452c87c5004e202c02386d1147a15f455e8a411e8229d44968adf18fe17b449789d304a204cc6048bcb14ae1b9c3638671186e19e479e84470f62133c5f7903d0b2929d6023847903ae29d255bc7db152e11e423b81cf03be0c3444f88a312f6079c2fd8b76951b1c5c33c4a759d0227ea521c1031dba106c6d38dba93c70d4c546426994b2009c4058a3d008e2adc368857d0736285c4f18a0b049a169c5208f41159e27ec5218a2b068611ec2ba826906b61934067822906d60a2457a89049487011c51e8a75004d278e52c839b142e011c01386d10fae15f455b8a3d1812295c3638abd14823d0456789fb1e3237844f18a431455278e0238c0914ae1b1c026857d101606ac1a18d73154611e423b81df061a43fc44f89e308f625ec63f82410bf6111c2d7907c959f29641cd8a17008e009c36887d7156e17947eb8a2b14960d640a5480b87ba202a564cd2d0e7e299a55bc027147a011c2198a2b14eb0d6436887d7157a2904521c14b072d27962e681e690170fbc40548e9846608b447449a3808e075c2ac802714b228f45e586e71c7a13042ba84911752033c3558141021a2b9c4e484c3099e17b426b8db510561d9c52b4991979632bc74f850712a125360f3880e90170fcc7ec41e78e0a1bcc4aa414b8ab238f40f3894c826b1f1421c81e30fb60fbc1a08479122e395474a8e2b125a08e438086ef01a6268a013c047147a009c1cb408595f60b5403d8ef1159d009e5288a59147a011c30e8027145610cc09a8a410296285c4058a230f8a0d2446c8a65148e3d04323808491b30f7421987db12262a2448a891d13a624b44f283b31db62f2c6578d4918fe16e4819480b808e28f452c8a51004e28ac0a5839b142d052e1ee84330fb601340d58343029240146b9847703be0ee437a814b06223f2c11c82311d4627721dcca6705d60b945c68826826b2af451e40859d0224b46a489fa804f187452c8a510fb628f40238027144610e43e28085142e0fbc5218341148e169c7a090db120a24b47528a8108f211dc11c8231026a073c0ef8e831cd502160238a230c3a29645288353010a282c12484050346290453a813b06fa0fd408280f71caa003c3738b73065e3e820d1ca230872011c52c90b7027502161a987c50872011c3ed83f31e1e02746048fb113a2075c0e781df061a2b7c4fd8087113e31fc4138407136225ec0428e690e8213bc2fd40859e1e275c4c78703223a3c1c520822b156d009e5288a59147a011c411839b142e1b443eb80270d2227ec0428a55157a29040a481a3141505261f78f0f046a3ec44ee830d11b224dc6c84085808e1a444fd857d07de18ec357808514160b542d38a411e8211ea013ca510da20e6c50b804d06b2296451e804708562b34505814914aa09c41bc8ab3021a049c007824b004e))) (q (q (ReplayFast.packedGroup 6 0x5245058247144610e41a088ed06ce27ec15c8a2b0356236423c84771ae633d40ef900685730b542058f350af631242578583001d091e0238a5114b204e450b814914160fbc02680010fb6091c34889fb052228ac0d5834308f211dc6b981df07720fbc02381ab08ee11e40a483111ffa2c5415c4291810a0b5422c8f3503da3d52123c04714a2296409c8a170292282c1f78001085610cc21e843b145602144fd81d701ba091c23e8f970cfe24ba123c0470292282c1f789fb0522295c19780270d9614f406e81d714560d6402687db0266208c2378a670122025c12389dd13d23f2c373878b0e6220942f6862f040a06dc0da808d06f21d8415287d4848f243c468837106d6060c0bd8239068e17544de8f5e82932b340a4413994b2294401380010aca1f6c023813914160e6c5118439049239ec4fd81d707ea395423c86e71f4224b429e86cb065e2b7c3c587310347208c413882b0f7e1f043e18b4b0bda29547a08ca282eb13042ae8bdd222e31aa09cca59004e0fcc5aa89d115be0e6c51184390f8a02746048c7f0396295c2f6853d0c5d000652c81a31016009c520802514ae1b1432b87db008e04e41728a230f8a000450b80e506a23fe45408a47120a29cc56f89d702ea209c6578fcb14aa1cf42e885e30e0d000652c8a41034604e41728a230f8a091c0008a0a848f068c52c8a410272011c1728a23216e202c3ed824714560d2422d892d125e2a2448d89d317760ecc6578bcb0b6a178c62b445b85ca288c1238a2b0692011c09c880b2201091e09c804705ca288c85b89fb0f8a202c013802514ae1b143ed8353080e09441be8d211752091c37385af100e277449b859b156d0b9609c880b004a011c22d8a2b0736285c072835105c91cfe5d490c921b2003a22dc139008e42dc4fd880b004a295c013839b142e0d44505824d0e32309455a4351808e03941a8892f14d6274c7c78f7f1d3e17442f1894e86a3011c3ed859b009a11e423b8ab7039e077c18684eb10ed04e6405802514ae10cc21c8a2b14460e6c50b813913f6116c505824d065e1c641a8840b1839116e02380e508b6077c189847d120e24bc1198f8f0bc642fa22dc047087610f43ed8d3f114613ac7bf81e71c1d04e602380e5087610f421980250fb6075c56085e713ba24dc48788d108fa060c09c9120848f1b143268247192e111c27c41a39482068c234804683472944520802514ae29643ed8027008e068c50b83ef01ca3dec3658741148e116c511843913aa2a04089890514e605d456f893114aa1cfc5f28f6508f1116e3a08a47008e03947bd83ef004a295c013853d0fb62e5c52a8917216e27ec4f7847908ee116c0e781df14562b244ef8c6693df011c07283ef009a009449790bb1cad116e50583ef08f2072c22d4917808e009452b80e51ef6282c19780270d961f6c411842b086610f421d8a2b122e27ec1a8840b198201ec38f82dd0f160a743b0491781ca0fbc0eb8ac10bce277449b890f11a211f448b86348e83166c02342e59aca06ac6338343039e077c23b890514ce246c1728bc086a310ac2198afb1455068e520802514ae009c29e8a5114b2011c4f7857d14360e6c51190b713f61d0450581a30492106c5158eaf06a229543e984cb1d722fa427c435186920f740128a5714160cbc01386cb008e42dc3e287db0c7629d4496892f16ce2a2448d89d306a217442f18d691dfd29d61a483dd008e1f6c5f284791ae6077c5648a6713d20b9449083b08e831f1402380250fb60fcc04e8b551f620c340e781df1ffa27444ee89d711462b7c49b88851366209c55b84ef0ba2153c3a0863b13820d2c6ef8e7f09422eba50dc439226127be83480468bcb10ec21e81e30bc90d9e1a084390fb61bd41f789111caa27444ee9139039e2a2449b890f20ca0d9c54049cb81ba2a024d1ce9d163a0b0a4a4c4a709f1245e04b818291331edc32884c0905b103c083800d06c2030c06087bd0b1e195427b86e30c32071c1e9476b8e6e38a2368c15902f5179606e85e11dde3e3c4ee892f121e234423e8635012e2ca22b7c53d1e422d821cbcb4706e71edc53042b986861f6c02686f51222274489c891b15be41945e088270462363a148c7db12222774487893703ae1a4423e8e41087a0c6431a40ab880e10144f74027808e28f41cb802711320ae41b98a0b0ed6226415c86d1171e033c2ac85730156285c1488a2b06860f5c3f38433008e42f42f2836b1a8627ec48281cb172a065a1b9c02711320ae48a68a570da202ac50b829114560f5c2198559009a297436e8315125a2944697864717e215bc52a4291904611bc0238133004e1b4405582b911320dcc1488a1b14150a460238133004e1b4405582b911320dcc3f9882308de3bd40558a1707d60acc0238133004e1b4415c889906e6292c0f1882308de294411a89171446135c21587650c9617b44fd82912059135e2ac83590fae2b6c3f983cb044e1b8c6ff8e4907310dce3f98559171e207c2b990290a2a3ba477386031396408c08342b9808e28f41cb837314561f9c21986d11132156401380470156285c0268133171e40a415c8a0b084227ec0838d490182135c49642b9804e0ae444c86d117e2161c52b8373145610cc2ac83d50156285c026831514ba34bc4968a550c8e15be8458a22857302ac50b83731456) (ReplayFast.packedGroup 6 0x3174740855d047d05260008135004a009c60f914d14ae207c04e8a230872011c2b2814914161c4c39384f90ab63a0426089fb03ae11e44968a8915be09cc52382590c06295469686ad0f3e38e2139ca89022e379c5dd87371456093e5598a548293000409a8025004e453452b809d144610e40238565062a2f94496893315122b7c4ab824f14aa226412c857d022e379c0a483910e6227ec12e8bcd0f5a3a0212cc7c5148e3d04506424f8d5a1daa0a4c04703ae0274511831517ca24bc47b892d15be2a2421c811718a2379c53283910e6a1cec39b834b177e09942fb88e5162a13b449c4135813a288c0a48a1706820f5421c8047004a159409a8a4b0b3e417471541358292285c04e8a230872011c09a88ed13f50526012809d144600042048a2b06921f9c20f89fb07aa1f1421c80470aca35244968a8912362b7c5dd8f9114ca2f04414810d04ba291c7a082890bda2e3c26090c70b1e0dec7f1409d804e0004012809d025b12b4079c37314c2156c7738f2e813b00040128027104611bc07989fb025a027450584212132341c432881116fe129c03d8e04813b04b4525804703c6000401280f313f62944411846f0292027450b82351f1628ac3f98359205a207c4328ee50ab63ad47b585ed08561d9204ec0f313f604b45258001004a011c411846f013a28ac1ec84c90357303c523409d820640b404e8865031f22d477241499496011c0f18001083e103c50b8a2b046a3e2a096c001004a03cc4fd8a51004e307c1cd8a17009a04d440f812d141616041488fc30e2628ac27c87e707ae0d0c45a80cf18ce241448d8adf076620a40a785ed125504b60008027004a307c0798a5113f60e6c50b8135103e1b9c8a68a57008e04cc4118315046a3eec1f586dd14aa45245158bb30292072c0c7855d0ab61564096861b135a09d20c7d0df08f5052623e8907125e033c535898d0af60da424887a30cd104d601380250002103c2108a2b14161b7452b869910b6063c58240f394a20004400804703ae03cc1cd8a1701ba350c51581490ec604d4806813514a203cc1cd8a171496011c0eb80dd1a8628ac1f6802500020acc11a864b0856135c799413581e60e6c50b8a4b008e075c06e8d431456009400080270266208c2cf83590fe615945238f41026a1f5c2ba9029201620b20a4c0010fe6011c411846f14ae2194035909c8273307c68341358aca291c7a087d715b503ce0b98a5100020094013846f183e03cc52b869910b614f48a680cf10320f543738ee50e3a156c2b99029092237841bb8a170272108c1b8890b150619a431c863b22922b6a079c0270002009460f804703ae05cc52881330736285c06e806b1a86282c5158359081a230c5d08d030e261c9c27c855b116a05a48148107011e158c061853f0c560f4416882cb194d02763f98409103d009600080271482009452b809d01e6288c3e2814921a103ce0138a41004a295c04e86c500021c54411813513f60524868804d0f822d2c50b8a550e7e132c079824e82931c5442d8c15192e2dfc2c341359482011c2348a4102e6009c0128a57013a1b14000871508de216c29e914d182a1e4475882d3026a108c3f98586826b000404e876914810276520802514ae00040138047013a288c21c87c521a2216c29e813513f606ac50b813911f23fe47528a4714e624c431b862d0396180c23a8ee5029106ae20f914c826b288c023813308de0eac02381d7004a295c01387c521a214f4000885b087244548a683d5026a166c52381ab029211d44968adf105e1cc487941ab90b62fac7724179822e291a04eca41004a295c0008027008e208c237809d0736285c0268f7311f2216c29e8139180229cc49886370c5a072c23a81491dca180c83441358a7a216c09a41498616162209ac5ed0c5902760238027000229040128a57085610cc515839b142e013423788231ee6216c29e813906b204d404e89fa826b216c09a409d813a14f442d8a1706b21fcc099846f02e63e5c18586cb0f223b94385862d0ade18dc5b086030b86181c2688273011631a209cca1714a208d450586cb16c504d62078fe11ed63b9204ec85b21f9000602381390002009c04e8a4b0b3e3974523409d808e04e452581e30002159452c8a51013a285c02683ef026a05245118a0b04b205e423c8fd71d2a291c7a081ab13f617b477d8a2b0b1e0e540424259808e296404e8a170292282c00085650272292c09a8a2307de10ac21985e5145602144fd409d94b2011c09c8a4b03c600042b280270736288c21c809d1fae167c50589fb1e823e646dd8fd0827304e41dc8a168273009c000813906e612b452c880b008e0d9c1728a0b1daa0964122822b001e192c2ae847b13f50b961b38047004e000409c8373095a296440585650fb630241728a5713a227743628adf126e243c33a81a308f211dc11582eb157d0d9e013800102720dcc25683671416093476a43b98272009c123800086a314f41a8902486cf00040138139095a296440582e513ba24dc48786c906ce27ec2bd8a611e6a1edc59a4367808e075c06e847d06e20c4c47443519cba2984268855d21922fca172c001004e04e42568a591016443c5e58a570dce399c5304247895a1b2412886751bba19345ee41398c3a00042b28a59004e011c411846f14a204e450b804d07de)) (q (ReplayFast.packedGroup 6 0x22140be818303520adc15e806100ca228c44d888317fa24fc58f8ddf111616ec2b885a7094a00fc0a083850c7e313200fc2d3004a11f449789d304e63a7c15c801f0dfa3ecc40387d90b36000423e892f11ee0d4c215809307960a2416282c300320eb404c8955112e24a40408066813311f449788f706a610ac04983cb05120b1416180191266255c21a84371c8602643bb873114b60b065258a470f9e330a15cc5e30e0a2baa040c0830102112a09bcf9302132e64523401f8b3610ac0008133003e0dec2d280e385ca287c0848f931731007e2d28437086a000404982d3004a11f449789d31d3e09cc4b288f7126624c4496835308560d2c1e683cb029e0a2405f8237041a0ae45758809026e1c143ce8a7901c601642b8801f05810ae61a9842b01260d2c1e58237054e0f3445d83870122088e047821f82b627ea012c59b00490426049835306960f341e58ef905ca087c87c8223063a288a012c02505a60ba418983150616000415c85a501260d4c1d6842b0aca04cc1a58a1f079a0f2c5fe821f033a06b406780c321f2002c15382ab0212023c0b1818b030a13e429c80b1006e050445c896513a62024407879d0dce35542b842b981260ba41598353075a10ac2b281330bb20d2c52d83cd07962ff40ce821f0186287c15c8c890602002c047810903f633ac52b421f86a6024c1a583cb046e087c1be423786a6024c1a583b9224627ea012c2d305d20c4c18a8001086e0e5410e859b0b4a009210ec2731f8a0866382880e826f009445182731299024e20389fa80c721343e78a46804b276c1a9842b0696009445183cd079626044ae814f0bfe0d3c0f385a70a62024c09b849f00c6143209bc5a713a20d4c215834b004a0f340a780bf07960a2444d89d7131e277447e8a891bbe21b455c820d077208ac1638505046e04dc10c821d0cd2097412f901084331e5410c838e846f275c44289dd110e27440a08571070a3492049c8a3128e169c26389810bfe276c0a7834f03ce274405f8289136626844ee88fd110e276415989550d9a1f746ff843311521d1421c80e301261f244eb898f13a22a3c1c283810d12270435b8569046e19a221cc89b1c8621b4163820d04560ee21cac43705a60ba41898315000217442f18fc513a227744eb89d9110e23f42cd83878bb20d2c1a9842b004a0e1c1e6814f017d0e1e45189b31136178c2e885d905660d4c2158025079625540f382890d9a1f746ff83950b4e159c1c3843311521d143e488dd0702024e0a08093002a0b1a219c63d0c8240421c3c89b1bbe21b455c864502820e1c46e43b9a1f20df21cac0e30ad639fc6ef864511ba22a43e4874486f71fe4172c39b14490ae617282b9143d0b961cd8a20857321546f188450fa22872012c3ad080e00944ff89f9057227da169c42b02760b9449782d305d211f2172c0df06cd0b4e1d6813b0bce037c215800106ce24bc23e82d305ca2774468817d03060bae0d4809717f90b96000842b0276037c2d2859b06ce24bc23e82d3061622e42d38ac10fb21e743ee85e7101e1b9c13980df02e60eb421585650266282c172840517460bac0a7817d119a22142b88875129e2494447844b010206b40a08377802e00fa1b3c5e71196274c0be8ac1029e1f645d18a0a85a704ec2f380df0856000450582d313ba23440be814f17460d2e3fc8a5a85a704ec505830b0bce05cc215856502662b0440782d30fb21b9c172c4051746030c084823f1f990b4e09d8ac10fba1e743cd87d904e610dc2cd85a500020b4c18c827515dd0b4e2f3880f0856037c1a98a6705a6026c04b84051746060c17583cb05ca053c46488cd051202fc45d8885028215c41c2866109420d2a1a7c7df0ba216fa1a5c2731772228453c42eb84ea1c04172c35305a630ec5228a53149e29243fc8b9885a7283c5038a09140a1fe415cc855173109d62f18e7284e71f7c8844267869e0a345e0425984ce08a2121c7fb0a0d068e0cc819500f601c4771417594020fcc5cf41498a2e43ea019c0330ce104e61a18e19153504d602380f381d608cc1b8404790e226f41168bfe804f12a454640259452101c4fa4001804a009c0238a51095a03cc000409d87160e34130825f1899011e09a809d144610e40238001004a1594013882308de0524525859f1e8215d409c80cf141605d47dc8a1682eb00040128135004e011c04e8a2308720524525859f148e38f42538b7f103e208c23786e70272282c2b28491181e27ec873892d125e2a2456f898d04b2295431d866303461f9c0ba8f908347009c0128565013a288c02384390f8a0524525859f148e11bc4118001026a04e45058c0f13f6439c4968a8915be096452a863b125e263446583f11e8213041068e3d094e2dfc40f881d10ca3b942d786e70aea033c24881e30cd2198c11b81a3021e044c536887310e223140ac817d02f6177c15e89551dae1cf457041a38f8a0e341c8879f02eb19f40d14149826a02745118439008e00040128565004e208c2378c1f229a207c52b8149142e0d0447689fb02d2282c3898727057213e451588b50fce0f5c067836b13aa241408b8a8915be09643b34169846a1f8a0a4c001004a04d40138c1f103e0274411846f029209cc4fd83f107b6282c51587130e4e13e40ba81690016090c1508ccd08d6022c18f8b3a84e7) (q (ReplayFast.packedGroup 6 0x288c5238a4b1f260d243048855181a282c1ce845b12360ecc1d8814f051202044198837207213e43668229125e274c40386e721223e82114c289141611e423b909b06163ff458a8249052e0d5c16b820d225902060338a230692007c3f0809300022a5c7c9845b12360ec414483b3029e2a244fd8a4b10aa3034505839d148e18243e784dd109a40e427c86df0eaa29543e490c7071602043de825d04921584114800e88b7007c49689d108ee35cc26b439d8fc201ec26d88070dce3e8412b8c1d187a0c2c14484771a0a0ec2049ca5908d2019c1ce87b10f6a1fdc3fa84eb107a20fc511801f06921f842b289fb09f213b440386e70a02295c7d08c0d0126116c50545019b0e14dc59b878c89db277426d89370a263f5423c44eb873a288c26ec067003e0d243fa87f70f6a1ec43f0856513f6087427c8763181a282c040807b09b6201c3738fa108b7095c22d8c1d050633da26dc9d113ba246c49b83b3184e11e21cec39d021106fe6f1874b060e119c0f681bf1b0e40e427c439d93f6291c3e7860910860c1c0f6863080cf3d6c51584db08be16942d38a5913f6288c5238a4b147a2e7430481ed193e187422f801f00023e4c5ce81ed01220df418a86fd08ee24b44978a8911ee274c78d827304ea399440389550f3e225c1c6838b00ce044c822437d93f60d4c50590f5073a0df226dc35302660f341e58ad50b4a169c52382c1149628f418086e11732182442a8bd90eb9135e13a827311fd132650583151f2513060eb80df02f9007e00f8334895f1c9c5ae44a596be1c845b6401f8b36000400f8c310856127e2d28a471736292a13dc39904fe09ec3c8401f803e2962235ca4b229a295a22dc2571621116637083010eb9112e20f8f86887b21447c3443b909e3bdc27c84398e362d72219c06f05b50ee62ed817c87031fb43fc8a2c803f007c19ac00114b50c8e0e781df1c650bee28889a6803f007c23442bf8a760cd43c142638fa20dfc5158bfd063a0244703808e803f0c8c215801f0ff228ac21784311ade29cc131821987de0862131c7d90ff228ac1a185930b3608763fa87f714ae291c4fd82bf09f1007e2cd801e833b0d641bc401f885618741608731148e18241c0821d0b4e28f45cb8f3114aa007c27b87590dc20ee4131819d086228ac1ac83cb138a0bec0b743b986460fbc072821d08560ba42178a2b06b20f2c4e282fb13f6075c2f3847d069f3e3c49742fb8312056c4d6808e84c70c8c1f782631ade29cc10cc9d704e60862131c32307de187410e837f000228ac5fe844b138a077c18c8923124e053c23e894312c624d426385ff069e098a00fc6090702169c51e821d172e3cc41dc8a550e621d8c19187d106fe007c400842b08de04cc27c875d0b5e2fa4171808b011a0c1418082fb0986098c2188a2b06b20f2c4e28163040a10a431784db09ba2d14877800e84c70fbc0268001043229cc4cc8d1f1ade1e8c1a2844b0d1a098c491421987de24c44eb821887730e043b1821d085613cc27a85330eba0b8c045808d06020ee42188a2b06b20f2c4e2816f031218ba1dcc4fb09e60e0419180e5043a0dfc21989fb02de075c4e283b914560c6443f443389f60fbc072837f000218bc0e583b9063211f443f892f1456112c535896d12463dfc50543b987de0394000887717fa1f846b7887f09d629cc1cac9d711fd0e0621580010b360e021c3c7d110aa21143a989fb046e07b467543818c3a04da191c01f142d087610e842d14450876234801f06ee0c8c511801f086a10dc50b8f1114e624c44eb821c86f713e427d8aee86ef0fbc50b43238c3a28ac3fc842b0002166c09b42e590aa183441d82d386461e3215fc8550c120ade29b82b685733b8450542b7909218cc3a981ec84b707b454942559b9e294211bc855108e21143069050843b09cc10cce6504ea2bbc47f8da2803f007c515842d2261038e30e8f9314ae211c4228ef70c1a038a0c2c327194d03fe1858ca681c71d4c3a581ed011e13e40398c448157170c57b408386a6101c1e6815b07963dac0b98a4b046e0a9c15584f903da2aac047408181fe430a00fc5a5003e0fcc1fa83d506a610ac00080810ff2020c5268a0f13fe07b416a829d079206140af837d04aa003a040c42b0102007a04cc871012221da040c3f307ea0202049c0ff04b60df2012c5e30431007e00f81d7004a04ea041c0ab0ff21fec3fe8a0f13fe13e416a807b1eaa065c0618d9e81030d4c05583cb14160a941a98a5e804b007c23981e303be073c0eb8001010204cc215834b01c61bf41d68bfd05de020c1398e9f04ea24e4435895b1126019c47b89b70049019e16282c30032019a041c2ef05ee1bf44ee89d911fa255c16282c30eee00642808067112a256c012c5a70049020600f8473085610d42cd800103ae078c0ef81cf1b2a3ff4451889f12f617fc1a9809306960f341e58237029e0a24106808103ce09cc1a789da810302041398e9f221a203a040c9d113ba02fc47e8871058a0064161402581060bdc894401f803e179c06f82d3004a11f415c8aeb125e1c0c37988cb12ca274c0c18273158201843ce85710b4e252a012c2d30626007c2f380df075a000401282731582203c10e879d057e079c0d68183112223342d388bb110a05041bb8570804b0ba42f380df13a227744eb888711a2) (ReplayFast.packedGroup 6 0x17c0f18a0b144629641f98059142e01341a0840706260c34750823f071a11e4089892f14d61412203c3f303c63a744978a6b13a6313c5408e9f045a08cc069887114da39c43ef81e714f21774575423f886e10d41f9831308e22a7c282405987e6004452081e30c3a04cc11f8a2b085a1f8423c892f13a601645a98a5080b310b41a483f303c611e44968a8914ca291c3e787e112360ecc0a783b105160a3414780111e8224bc4e989331482101c52b86fd062a203c78d85dd0b9a35a41c68e5d1a2a253c577810f147a21c401e80590145101e12881030d8e111c78c85311b761ef43268649001e295458087c914fd08fe081846f080e0d4c4f1823f02be421458045898e0608d47834505989e08b4282405f9446292c52c8a0b00be28ac1a4842d0022127c6068a570b120e3453283910f92291c12e8cd314a916263f083f312262a2448e89d3125a2aa202fc0111482017c0e5846f026614e41d54583801e25c456c4581a09a2e041b98bb10eb21cb22b5c6c91f39141662782331cd50b962828a5c84b71f3c84041758ff2096c0ba82e5173914e620385f88a631ec43d987f70ce2144e4dd84f8846f12443344175908a3bdc11b874b067617045e3413f8d961b043638a3d14aa2944381823515622a14783405f80be28ac0ba8137802229045118a4b085a0d2424f84790a0e24b450b8a8902062994041cf410ae9017e3fc80111482282c5118a5914960fcc24f8083062a1bf423e892f126623dc53589d30a16203c50b85071d4a201c5408e65086a10dc11682330fbe04fc0698e6b14f213fc02f80a281070044525849f14821fe44118a571f26020c50b8507085604dc2d08a3d0a1b14f436589692099142e203835313c608ac11f82c302be2cba283c4790a0b2a2c4c3449f821a045c5238f41164d020e41187f9080e040c4f18083047e2e74053c15f014d0046008833488d308e475f443d8c263aaa136c7d104da118c1cc40c788ba1f44423884501561d74063819c86ef3f6c15f42b185620ddc42242b180ee3e04158437780ee0ac418082d6814f0664053819486cf0b5470083cb079a003c14e815b19923dd2008c367000200441ea843d08d10d9e52c801106ce0dda1c3c55f0c1e163a1b3c01114b20d3e1fa83f307ba04ec515401180220cd212dc8551086211c3a9825b173905660478b9d1e090426496892f1512274c1c6879f1221007e1a7847880230044084846901be007c0eb8479125e127c52b89d302b2214452c85e71b62203c7c78a2b0dfa285c22e836682b3127c52b838702b1127e42a846888cf15042c44109821211a213acc33147906fe3e8881d16ba38443858ee50abe183c2e48847077e2f14006835d0caa365a0b3c7cf103a2d7477287970abe183c3a985c9108e0efc5e2816708cd0426000801104ea042461885a70b36127c51e8a4708ca14fc304862c8213075c00f8a59037e1f643f08a2b0b36117408445018fa2023c232875b108913b63e88465046d13ae3558bc689831dfc316443b8fa2376422e90ae8607060c285880c84eb41a400080110876056461881d708de06e40008c31003e2074206840914160c0c18a8a3e82b3075c00f8a2314b2179c23c81bf125a24bc3cf87930fba1f7c3f08a891196274c1c684c104ea044c0878dc102b10e765cd86090f9e407c1838dab20d631d4275821308ce0e740e184cf1a221652275cc750f9e18246d58b9b09f2157c2e483bf1039137629b874f0d823e0c4248b370c6510ee52b85a70b3628f426b8a468577018404e41bfa24a11e2008c011070e11a44fd81bf0002004421e902d08420aec5158d6f14e624c400f8a0b062a11d40e58ce320d10aee00882bb14ae2d7421cc70b08721f4427c843b08ca18140fd8a92857706fc00889fb08d20d940008c31003e11bc81681b90575136e11a8c2e88b71f3c8168b5d08721c2c27c87970abe183c2e48753108e057423341b98f9e2e6c3048ce30372407c183846688970d041a18a1885770aec523438790a211a20dfca17037e11a210ccce1148d084e0dc8466837f00040088851089627ea09cc6e71031004652c801108d1019e3f081388023019c0df8387142e27ec52b859b01ca291c3048f31042624bc53589d3180235bc13a8a2b1afe004411990711415084e00f847908ee29740e78311141608646ca8a731cda451c68f8d6f042621c4515801120e10e1e80b8a1708b624bc5358d6f14561fe422e838689af2154667445b803e11e40e59069073b215464e41bf80ce06fa1abcead08cd0b964208a6e837f11a41728357037d0b9600f8a1714460c0c70e8a73022624c41724357803e215415d8ccf148d0c0e50b8f1114450b9650b8a2314ae3c4484d8a73043106fe834885513f618240df874f20d61e5c3d887f509f21b0464c81ed1b0d0aee50b8ff9144506fe267885502663a1a033c067073606fa114c7170d8a1e1a0dfc1bf14b1087654c8806837f27ec203841b1416166c00f8a2b0fc22a5c5258001144630347c98a57069227ec2378a470f9e182410e81bf0f661fdc3fa883d09f2361c2808abb03da1c5c51e830314a2334c52a84cf0f920aec2ca891314fd06fe30481be843b007c3f08a97149600047c9821d0211019e1cd8066812714dc38f82e481031b2c53740678b36296400f80670fc22a5c049800113f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3e686090f2e36ac26e84f882f3208c7c98a4b14ae11bc099867b02f228f426b823789a215ba0bcc67b0022292c2698178831b00445258a570d821b2c51e8179899e168407fca471e823b2a053c01708de04cc1d580111482282c4fd8a5901fe1bf4053412d84be21c207fca0b07e2075c5118011148203fc18a847d125e274c40785e11496127c02c842d14560d4c1238a3d0b42291c3e7814a81ff004452080a7814e038e2d482471479029e0088a4104a2295c363844701c6029c52540e38f624252053c01114820d4451e825b002229041a880e3014e2952071cc9120d61332053ca3d0022290433d84cf1bb6420202cc479125a24bc54489d31e3642e4403401780b2282c00b80a714a2038c37386f916ba213c52b40e3802229041cd8a17014e29440718a4b03c608d41f587ed0fa204b45158bd1121629cc54189312092295c42788191dca156c21e832702f210ac2318465031a03fc23a418d8fda213c40c8ee50ab629446f686cb17aa013c2a08a5509a218ec11b84e281ff1fb442788191dca240c3cb860f0e9e1dfc4958a55031a062478380ff147905e6772884f0fda21144238b5b0ea61dfc3be860f14aa1344047863b1e0e19a451e84911d4d04b620789031352295c14483151345038e11a83eb0fda1f440b9882310a220645c386e714562f444858a7311f62a0c4ab893101c6295c18a8f0105920b0c52a828f051604b40e581cf03be228c4d9874702f228f45c08de9209a13e4231879882f31acc335877509fa126c721412d88ea10ac4228ef70f321d6c27c81ed10f5038e4288438814f0044520850514ae029c52580e3145604b437385a9147a1b24583412d94960044520839b142e0fac824893312ae24bc53581e3062a21fc5e880cf045622d42bd8b831dce12b43388a3d0d56326a071c7ed081e0d6422e9000814f14143f687d110a220640ba812d1dce1c3c26686051dee3ce4711901e802f282c02c8a5907e60e6c50b80a714a21c0c11a80170fb21fe41728a2a802f01645058a590736285c0538a51046a1c0c1f9801114820dfc41180e303c605e4177890b14e62a0c49889d71d3a11e44038e9f101e0c4c1868bfd0f3e1e6c3ef85dd035a19a44a78491127a16a42bd84a3019e005c63642ef846a1c0c1f9801114822ac476883710f46275c067898f206d038e5058a590736285c11a870307e6038c51587e105cb2f245e840e394b20eb4505839b142e08d438183f306fe208c07182e5121629cc47d8931058611f41918e4e85cb08d438183f31da239b44ee893711fa11f472782c305de3652071c45d1496282c3e8882309920c544228a570ea610ec0f68dea814f01645058a590736285c1f980111482029c3d887b30fb21fe43fb87f514562fbc2bc80cf1e6a2a6c1208a73207619da053c059141629641cd8a170022290405380e314ae3ccc11fc6c71e3237843e885591cba422c3de89c7099e19340078f351e4a15ec3078bee8357253c3ef8e70808f26f4023417986861f841f98807180627444ee8313061a246c49b890f1b5e2a6c5e8889b01c2034c31240738d8e3c646f087d10ab2397484587bd138e133c326800f00e63c92071c3f30dfa0c548248c03125e1e7c3ef8a6b13a60dac070823e80e7183c82984f917de1c5c039851a814f282c52c839b142e0fcc41180a71f26132437e80e314561f841a1817881c7296437e80111482292c0ba839b142e0fcc3e8817310460eb40718e4f125e24cc47b8a6b13a6255c403880f1cca1e7c3ef836b17fe254407080d3045a13fc28488710eee0b1447882f10531038e1d686fd148e00445208a17009a0dfc0b980e3039e077c5fe82f705e615ac78c81ab06e62d1c12085828357291c51e84cd1e72295435884c5132a1dca071c6fd07e60044575847d020624bc17b88f714d6274c4038e650f3e1f7c1b58bff12a20384069822d0a1221c46be82c4814f292c5058a590736285c1f9846f014e28ac21287e10686038c52b86fd062a05e640389d113ba246c49b890f1b5e11f452e8a9b17a2077c21780e11969038e3e888230ec613b436380e303f629bc4208a9282eb1f442ac86091cba422c2678aca814f292c5058a590736285c02683f3002229043e8817308ba2e644228a470e62029c52b86fd062a040c0e5856b0b0228f42668f3914aa1ac426287731ba226e43cd89990d09040e575847d125e24cc4e98957100e39943bb87df09fe2542053c6c702e9016602c87ed002211bc0998a411416101c0bc83d507d60f6450b8a2b02060d4c29c90eb1716029c1044179880e292c51181ab142e0b9420f817914a1107e11a8ea485cb285c2038a4b14461fb4237890514e62a24498904914ae213c816845b1456318c5234179802229043f6841f0a0a295c172817900222904285ce5d1e6d14163f69054883f10ac2168a2b081e207c7738f6b06be25c479a8b648357101c52581e30022290451187ed1a8e107c427881f14ae1b9c8248315125e23dc2858a2b18a206aa203ca230fda11bc428881d205a351c0dc83d51456285c523842d1336244c5448a6b123a24b41a4842d0fda004452088511032127c7a78ea501c2034c116823510e229442c38ee714ae156c30285c9062a053c23a83af0516365211fce9f100e203c3cf85dd129e011e1b580d3008d017e107886880b3) (ReplayFast.packedGroup 6 0x201a117ca5907de295c2838437043227ec06e8a8114e624c44eb847d1cea3a2c7f388fe843310ac2168a2b0ff20044520801708160b547008f35001e01dc1258f6d00b2292c2d48a3d00923ef202cc1ed037d011e52c8a571446291c08b87cb00222904124834f008e1eac3d787a91dba27ec0eb813f08f2042452880590ad6423a09fc42b085a04fc51540478022290452c834f0492295c5118a47022e1f2c02381d72152086423c810914a2016425686c9191d0866215842d14561fe409fc40518d633345ee404794822964159813b008e04fc515830b1f42302a09bc9fb027604dc51540ff88de04cc07f83aa840b14342b741bf85aa1b3a0dcc6cb049a12b465d40ff802e0cbc511806b148e045c52c8011148211bc0998249069e03fc3d787a90f9a3b7426889fb03ae168451e856f1496018c515840518d6041407b800f16e63334373842b00b103fe0358a470102005c0088a41065e011c0b9846f026642a429e8ca9046d01ae00b846f026601ac1d540e38f621fdc3fa8ee117de19da035c7cf14b2288c0088a41026609241a7806b14ae038c7d080ff03ae06e452585e100c6203c51589dd0ff21014635893717ba3f9486e41b98f9e004424f86091eba016207fc2b30276011c515830b1815038e0088a41069e09243e7813f03ae03fc0718a4a81ff1f3c2be80111482127c07f86091eba063426786bd0c92423c02c418d8d920e5a09fc249148227ec0238edd1b760a0c78c406b849229042ac87cf14460cbc0b38a4b008e05cc0318a2b0ff210141a98c6b0f7a03dc5ee822707a22b54055858e80c710b41f48a9521b9011e12482b313f604ec20d8edd0f6a0ac46dd401780c6005c0358a47008e04fc4288080827f291c4fd839b142e03740408a170fda27ec50583f10fa211bc40c881d0dce29f42118ef7108a3b9477386d914ae294418a823506e2242c47d8a8305863ca41448a55138a1d6c06340818b3e292a023c06b148e005c4fd81d714160fc4031882314b202041cd8a170b3e3e4c2648046810329640358a47002e27ec0eb8a0b07e2018c1cd8a170b3e292c0408a57062a011e37e847d1f2e24bc1198a6b13a6011c4cf408193f60fc40088a4108de0202094cbef13e50206523813301021ecc276833b0b4228f47908a3709a1020604087f90fee1fd451584f9068615cc29b8c410a2a04fc5b089690c5a2fec5e3408189da0cec2a1862d0ae604a430284a720de0202094c4ed0a861f443168573205218146f087bd0c7228ec52884bd046a14542758ecc80d7005c4fd8a0b002229040318129031a21444278a4b14ae0e6c0358a16831b005c0318129002229044fd8a0b0266063452b81b9142e419c525806b80d6142c52841b98736018a0c6c7ed104620741cd8a7d16b606fa094c9fb03ae282c1f88a5902520c5437e847d125e29ac4e9839b142e03747674129825229644fd81d714160fc41bf88231f2617841cd8a1701ba3e3c00f892f08fa0c4c186817917fa06a467888cd119e29cc4ed8f8c82f32d3c54f8a9a825329640088a410ab227ec0eb8a0b07e21f44237813302f20c5437e847d125e274c40785e114961824316858f0c6204a4056820482f327ec52c801114ae059c52585e11482282c1f8839b142e16a451e8e5d14a21c0c7a582ee82cf15f407f84d7048e133a031c063002e282c4fd816702f2292c7998a2302f2292c1f890491266255c497898d0022290409985590f9e08bc52886f919f228f412d8a550d5a18ec10c818d0371096e3e78e8483730fc4824893312ae33e437c8931117624bc465892d151e2a2418a87c90d5a18ec3bd8a63179e06e20c6c01114820fc4824893312ae33e451e86f90ab224bc465892d151e2a2418a81d7021a044c5738ae9098629543e486ad0c762bc43448bcf0b9e0632117c011148239748154219819e394c2bb41b983ae0fc40a086230306018455c803f086e0a54446418d870a0e0c15d818282f30c543f6846f0266214440e817908120eaa0bcc85114461fb42378a2b03723f04523416794ae27ec0bc846f1e66213c3f6816682f3295c42780111482288c3f6846f149611ac24f8819073a3b94523855b0c0a17240bc8a2b077e130442441798f96075c1f8842d06922bb2053c10d13a9018e00b846f0266282c51189fb14b2029c528817900c60eaa0bcc70307e2075c0088315181a11f4575892f0bc217a42ea88f713a6292c76d8f1b093e255408488f5086a10dc451805b05920b14117829880c729640538a5114161c0c00b89fb07e2075c5118a5702f217844078aeb13ba276c1858313061a24dc4c28e0b21ba220c215842d12b228ac3fc806314aa1f343a786c1108a21342d4859f147a0af410c40639446005c5058a59014e29440bc89fb0e0617841f8880f13ba24dc86e842d1456075c575830d0626382c4418959085621dc4ed898513ae263c468830b14ae0044099867b0c7606342d4859f06a61fe452b8a471e821f3c3de825b057a018c2c7874b15aa195411383d2857b17b441a86270a3a14bc3c584fb0db61cba12dc7cf14ae211c42285ed0c1e1d2c3138d5f09f1063635586cb0cc6199451e849b045e0af443880d1030505e652b882308de04cc5258f93031a05e452a874f14de091c12d84cd0a7a2d8212dc74f0f9a0f3c63d86a3173a1ec47038356848f)) (q (ReplayFast.packedGroup 6 0x246c539892d13a22f4423b880706223a2c7358553042a2372042ca2b0fc2295c3e88ef7108a211c306812b09f201ec0c98c1702e20d741bc826d0eb901d61a187e107de2a6c0bc890514e6246c49889d7076611dc7f98806803f005c02380730102296452b839b142e0fbc3e8801114820acc09981ed08f228ac49787f908ba232c53589d3108a211c7328085148e07ec10289fb01ba167c3258e7506d6007c5258345068e17a403a8a790dc200644e2814f02f5021622e83ef00222904042860913f6292c0b3c0dd0bc2007a040c011148202040e581e31496075c4fd8ce3037e28ac52c8a570736285c1f7813d0157291c3f08a41153629cc4eb891114a20934049c18d1f39020652c8a570736285c1f7801114820acc0498a4701021ecc3ec87f90fee1fd451584f9068610bc2188087019e03840698579094e2fbc0b38a3c8103024c5238a5914ae0e6c50b82b3010227ec06e859f149602ac07fc42f0862021a055c133145607ec1ac839b142e27ec06e87d1085621143988847148e295c1f7804d0022290430680ff0352023c19680750f321b8436c8a55138a3be4055831d0aba097413c89c705b6294402a868702f623444ce41fb86b20a74781826c81ff03741f7813301fe0ba423e8f97125e232c53589d31f1e0dac7328e75068a17a41a380c790ea29e446280190da101d63e888470c1a023c77b835909f2031c03a89c5079a0b3c4e18f9c81ff28ac1bf882317fa098c0488ef9011e0a744e240818fa210ac4238093148e296452b839b142e0fbc026801114820acc1028a2b068610bc2188087019e0384069808114b228ac3f087d1108e211452b860d02561f44423860d1dee18745158173108a13e403d80ff011607ec3ae8193182e05c4065837881ff29643f0873114ae023c280831f060229541048103100e0c644e8889b10da190c07f89890aa60dea104c6e71f42093416d420786861f841f7804d1146226c4ba886d0bd6190c2a985b51e8a1e9c1088921076d021e1a187e107de013454d817910fe241453983191236275c0438e65100e23cc74585530b6a019c1db821b052d08164b683590816022c0448f6b00b2185a049ca5914ae0e6c50b87d106fe0044520809313f6037410287d90ff21fdc3fa80991455081621583ef1046211c5cc85ed149617847c78179125e260c7ff847d0c4e0c443b78bfd101e06a44ee88d119e1024e0088a410ab2296452b839b142e0fbc04987d90ff21fdc3fa8a2b09f20d0c2178431183628f404c80cf01c2034c2bc8bef02cf29447d086670d66226c595906481330fbc54d8a7313ae41f44888a508127004452085590856295c1cd8a1707de1f442378133108a211c5cc860f0c2a292c0428a2b0fc210bc2188093019e0384069809902571e6437086d90eb229540478071065a0b6c115824d04a9026651583430fc2295c27c807b01320244045889b0eba21b48458a511d1e244207fc7e11cca1bac322829311aa274204cc08f0412064c60b8171019609b2049c3ef153605e443f8a730bba17341ca407394b203fc0998011002e011c1cd8a1700e6075c06e809307de0acc0f6801f145617843fc845d0132292a07fca590266004400b80470736285c03981d701ba024c5238a41025610ac0998011002e011c1cd8a1700e6075c06e8093148e020404cc7d1108a1d3c2688a4708de04cc1028f9c812705cc19783ef0fa211bc0b38a4b040e17840bc801f145610ac3fc8845108e414c3a5860f09f201d429d82bf050a02c2039c017008e0e6c50b801114820acc09989fb00d628ac03980931496078c04c81ec81270cbc07f87f70fea13e438f80930a6e1e3441e82b681ff0cbc07f84ed03f6150c5498ca51082181465584f883db0d0c3f083ef08f224b4497891b14d6274c1d883b315362f445a7880704221b4c05b85b501c2237a07fc7d11dee01ac422884709da03fc3a5860d1e6a13e469d835b06ed02664fd8073148e0044520809902571ecc3fb87f509f216842b984a71479026600b804713f601ac515842b00e6291c1cd8a170132033c04080ff8fa221143a98847065e13b40f685431dee183403881930162305c0b880cb18bd0266218842f0ec6005c159887f14ce0244276808080e7005c023839b142e01ac51583430fc20fbc159801102ce292c0f1807308f224b4497891b14d6274c1d883b315362f445a7880704221b4c05b80e1164101ae22e806a80e700440b38a4b03c629042ac8017065e1d8c023839b142e0fbc3e882b3085601ac515842f01fe10c403987b50fee1fd427c871f17ae28f409580cf01c2034c2bc84b50a1e09ec3c681270ea6003c8a0820d013104ae1a1887f0ffe31b2039c017008e10ac0358a2b086210bc1cd8a17068600440b38a4b03c61d8c1f78a410566414c0488a671d3a21fc49780e100e629ac7358e8d14a103fe00b8047085601ac515842f0022059c52581e30afa0cbc3b1839b142e1f441bf82b3021a06b407f809120a61ed43fb87f5073213e413c8c1900f604aa07fcf6714ce034c43f406b8ff20d642058afb0e3e0d9a023c017008e288c3f6881d081a28ac21688231b8a27ec20e88ed142d011e511801700d6291c07f8047142e29641a083ef14ae045c0088a41002e08bc0e581d7039e27ec10c81bf133628ac4898a890fc224744e9892d1fea) (ReplayFast.packedGroup 6 0x5c159846f14b200ec1cd8a1707de004c00a8a4b10ce078c0f68a2b00d6059c4fd40158026296400b801f00760e6c50b80111482208c30e8f93002a072c0eb81cf13f606fc515813d00e9005600f88550026296400b803b0736285c1f7801114820acc0f68479145624bc3fc835908ba29ac4e98015019e037487689fa802b0d6452c87d106d60dc43cf822b100e3e840c680592151004e52c8017003e00ec1cd8a1707de004452088230026072c0eb81cf03be078c23989fb14963e4c0df885514561f842178d951ffa2c7c00a80cf01c2034c438803f1892006201fca590fc20fbc5208a47007e2d3c4038fa10df609340c68207099a3cea01fc343009a27444ee891b121e036c5e840198fa2376c30481750af618bc528851d09b22d2451e401594b21f845258a41153629cc4eb88071f42093405580e302e9004e0088a41002640fc00f8823002e0acc52c803b0736285c00987f70fea1fe4515842f0862006452580151e6500663ec8011148218747c9903f0132021c523401394b200ec1cd8a1707de0dfc4118013149600fc06e85e11f1e05e4497847d05d200644ee8bb906d624344678b2905d633c200cc2e901ba0fbc48788d106e20dac5948cf1068a006404b81a91cd500fe0098a4b1e66005c01d801f08de004c43389fb00d628ac218842f14b21f84525839b142e0fbc0088a410afa005407080d3007e2d3c2ee85cd047e29443998da910e2155c1188f44807f034c07083430ec601340088a41056627444ee89db123624dc487898508fa2f4453380a10b5228f40dc8a51046200fc2778b791a1a0eda01fc873123621bc45283b7131218f468640158afa10c42178a590fc2007c23788670ec6292c00b803b0736285c1f7804d002229041598a9b02f221fc4868a730b9a299c2d488bd13ae026c51e81410d9606e40868d1914a2295431d873300ce02f42ab401394b2005c00f803b0736285c1f7837f0566208c30e88551f26011c06e8069148e00544ee8e651cea031c009847d1f2e24bc4988a6b1f1e22ec1b585e902820d141a38fec802729641f782b3002a27747328e75018e0374040801114820c6407f81a900261e7c0498807049a3e82009c0dd18da0dac48688cf02f605f42d0850900262554448803e812729643cf880701263e82063c0dd01020fbc088811501fe11f47cb892f119629ac7c7836b0bd20d14063401581ba02041f78937002a398c23e40ff86220c645fe406994b21f441cd8a17008e03740408a2b0c3a10ac0088a41104615f42ac860905822c94398810d00d102061f78a9b086205e443f8a730bd217541ca40698afa18741cd8a1706fe004452082b3075a0d64034824d00b101a652c83ef002a277473a8e65137e03740088a511f422444407899f0f3e17a44af8c6d06d625544868897119e16ac03484d50eed01a6188831917fa06a40bd801300d101660c6814a802b03741f78937121e221c468847d06e20dac0a0831106320d141a3801517fa31f40d4889302fa05ec2f48068808f29641cd8a1707de0044520813313f6011c07080d30102291c02c8a2b0fc210bc21880ff100e3e84854824d031903fe1a1804d13a2277448d8937121e11f41b48319113639ac58f80db842a08444c483b70aa6055a040c9fb0c3a10ac52c83ef148215f40ba82c1052229447d087311456040c3f08343085e10c418c8e911221011e1f782b3008e291c02c80ff145501660fd8058808f05d41488a5114561f8454d8a9f122100ee52c801f0022290400b82b31046288c023803b0f6a1f643fc8a2b07ba10b40f68479142e24bc1248edd13a6038c4fd8a511222018c7c940478022290441181cb03ae073c0f189fb14963e4c24f81bf14560f743f0842d0692011c50b8075130e0384069891314d624744e98ea507660ec45a782110b6a21ba023c249148500ee00f801708de04cc02383ab144629640088a4108de09241a78479125a24bc544891b1196274c01d8a4b10ce0cbc06d8f330f9e156404040db8022290415980cf18d628ac3f0834907660ec405b8289021227ec2f08c6f01b6203c1c586d3042e0bb468640818492020451587e106920ec4144810913f617840c1880f00aa1b9c16d410988363b7485982d681030924159813b00e6053c678403b802229041a78479126222ec49789d3125a246c544824914460acc411861d093e3e4c09b803b148e1f2c084809314a100ee51182b3026615f43e785590c12163c56a807314561f841a4803b076605040bb880880e710141a98c6b0f7a0f441138bdc80770e4412e87e1069224441d983b1071a054c10b82ed0f923994808803b1a19011e2378133002e00445208a230756092409f401f8022290400b8823008e1f4400f87ed0736371440e8a1713f60f5420680dd145601cc5258081010b2a8c4978a6b18cd020600b80470fa2007c0088a4100e6292c2158f330fa21fb442388450ab2183c30a80810e261b843ac86df011e1ef41968de1049610ca040c4af09f101ce3f6881d081a208c6e284af10321c4c27c855b0c0a3bdc4958bc5018615d200fc0470fa20044520801714b20e6c50b83ef00e6295c040801f0396075c0e781df03c627ec52581bf19c628ac52387e1068601d4067812b0766053c0c9807100f6119477b90ad010904ae03a80e106861f841f7804d123e))) (q (q (ReplayFast.packedGroup 6 0x142612681b88a0b2ffc1fc8bc88a030cd451a44ff8ab6298227ec4c3145504f6000813c884b110c21244ed845e1c1a275c4ad1605138e17283511c8d05de1a183e30fc201345a7817916662744544891b15be05da10ed0730e85067e3f08c0b03da08740cf80aa89bb0dac1b480d708d105ee02a817a89af1cc415b44d58d92304a088c34902210e76165839c89a30aa404741db895a076c57f824104a609e4007855901e215da267c64d001d132e17582931089132613d87bc89870f8c53841a386a2068a260c293108512fe16782b0896b1fbc142831f0dc912be167885d06721c2c18f878886b70bcc1ad44a79f222eec132810f1ae90d6e8a4835b0f791296207881e81ab0354331449f96720f3224ac42b021a261a23ac02f020d11ae1fd8eee84b30d7c1538258801b003415082d521a5118e2ac82e50f79116e28a857a833b0f940ce445984d60ac2204c4091f35111606e843d87f62a0221dce890b2110e633d8458837306e452a406980d22952219c4a514a910be6598a54884b250452a441b9e4e2952206cb6b14a9101e4318a54880b27c452a43e995ae29521eeca6914a90f6e5528a5487b3412c52a43d398aa29521e7cbd914a90efe5d58a54873b2b4c52a439b8d4e29521ccce1714a90e5e6708a54872b2db452a43919d7229521c3ceb714a90e1661b8a548707354c52a43799b3229521bbccdd14a90dce3398a5486e332a452a436797c229521aecbf314a9082e1058a5486af2ba452a426f84de2952135c26b14a90d462658a54869f1d4452a43458d2a2952196c75b14a90c8e3aa8a54863f1d2452a431d8d2e295217fc75714a90bce3288a5485df1a4c52a42eb8f9a2952172c7d314a90b3e3608a54859b1af452a42cb8d862952162c6bb14a90b0635f8a54857b19ec55642bb8cf61d7213bc67b04ed0ade3548a5485631a8c52a42ab8d42295214dc6a514a90a5634f8a5485271d3c52a42918d362952142c64f14a909ee3248a5484f319ec26842718cf61d82136c67b099d098e35c8a5484b70fdc7da42558e121e1a124c339196d091e195848e847f0f8486040e181c2380a025c04b0299029e2c6842b014d08de1fc8f1280d71f9c035422f88d2253a113c4031f35086e1a183e306d108661a183b68423213c5ae42098d8a2ec2103c7df0b9a201205fc7e715e500e60a980be804300e401042058dce124433541fb83ba0fb423e41ed87662b1440341e397ee13e20efc0fb1a61075e2ec8e44839f3b846c941cd9012279440341bf894e39e2069c0d3228906e63248c22804b3a7c0128273129d0176026855f0b162fa4307805c835f170c61f41ad809a0d0c3f3898883471584090859081c71784071419d8fce0ecc5e0815102a633ea02bc5550aa6379424a8056831b058c0cc81a300ee25c20c5c38f071606b408e406b80d600745e083b3104e1b5410880b71a1905de035801d08862eec7c88bc1104e02d41078d0e8287399473a8fe915de23fc67340c1828603046fa41758fea37520b3c1db0d922fb47754157822e24020a5c25d12fd05067db8a50827f3ca45428092827b004c52d413b8f661fc43f78512826f41945a687a3097d04ae2218646824f1f9c4d5411585fe1b92088c7e1131104261fc88a6820b16a44f54103967a0dba061c0c3079903fe54f8ab081ef1fec4a940e38dfa0ff440740db8a821e3a06ac49117c5031e1a4892112320e2c1d8825d20f502ae18c831111ad026e3b9877b0e72027a04cce7508ee11e40e688fe81270d0c11a83df06d1021e0ee83f108f9021600989ec81030aac1e54075877a0bfc1564073897a3182035c44507620bc441340698f9a411a02cc4f309ee1caa023c82510560ba471d40438d8e43da01fc1af130d00ee21a830d1c9d007e38b879080331c447f740178d061dc200ac361220d004e00b801f0026214452580191e6600445209027142e00445208015007628ac1eb885114960214008884f10a2292c0f18a17002a290401d8a2b008610c4217842b0ab21f3c3f680470c1e00fc06a857509ee05cc5158a570ac601640b68a51011a2dac3ae4047802229042ac85750022292c0f18a17148200ec5158043086210bc21587cf14ae1fb402c804714a101660b98011148215642be8a17009a078c099887f18ce16a418c8905147a228c54789472052131c6f081070f7a049c6df86390732295412e86ad0d11011e3e787ed0ab238f48148de11475010e2158a410ab21fb44fd8421103e1c4c7cf803f01aa21fc18585751e6a062c1ad823d18f20b5c14d875c807715643f6840d06b211745d089a920b20f3465f8ccd11de230c32a8f9f059a0b2c138819d01aa25f48a0868f00860a1a00ac011148215644288a4b144600545158e59085a351200ac011148210342ac87cf0fda04cc40f8f9f0c1e00544e640198026007c4288a4b1e66006400b80111482004c099804714560f6c01d40478ab21f3c124839b0fda01cc00a80588033005c0088a4100260e6c51187ed049204fc20e801f10a2292c0f18479125a2a2448d801914560d245328a4700d21e4c1c6810d008e291c3e7838680d31fb41d9814f007e011a02cc41d008f3e7c40f403f8c1e24aa01dca41181e27ea00cc39b083a09243f681331fbe278c1a9810501ee167c0078a4705421f3c1e890d3002b2b541c34013803e) (ReplayFast.packedGroup 6 0x66c0cc800903d63acc0b88e131ee104ee410813b16f5146628c80fb0eaf16a44f647558d7e288a082c5190eaa03ec08247558a3215d42ac8a30884b1f9c2124519946a144c0fe86eb1f361ecc3f787f109f2208489d89bb0a32170407a81af032d02063fd835f010107463d8881c8367074422481b28ea30d2422187e70766353c05f474f8aba156409846df8ab2138c45a86de8c17144c30541c18b8607042ea464b8ec628cc32546df85ca1b7a3a4c5ab1072173a312c53b0c491d1e16583968e8b2a3c5448a6304c210d47d34741886e0e320d9c1130bf217d40d9473f921e24dc1f68a2f1a6e426c21b86348e7b34e407c89708e770c8c426473991ce21da39ac64d06be1ef2397c42b0d451c463ee87df129d0d361a68fc686371dcc18d87708e13008440e44c980421322383c2cf0f1d01ae10d806b15351bce29c861a8dbf156436f431b81420c6a375c51310391b863fc86e086e314ec1b8461985961862347c64d0d1d1b8629d84ca8dbf0d441ab8acb038a178a2abc7f10ab637b205ec0bd022e155a0cec06100b60d240ce46dd9e6627b236ad00913d906162a081848da714345be46d1a05241842ba46cf837a1722361c9ed0d8304f451a45c58b8a172235fc3a313da04f41cf8a34876b1b2c1da46498a5e2072034c06905260b0426682b6876b014432443af875e1e7c1da46b986861ae2133c59d148d0676133819c8d7b14e452b46bb834a290235cc3df188d1ade51e8a470b32290231cc1ff03de023a09ac55d001d00964e981350049084e3e78639108618a410985be88470acc21144659086211c109c465173a0c1c10946a98a7e16aa102c20510311a9e53085470b5d102e3fc840b01de38045ce845f08c207cc65643cf8a160f3c12e810d0d211a9629e85aa8d4714e47bb46a1832a00a40cb40c3818a030a26ac25309a91a7e13d86708d371c5440f469990ea33fa0d5c1370dde29ac4c689d306d23b0471f81aa8d271c0c34946978a722bf225dc537097510be16682030a4a07c429e808f069e09bc158842f099905961b0849f02ca023a34ac971093d1a4e11a81368d230134632468f8d922d1a09ad14702691a363a58dab0af20b4a105c25d021a082a343c66f0a1e1e1a0f3c1e71ec1128e2b584a28d07024404e467f975a2b8c699467b82a6055453c4673899a0a52218c4311c11199e14983dc8cc313cc27b87288cab07c4101808e8ca316542d7464f80423622325c6cb0f11192629e84e68c8b2a142c446438fc22a8230dc6cb0c3518e63e78553108d18ce02782868c0f3a944858a731506275c60286688b170fec2f08b32868f0134234865b068e262405c836a8a4b14e410181f10c0d145e223909281a3054c068817c898325144bd4255863e0952251c2eb0981126617285590b150e4e251893d129d0086010863886f7320c520424d8a6e16aa010c64916fe093420b841907aa13ec5f886450a4a08ac61887f10fde1fcc3ec87b104a6090400780b3072628ac5208a0b142e27ec51e834301d20dbc482890b123600842218dca80430ecc1d8826702a20554145828f06f629e402d849900410e4e2548f2e849b14941408649142e01343f98a2b0a4a093450583df06862fc452082530482003c05986450c8e13ec1158c310fb21ea43d8866f0a2e12a4410850d14ae190c511900913da18cc1b7890515be34d41c94633819e03a4319439388862a2448d8adf07660ec46b680bf024e34b42dc828f0e620fa44aa825d116e04741c9464984a21492323c513104119163f887ef1b0918ce61489fa8a4b18cc02687f314562fc461887f10fb21ec4572863914823b9c5bf8a570ce230940dc84fb18721aac39b85251e5620844fd83d5082e03a450586451446110c32389e9104d191e1a1890f12420dbc76f83b104ce08cc0aa81531a1519165208643947a0e8c31fc5a713d9149651e87f314561f6440985131b96149439b83430886049c4f489e71242255c3bc8e5f06160b8450583df185918e66188637800228d2319cc31000218c650b85c7874a28d2083c173020d17162e285c70f7918be29f82030b8118b629e84de89d32524274462b8a6e16ba162c2c504f62ec22c5c3510b1518a62df80ad0b5d18963e785531b5518762d7853d0e2a1dfc6f687ad1085186e29e87908c330bcc135850a8c2f139c272850f09f118362a988428c17307c40e46098b5e16ac0dd82030c0f023c19e834f0f1d181610085aa81330fd404c409d8f920272301c7c50c8d17fe2218cc483db1f840f6412989e604a2033c04d00cd17e63e28d5683bf07d40ef44db8df2136a0c2c0890309049e3e28126817f1f1405f42298a6a08a220fc3eb083d17de3638cb08a1b217428645eb8c3a21922f2c61d10cd151630e85448a9318742a445e38c3a18622eac61d0c2d173e3178a4a8b8318cc52545bf8c62292a2d7c62d149516ae31b8a4a83ff07fc52542038406292a0f7c1ef149507c60f88a4a8b2b180c52542018402292a2a1c5431495161e3148a4a8a7f14fc525453d8a7a292a2c0c60b149515e63068a4a8adf181c525456b8c0a292a2a9c609149514de29b8a4a8a6714cc525453b90aa292a0fbc1f7149514e64308a4a8a63216c525452f90a2292a28dc859149507f60fe8a4a8a27217c525450d909e14021c1c7210705142e17283510535)) (q (ReplayFast.packedGroup 6 0x8ac89b83eb1a95056619a81590e450a0e3da87750ef213e20acc7b50f5e213c0ac41759ed20aa43dc87cd02ea07cc0fa87af04de0aac2808b9d05060dda0bacf6905521ed43dc87cd0dca07cc0fa83530f5e0cfc3e88a5b173a05d43ea884f0e1e1c4c52b8a35142e0fac7da8a508fab3da415481f30fa2296c5ce80f903ee07a427b87af0f9a12ec2ea8b8f02ea1ed43dc86e503ea0d4c19f87d48faf433c03b879584961e523eac4f70bca1c3440b87d3942e296452081d714a11f460fa86368f9b3da40fa87590a01073e25684ff039d0dc629e83708f93128c52d439180a21b2c1c882e50c2f0d4402e86168f8707dc4fd41b183620c6a3e0c5e105f215ea0a1c9fb026a11ea04cc93113ae426c7f48143086e026220ac41513f5011e1f580468f7f068c25883d282cf12b45a881668f4f09045a147a5860a0a1a0d1c2e503451e8e7058876808f0fdc02389fa8f3b1e943ce8bc906d51e8606e89fa8f3f0d0c3f08504835306a44fd47738a4a1a920fec1fd13f50ba617a877305ce0ba44bf411f8f9e047a1aac6cb01b508ee289881881db0d5483b400584760014076479988d2126a3a0c43f07090d5e2ac8356834718640d1800e8e670d3c14e83768e230ea44fe4307860e18e2340c3410211091616a906319021df20e7c245039d194e1a7826f07d1007e29b801e81ff10dc21a834114ce03fc23844bd8ae640a425e84f30a6e18ac70d85aa89371ccc7b187108237046c3a041cd9fa6073222dc6811209087626283410c76013441183eb046a107c629890509362a24547845b071a1a1412f826102320872151c65305461b92344c6c7088d0cce1998a0a85671a2450541e38566078a02cc2b300b1011e159804680130acc00441a98352282a169c2d31415102e2058a0a85fb0bf4505429f853e282a333c667141500360068a0a8f2f2e2450545098a12282a1ecc3d914150dce1b98a0a880b1014505424f849e282a1eec3dd1415091e1238a0a80eb0acc03a418d831a282a255c4ab1415010e0218a0a8f2b3db450547939f3e282a00cc019141517de2fb8a0a8f17234c505478391de282a3bec87914151dee4618a0a881b103450547799f86282a3baccdf14151dbe1598a028edb41d450543db87b6282a16ac2d514151dae7e78a0a8ed3335c50547679f4a282a3b2cccd14151d864b98a0a8ebb0acc4d7475b93c2282a190c32114151d266948a0a8e5b3214505472b85663222393cb63141501c60388a0a80df01bc50542d185a2282a152c2a514150a8e1518a0a8e4b0acc39647138e26282a391c2b30e5501de03b8a0a85430a8450544218842282a195c32b14150abe15982ae85b70b6c50542dd85ba282a03dc07b14151c7e3928a0a8e3b1c9c50542d985b2282a170c2e11415109e15984268e1b1c3450547198e3e282a38bc71d14151bb63918a0a8497092c505423d847a282a197c32f1415105620a8a0a88530acc214460d8f9e183236fc7f307951a0e215868316710aee18382ba8957194c665429d853a282a17bc55909550bd617a82f712fd00fe0d8803e85af0b5c50546d785ca068c1a882cb0c322f6c00744eb8f6e38d427541cf839e282a26bca8915be3e44413825d09ad107620e8a0a8d433ffc218869b9ea60c4443b4695862e0b22347c349131115a600089ea8aa316542df41038f4215a42a8854f045e040a292c53d0582149233dc7e90cf51a1e38b868684af095c505468d90da06ca2f5c0210e121a6c2f5443f8e32282a1ffc43f1512246c4bf82ed075d084e2a9821286670ccc1ff848e8437162c10d81770b9a1902302c53d0c09162e1a0858a8d130ffc3fe81fd02c6065c35080710d29190653989d7120a246c54483410fb6110c1f18b4f09862eec2ee8c568a0b1bf42824387870e0c7c17284cd056109161228a0a8c63242410d41e78a7a1e3c59b8748839b0fcc74f81cd0fbe079c73745f18c821b5a2f7c3f308f211f421b8fc48a3314f429d85ae89df0d242218bc089771fe45ce884c894b100c305445b8f922a24547868b0d121cc46c08fa6882f0ccc50543a187fe282a1adc5e11c5d0bf6386868c857f426c3a2892c855b178415642b588be0f2a156c1dd15d5086615f8a0a83c7322415682fd0555077e20b8a0a83a729cc4eb84c28257156409541bf8be238da0d9c1d303ca226a0d4c02120ad05c631c85aa81f714f425d40af815e151203fc2410d1d011e5208009141618c451a8a3d00fe27b402384190c1641e407d8bd7171e156436f8b7f06b63cd207dc9ed01f6291a09dc35f1e6a316207dc4190b3e182a03fca350832002451e8a41172203ec0ef81f5037e1a741d0807f014a06546778b84808f10643698a5720f2296c51e860b008e28ac1ef83431f6a294472e8a471b721d52023c7f3094a28f420c860b20f21b4c52b8a5b073e288c0238a51095a2f8c77340478682013439b8d1d1e5218ec59886ad1f6a0c5c18782b51316264c4c78521151e2b7c0d989b91896011c71d876d0bde04ea085c3a5142d00a6014810a82771cdc2638947128604ec5d687730142148445184491a4d04ee37686ff1bee38dc4a740099482002420c8a34820b0d0c277828f0fd208641d881a910dd002608285192026116c0048d4d027622d45f7413b9a9a078a004c13b10ba0164395857b09a604ec40890bd097a) (q (ReplayFast.packedGroup 6 0x40c302406b95be246c1a183e3009a01aa0ebc2210aca1aec0eb412989ea04a216dc59703150b4e07991471e2a0da215ec3d70861047e1e2811e856b10b41c5406f81121e5c037824b05c104b6096887685670e2c17381b285630af416d428da19e27ea141ca730131091614e82b4847f14ec52d421d89fe12b43628bdf09f204a43db8bf88427383440342118aa6296a055c7e1125a274423c84771012130c7f880aa80130374072800913f508062918a1683ef130c58540af815e1e1a0cdc19b13f507d67c889cf047d074e0e98a9a83d316542e041e78a721dca0ebc2211e6a03141ba8474836f1d041c283f9158d04ee7738818824b1eb43db87e709ad02362ca82df0b9101ce54d89050886180a02bc29d0caa091a009c3411002195c31b8a3500ae296c52b8fa1002602345158073046a313c0b483151c8a1414303890b086e10d46a587df0fba140c47d8aef012a0b22046c341085a130c0cf8a2f13b901ce51a863714b6015c52b80851002195c7d08341011a277403989fb0132267c53984dc811b1cfc4fd8073a19e07dc122406987620ecc14b815510f9015e081863714b601cc02b86250aa618ac27c40578eaa1b0c034827900ae0ed451e405780d201cc02b84f90a6e1b0c31b8a5b020600d452c808b0e320494046875305a5049631c81030499022e11a8645189d01a6039805709f228d431b8a5b02060bac149808b024a2414544897f04ba01a43d884cb02760b040f3413b92fe097426684be824b107c38c8666811718dc52d8a35085610b43708a2a80af18dc52d81030e96015c6d58579064e022c167828506e219ca045c1030c6e296c02b8cbd085636ac2bc8a350d86291c35f8a230fea1d2c366876304f20ed451e86af043a0bf438682a30a86023c04587b70b32290435d857480af00d452c8637146a0fbc3618a470d7e288c52d87f50e961eac1758279076a28f402b823104be3a946a087c680af1abc31d83410d9a0134092890512162a0c2c48f4900ae1c344c486e50fc20a94515412586821b341f7804d06d2107c11c870d0dca0a241528a2b0fc210b41d8891f131e015c46e40738c6e296c2b585190c6e296c2b587f709e6195c081807914821b0c2df8629116a119407e807282071d8c29c86371f2501e651e856500f204941bd80e913f607dc0814125920a28f42cc8a470c7e157c2ca803514b22a6c51589c9024a288c1a08a811e3e0fbc38882b3146904c61d4863680f328f42d389ed00f228ac09887fd0c6e296c109911280f3013401a8a590fc20d0c09d863714b61fdc03c82130c763eac523413b8b4e27b4098c201020716fc2ca911280f31fdc2514035826204ec4f68a41202e00d452d813b13da04c452080790fe214c40818bf5142e1d240db8a2b07be360c482864f14a214f42d585250c7606b42a68651148d06de29880790206100c7134175869e1e220a0c26f0561037e06f80dd142904ee2988079020604c410086050aa21ada098c53100f21fc408186eb0262121c35241318a6201e43278556825f0a3468540c1836e03045c7812e822b106c22c82e5099901e603c8103806a140203cc53100f21aac77283390f2214dc5bf823a81171d3408a407980f21c2c3f7823a80f314c477284f900f2080412640798a62191c2098a17080628ac79589fb07aa27b406e808b14821d24298864f14a208d41a1836f12162a0c03c890509f600d452d85a70206093451e81ad0c761492045c6470a623cac209864f18ee14dc01a823b183e1ecc12684bd0da2122457387910f1a09b417740798c7a1bc4332406d87aa10643d08a80806b08443f685311dca15ac30e85190b5e290451e877f0b3214c43f6860d148d0096535802480470d7c1348b0908de04ec3dd8023006a03e43d787b91d6a07a403c802b005a01b427c808b0cee1b6425d850081171eec75a81e900f213e4036835906a6285c3da87af0002296c0ba873b09761d2c511814114ad008e1af87bb08f603e401a808b02ea0d4c584846f0276008c50b87b50f5e0cfc3dc8a59148204c40eb8a5103d201e4015802d03ea19dc2f28e1f0e4904c61ac8361011615e42a9813101f200d4022814c83eb00ac01686c70ce9022e19a8b0880472c2401a80f90f6a103c39e8ce909f2008c385881b109e0cd2011cb09066a03e401a840f0116066c207803500da008c047408b881e03e401a81750e7a33a427c81f5106a1ed43248b0902760d4c52b87b90116023415485490baa1b945c8870f0336138450b8a41147a2cb4528402381f2071478b8023029907d63da8cb9103507a60cd83c1032505d65ce83bb07863c720acc04d0f8a284209dd0cf00ee03e401a8191078e3c5c08fc79704960b5a01acf690fae00d40fb81f5023e294452c835906a6285c11a876f067e1c0c51186070fa6124409d411f83ea00d4022817503e607dc07c87b909aa094c0ac84f9146a07a43928677097217940008a5b173a047c51c41e983ee1ee40fa817506a6285c07c804504a6056427c84d51ed21ebc32986c704da3c6402e8a3882b301e425b403583ea28d40ba840f0f6a207c14181cb067e05648658ebb00690566207817503ee07d407c87b909f2058c0cc802d17ee056426a85eb16e228e20acc40f0f6a05d440f828303e607a40ac403594ae0c5402280f902661c8c03c8515006a) (ReplayFast.packedGroup 6 0x315a2b5c15b186212ba2abc5bf03de05b22a9c6db0db20e5a150c35f0541138638e84e08a83058c131819716720b4616883c8879f08441e7447788ee170c19082630522123a29fc451096d10e61a584a3079612dc21c82ea83830d2c25184b507ae070224fc07b0335088e111849e8a770a4c3c78f830a86143a29ac1f9011d087e1a58461043d141e1a5845f0a0d087e146821f079901f6038808e80570b7416c802b00f9143e17582910282143a298c211096d14be3ab8a3c8a4b295c52886b31479148e03b810104960cbc16b83c70331146e14984b48a3309ec175869f0e4a0c8c1ef8515852a0e7c266450f85260fd425a4507853a0f2a26fc56109aa003a26cc1fd0b66066a257c40f1039116e086835688271b5c24c43bf94e6263c668439f84220f5c25d432984220f5c565431d95021d52179d01713d90b0617584b48523115c22a808e838b1b2c29e853915f106f611f81410f9213e20a0c3e507be13e206dc50101b60bac42e8c31052611fc25a40db90ba12bc160829101b63b9457e40db852212bc160885d037a0cf406d878f011e07141cf8140838b00d4137839b209d06f63f8831d038a06f4179892b06510c7618e855b0653157c283431d895e0ca418e8506873f13645f1431d87520c72194c611077d0bce0e286ce85232174257831f052214d43bf84f90fe22062148c2f30a020ca440a871b0826106420184af05820a44763831d895e0e7c01a84990dba00d2148c39f063e13e4148831d0ab60ea42ba87bd018a041c005836285e712bc01a82f306a2413a179c4af06521c6c22d82c105e50ca642e850282eb0ca40ba42f389be3bcc273422585e60892283d04f0069140642e8b7c895f1404257885d0c9e155c77284f90a0620642878c42840b08145fb4503859e3082280ca3d1482168c01a44bf8832208206dc2c101b5116e42e864e88170f5c1088ad08813089c31b433b8d56117c230808f08160d2c2158a23009e28f419d8feb1dca1c5438b8a510d5e0bac25d84670812133450b84bf08b6107a19dca3d05261abc3278a50809f118422f808f0816150419d834f0e4e0a4c373871514a2102450b82350c76013c2a08a23142e107c4858a831919098e0388196841317b408683be815f098c10480ae868b0a8c1a284aa89f70be45c744f5820204d215dc18d0575135e37a88050d5a188c3b841b18e6e27444ec8a8f15be255c5318d5b036234b2150c28d054200340b183d0893315641ab849909c6071445a84d689e70a1419184bb056e084426640b1809e14fc03880b089d727444ee890f00d5138603d82e0857712ec15d84b68393087c0e444dd864e3aa2214c45d096905ce0b98428884705cc211442782e6109a03ec17300f905be0b9816e82db05cc0b64191832227ea0cbc19713f5064e0c989fa833306644fd4195832a27ea210c42113f507ae0f589fa80e301c44fd407780ee27ea07cc0f913f5040608089fa83f307e44fd41f383e627ea207c40f13f5100620089fa883310644fd4411882227ea077c0ef13f503d607a89fa80f701ec4fd416382c627ea0c4c18913f505760ae89fa830f061c4fd416182c227ea0afc15f13f511b6411846c89af208c2f14271904609c2265c8230ebd12f64268a5a8977210c52d44b7908e296a25ac84514b5128e4248a5a891315e452d447b8a36296a191c32314b511de3098a5a88eb1d6452d445f88be296a230c46114b5115e22b8a5a88ab115452d44678c1e296a232c61514b50cb61968a5a88a3114452d445388a6296a22ec75314b511663a58a5a85270a4c52d4431906a296a205c45d14b50fd642b8a5a87df20c452d43ed909e296a1f5c85314b50bae1758a5a87cb1fdc52d43df8fea296a1ebc7cf14b506761f2819c82571f14095402587f20092156c3f505590f16011860687870f8c32143c18aba1e2a1ddc02318a50ad61a482b48277008409d411b8f96046a1c2c1df10390e061fd890086ef0fe434943758046141a1b8c4490bf10d66011888886ab1ff4548433b86760d52006c35f00190d4e19c86f284ab098c12a4043865e010a1a7c33b08cd0cfe0118ea482cf1fbc0b340278d8a009a19ac70b096908b61768b5683431eb46f741678e1e424205dc4eb02cd02ae1a0813d004601341168a5d125a24bc5448a6b004a0e346d08a8080bf0d0409e8023009a10b43f0805f125a02ac23c8daf0342247c48a838c80bf1f84216834100460134544891b00be0e3405d8ba4839b008c7528a731262426c4eb890b11f60d0409e831514ba0b246a58437012a073446b433180463a9453989d7120a246c5448341009a10b43f08631174a316c1c685b50df6315a02fc2b5181a017a181c023050637f210aca8b14b9083e107821506610bc61788d0e800b0d0c09e8023126e243c350836b06d222b4471801d00090bf684d87a285ab17a4181418d8ad6296a042c001010a296a011c3350046428c1f689fb07de0f5c1f583d50702207c389871d09f2091451582d51e6a0632122ca41002227b2011c33507d60f5c1f689fb004628ac20581f305aa0f543be402387ae008c515415b8a5e296a011c3ed13f6008c85187f307d60f5417e815b011e091419a42fd87da27ec01190a321062e7419a42ef81ce035c53c42e78c763c1c3328669147a1aac248862c85bf144c3f88bf48443))))) (q (q (q (ReplayFast.packedGroup 6 0x197c1b48967120a29cc07580d91512275c2cb8e77093629e445889610316168c12f86b4800f1aac2ec8023009a1d541a0880f13a227744eb8a89126e243c4c78e0b067e451c608822b0462001c439859711d622cc0c5811d04ba261c143843500a209d4132422fa26a285c011804d0eaa0d044f68a57065e168c51e80510d960b6c3778701045e27444ee8a89121e0cfc8a38c11045608c443982870b2e22cc12e818a845f17640118755045e39dc404849b120a29cc278879b12862a3c49889b11cde165c17e42b388e60aca17eca3d009a295c52384c707221a14764874285b71764011804d068204dc407822b047208c44e889dd050e2a24487825d228e21cc45982da83e727b45288a35002644d450b80230dea07cc2f0880f13ba1cfc3aa41f3a26a285c01186f505fa29043aa82e7145607cc19842fd80461bd472889dd126e243c7ff91470eaa0cfc23482fc85cf0a3417c8e1300f90af615e802308d21a6a160cb7902fd0a2e175851a84070fb452b407d80b201f20f9c239046201341a187e1098627444ee891b126e243c6d78fff06d622ac05c80b71b4901660f9821e802f0cb41604013802e00d4618801308f6294452b83a504060a2c201847f090e28ac11d8059142e04fc15b84f90a2216aa145c013002e30c423d881c8407005c1018012845b098c6ac819a840730c423d838483e342945234017802e29620d7c3d70a61024e195830680570f942ad88b50ac605b42e44017873e004c23d8093035e128c52883a5142e005c06e8203145608b452385a1147a18bc1398a570b7e16bc0f8865517a6121c299832d060211d435c8729005508b60098093035e11ec1eb84b707ca0f7c27c828b045a19542df428b8a6616ba116ca510026024c0d7839f074a285c00b820314561f843aa844514e6275c23d84a3065a11741368fa106522c8c52042038eaa11144858a8308f60d2c25b87af07ae0bac52385a1147a09cc52b84391e520e8200bc01303fa024c00b41af8026024c0d78290838b0ec41d9828b045a054439c41af88f618a2049c40b073e08440098a510eaa291c08b849d0e0606bc1f382030b36290417383a5075a122419b818d08f6285c21382350126123c48581cb0caa161c5418c73038a00dc52b8f0109d10b9e1cf82112151080e52880130422122419b839f035e1d541a48703148e1f2c08b847b03fa123c2088a17046a024c482890b15122a0c1c7825d1f3a080c352808f14ae3c0428341af8e06291c3aa8a2b074a0d2c50b83f9068208d4557890b1506168451e81af04f23ca41738a56893b08445288013073e102c52387550f96045c2448337031a11ec1d28307142e03742cd8341088a24144858a8915060e3c12e849d1456168451e8203011e141c31d825f022215540e28a571f421ab478083c30cc608e42f4893a838b11740e2450785d60b2c0d7832d09e71ec415544e9856e0b2c274420384061aa224ec47b06960e8402b83cb07920d840b7440b80260a44101839f042211ec52385a10d5228f21cfc38900250e2e3ef87dd07250c1e0fe8415091d0ade17583df064612d20d7c2eb08f612d425b832d091219541cf4193821a045c2058a468303084420580c10b7d05c61a5853e812b08440fe801788f616fa009c755146a02141d38013002e2b0c51a803514ae025418a8c3102b620741ea88190dce294450b8235083e3edc48582eb11f62a0c16480550302108c0b8869d059607bc007841b08c216ca0b8c01700260bac1838a35012a30c40ad88190dce00d452884cd0a4a37b433587b7092215ec0d2826b09e60adc391832d0a2205c20c0cac30f860be42578193035e16fa04acc3102b620642c485b50e261c7404284f9031a155c495401380261b0a00bc507146a290400889ed0302141c51a8a41002227b435f8a23002e00d452b8a4716161f2c18a8a510df200444f68023046a3edc20f8341120a242c54488fb1506046c16182c909b628f404a806100b607bc215838b071a0bb410b8119150d07be175815b186212dc25a84890b650256528841f14e624c42b58a2b16b20a2c04a88d6802f141c51a8a51148200444f6801703030f5c1834017802227b41d18589074e285c511803514ae291c2cc8a3d03de37f4482804d0682153431d89890d5a1d14544811b14e624c40118d37002e228c2db85fc802f37f4482804d0682153431d89890d5a1d14544811b004603a42cc8a731262242c4ab8a83121a2a74467896b1a6e228c441887712ba224c00b86e90dee2bbc2e985bd0302450c2b840178d5a18ec2a6804d0cca198c234849d023214b42c280170d2107be0ad8c3105d6174425d85b303de16fa2e8c15b186206343c988188b870a4c3834507946a0914009ca51002628d2139c53d0b5d08be011833f228e3b6c139822e80270e8c009421f851a087c283808e802729641d38a170046004c51145579586155a1eec29307b916d61a5909c8b670cb431c839f8d52023a183c15b186208441cf85bf060e12da2c4cc3102b6108440e44f385d60f7c279457986960a8203ec21f0a0e01f40cd43139262275c04390dd062611c22bac34b08be10a2287cf830a1d14ee1968638876f0ce4167847b0a75078629581e1033f0edc5bc886e80bf10b409e83e30fc20d0c198819f00be1bec0758c671e9e05e448285d11236) (ReplayFast.packedGroup 6 0x3a42ed8235009a0fc40ee8fb7067e295c1018905121a29cc2d185971512233c4988a3d148e0ee40c1806100b6013c5158b59056a05440a9830d0259013e1eb86cb1862013c2ba80d5096d012e51a8097146a04f44f68a51000e285c02e8c31002601541f6804b05f2063c40c404b946a1d5420f8905151202cc4c3810d12162a0c1f682351862290402586cb20be291c1eb80b508ba116406a8c751a2503561f6846708ca3b941a7808e816b0fb461884b50976071c19387891dca119c82740b387da10b451580ad881e3e6a025c755147a175c17582cf05260a2c20d84bb085602840e38987064e04342e18f830a8a02b40254055a1d228d40038a57062a294437c8a17046a008c02e8169083e10ac216890b14e628ac47d8931081e0b0c164847d051201540e586df06be02840cd405d946a0174042407d8696057c3de83cd07a2117c37182ae80bb29440098007146a29643aa83a700830fcc50b841f068229cc722893113ae17742e68edb1d85001e003804114ae1c5c1f68e4c808328d4020813d2265010651a8013000e294403e805d07aa10748178a2b069210b40ee8a17009a43346bc8359148224b449789331512246c535895718ce0cfc06780e701ae08c4234886d11ca2e3c523811b008202cc18882f507fe0bb43bb83b10a4219ea059c2650c6a1ab45e7405d946a01740424097827a44d202eca35002601f40038c3114a20e9c50b802300ba1ab415f809714821cfc4c9881f14a21ab431d86e701aa1e4a04bc341004607742ed80e9219a37f4716842d086e24344858319119e2a7454183b91b3a226c6fc8b1f094216ec2b8405d874e285c1a08a35002601f40038c3105d60174520881f00260e9c50b834100461e4c04b824f14563f744978a6b0fca0daa04bc1a5116901761d38a170b2e168c7168a47147a0c2c0d1835107a6092c016805d0f260b8203eca35027a025c4f68007084230c403e881f05f222d43c9407d874e29440038421146a004c6188a41142e02cc40f86ad00460afc210871d09f201f451580b504be417c523855f08ce03bc1eb8c9281df10b47a7837501d60364346407d8af2028403e40b3884230c4389881e812f001c04b84211862207c3c989ed0ab6289a04bca35226a285c1228a4105d6004c0598096816f05742e440b380260a1419180b2816b10b4011804d06b20ad40f28913151229ac496833f228e0af2059c5a30b2e28f43a38a46814303e4077800e80fb058c03e819900ee25c204bc5a30b2e28f452380510596185a020c6e90dee196c6b18de50fd6236a003ca35027a296451a801314a207cc4f691350eaa285c1a0804d0046001c520804101421bbc380865f06d224144868a731512233c49889d71c1639dc4aa89391cde231c1598479085a11c4515809705ce17847848b2881431aac89a8a170eaa27b405080b302fe1f0424883c4816727b451e8051226a285c011875514ae0cbc40789d113ba276c5448937121e261419f8a81045608e4118818a814344d450b8023009a1d541a08a57014217742f085cd02fe0da45398a6b13ae3b6c16040a1a26a285c01187550682203c05a8dc88083001c5209135142e008c0268755068227b411786ef0e0201042f085cd10060b9c49c8a2b085a028449789131cde0acc23c40a1804629ac48e833f15022e9405b84ec8083001c52080b3045e1c043779135142e008c3aa89ed023227444ee89db151224dc48788d1130a0cfc540822b047208c402081dd03f635e417780ff014209d208cca57147a1b2c02887010dde2904011875506820cbc5a78e771012126c51584f10f36250c4d882e703ba06ac115823109da0a1c177825d1f1e24bc48989971cde1a4408c82fc83570da45de890d0726233c073801b165102ce11787010dde44d450b8023009a1d541a08a57016617842e68803129e06ac16089d113ba243c1a3833e83571c04377804d068229ac0d58a810cb6147c27642c1927224bc4898e6f056611e4238842d012228ac10f828d0a4625c2059c22f0e021bbc89a8a1700461d544f68a57065e02cc4e889dd13b62a2449b890f11a2261419f8a81045608e4118804103ba07ec6bc82ef01fe149c13ac097058102ce38086ef00461d5473b80b304ea3e3c0d5823105dd09d60118e7710ea25ec49789831c1639bc6bc84710a4e1674300835a81672d3c51580231cee1c0437786e70eaa0be42bc828d04ea08ac27682e101660ab603b800e84eb008c404879b1cee24e40268341077606ac248892f122639bc159847908e2024462c821e845f44d450b80230eaa27b452b832f026e08ac11c823102fe203c05a89d113ba276c51e8a89126e243c4c280510d962a040c5c287008209741568d7901ae1a4407f8a6d014225bc1ad857f0b5905fe89a8a17046208e411580230eaa27b452b85e102fe27444ee8a89121e0104540417f8bc20be40fb849b145611a42bc828d0166003c291807c816b44d450b8231047208ac0118755101e27444ee89db151224dc48788d1130a382c540804103ba0ab46bc80d701fe11a4293809712f216741ad817f0b721802020d135142e01343aa89ed14ae0cbc45580b3069a02d412e8987085a28ac2bc828d001e01dc022852305c20a1c02c821f0f020102003d135142e008c0268755068227b452b832f045e001c37787010cba)) (q (ReplayFast.packedGroup 6 0x2eea04bc097016b000c0008a350eaa0e940018a510d02285a04bc003000228d404b80b514b2106430540b58006000451a8a59012e144c25f84191482004c3b18a51074a285c11a8b0913da01544858a831e520b2c0e8906901670e5c2a9850b060a132a04bc003000228d41d28a17010a159452c8047142e022e2b28003000228d40098a510eaa1afc1a0838902663ed42cf8007948e001c5c74085a012000c0008b74810714e40fe86a48027004c31b800280db1f9c347406586a22b7c5448443017e2eec092820880270e94009405d9482167c04140138006004c5288a170d021d52009ca1714b2000c0008a3500ba005c2018a2b06861f9c5288a5701b618ec01a801307ee1d54221806113da037403681d913aa2414486891b035a233c277819d07660a3c0c181550bbe02f44a740618262000a02eca5914ae00d40018001146a0ea402740178a02295a009ca170026296400187550682042452840138006000451a8a5710ba10645be4007948e3d042714003800e0e9450b805d002e018400180070026294406e83fb0bc21afc03286f5101e01be4ee890f0401019606e83fb03b2178452b8a2304020fd4482890d14e6233c4eb859f02fa291c0a783d700ca28ac1a5845107421d941998575079a12dc0dd836108ce023c0078a1300dd019606e81d907f617840be804d0fc203441e1815505aa1b9c37783dd10ea18ec08885a51149016e0c383c88037040400740178006001c20a806114a2017400d86f500b6005c515857900ca07ac0fc848b011e087c14e83610792061c16b824b001d019600185790696001c20a832b00ca0f3410f83cb02be058c03882a5001e13e417d806e80cb001c001832b0af210541b0800f00ee092c16b83c7032d005e528805d06860f8c00986f50986277448783690462034c07089db130a27644ab89d112362a243f080070006016c0268065039607ac0fc848d011e0b8c436846f0eaa35a444d852b002e0c6c178819e802f1aac35682eb065a09bc279801680cb294402e83e300261bd426189dd121e034c1a18369046203844e8886d06d6033c4ed898513b2255c48d8a890fc2001c001805b082a0134237832b091e1d546b4849f00ca0ba418d889b05e20782032ca5100ba004c37a800700060cac1f184c313ba243c069834306d22744234822b15121f843b1804d0d561ab429286590426152c03280910c6611040a540658a9201942cf8a4707360d4413e406587de10c41968323011e02dc27c405b882a10ac228845305221204515844b00e20f8c26181ed13ba053c487884b0321006e0018007082a0184528805d08de004c52b87550d7e0fd420b805b145601940428247039607ac0fc808f08ba128c2f6801b011617342ee809680370b3c00d40978b4a0d04099863b0a5e0f8c3f0804d09a6192c37381370986084c11c823113ae1e7405c8a791276263c6d6408b969e16a44ed8a3d130a137428e8626810b105c02d8a2b07c61f841a0841508560a44240807104c6066c0a780cf07663354100406587ea105423786ab00ca091c0f581f90036023c357845d147a192c2518a1308ce3cca032c6ab07ea1054148848100e208640c28a3d0d5e0bac1ee82931426050423b84ba80b7114420a83f500b6091c3d781f9043d01861c4800680bb2964001800707d630c41c2404f8b4a27b2025c3eb14b1000e030800280370a4c1fa81eb03f20cf428740038006012c5288a17002629643aa85e106823912001c04b14a2285c11a800700260ea404289ed14b2242c539870307f223ec54189d7201215941bb880709863d8c76d82070f3628ac4aa866900ba23d452b86b30726000c00d82c9058e0c3c14c404b800e30c41f5804b1456100c40e404b942e1d541a0808b07ee294411a804b13da03741b789051512004c2d28a410b3e3d04523804f000e036c61883eb05d6019415b84b708ce206445f84f880cb0d045288a570df20134027800708560a441c68091021a01941ab85248117001c20c8c3107d62072032c34307ee08d41b48b4d077e241448f8a89038a25fa030c3a5000d013e00383a5009d017619c83f508a20d2c200805b091e1ebc4d281f90796070411182a70e55013e528804b000e004c027805d142e0fdc11a863b0eaa29644f680850e06022c2f081d901ba24344858a73119e2a0c4eb8183201219a4406806100ca15941c5405d942e08d402e8a571e52264c4878085942e1d546278a5880bb285c11a833913da1d5452c8703189e29cc4eb859f148e0f5c27e805b87ea0d2c22884010aea123c25b81bb0a69013e0258007002629442978a17009e295c3aa834104b6285c61883eb027e12bc5154055942e1d541bd8b40809f30c41f58a1713da1d5436a86d300da167c4828a4715120f5c02780d515a2125425b404f98620fac22a842880970ea4003404187f23942003ca35010a0e9c09e89ed0096001c0098a51009e29640208754809f285c11a83f103ba1d5419f8a73126230ac50b823500aa29043aa833f12162a0c6188a5704061b4c211804f05d60b3c149828b08360cec1de8461034a0cd4193820511c1013e52b8203046a1d5419f890b150630c40278a3d02723c1a027c63b18620144365804f04f2139424881390cd1015650b80550eaa0d042d18597147a291c1c88a57062a38b202ad0e9142e) (ReplayFast.packedGroup 6 0xdc444e40558ab21fcc0038a170266294400980030c6e077c00b86ad068218ec070877b171e15cc81486e7020e124406186631eb21a0a01bc0ef142e000c31b8007006200dc52c4047800618dc1c480311e6600c4099800309323cda01bc46b13ba243c2228388800f000c31b86bf14460e240238037002601ac034807100ba1b9c1d28a17000e000c221834300622944699867f13d214ac487891901c20272003c013008e00dc0358003071200c46dc813300aa001c51e85a9006101960328a4680e3000c0188a510d5a1acc51e8a231b72104c523405d8062011c1c48013006e105402a881f16fe0cac270823d00360172035c415145638943f9877b05421e4c00d854102c61214168819880d3004c3a48a56808f1afc023406780e20b82023ca59144600c40018a5100260e2401b83a5142e11bc023806714ae01ac20b841500ae006c03481eb03f2016c0478b3914260a740b183c880cf000c39b8a510d5a1bd431d80310fb6004c0d8880509ae26d456f861f1ab5011e1c48013006e0e9450b8031000629440238a5700ce01ae515844307c6086c0bb85cd0c8201ac06989d10f31019e20b8415049e006c033800c808f011c01b406d8b3e00c2023ca510dea004c1d28a170062000c0238a2b088605dc26185cd13a21904035404780261d8c20a824f003601b40f581f900b612040478661008e0a7427c83c900f6057c3ca800e80db004c034c4150019016e20a81eb03f20c8459c808f053a016c16e406783d607e40478b390e65018615080a1001901562b28037810a00c601b8a4100c21d540368801006e004c0018001146a01a403380770a723e8435e87c506fe27b43ed8a5105e601540f8880513a22b7c018863b0d5a06c2018c0130006000451a84150656015c0fe803100190156179801300d2000c0008a35082a01dc195805700ce01e450b834100da200429c8fa10d7a1f141bf89ed0fb607f4528800d0b3615b42b38a4700aa262c7fd801300060b2c27187b70ac202cc3b5800e80ab000c5288adf131218ec018c35105ca391c3db856100aa00c4007407983fa10541be407780da20040018001146a019c29c8fa113da28ac0778a1701ca074a006c19b032a01ec03b815f02c613e4006800e80cf000c01b8001146a01a40fe8013082a024c1d2806714562ce4227807104c6047c116406793da000c0008a3500d207f400983a5142e03940368a5107c62a6c2cd8905121629cc5238a8912362a0c4eb8f9109de3a6c12e828914ae019c50980790a7a07a2033c003000228d4009841506560e9450b8a5106a60b6416e8a3d00f208ac140807b0bae019a036c0130006000451a8069082a02dc52c40698eaa01a40018001146a042c4f680030fb6000451a80d1088a295c53989d716461b9c1a982f280d301a40018001146a2964289840880d328ac528806d0bce03bc50b80e915360f0c48286ef0e02246c034875481df000c06dc0010b8d01b60018001146a27b4085806d14b101a61a183e100061f9c009844303ea13bc176806880db00d452b80130006000451a81df07c2360c4858a8314a2241448d8a890c8e1d54373844303ea13bc7fc806d05da085c2ff84a711ca08e42508b150cd218f414b406d8006110c5288c3300d90356009800314a218ec39b8a63063501a610b8068817f2a240958a65148d00363fd800c806f000c09880030c6e00dc009800314a227b43aa83a5142e02fc37a80d103fa020c51584c3088613aa041c32b0742020a068ca5100060fec2228a9f1d3502fe52c80bd83be02de289901c8107015c00d81950336057c156401b81ea006a02bc2a10e5a1ff43fd807b09f100de00186370752295c29c801301a21d5435f89ed074a285c1a080570a7a020c365835304e60fec06e8a1303ce1a942ca81cb148e09e408b84e7006e31b202bc9ed147a015c84082cf017e3ba2033c38709f1015e50b834113da000c3e2853900260cbc3ed8a510aca18ec357826d0b42291c03380b7088a0fec06e8905121a242c544891b1312233c5418f49017a28ac34186a300ae072c1e48767029e05ea05ec44317763e4406a83b280cf2944357863b0682000c3ed801307aa10541d080bd01ba28ac482890b00ce110c544891b15060e044bf83b31e920356087825f02aa188205bc5590a7202da068ca57006a296205fc5390a6e182205ec3d51396105205bc1fd09b209340d08e46816b023c045c29d0791015616583510c320e742728561009301240074047864a09bc15482ff0611004e05a805514b215940458a3d00261d8c2928003000228d452886f90eaa0e9450b8235008e0d0409889ed06d2242c541866b0922025e71e908080ab022c51e8a4100aa0d942d3913680ab000c0008a351482022c51e801314a2285c11a84db1326243c1d48054811702d40018001146a0e9405b875514b2025c0018001146a004c5288a1707ee0d0404584a51456110c7da838901ba055c4ea845b148d022e04b8a1707ee022a05cc59f0932291a05bc003000228d41d280b680db294431d80030e6e0d243f387c512362a3c56f806d0766312c417854f02a2131c26085fa816f29640098a51142e025c1fb8755068208d452080e906de242c5418f29059624145448003000228d43b183892012144c2cd8a47016e28ac20181d10166208205bc1f50416))) (q (q (ReplayFast.packedGroup 6 0x58408c800e802f004c1758169017605f407f81e9000e02dc0e98017012e156c1f2818d0056172404481b50a8e173a05cc2eb016f05a40be80ff03d2093c00b8355001d02be0c685be815309a423140698752004a025c3a30025002e00983a3001500be05d80138d7e00bc175801314b201a4361804b06ca05a40be80ff014a06ac726810b1c4e10640548107116902a606288b4814b05a40be80ff0ab604d4085815880d3004c52c802f05d6285c010816902fa03fc0348177027203e408b855b1b6e03b203ec36100f900be00580210c6e27b405480a5047628f4085802f210102a64f68f37017227b2052c1a3033605fc02ac0f909f100be2ad808c80272004009802f00aa00c4005822b009a288c36189ed189e0d0423d8193120a0604544838f04ba0bac07280e1029e04d40c584cc80d701ac52b405583d2004e018836507560154017800b08f6052c0be83b700250156017803100160d941d580a508f60bac0b4817d01fe005c1f2855b00aa06344b884b70b92115c065816c814b11ec0a582eb02d20604266817d01fe03d414d826b001d00be51186c300620d0400582eb02d2029411580a9019e00bc0eb836d14e6275c0f480e5003604d4071817d0f7a295c0948140815307a4115834105d605a40be81b10aba22d40548a570f3e141451587d921c502a60b4812905260fd40f380ae814b052c297409782d20be451388b50f761ecc09a811f002e07441a2400b801618da042c17d02d205dc07786d9016e1c9200bc0ef0032045a005c3a914b2002c01883f9002e08ac51189ed0682313c53989d7017e295c05280a9147a162c04280b3012d0216167853902ea19540b480850d2e140c18f8543022e023c2b785be817f1f6c28240a987f208ac5118c4f14e6275c05282cf0ec6241456f8341009a05a42b28b3317963a7c3738705010a02a40fe8991017e16c45158c7f08021cba054c09d14e6275c4828adf0fb601340b48e770c82325451585f301ee291c4b88462814b374c0d14017801600c41fc8a2313da02942228a7313ae3bbc054801714ad02a629c8169059e06640a58a3d033e16842a88a46814b00c40058a230682052c4f683f902d2029452b86fd179627440be80ff02ee03bc05b87250db2045400780bf1456057c1b08401048502965118169059e03bc04e81990ab6052c1fc8339037609ac1438053015202940db81978802058c0cb41bb82d20b3c077809d0332156c1fc800f037606de51582cf0fb605a40db89d112362b7c21287a90ea106ee200875c801729640f48031144627b400583fb088a29cc4eb8bcb0dce076a005c14b000e002c0dd41618ffa06b205fc443017d002e005817d065600640b041bb829605a40be80ff01ea003a0b0c17d022a101474b84ca81eb03d40dd817d0032045c195816901fe10540b0819503d607e4029808f04de0a1a076c0ed001d084e04784890979000684780008417133c000420989be000202fc7bf0001000e001805e835306a400040af815e0002013c027000106de0db8000825304a4000420797f2000209dc13b0001081610e800082cf059c00042039f0a0002002c003000907ee124800083e71a2400040bb8176000200fc01f0001073e0e7800081db03b400041ed8f4e00020f4d08d0001079e40b800083cb1bb400041e1881a00020efc3730001076e284800083b30a7c00041d38eda00020e8c2b9000107063c18000837f3d4400041bb87b200020dcc709000106c67768000835b1cd4000407f80fe00020d5c4c90001068e16280008043008400041a18d0e00020cfc42f0001066e27f80008333145c000419184aa00020c7c00310d1062e5308000830f1a9c000418589aa00020c1c1db000105fe1c1800082fb0b34000417b87d200020bbc1b9000105a613d800082bb0e54000415986ce00020a9c433000105461bc8000829f0e64000414b86ba000209fd00f000104e6203800081ef03dc00040438086000209bc2290001006600c8000826717dc000403380660002096c80b000104ae2238000824b125c000411f8782000208dc8c10001046653d8000822f2fbc00041139cba0002088c7690001043e3b0800082173b9c00041098c9e0002080c677000103fe5f6800081f31c3c00040ef8cea0002072c24100010386129800081bb1b1400040d589620002069c71f000103463908000816f12cc00040b38cda000204ec4b900010216337800080f319c400040778cf20002038c64d000101b621f800080d71b1c000406984a2000202ec4a90001011e2568000806f1b240004031808e285c08583a70ad200dc000827b059a2fb46dd8030806f15a401b4031800209ec1668251006219d41ae84cd09660504231405587ca06342ad85c48027000413d8012808f042c36040378002095c175827b059a2fb43b6801909f20f942ad8db701da003a018c00105d609ec1668251037219d414a84b305260c8c39240178dfa0ff45e540138cea12cc28c400787b60002001c65700031afc01880851446000c31b8389008e004c0018637006e077c00b8737006203bc0ac813300da291c0038a2b000214ba003c007142e037400183e1024e277c100400189a600c400381d914a2004c001863703be005c3568737000215f402a890512162a3c56f8957189606fc26389431ac603542fa84490226) (ReplayFast.packedGroup 6 0x64241800c8033285c11b83f900dd004e66d8012801b10540f4832b00ae003400c81d10ed60b84007807b0eb5011e35e857d0072002c8138559008e01cc515403980021f6c22283fb120a29cc5448adf13ae356c01f8038808f00040058a3d0d7a1ac400880828077000404e81f300a61e9413840399cea39947f486988023000439b87db0dfa0fe40088bcb0a3a27442e78adf1ab900ce000826d0ab2081c8148143022213e42ca8acb1f921ea404640318ab240a42df81430b2a01c40728198805f016c20a8247065607a40338b38805301c411e807880370ea44f6800b1e6d004637e83f91b99002e1d483a50d7e000450b800b0052144c0dc840314560d0c04280bd07ee01340088a41006a295c4f680df144608042cd8905121629cc5238a8912362b7c01c88fb0be2006c7c88d690e6e1f9c221826104be20bc0ce83b302aa17ec4bc897712f621c449c889f04661bfc34a401b8016144c0108211035e18bc14840118016144c04980210336015411d400b94b20ea41d28031005e002c00d89ed1482037c2f3803314ae290450b906908f608441eb81710c5e28ac14883c3035e1bf40088140806700c44f68a41005e006c23d853d0b36291c10885ae803700c4005803313da285c06f83fb003500ce018800b0bce2902018c3a50016062c09f87b70aba00c200dc01b195d00c60c28106805f0ea4014c6dd02261b5200dca1713ba243c18e401980361ff4061400b87520e9400540139e1a0002005c01314b227b400c8a1707f21d540148a570dfa002c5208f1114e6275c5e5809503e100a60fe8205020614f41a981e70b8216540f84019942e00bc1bd80010052295c0fe87550d7e017400c87371456336c093402f808e073c2bd84f50ae500a6036835280270ea402780128037058c20081970052065200cc401006e0cac0f4801100ae006427c87fd02c6006c226808a8037000401b82770c660a1c0b280488027002c520401183d200dc069802e801701fc00d813e80031afc000400781aa092c077400581aa092c03b400180620014003815b012600040b480110026002c0088031000e025c002401380620014003815b012600840f78097021613e440d8151064603940b3807503c100460188005000e02243614005800e00c40348a57002628d40008a410022288c52c8033000229040098a35002227b41d38031000229040098a35002227b43e18a59000e01a40968a5705d6288c50b800314560d2c01e86fd062a00940e6892f136e08cc055803b08fa10ac21b88d7000a024402f8f3e807b0a340304033a26a0c0c50b4013874a29641d48001148227b480b89ed142e001c511803102d20b2c00983cf012a244c5358444802700040f889ec8017042c0be8032800f00c431b800b00260ea400340138a26008416f810b14ed001e4f68031001618dc289803514ae021405e8a230002290450b834107ee3c44482890b1236001c51e82271456110c3f381f5033a07140ea803d0a520c5c051400793da002c010800102d207c4172861906a2082400387bc8017036c0058a59014a1f6c31b8a590752288c50b8001148227b400986fd07f2201c54f8f10802707440ed400b94b202940be8a170fb618dc032800b14560f8c0988a230886285c0008a4102d227b47888ff9120a018c523400b942e00045208a591446002c37e83f90166201a005ca171446000452083a100163424009406594b2288c50b87db0f8a18dc0008a41016a0ea44f680b114560f8c6c1859b00ca241205ac0a5142e00045208a590c6e288c37e83f9179602ce4ee890f1e220e22058ca23142e0d040008a410742164c00981da814b18dc05283a9000202a61798a40814b295c19c80310d7a0004520853d0c3608840f389ed0ca241a204bc15b05d600840c685bf0a7612ea049c02101a22062044c15b004205f40a9808908fe2072044c15b05d6008425b82b7031a13e2042c5130042106440e406985260b3c11f80690a7a04dc0c881bc80d301a40b48293047e06840a0406985d605a4149823f0a29018e172842480bf1cc4109405d88f60cac04980b10521012e200801280830a340064031800229042cb85a5148e168c4f6805f147900be02e8076800b0bac196800480571bf4020400b800207a4195800b03bd004e0b1854103f207ac59c80b48017052417040078b22032421d4001809600041d3801280030214003800102160bac005802102d205f4052817702ba06ac0d8811706c200c2003c08505d600042ad81ab0026018c4b88a2b005e05a401584cd142e001c52b804d1446002c034814f146a0974216821505690216034863680c703f4101403186461b940b4817d02b2078a015c55908ce00ac27d8ac31256163c091816c802f02bc09d400b83c20002003c50d021100060258000800b09bc0bd40018002002c52c8a2300620d940028a2b000e295c0348c0d1469001e0038012800b00040058004800f02ec175801302d20a4c1678129052a0aac0a084cd0ab2118c11281e306c603c4650857708ce066427c80b30dc90016003834b05d605a40be80ff000a02140728582800f0d2c1758293059e00160b48295002602ec07f841b01521332000c00b002e288c52c8031000e295c0448a2b00d228d403180130aca05a40be8001000a27740fb4089801602e2015c55b06aa)) (q (ReplayFast.packedGroup 6 0xe00080110031000600980111446285c0118a59000a001c044808b000628ac00583150dfa00940e6892f122626dc115909b14ba11f4215843700f601dc0008777012200ec0228a3d0d22013c0868047005601c412c808f09120722005c0110696022c00a40078022295c0028f93144601ac00380130022295c0178a3d1f26296450b834100460094497800f0066006c01a806900ce29cc3ef806513ae01442f78a470396002a007c01114ae00bc51e800f00a2291a007c01101163e4c0054007805a005a002ca23000a004c52c800f142e0224003803c801f004c50b834100460094014892f13ba3ffc705909b121e021c43b4007802200dc52c8027145615e4015804100b21ee41b08007001d009e0098055142e2d3c0bc8631085a27440248a8912fe012c02e818e800b296452b8a23004e033c002805380ae291a013c01300aa285c0118f8f150224bc539806713ae124473b8809101e04cc3ee87051d8500160358a57007a00140728a230022004c013814100e20f5c50b804d00f201b40f380250abe119c48981ad0f7a42ac8634005944600f40098011009e0f5c02a8a17000a08ac0f481b1189e18c402d856114e628ac023831300fa0d840c480cc807b014c51e402d80da04cc197802c800b004402783d7142e0d04026812b004e13e42af846700ea163c007806100c600141938025050e244c0374015807a005202cc059002900ae0508014805300ac0144003800600a2045c7c300290026004842281130c0c014408785a600a2012c025005102167168028810718e400a408181e600a200dcdfd0051000600d809b000101fe8a3802880f7006c04f40778036235a03acca1002901ce2e5802880df2edc00a40698b2600a2033c88100510196249802880c7048c00a4061828a005202fc2610001017612f800080b7048400a40578b2e00a202ac5d90051014e2d1802880a31664014404f80a20052025c0d9005101260758028808f053400a40458cfa0002021c26d000100ee35880008073006c08e40358bce00a2019c0e9005100c6233855f1399005e00b813301f6010a017c015000208fc29e83b50b5e084413c400580da0374002402d802a00040f48045005a0ac414340299482005e00b801f0051005e00486370062005a014c009002a28d450b802314b200a406782f9007600a4004801514ae00c431b8f9301fa03c410581a500d606c40cc8079031a02bc2d78639028e1e140f640298d7e00545618009002a28d452c8033144600a46068a2b116a06c401781250002002400a87bb0f6e18dc018818304da0ca412c8639006a00e46de8ba719de1d3c0e18f2c807322d408b857a806b1edc45a80790202045c13f8dbc805f00540048637144e081c08c817309f2003c7be808108c205ba014c009002a000450b8341146a29640198023009a18dc01880290aba289c0df809904da28f45398999006a0ca43588369041e291a014c009002a000401888b503a200bc51a8a590066285c011804d0c6e003c105820d039e08f4087802904da28f40a084f90d560ca41518a470e62131401a8a2705ce1eec51584ab0fc210b4063825d133a1a2a01ac009142e0d0451a8a590046026401c8a7301ce035c0c783688067005452b806b00662b0c0d8401782b604ec049855b002a00c401a815b0276005c0c681ff030d00ce45a81f30332045c6eb4031802a0e9c00a8001001228d40248033008e0c540188a590042060c51e80870d6224cc4ab8c9b0dce207c211859d0012005431b8565148e3d0417b83d70359012600a82f9027e28f427d8266808f00240188a59146a06a450b8755038228ac00ec00106820774011842d1fba0d64497825f14d60da4540801d01ae063a019c0090062296431b80198032295a018c01f002a00240198a17146a04b401880cf05f200ee3aa8039850610f2019c0150062033c17c80fd01e2082c0048a3514ae285c3aa806b036210f403c8a73062601b2018c001002a060c51e859d1a5500be04e8dd703b1007e89a801b827a004a00cc3ed0211005600486c28027002451a4011801218da006c00109ee0aea004c3a507520022005c2110b7d00264f6800b147a40c40008009003627b40058a3d04da0ca4840400987521afc00089ed142e002c51e801b04da11bc511800d14b200d405e80850a2600240dc8a57080628ac00084430fce1cdc1fb804d063a055c4ea8905148e043456f882f0bda1632006c001142e288c4f6800b147a006c136800d002207f401c85a114ae291c00980a901821632009c5950b0e079c0fd4011801a288c4f6800b147a285c00d8015007200441bd8013003228ac017804b03a10046000800b147a1ac44f69081001600441958415006500560068801142e288c4f6800b147a00c422289051512168452380a90002295c19c801b00d6007c511800b04da00ec00a8a2b084e2eec351810d15ce16340e3859508da079c7ab84f8802b006c00a8b390a8616aa00ac01b0672007c0058559171e16ac08d85bf2052041c2a1808d0b02005426884f88077295c19c806b001607a4036813300861a5c2a1803a806300344f6800b003602a452b806b001628f40189080801b288c4f6800b147a285c00d86bd001a07f401cc5a1007100360058a3d13da420400d86bd144627b450b857d0072011c1bd80131456) (q (ReplayFast.packedGroup 3 0x42a001c01300220004002815b0042288c50b8023015a00cc00180430016291c10880a7035d002e00180511479000e000800500061d8c008815b00422064085800d031a1eac3d685bf0b920614041816b12fa06c412c400780220004002815b0042079440c400580a6004c0018a1714460d040028315010a00042be800b000e28aa005c0130006285c5118341000a0c540428023009a10b452e892d125e24d4544891b14d6261415a838d00fe020402e805f14da21b408288af036601cc01c803f034e189c1d983af0a421fac09740078022103c010881f0216058c0184005802600040f28a17144606a400e877b1455) (ReplayFast.packedGroup 0 0x1f0d7e00440008021000a056c0dc8007000600240458819015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h60 h64 h84 h92 h110 h122 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z803,Z4001,Z803,Z803⟩,Z1529,(R Z2408 u39 39)⟩,⟨⟨(R u7 Z304 7),Z3333,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u84 Z1011 84) 92),(R u92 Z1638 92),Z2610⟩,⟨⟨Z484,Z3547,Z484,Z484⟩,(R u71 Z1171 71),(R u37 Z1909 37),Z2770⟩,⟨⟨Z677,Z3757,Z677,Z677⟩,Z1353,Z2183,Z2897⟩⟩,⟨⟨⟨Z61,(R (R Z3210 u110 110) u122 122),Z61,Z61⟩,⟨(R u65 Z845 65),Z4046,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1546,(R u44 Z2442 44)⟩,⟨⟨(R u7 Z344 7),Z3388,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,Z1732,Z2642⟩,⟨⟨Z523,Z3596,Z523,Z523⟩,Z1210,Z2025,Z2796⟩,⟨⟨(R u7 Z710 7),Z3800,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u92 Z1426 92),(R u44 Z2232 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z178,Z3257,Z178,Z178⟩,⟨(R u84 Z894 84),(R (R Z4137 u60 60) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1565,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z415 65),Z3443,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1097,(R Z1763 u97 97),(R u84 Z2680 84)⟩,⟨⟨(R Z567 u28 28),Z3644,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1239 57),Z2056,(R Z2829 u39 39)⟩,⟨⟨(R u71 Z746 71),Z3833,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1479,(R u101 Z2316 101),(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z264,Z3310,Z264,Z264⟩,Z935,Z1595,Z2560⟩,⟨⟨Z454,Z3489,Z454,Z454⟩,Z1128,(R Z1866 u108 108),(R u101 Z2742 101)⟩,⟨⟨Z632,Z3703,Z632,Z632⟩,(R u121 Z1280 121),(R u121 Z2106 121),(R Z2858 u103 103)⟩,⟨⟨Z776,Z3881,Z776,Z776⟩,Z1506,Z2345,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3181 u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,Z4013,Z809,Z809⟩,Z1533,Z2414⟩,⟨⟨(R u71 Z320 71),Z3341,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,Z1646,Z2618⟩,⟨⟨Z488,Z3566,Z488,Z488⟩,Z1177,(R u37 Z1914 37),Z2780⟩,⟨⟨Z681,Z3774,Z681,Z681⟩,(R Z1362 u28 28),Z2214,Z2907⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3234 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z4057,Z859,Z859⟩,Z1552,Z2470⟩,⟨⟨(R u71 Z365 71),Z3401,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1064,Z1750,Z2646⟩,⟨⟨Z538,Z3612,Z538,Z538⟩,Z1217,Z2030,Z2800⟩,⟨⟨(R u7 Z719 7),Z3809,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u92 (R u84 Z1437 84) 92),(R u44 Z2241 44),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3261,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z901 84),Z4147,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1572,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z427 65),Z3451,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1102,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u84 Z2689 84)⟩,⟨⟨(R u92 Z584 92),Z3654,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u57 Z1248 57),(R Z2061 u103 103),Z2833⟩,⟨⟨Z754,Z3854,Z754,Z754⟩,Z1494,(R Z2325 u110 110),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3317,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z945 84),Z1603,(R Z2566 u58 58)⟩,⟨⟨Z459,Z3503,Z459,Z459⟩,(R u7 Z1137 7),(R Z1870 u108 108),Z2754⟩,⟨⟨Z641,Z3713,Z641,Z641⟩,(R (R Z1310 u28 28) u58 58),(R u44 Z2119 44),Z2863⟩,⟨⟨Z785,Z3886,Z785,Z785⟩,Z1510,Z2349,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3186,Z35,Z35⟩,⟨(R u1 Z817 1),Z4017,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1538,Z2421⟩,⟨⟨Z334,Z3359,Z334,Z334⟩,Z1038,Z1712,Z2623⟩,⟨⟨Z497,Z3572,Z497,Z497⟩,Z1191,(R u101 Z1934 101),Z2786⟩,⟨⟨Z699,Z3780,Z699,Z699⟩,(R Z1366 u28 28),(R Z2220 u108 108),Z2911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3239,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,Z4071,Z873,Z873⟩,Z1556,(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z386,Z3425,Z386,Z386⟩,(R Z1075 u69 69),Z1754,Z2653⟩,⟨⟨(R Z545 u67 67),Z3616,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1222,(R Z2036 u39 39),Z2806⟩,⟨⟨(R u7 Z725 7),Z3824,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1469,(R u37 Z2278 37),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3293,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z905 84),(R (R Z4155 u60 60) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1583,(R u121 Z2529 121)⟩,⟨⟨Z441,Z3458,Z441,Z441⟩,Z1112,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u37 Z2706 37)⟩,⟨⟨Z602,Z3666,Z602,Z602⟩,(R u57 Z1254 57),(R u57 Z2074 57),Z2839⟩,⟨⟨Z765,Z3873,Z765,Z765⟩,Z1498,Z2335,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z287,Z3322,Z287,Z287⟩,(R u84 Z952 84),Z1608,(R Z2589 u122 122)⟩,⟨⟨Z470,Z3521,Z470,Z470⟩,(R u7 Z1145 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2760⟩,⟨⟨(R Z651 u69 69),Z3739,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1314 u28 28) u58 58),(R Z2142 u58 58),(R Z2880 u64 64)⟩,⟨⟨Z794,Z3964,Z794,Z794⟩,Z1514,Z2385,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z3205 u110 110) u122 122),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),Z4034,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1542,(R Z2432 u103 103)⟩,⟨⟨(R u7 Z338 7),Z3382,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1049 u5 5),Z1727,Z2636⟩,⟨⟨Z509,Z3579,Z509,Z509⟩,Z1202,(R u101 Z1941 101),Z2792⟩,⟨⟨(R Z703 u110 110),Z3787,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1393,(R u44 Z2225 44),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z154,Z3247,Z154,Z154⟩,⟨Z884,Z4105,Z884,Z884⟩,Z1560,Z2488⟩,⟨⟨(R u1 Z396 1),Z3433,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1080,Z1758,Z2674⟩,⟨⟨(R u44 Z553 44),Z3620,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u84 Z1226 84),Z2052,Z2813⟩,⟨⟨(R u71 Z739 71),Z3828,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1473,(R u37 Z2291 37),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z259,Z3300,Z259,Z259⟩,⟨Z909,(R (R Z4165 u60 60) u124 124),Z909,Z909⟩,Z1590,Z2545⟩,⟨⟨Z450,Z3471,Z450,Z450⟩,Z1124,Z1845,(R u101 Z2729 101)⟩,⟨⟨(R Z625 u5 5),Z3689,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1274 121),(R u121 Z2093 121),Z2847⟩,⟨⟨Z771,Z3877,Z771,Z771⟩,Z1502,Z2341,Z3105⟩⟩,⟨⟨⟨Z291,Z3326,Z291,Z291⟩,(R u92 (R u84 Z998 84) 92),(R (R Z1629 u28 28) u64 64),(R Z2593 u122 122)⟩,⟨⟨Z477,Z3530,Z477,Z477⟩,(R u71 Z1163 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2766⟩,⟨⟨Z665,Z3753,Z665,Z665⟩,(R u92 Z1328 92),(R (R Z2168 u110 110) u122 122),(R Z2884 u64 64)⟩,⟨⟨Z798,Z3976,Z798,Z798⟩,Z1518,Z2398,(R u121 Z3144 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3166,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,Z4002,Z804,Z804⟩,Z1530,Z2409⟩,⟨⟨(R u7 Z305 7),Z3334,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 (R u84 Z1014 84) 92),(R u92 Z1639 92),Z2613⟩,⟨⟨Z485,Z3551,Z485,Z485⟩,(R u71 Z1172 71),(R u37 Z1910 37),Z2771⟩,⟨⟨Z678,Z3759,Z678,Z678⟩,Z1355,Z2188,Z2900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R (R Z4047 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1547,(R u44 Z2446 44)⟩,⟨⟨Z360,Z3390,Z360,Z360⟩,Z1056,(R Z1734 u33 33),Z2643⟩,⟨⟨Z526,Z3609,Z526,Z526⟩,Z1212,Z2027,Z2797⟩,⟨⟨(R u7 Z713 7),Z3801,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u92 (R u84 Z1428 84) 92),(R u44 Z2234 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3258,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z895,Z4138,Z895,Z895⟩,Z1566,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z418 65),Z3445,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1098,Z1765,(R u84 Z2683 84)⟩,⟨⟨Z573,Z3645,Z573,Z573⟩,(R u57 Z1242 57),Z2057,(R Z2830 u39 39)⟩,⟨⟨(R u71 Z748 71),Z3835,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1485,(R u101 Z2317 101),(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z266,(R Z3313 u124 124),Z266,Z266⟩,(R (R Z938 u3 3) u20 20),Z1597,(R Z2562 u58 58)⟩,⟨⟨Z455,Z3491,Z455,Z455⟩,Z1129,Z1867,(R u101 Z2745 101)⟩,⟨⟨Z635,Z3706,Z635,Z635⟩,Z1282,(R u121 Z2109 121),Z2859⟩,⟨⟨Z777,Z3882,Z777,Z777⟩,Z1507,Z2346,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3182 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,(R (R Z4014 u60 60) u124 124),Z810,Z810⟩,Z1534,Z2415⟩,⟨⟨(R u71 Z321 71),Z3351,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u92 Z1649 92),Z2619⟩,⟨⟨Z490,Z3568,Z490,Z490⟩,Z1182,(R u37 Z1915 37),Z2781⟩,⟨⟨Z683,Z3775,Z683,Z683⟩,(R Z1363 u28 28),(R Z2217 u108 108),Z2908⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3235 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z4062 u60 60) u124 124),Z864,Z864⟩,Z1553,Z2471⟩,⟨⟨(R u71 Z368 71),Z3412,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1067,Z1751,Z2647⟩,⟨⟨(R Z540 u67 67),Z3613,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u84 Z1219 84),Z2031,Z2802⟩,⟨⟨(R u7 Z720 7),Z3816,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R u92 Z1443 92) u124 124),(R (R u44 Z2244 44) u60 60),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3262,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z902 84),(R (R Z4150 u60 60) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1579,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z430 65),Z3452,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1106,Z1799,(R u84 Z2692 84)⟩,⟨⟨(R u92 Z586 92),Z3661,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u57 Z1250 57),Z2064,Z2834⟩,⟨⟨Z758,Z3861,Z758,Z758⟩,Z1495,Z2330,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3318,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u84 Z947 84),Z1604,(R Z2567 u58 58)⟩,⟨⟨Z460,Z3505,Z460,Z460⟩,(R u7 Z1139 7),(R u37 Z1875 37),Z2755⟩,⟨⟨Z644,Z3716,Z644,Z644⟩,(R (R Z1311 u28 28) u58 58),Z2124,Z2866⟩,⟨⟨Z787,Z3945,Z787,Z787⟩,Z1511,Z2351,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z819 1),Z4019,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1539,Z2424⟩,⟨⟨(R u7 Z335 7),Z3372,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1041,Z1723,Z2626⟩,⟨⟨Z499,Z3574,Z499,Z499⟩,Z1196,(R u101 Z1935 101),Z2788⟩,⟨⟨(R Z700 u110 110),Z3783,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1367,(R Z2221 u108 108),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3241,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z881,Z4075,Z881,Z881⟩,Z1557,(R Z2485 u110 110)⟩,⟨⟨Z387,Z3427,Z387,Z387⟩,Z1076,Z1755,Z2659⟩,⟨⟨Z546,Z3617,Z546,Z546⟩,Z1223,Z2048,Z2807⟩,⟨⟨Z728,Z3825,Z728,Z728⟩,Z1470,(R u37 Z2281 37),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3294,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z906 84),Z4157,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1586,(R u121 Z2532 121)⟩,⟨⟨Z443,Z3460,Z443,Z443⟩,Z1113,Z1818,(R u37 Z2710 37)⟩,⟨⟨Z605,Z3668,Z605,Z605⟩,(R u121 Z1268 121),(R u57 Z2076 57),Z2841⟩,⟨⟨Z768,Z3874,Z768,Z768⟩,Z1499,Z2336,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z288,Z3323,Z288,Z288⟩,Z958,Z1614,Z2590⟩,⟨⟨Z472,Z3524,Z472,Z472⟩,(R u7 Z1146 7),(R u101 Z1891 101),Z2762⟩,⟨⟨Z652,Z3746,Z652,Z652⟩,Z1320,(R (R (R Z2164 u108 108) u110 110) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z795,Z3965,Z795,Z795⟩,Z1515,Z2388,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3206 u122 122),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z830 1),Z4041,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1543,(R Z2434 u103 103)⟩,⟨⟨(R u7 Z340 7),Z3384,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1050,Z1728,Z2637⟩,⟨⟨Z512,Z3589,Z512,Z512⟩,(R Z1203 u20 20),(R Z1957 u110 110),Z2793⟩,⟨⟨(R Z704 u110 110),Z3789,(R Z704 u110 110),(R Z704 u110 110)⟩,(R u92 (R u84 Z1422 84) 92),(R u44 Z2227 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z156,Z3251,Z156,Z156⟩,⟨(R Z887 u20 20),Z4106,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1562,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z398 1),Z3434,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1083,(R Z1760 u97 97),Z2676⟩,⟨⟨(R u44 Z555 44),Z3632,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u84 Z1227 84),Z2053,Z2815⟩,⟨⟨(R u71 Z740 71),Z3829,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1474,(R u37 Z2294 37),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z261,Z3304,Z261,Z261⟩,⟨Z910,(R (R Z4166 u60 60) u124 124),Z910,Z910⟩,Z1591,Z2548⟩,⟨⟨Z451,Z3477,Z451,Z451⟩,Z1125,Z1850,(R u101 Z2732 101)⟩,⟨⟨Z628,Z3690,Z628,Z628⟩,(R u121 Z1276 121),(R u121 Z2096 121),Z2850⟩,⟨⟨Z772,Z3878,Z772,Z772⟩,Z1503,Z2342,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z293,Z3327,Z293,Z293⟩,(R u92 (R u84 Z1001 84) 92),(R (R Z1631 u28 28) u64 64),Z2594⟩,⟨⟨Z479,Z3531,Z479,Z479⟩,(R u71 Z1165 71),Z1905,Z2767⟩,⟨⟨Z673,Z3754,Z673,Z673⟩,Z1331,(R (R (R Z2169 u108 108) u110 110) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z799,(R (R Z3977 u60 60) u124 124),Z799,Z799⟩,Z1519,(R Z2404 u39 39),(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3179 u58 58) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z805,Z4009,Z805,Z805⟩,Z1531,Z2411⟩,⟨⟨(R u7 Z314 7),Z3337,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u92 (R u84 Z1016 84) 92),Z1642,Z2615⟩,⟨⟨Z486,Z3563,Z486,Z486⟩,(R u71 Z1174 71),(R u37 Z1912 37),Z2773⟩,⟨⟨Z679,Z3762,Z679,Z679⟩,Z1358,Z2196,Z2901⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3232 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z4049,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1548,(R u44 Z2448 44)⟩,⟨⟨(R u71 Z361 71),Z3395,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1058,(R Z1735 u33 33),Z2644⟩,⟨⟨Z529,Z3610,Z529,Z529⟩,(R u84 Z1213 84),Z2028,Z2798⟩,⟨⟨(R u7 Z714 7),Z3805,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u92 (R u84 Z1431 84) 92),(R u44 Z2236 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3259,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z897,Z4141,Z897,Z897⟩,Z1568,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z421 65),Z3446,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1100,Z1773,Z2685⟩,⟨⟨(R u92 Z578 92),Z3647,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u57 Z1244 57),(R Z2059 u103 103),(R Z2831 u39 39)⟩,⟨⟨(R u71 Z749 71),Z3837,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1487,(R u101 Z2320 101),(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z267,(R Z3315 u124 124),Z267,Z267⟩,(R (R Z940 u3 3) u20 20),Z1598,(R Z2563 u58 58)⟩,⟨⟨Z456,Z3500,Z456,Z456⟩,(R u7 Z1132 7),(R Z1868 u108 108),Z2748⟩,⟨⟨Z637,Z3708,Z637,Z637⟩,Z1288,Z2117,Z2860⟩,⟨⟨Z778,Z3883,Z778,Z778⟩,Z1508,Z2347,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3183 u58 58),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4015,Z811,Z811⟩,Z1535,Z2418⟩,⟨⟨(R u71 Z330 71),Z3352,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,(R u92 Z1651 92),Z2620⟩,⟨⟨Z493,Z3569,Z493,Z493⟩,Z1184,Z1931,Z2783⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,(R Z1364 u28 28),(R Z2218 u108 108),Z2909⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3236 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,Z4063,Z869,Z869⟩,Z1554,(R (R Z2482 u108 108) u110 110)⟩,⟨⟨(R u71 Z369 71),Z3415,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1070 u69 69),Z1752,Z2648⟩,⟨⟨(R Z541 u67 67),Z3614,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u84 Z1220 84),(R Z2033 u39 39),Z2803⟩,⟨⟨(R u7 Z722 7),Z3820,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1447,(R (R u44 Z2247 44) u60 60),(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z185,Z3263,Z185,Z185⟩,⟨(R u84 Z903 84),Z4152,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1581,(R u121 Z2523 121)⟩,⟨⟨Z436,Z3454,Z436,Z436⟩,Z1109,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2700⟩,⟨⟨(R Z594 u108 108),Z3663,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u57 Z1251 57),(R u57 Z2067 57),Z2836⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,Z1496,Z2332,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z284,Z3319,Z284,Z284⟩,(R u84 Z948 84),Z1605,Z2586⟩,⟨⟨Z462,Z3506,Z462,Z462⟩,(R u7 Z1141 7),(R u37 Z1876 37),Z2757⟩,⟨⟨(R Z646 u69 69),Z3727,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1312 u28 28) u58 58),(R u44 Z2128 44),Z2869⟩,⟨⟨Z788,(R (R Z3957 u60 60) u124 124),Z788,Z788⟩,Z1512,Z2382,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3193,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z821 1),Z4025,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1540,Z2427⟩,⟨⟨(R u7 Z336 7),Z3373,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1044 u5 5),Z1724,Z2627⟩,⟨⟨Z500,Z3575,Z500,Z500⟩,Z1197,(R u101 Z1937 101),Z2790⟩,⟨⟨(R Z701 u110 110),Z3784,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u92 Z1373 92),Z2222,(R u57 Z2920 57)⟩⟩,⟨⟨⟨Z87,Z3245,Z87,Z87⟩,⟨Z882,(R (R Z4076 u60 60) u124 124),Z882,Z882⟩,Z1558,(R Z2486 u108 108)⟩,⟨⟨(R u1 Z389 1),Z3428,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1078,Z1756,(R (R Z2672 u20 20) u60 60)⟩,⟨⟨Z547,Z3618,Z547,Z547⟩,Z1224,Z2049,Z2808⟩,⟨⟨(R u71 Z733 71),Z3826,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1471,(R u37 Z2285 37),(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z247,Z3298,Z247,Z247⟩,⟨Z907,(R (R Z4159 u60 60) u124 124),Z907,Z907⟩,Z1588,(R Z2537 u97 97)⟩,⟨⟨Z444,Z3467,Z444,Z444⟩,Z1121,(R u44 Z1836 44),(R u37 Z2716 37)⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,(R u121 Z1270 121),(R u57 Z2080 57),Z2843⟩,⟨⟨Z769,Z3875,Z769,Z769⟩,Z1500,Z2339,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z289,Z3324,Z289,Z289⟩,Z961,(R Z1627 u28 28),(R Z2591 u122 122)⟩,⟨⟨Z473,Z3525,Z473,Z473⟩,(R u7 Z1148 7),(R u101 Z1892 101),Z2764⟩,⟨⟨Z653,Z3749,Z653,Z653⟩,Z1322,(R (R (R Z2166 u108 108) u110 110) u122 122),Z2882⟩,⟨⟨Z796,Z3972,Z796,Z796⟩,Z1516,Z2392,(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3207 u110 110) u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z833,Z4042,Z833,Z833⟩,Z1544,Z2435⟩,⟨⟨(R u7 Z342 7),Z3385,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1051,Z1729,Z2639⟩,⟨⟨(R Z515 u3 3),Z3591,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1205 u20 20),Z2011,Z2794⟩,⟨⟨Z705,Z3792,Z705,Z705⟩,(R u92 Z1423 92),(R u44 Z2228 44),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z159,Z3252,Z159,Z159⟩,⟨(R u84 Z891 84),(R (R Z4111 u60 60) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1563,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z402 1),Z3437,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1088,(R Z1761 u97 97),(R u84 Z2677 84)⟩,⟨⟨(R u44 Z559 44),Z3635,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1228,Z2054,Z2817⟩,⟨⟨(R u71 Z742 71),Z3830,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1475,(R u37 Z2296 37),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨Z262,Z3305,Z262,Z262⟩,Z917,Z1592,Z2553⟩,⟨⟨Z452,Z3486,Z452,Z452⟩,Z1126,Z1851,(R u101 Z2736 101)⟩,⟨⟨Z629,Z3696,Z629,Z629⟩,(R u121 Z1277 121),(R u121 Z2100 121),(R Z2855 u103 103)⟩,⟨⟨Z774,Z3879,Z774,Z774⟩,Z1504,Z2343,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3328,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 (R u84 Z1004 84) 92),(R (R Z1632 u28 28) u64 64),Z2601⟩,⟨⟨Z481,Z3534,Z481,Z481⟩,(R u71 Z1167 71),(R u37 Z1906 37),Z2768⟩,⟨⟨Z675,Z3755,Z675,Z675⟩,(R Z1339 u122 122),Z2170,Z2886⟩,⟨⟨Z800,Z3978,Z800,Z800⟩,Z1520,(R Z2406 u39 39),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z3180 u58 58) u64 64),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z807,Z4010,Z807,Z807⟩,Z1532,Z2412⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3339,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z1019 84),(R u92 Z1644 92),Z2616⟩,⟨⟨Z487,Z3564,Z487,Z487⟩,(R u71 Z1175 71),(R u37 Z1913 37),Z2776⟩,⟨⟨Z680,Z3763,Z680,Z680⟩,Z1360,Z2207,Z2906⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3233 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z4050,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1551,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z362 71),Z3397,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1060,Z1749,Z2645⟩,⟨⟨Z535,Z3611,Z535,Z535⟩,(R u84 Z1215 84),Z2029,Z2799⟩,⟨⟨(R u7 Z716 7),Z3806,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u92 (R u84 Z1434 84) 92),(R u44 Z2238 44),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨Z182,Z3260,Z182,Z182⟩,⟨Z899,(R (R Z4144 u60 60) u124 124),Z899,Z899⟩,Z1569,(R Z2511 u33 33)⟩,⟨⟨(R u65 Z424 65),Z3449,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1101,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u84 Z2686 84)⟩,⟨⟨Z583,Z3651,Z583,Z583⟩,(R u57 Z1245 57),(R Z2060 u103 103),(R Z2832 u39 39)⟩,⟨⟨(R u71 Z751 71),Z3841,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1490,(R u101 Z2322 101),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3316 u124 124),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z944 84),Z1600,(R Z2565 u58 58)⟩,⟨⟨Z457,Z3501,Z457,Z457⟩,(R u7 Z1135 7),(R Z1869 u108 108),Z2753⟩,⟨⟨Z638,Z3710,Z638,Z638⟩,Z1305,(R u44 Z2118 44),Z2862⟩,⟨⟨Z780,Z3884,Z780,Z780⟩,Z1509,Z2348,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z3184 u58 58) u64 64),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u1 Z814 1),Z4016,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1536,Z2420⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3353,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1032,Z1656,Z2621⟩,⟨⟨Z496,Z3570,Z496,Z496⟩,Z1186,(R u101 Z1932 101),Z2784⟩,⟨⟨Z690,Z3778,Z690,Z690⟩,(R Z1365 u28 28),(R Z2219 u108 108),Z2910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3237,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,Z4070,Z871,Z871⟩,Z1555,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨(R u71 Z370 71),Z3424,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1072 u69 69),Z1753,Z2650⟩,⟨⟨(R Z544 u67 67),Z3615,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u84 Z1221 84),(R Z2034 u39 39),Z2804⟩,⟨⟨(R u7 Z723 7),Z3823,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1468,Z2276,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3292,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z904 84),Z4154,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1582,(R u121 Z2525 121)⟩,⟨⟨Z440,Z3456,Z440,Z440⟩,Z1111,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2703 37)⟩,⟨⟨Z599,Z3665,Z599,Z599⟩,(R u57 Z1253 57),(R u57 Z2070 57),Z2837⟩,⟨⟨Z764,Z3868,Z764,Z764⟩,Z1497,Z2333,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z285,Z3321,Z285,Z285⟩,(R u84 Z950 84),Z1606,(R Z2588 u122 122)⟩,⟨⟨Z467,Z3519,Z467,Z467⟩,(R u7 Z1143 7),(R u37 Z1885 37),Z2758⟩,⟨⟨(R Z647 u69 69),Z3732,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1313 u58 58),(R u44 Z2130 44),Z2875⟩,⟨⟨Z791,Z3961,Z791,Z791⟩,Z1513,Z2383,(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3199,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R (R Z4031 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1541,(R Z2430 u103 103)⟩,⟨⟨(R u7 Z337 7),Z3380,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1046 u5 5),Z1726,Z2632⟩,⟨⟨Z503,Z3577,Z503,Z503⟩,Z1198,(R u101 Z1938 101),Z2791⟩,⟨⟨(R Z702 u110 110),Z3786,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u92 Z1375 92),(R u44 Z2224 44),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z141,Z3246,Z141,Z141⟩,⟨Z883,Z4077,Z883,Z883⟩,Z1559,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨(R u1 Z392 1),Z3430,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1079,Z1757,(R (R Z2673 u20 20) u60 60)⟩,⟨⟨(R u44 Z550 44),Z3619,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u84 Z1225 84),Z2051,Z2811⟩,⟨⟨(R u71 Z736 71),Z3827,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1472,(R u37 Z2290 37),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z258,Z3299,Z258,Z258⟩,⟨Z908,(R (R Z4162 u60 60) u124 124),Z908,Z908⟩,Z1589,Z2541⟩,⟨⟨Z446,Z3469,Z446,Z446⟩,Z1123,Z1841,Z2722⟩,⟨⟨(R Z621 u5 5),Z3677,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1271 121),(R Z2086 u33 33),Z2845⟩,⟨⟨Z770,Z3876,Z770,Z770⟩,Z1501,Z2340,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z290,Z3325,Z290,Z290⟩,(R Z969 u67 67),(R (R Z1628 u28 28) u64 64),(R Z2592 u122 122)⟩,⟨⟨Z476,Z3528,Z476,Z476⟩,(R u7 Z1149 7),(R u101 Z1901 101),Z2765⟩,⟨⟨Z659,Z3752,Z659,Z659⟩,(R u92 Z1326 92),(R (R Z2167 u108 108) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z797,Z3973,Z797,Z797⟩,Z1517,Z2394,(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3209 u110 110) u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4043,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1545,(R u44 Z2436 44)⟩,⟨⟨(R u7 Z343 7),Z3386,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1053,Z1730,Z2641⟩,⟨⟨(R Z519 u3 3),Z3593,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u84 Z1209 84),Z2023,Z2795⟩,⟨⟨(R u7 Z707 7),Z3795,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u92 (R u84 Z1425 84) 92),(R u44 Z2230 44),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3253,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u84 Z892 84),Z4132,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1564,(R u57 Z2497 57)⟩,⟨⟨Z410,Z3439,Z410,Z410⟩,Z1092,(R Z1762 u97 97),Z2679⟩,⟨⟨(R u44 Z561 44),Z3641,(R u44 Z561 44),(R u44 Z561 44)⟩,Z1235,Z2055,Z2824⟩,⟨⟨(R u71 Z745 71),Z3832,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1476,Z2299,Z2999⟩⟩,⟨⟨⟨Z263,Z3306,Z263,Z263⟩,Z932,Z1594,Z2554⟩,⟨⟨Z453,Z3488,Z453,Z453⟩,Z1127,(R Z1865 u108 108),(R u101 Z2738 101)⟩,⟨⟨Z631,Z3701,Z631,Z631⟩,(R u121 Z1279 121),(R u121 Z2102 121),(R Z2856 u103 103)⟩,⟨⟨Z775,Z3880,Z775,Z775⟩,Z1505,Z2344,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3331,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u84 Z1005 84) 92),(R u92 Z1633 92),Z2607⟩,⟨⟨Z483,Z3545,Z483,Z483⟩,(R u71 Z1169 71),(R u37 Z1907 37),Z2769⟩,⟨⟨Z676,Z3756,Z676,Z676⟩,Z1341,(R u44 Z2177 44),Z2888⟩,⟨⟨Z802,Z3979,Z802,Z802⟩,Z1528,(R Z2407 u39 39),Z3155⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
