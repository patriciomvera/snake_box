import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2475751 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 20669964338) (lf 6913024035) (lf 3227973)) (node (lf 1237139) (lf 680003) (lf 68726792478821) (lf 1105972)) (node (lf 12819112095) (lf 1843409) (lf 9224480056518695862450) (lf 11543150636)) (node (lf 8560118009301034123400) (lf 6241869851) (lf 3252619) (lf 15033983072))) (node (node (lf 1630343) (lf 105015642742935) (lf 15369789637) (lf 3359063)) (node (lf 47830433718291) (lf 15503909063) (lf 13503584176538449985582) (lf 16912449543)) (node (lf 123705863954589) (lf 48933972369477) (lf 16577781975) (lf 1597492)) (node (lf 1450157) (lf 123709890977949) (lf 3211535) (lf 15435874383))) (node (node (lf 9887797121270329483268) (lf 16980074669) (lf 135805726941383) (lf 3178861)) (node (lf 18143619768329) (lf 1925325) (lf 15906709681) (lf 125354526933016)) (node (lf 15369347235) (lf 103367511432038939215151174) (lf 17114816731) (lf 117659958689846)) (node (lf 12819226791) (lf 1826911) (lf 3391773) (lf 139652339056726))) (node (node (lf 3288473609) (lf 96114251527134608856825886) (lf 15638257833) (lf 3424633)) (node (lf 837756402579759250) (lf 13758931085) (lf 13651140118577370775602) (lf 139648446742556)) (node (lf 127005875298467) (lf 5973401625) (lf 140203773386943) (lf 548928)) (node (lf 1466419) (lf 123710025212121) (lf 3408183) (lf 1466419)))) (node (node (node (lf 1597587) (lf 20669964338) (lf 15772475619) (lf 3342663)) (node (lf 10403111059) (lf 1728707) (lf 15906726117) (lf 1105984)) (node (lf 14966579355) (lf 1728595) (lf 138554908639444) (lf 13087637548)) (node (lf 58827831894059) (lf 16846151899) (lf 3449251) (lf 16912449603))) (node (node (lf 9739988966106397196292) (lf 9076626847213796245654) (lf 16443547845) (lf 3277149)) (node (lf 47832447049751) (lf 15638143175) (lf 17114718439) (lf 92369177608216)) (node (lf 123705863905425) (lf 1531272257522516036) (lf 860249) (lf 14362001460)) (node (lf 4228259887) (lf 139103322218709) (lf 3326223) (lf 17046683727))) (node (node (lf 1187975) (lf 16912957612) (lf 9076843046387410583718) (lf 3244399)) (node (lf 1261056276323049480) (lf 1925315) (lf 130857723101360) (lf 92369446043676)) (node (lf 15302230178) (lf 135804653068487) (lf 8389615725) (lf 138550679928886)) (node (lf 1450033) (lf 123710025195679) (lf 3408169) (lf 139653010145376))) (node (node (lf 11879456909) (lf 140200551866543) (lf 15638241449) (lf 3539321)) (node (lf 10805813403) (lf 647239) (lf 2007251) (lf 102265856147496)) (node (lf 26940786663433) (lf 6510288921) (lf 1148555359906676926) (lf 14227767360)) (node (lf 3557187603) (lf 123710025179297) (lf 3359035) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 11437260579116744491030) (lf 57731139264581) (lf 3342667)) (node (lf 14295474329) (lf 11953868503918561476612) (lf 15906676941) (lf 14227767303)) (node (lf 18144022470681) (lf 102157552558725185994768402) (lf 974935) (lf 123156845821996)) (node (lf 1053937981860438178) (lf 51133398294557) (lf 3383707) (lf 14227767375))) (node (node (lf 11342585993) (lf 12416630936) (lf 57731273252903) (lf 3391845)) (node (lf 118207768879251) (lf 1044949476048404616) (lf 140203773485231) (lf 102264782405656)) (node (lf 1368227) (lf 16443449557) (lf 8523833403) (lf 16912449588)) (node (lf 7449468967) (lf 139103322218653) (lf 3277079) (lf 125358553464916))) (node (node (lf 1302663) (lf 35738356244535) (lf 7047274597) (lf 3482023)) (node (lf 7969822190145161576584) (lf 6241755205) (lf 974931) (lf 13087506460)) (node (lf 56628003282983) (lf 9076770979996205891734) (lf 16980484317) (lf 13893058618)) (node (lf 26941055115281) (lf 140202699612375) (lf 3457325) (lf 138553901154406))) (node (node (lf 14026940553) (lf 860289795624386718) (lf 7449960547) (lf 3416479)) (node (lf 1810589) (lf 1695943) (lf 2023635) (lf 13892911144)) (node (lf 1333122667058085896) (lf 15101272279) (lf 1040481) (lf 15435874368)) (node (lf 3959840803) (lf 1013431976714698912) (lf 3350935) (lf 3959840803)))) (node (node (node (lf 581639) (lf 11437512784544503480342) (lf 1603338648727339076) (lf 3424597)) (node (lf 14228357272) (lf 125908377247941) (lf 15906480301) (lf 15033171975)) (node (lf 35736342732817) (lf 14430134419) (lf 7986667575) (lf 139649520484396)) (node (lf 1351139265060642828) (lf 68725718556701) (lf 3326217) (lf 15033172047))) (node (node (lf 24740957921293) (lf 11585104751532957909018) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 118209782210711) (lf 876635) (lf 16040960209) (lf 13892780056)) (node (lf 11476983971) (lf 9003002018649834406084) (lf 16980599019) (lf 13087719478)) (node (lf 12819243183) (lf 8265136760400524181660) (lf 3424537) (lf 123159664394326))) (node (node (lf 1695919) (lf 35738356211743) (lf 15638257893) (lf 3539315)) (node (lf 50029725442067) (lf 14832771277) (lf 1007667) (lf 123155772080156)) (node (lf 100617059377319) (lf 53332287348821) (lf 8523833407) (lf 125356808634426)) (node (lf 11879686313) (lf 1843297) (lf 3473717) (lf 11879686313))) (node (node (lf 7674638256168252833928) (lf 4362477601) (lf 16846266603) (lf 10201653272)) (node (lf 6375858207) (lf 1712333) (lf 2056371) (lf 125355600674856)) (node (lf 15637749927) (lf 123709622493337) (lf 794689) (lf 14227767363)) (node (lf 12282388627) (lf 6913040483) (lf 3522881) (lf 12282388627))))) (node (node (node (node (lf 1204359) (lf 20669964338) (lf 15504023779) (lf 3162439)) (node (lf 1269907) (lf 811075) (lf 59930565189677) (lf 12214919222)) (node (lf 14966595743) (lf 15101206673) (lf 16980549861) (lf 100067101294636)) (node (lf 32438747504683) (lf 14967087323) (lf 3285391) (lf 15302418532))) (node (node (lf 1122313) (lf 7010591510958326464662) (lf 15906709733) (lf 3408215)) (node (lf 30238650343447) (lf 8486466157489704943750) (lf 16040943847) (lf 16912539772)) (node (lf 123705863954585) (lf 51133264076869) (lf 16577781943) (lf 647220)) (node (lf 1941677) (lf 139103053766869) (lf 3244303) (lf 15436734566))) (node (node (lf 112710479126669) (lf 16980074653) (lf 9076870068535266394310) (lf 3244397)) (node (lf 48929945346057) (lf 1794255) (lf 15906513073) (lf 126454038577176)) (node (lf 15369347241) (lf 103367511432038939215151126) (lf 17114816699) (lf 123157516910646)) (node (lf 16040452263) (lf 52232909938719) (lf 3490077) (lf 125359358771296))) (node (node (lf 3288604689) (lf 96114251522628260181950494) (lf 15638257833) (lf 3449251)) (node (lf 1286173) (lf 15906611405) (lf 2023669) (lf 94569274638376)) (node (lf 127005875364007) (lf 6510288981) (lf 1148555360443678942) (lf 1597504)) (node (lf 3691421747) (lf 123710025212113) (lf 3473719) (lf 3691421747)))) (node (node (node (lf 1597603) (lf 2523189) (lf 15504007331) (lf 3195211)) (node (lf 10537345171) (lf 1859779) (lf 16980484331) (lf 1597575)) (node (lf 12819095703) (lf 5839167571) (lf 2023543) (lf 13892943916)) (node (lf 129204227498147) (lf 14967070875) (lf 3482023) (lf 16913031292))) (node (node (lf 9740061023700435124228) (lf 9076653869361651826838) (lf 9003074085041039229124) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 14564335813) (lf 16040911023) (lf 94568200896536)) (node (lf 725166411895472272) (lf 1531274456545771588) (lf 206716105719896) (lf 15033172020)) (node (lf 7449485359) (lf 123709890928797) (lf 3490067) (lf 17047347326))) (node (node (lf 1302673) (lf 16912957596) (lf 9076870068535266164902) (lf 3285391)) (node (lf 10805780631) (lf 1925339) (lf 130857454665904) (lf 10469408796)) (node (lf 15302230184) (lf 9076798002144061571270) (lf 1711436586065690716) (lf 139650191573046)) (node (lf 26941189365801) (lf 140202833862871) (lf 3457321) (lf 126459138850916))) (node (node (lf 14026940557) (lf 140200551866527) (lf 1908905) (lf 3187075)) (node (lf 1286299) (lf 778319) (lf 2007219) (lf 11274813480)) (node (lf 57727112241161) (lf 123709622509781) (lf 1148553160883421374) (lf 14362001472)) (node (lf 3959873587) (lf 123709890961617) (lf 3391803) (lf 3959873587)))) (node (node (node (lf 73735) (lf 11437512784544503578662) (lf 59930430971973) (lf 3195219)) (node (lf 10470228114) (lf 14295867589) (lf 15906676909) (lf 14228185172)) (node (lf 35736342749209) (lf 14430150867) (lf 974903) (lf 125355869110316)) (node (lf 1417261) (lf 68725987057749) (lf 3178761) (lf 14228774996))) (node (node (lf 11342651529) (lf 12416516248) (lf 56631493189671) (lf 3457381)) (node (lf 100615985504407) (lf 1044953874094915720) (lf 140203773452463) (lf 10201071640)) (node (lf 1400995) (lf 14832804037) (lf 8255266875) (lf 17046683700)) (node (lf 7449600047) (lf 139103053717709) (lf 3326231) (lf 126458065109076))) (node (node (lf 1433735) (lf 35738356244527) (lf 57731273498665) (lf 3359091)) (node (lf 1269787) (lf 7315497029) (lf 974899) (lf 13892812828)) (node (lf 56628540153895) (lf 9076798002144061472918) (lf 1139548161054703836) (lf 116560715481146)) (node (lf 11879702701) (lf 140202699579551) (lf 3375413) (lf 139653412798566))) (node (node (lf 11879587985) (lf 1144019321196232862) (lf 8255299691) (lf 3441021)) (node (lf 4228128799) (lf 1827023) (lf 2023603) (lf 116559507521576)) (node (lf 10920940892388331929608) (lf 123709622509721) (lf 1040449) (lf 16912449600)) (node (lf 3959840787) (lf 1013431976446263456) (lf 3375425) (lf 3959840787)))) (node (node (node (lf 1122439) (lf 105015777091751) (lf 1603340847750594628) (lf 3473749)) (node (lf 1237015) (lf 1026937276964839618) (lf 139104127590605) (lf 15033491552)) (node (lf 35736342700049) (lf 14698569875) (lf 17114783975) (lf 12214255668)) (node (lf 11879686315) (lf 105181121531399715726917660) (lf 3178765) (lf 15034081376))) (node (node (lf 24740957888517) (lf 12819325099) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 6715326495144419672198) (lf 12175328519692063703106) (lf 16040960177) (lf 116558433779736)) (node (lf 15235080355) (lf 1761367) (lf 16980599003) (lf 12214460470)) (node (lf 16040468655) (lf 9298167940976811344028) (lf 3490073) (lf 125358687682646))) (node (node (lf 927837191354318982) (lf 69823350956087) (lf 15638257893) (lf 3252619)) (node (lf 32437673615379) (lf 15906513101) (lf 811091) (lf 125354795368476)) (node (lf 127005338443943) (lf 5973401685) (lf 69826438225983) (lf 126456320278586)) (node (lf 11879686289) (lf 53332690051105) (lf 3506485) (lf 11879686289))) (node (node (lf 1812127763) (lf 1441187619047604256) (lf 16040943787) (lf 10470088732)) (node (lf 86441664369572614550798358) (lf 15101206733) (lf 1859795) (lf 126455112319016)) (node (lf 101716705222823) (lf 14564368537) (lf 3162371) (lf 14228676692)) (node (lf 12550824099) (lf 7181475939) (lf 3547567) (lf 12550824099))))) (node (node (node (node (lf 1335431) (lf 20669964338) (lf 15772459235) (lf 3211591)) (node (lf 1466515) (lf 1614019) (lf 68726792429613) (lf 12483354682)) (node (lf 10671579287) (lf 1712273) (lf 16980549845) (lf 102266124582956)) (node (lf 32438613270563) (lf 16846135515) (lf 3350935) (lf 15435874371))) (node (node (lf 22541666164741) (lf 9076653869361651925158) (lf 134706081079493) (lf 3490135)) (node (lf 47830836387863) (lf 14027382981) (lf 17114718443) (lf 17046683655)) (node (lf 123705863938201) (lf 12544200349672429731908) (lf 16577650871) (lf 1695796)) (node (lf 3288719403) (lf 139103053766813) (lf 3260687) (lf 16912449615))) (node (node (lf 112161730035853) (lf 16979959965) (lf 9076870068535266394278) (lf 3162479)) (node (lf 1261056276323049494) (lf 1925327) (lf 130857723298000) (lf 138548666662936)) (node (lf 11544101026) (lf 103367511405016791359471638) (lf 16846250171) (lf 125356540198966)) (node (lf 16040583343) (lf 123710025195735) (lf 3522845) (lf 126458870415456))) (node (node (lf 9731940489) (lf 105015911309487) (lf 1908965) (lf 3473785)) (node (lf 1279072873855819802) (lf 14832738445) (lf 2056437) (lf 11274715176)) (node (lf 8486285992611741450374) (lf 53332287332377) (lf 1148555360443678910) (lf 647232)) (node (lf 3959857203) (lf 123710025212065) (lf 3506487) (lf 3959857203)))) (node (node (node (lf 106663500726406) (lf 1499191) (lf 15772442787) (lf 3244363)) (node (lf 14295441555) (lf 1613893) (lf 15906726061) (lf 1105999)) (node (lf 14966841503) (lf 6107603027) (lf 1040503) (lf 116559775957036)) (node (lf 129205167022243) (lf 9224371956933029675162) (lf 3514795) (lf 17046683715))) (node (node (lf 92919001391241) (lf 9076653868811560468630) (lf 1892455) (lf 3514795)) (node (lf 84023517546408279781031942) (lf 1044953874766020804) (lf 17114718383) (lf 10200973336)) (node (lf 1008894837821505688) (lf 1531274456747122756) (lf 2056315) (lf 15301640244)) (node (lf 4228243499) (lf 139103322218701) (lf 3211543) (lf 117661971955796))) (node (node (lf 1433745) (lf 16912842908) (lf 9076870067985174806694) (lf 3309935)) (node (lf 10805780617) (lf 1053962173398220994) (lf 129757943038128) (lf 100066027552796)) (node (lf 1368103) (lf 8191327264458147414166) (lf 139105067180253) (lf 12482773050)) (node (lf 35737416622125) (lf 123710025162911) (lf 3522857) (lf 138553766936676))) (node (node (lf 10805715081) (lf 140200551833775) (lf 1925227) (lf 3219847)) (node (lf 1319069) (lf 909391) (lf 2056439) (lf 13087604776)) (node (lf 57727649128457) (lf 14564384981) (lf 9408965512754617893054) (lf 15033172032)) (node (lf 3691405347) (lf 1013431976714764496) (lf 3211583) (lf 3691405347)))) (node (node (node (lf 188423) (lf 11437512784544503578646) (lf 13134568226422340206660) (lf 3375445)) (node (lf 14228324498) (lf 15369609413) (lf 16980484301) (lf 14362001415)) (node (lf 35736342732825) (lf 14698586323) (lf 7986798679) (lf 126455380754476)) (node (lf 59926672416811) (lf 53332555767837) (lf 3211529) (lf 14362001487))) (node (node (lf 756688309946753158) (lf 1531963) (lf 108203214782563847118798918) (lf 3506533)) (node (lf 118209782161559) (lf 1044953874766020744) (lf 9372022478413690945710) (lf 13087473688)) (node (lf 1466531) (lf 16443482325) (lf 8255135803) (lf 102266795671606)) (node (lf 11879702699) (lf 139103053717661) (lf 3375385) (lf 138552693194836))) (node (node (lf 1433759) (lf 35738356244511) (lf 7047274537) (lf 3391859)) (node (lf 32437673631771) (lf 5167947789) (lf 1007715) (lf 116558702215196)) (node (lf 100616656707747) (lf 9076798001593970114710) (lf 2089087) (lf 117660227125306)) (node (lf 11879702697) (lf 8265145767599913156766) (lf 3391797) (lf 139654889193596))) (node (node (lf 14027071633) (lf 4362592305) (lf 16040960235) (lf 3473789)) (node (lf 2080595991) (lf 1958095) (lf 2056419) (lf 117659019165736)) (node (lf 1333122667527872520) (lf 14564384921) (lf 1024097) (lf 17046683712)) (node (lf 12550856883) (lf 1013430876934635680) (lf 3408193) (lf 12550856883)))) (node (node (node (lf 1237127) (lf 105015642841239) (lf 1603340847951945796) (lf 3490133)) (node (lf 17044108140563) (lf 1630279) (lf 9298226494919463764140) (lf 15301927012)) (node (lf 53328528744465) (lf 8043744303020015894674) (lf 17114783959) (lf 12482723892)) (node (lf 11879686315) (lf 123709890978005) (lf 3244301) (lf 15301640271))) (node (node (lf 42334217805837) (lf 12819325083) (lf 108203214782563297027211302) (lf 3457383)) (node (lf 7895918115861830975622) (lf 1695949) (lf 16040927409) (lf 117657945423896)) (node (lf 11611218083) (lf 48934106587159) (lf 16980598971) (lf 13893025846)) (node (lf 11745452199) (lf 9298154428528259072156) (lf 3522841) (lf 126458199326806))) (node (node (lf 1187857) (lf 34638576148527) (lf 128108608659625) (lf 3375481)) (node (lf 10404368998033204142098) (lf 14832738501) (lf 811059) (lf 126454307012636)) (node (lf 127005875314855) (lf 48934106603545) (lf 140204578693311) (lf 138550948364346)) (node (lf 11879653521) (lf 6510321753) (lf 3522869) (lf 11879653521))) (node (node (lf 5570224147) (lf 565315) (lf 9224444023324234498218) (lf 11275395112)) (node (lf 10805829787) (lf 123709085556881) (lf 1859763) (lf 138549740404776)) (node (lf 128105521160359) (lf 15101272217) (lf 3195139) (lf 14362894422)) (node (lf 12550824083) (lf 6778806307) (lf 3178821) (lf 12550824083))))) (node (node (node (node (lf 1335443) (lf 20669964338) (lf 15369789603) (lf 3227975)) (node (lf 1728659) (lf 1630403) (lf 13429788191944845393964) (lf 524295)) (node (lf 12819095707) (lf 15101206673) (lf 16443547861) (lf 11543248940)) (node (lf 58827831877675) (lf 14967070931) (lf 3416479) (lf 15436636262))) (node (node (lf 22541666230281) (lf 9076653869361651925142) (lf 15906676933) (lf 3539287)) (node (lf 47832447000599) (lf 14564335815) (lf 16040943791) (lf 17046757502)) (node (lf 123705863938193) (lf 1531274456747122770) (lf 974937) (lf 14227767348)) (node (lf 3288719399) (lf 123709890928845) (lf 3293455) (lf 16913129596))) (node (node (lf 9961593105864873607174) (lf 12483657884) (lf 8781695141208057757862) (lf 3211631)) (node (lf 1261056275853262856) (lf 1794243) (lf 130857723297968) (lf 139648178307096)) (node (lf 15302197410) (lf 122609976631495) (lf 2072701) (lf 126456051843126)) (node (lf 8781505959783715651750) (lf 140202833862875) (lf 3440927) (lf 138553498501216))) (node (node (lf 10805715085) (lf 140200551866551) (lf 15638241449) (lf 3506553)) (node (lf 1279072873855819788) (lf 8707854109071898083468) (lf 2007267) (lf 100066832859176)) (node (lf 1384489) (lf 5973385241) (lf 1148555360443547838) (lf 1695808)) (node (lf 3557187619) (lf 123710025179345) (lf 3522871) (lf 3557187619)))) (node (node (node (lf 872488965) (lf 34638307581975) (lf 1876069) (lf 3260747)) (node (lf 14295474323) (lf 55531042021381) (lf 16980484325) (lf 1695879)) (node (lf 1318945) (lf 5704933395) (lf 974951) (lf 117659287601196)) (node (lf 837765199746654370) (lf 1810525) (lf 3547567) (lf 17047249022))) (node (node (lf 10268844169) (lf 101717107875993) (lf 57731273482311) (lf 3375461)) (node (lf 100615582834835) (lf 972891882010476680) (lf 140203773485287) (lf 100065759117336)) (node (lf 1008894837687255184) (lf 14832804051) (lf 8389615675) (lf 15435874356)) (node (lf 4228243495) (lf 123709890863261) (lf 3227927) (lf 123159530176596))) (node (node (lf 1695889) (lf 1564735) (lf 1908841) (lf 3342703)) (node (lf 12416458905) (lf 1679437) (lf 974947) (lf 10469507100)) (node (lf 56627600613411) (lf 9076798002144061571222) (lf 16980549869) (lf 13087752250)) (node (lf 35737416605737) (lf 140202833862815) (lf 3440941) (lf 139653278580836))) (node (node (lf 11879456905) (lf 140200551833759) (lf 7449976939) (lf 3391869)) (node (lf 1286285) (lf 1712335) (lf 2023651) (lf 11274936360)) (node (lf 1333122667527872550) (lf 119311441764505) (lf 1040509) (lf 15301640256)) (node (lf 3691405331) (lf 1013431976714764448) (lf 3277119) (lf 3691405331)))) (node (node (node (lf 319495) (lf 11437512780695877238806) (lf 1603340847951945826) (lf 3391829)) (node (lf 14228357266) (lf 15369674949) (lf 16980484269) (lf 14362402902)) (node (lf 53328528777241) (lf 14698602707) (lf 7986798647) (lf 138550008840236)) (node (lf 1351139265060642858) (lf 51132995575837) (lf 3227913) (lf 14362992726))) (node (node (lf 1155085) (lf 11585104751532957909034) (lf 108203214782563847118798886) (lf 3539301)) (node (lf 118209782145171) (lf 1044953874766004360) (lf 16040960233) (lf 10201194520)) (node (lf 1859747) (lf 16443416773) (lf 17114833147) (lf 12214337590)) (node (lf 11879702695) (lf 139103053652125) (lf 3408153) (lf 139652204838996))) (node (node (lf 1695903) (lf 35738356211759) (lf 7047258153) (lf 3473779)) (node (lf 32437539397651) (lf 14027432133) (lf 1007699) (lf 117658213859356)) (node (lf 127004935774371) (lf 1777753) (lf 8523833439) (lf 123157785346106)) (node (lf 97318390276241) (lf 9371950412022486253726) (lf 3424565) (lf 97318390276241))) (node (node (lf 14027202705) (lf 4362592289) (lf 15906726115) (lf 3383707)) (node (lf 4228112407) (lf 15101206733) (lf 2056403) (lf 123156577386536)) (node (lf 11879653543) (lf 15101272277) (lf 1024065) (lf 1597519)) (node (lf 12282388643) (lf 1859683) (lf 3440961) (lf 12282388643)))) (node (node (node (lf 1368199) (lf 100617327796375) (lf 130307497681093) (lf 3539285)) (node (lf 30238247673875) (lf 12027664488512300269574) (lf 1957999) (lf 15436144742)) (node (lf 53330676293657) (lf 1744981) (lf 17114783927) (lf 524340)) (node (lf 1417387) (lf 139103322218715) (lf 3162383) (lf 15302516836))) (node (node (lf 9887797112474236461060) (lf 9224227823600260169882) (lf 131407143526599) (lf 3539303)) (node (lf 1253401) (lf 1794253) (lf 16040730801) (lf 123155503644696)) (node (lf 15369314467) (lf 48934106488855) (lf 17114816747) (lf 116560447045686)) (node (lf 12819226795) (lf 9298167940976408625308) (lf 3277083) (lf 138552827412566))) (node (node (lf 1140957193) (lf 34638576148511) (lf 1908967) (lf 3408249)) (node (lf 120407194837147) (lf 15906480325) (lf 679987) (lf 138548935098396)) (node (lf 100617059360931) (lf 6510288983) (lf 140204310388959) (lf 139650460008506)) (node (lf 797232803100295312) (lf 6510288929) (lf 3359031) (lf 797232803100295312))) (node (node (lf 10109185075051814371347) (lf 581699) (lf 1941613) (lf 11543830572)) (node (lf 10805829783) (lf 14027432081) (lf 1728691) (lf 139649252048936)) (node (lf 12416589993) (lf 1794139) (lf 3227907) (lf 15033172035)) (node (lf 837769598262853778) (lf 7181492323) (lf 3195205) (lf 837769598262853778))))))
set_option maxRecDepth 524288 in
private def p2475751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17542c3865f0ba61644329878f0f5622dc35385390a5a115429583630f921fec17b891f1062125412381d3099a11943e783f910b20c842704925852a10aa48ec5370f1e1eac45b84950a6e14f43af81e51239248e4548328924311ac266491f86fa22e248ec30b06b6144429684f509ca08142e985d50bb616442c3858d0ca6197c30e84e10a5621b4208844f051a10ac3e748eb8a6e1e3c3d588b70a7213dc27288ea9237143c28987d30e9602d4447460f82aa08922c1c2bb0b06183a48cc14d0871245e27b84e505260db419c4915818a244e33385bb8c5a16ea488c50309ea10143fd85528b13175c2ec85890b1619cc319890f8a96135420b4831824620c2484c8450451241e05a8228920b145c0a9821291d3114c0a9816e91cb19dc3104263808e098c2f7c5a50c9617ba470c10300e6016a3f6c29906711b4e1e585628d9323a43f688e50db2241c1b8844f0da61b4433d86c9120a0a9c48482a28d93239436c86d30da21fec47087ed11ca1b6422786d30cf614dc44b86db08ae114436486dd0602234c254851b0fde15942b1810d00b52436281848f0aa5241e3f688e50db2113c36986d10cf60c0448386cf0aee15cc36f86e112161fec1f683f5079e0f1c46e82cd092a1312485c4a51205242624584a30989241e22784cb099a241c36e84510db6123c474490789522382482c8e50db20c043f6844f120a1b7422886db0912131425288e0920b1fb422784090946110c28d86e10ade1b7c481c48b098924061e288ff862e0d2a47ec3c70ac523ee18a833891f304a426688f783aa016a47ac48911e7101421548f182ba1122477c4f50ac923ae40088ea91db0a3443648e7860a132a3f6c7ed11cd226629b88988fdb1fb428886d70a1e1b7428686e10a160f2c25485630a6e23a23f6c7ed11c31b842b986ce8fdb14ac1ab86d30da21fb436b835f06b61b6436a88ed11c223bc1d488e891df0c041f648ed89ca13dc3f283a711d70a4c19c48e18a561fb436b835f0db20d6c36a83c70da61b4447088e98dbe15dc36748e18a0a0ea42a9848b11c11fb63f688e78db223962bc86ce91c70c1402d48e1892a0b323f6c51d07961fb246fc30307e51fb61ab86d30da219ec36785770dbe14dc2b18567095a12943fd83ef07da04043f648dd80e606ec02d48db89ae0c9a46cc4630545038608380e0825f0a8444784fb089104b6096804b025d235e185834291ab081426f832891a712b40ea84ca91a304943b646198ce6198c30c48cf86120d3a466c2970855232e15083548c17182c15d45c38b1a170a464c26904d6016a463c1e511512316247876e91870f2c28e8566918313dc1a748bf8a7a150c3ea48bd8af21d0a45dc267044d22e617b83f4916f14e429d82cc916b0ddc1d5885491670ec409288b186020df41fa48af826206020acc15900b522b630e858d0bb6082a455c1d5030122a64198208914f1064319858b0bb2082a2e0c6710b812186430820a914b076424b84cc9147147c137822691430b7c16e8552913f125c0ec88689013078c404489d892e226e29b8552912f123c44b48998952159244bc5370a06154a44ac0070291224e2c586649123150c11f488f854214841a8488d8af21caa445c155001919d6328867491131dc442c876e910f05540fb822890ef21dc3194885801a220e142828705652206103887f9022106230dc6330ca2186a115c4f3045521f60dc887b8202016a43cc1e5101121de10488758b1617622e2c58f0b89174632885d090e719c43184871830204c40a4486f856a0acc16b829a90a7101c429486d86b621ae185832890d30c0426648678a3a0d3a432c2df0999173e2eb86630b9d218e0ec870690c31f9c2fa485f872a0d8c196485d8ffa197a3bdc77b0019216e18082b490b30fe4228841890af1a4c3c9805a90ab0c041fa4853811a00323a7c74f0d0a003240ac25110292146062884f8bbe19dc2da484d808e0aec2d0866d0c15212e189835090930d0c31085910b6a03122f3c58f0bcd19863318660908f205c32e4845826a07e4006484386260d3a420c153086d20fe102883d8b1e177241dc313069520e625c83f0906f175441ac6710b6d20ce40f85da906304a402d482f83c6202a411c1e3104520b632984e0905707240b74593808e00ac2cf866b0b2520a628b843709ba085a2d4c6090b0b011c2c285a8904f080c1ab85dd0a56163c33448238a2e208a412c1c90999208e0a982131043177c2c885d30405207e2c6861c8cdf19c4337481d860e0fc240dc8130cb9206628b83f902a6105c21b862f102f19dc31c48158a2e073c0a9827b042617cc409c6770bbd167633086630bed160600080470afa19b42d0404181ce039402080d70b3a15fe00085810afd20462ec880f8ca218ca406c52b1017197c404c5870baa080a403c1e50405201618b83549007078c10245f98b1e17e2400c3a307660b323ffc267048d1ff633886168ff70e7c1d682cc8ff30fe420b47eb8fd614aa3fbc001057615fc32d860c8feb0ea42a947f38cbe14aa3f8c5890bad1fbe18381dd09951fb6183805a8fd7197c2c38631082d1fa632f87e78ce217523f2c53f0a820b323f1c1270242016a3f0c46102ba0602164c2c900191f7e0a9843709ba084a3eec3a5076e0b323edc35f06d21af23ecc7ad06be1eba3ebc2970671) (ReplayFast.packedGroup 6 0x25de29589758cbe185e338861692e70c2c1ad86118c22082a4b8c4cb099a0b8c23a82cc92df0c2c193491b8a1a246a4b6c2dd05b20ab24b5c30b06b60c9a4b3c0f1012d258e2fd85dd1005257e1ad885c92bb12144a245898b12080a4a9c56b0cd124e614282870559175e1be83f2877f175c4a983bf12721d8c3b386b30dd61cdc4af851303c62574406845708aa1dbc3b883010a3612a44b2856305c612241c182cc92bb1a243b3835706b61dac18086638a3a0f2c2b383f30ac6071441845d792a60efc4ae86eb0d121d9c1c7896304da099c4ad88310e9a079429788070bae198c339854b08fe12143b7830712ca259c4b4c4650989259e2b084a907e61dc41ab850f101925962278455098a12a43b84963877e254c4af86eb0a3e25862b3856507961dac4aac35b071e12a44aa877092bf1d9c3b1838f09ea139429685430fca1d3416e82e3100e175c33186730a9612144a3876e92bb24e4359495588aa21724a9c3bf1272254c359822f0a3e2554288850f0ed61dc41b983cb016a05741a784ff045125564ac86890ece08bc0c9895507ca04a44af49558ec61d9c344895d045e147c1c7862107d60f844af81dd12aa0b943f28563094a0b341d0804492bf147c4ad85690ace12b427c805b0166089a4aec22f0a3e00b4422895b1117089c11280af1115256e136826f00b5188634487670ec6147c068809b016a02cc3b5830b064e185433b862106860f041f9830705f6016c3f2826d0acd25663448767045e147c1ab835b0ed600cc1e580b501a20d3c09484ff10e9255e05a80d0921308bc34487630a22143c3b589090ee1255601680788ad717ec2ee820a8ad315ac276856892a70efc49c838f0d661cdc28981e3040a17542ed86710c5a197c30e830112a31a243b3895106ae0d6c3b5846b0796234c41883f292a31a243b3852b064e113c18588d30ed620c41b983cb07e5253e18084c4929b0bd417784ca92970c2c1a249458b1225124a4c15b096611124a3c46508550efe2a3831f01e20eee1df82bf0775251631982089287134c1014909816a0574484494189a61344454493f86e20fca49ec403125924ee342805a9273082c49bc367071e176c316861d064e0c2c3b585750eda13442b7877507961754338865f0a56113c180893907e6043c49b493986ce0e3c1b883e10ed60c2c193861d0c5a176c10288070ade078c3a687750e6e150c28f82670acd24de2ea85db0ce218b42db861d01920cb4011828d056d24d627184e702b612ac222493383ba00c40c048f189c6139c478493189c6139c254845f088924be24f84a9086e1dc22bdc66b0af60002300c65b0c01165e32d8596925b146c2548442906713b427184950aa5033603680cd0069184641983268577184415d491788ea132a475c3f908a623a44928416916f078c10b487b87460e3243ac229044e070443d463389b213742a58633082d1fde01982b287ff0ffc20087f69003028c04f85808c2f175430b820709be0c9a2e5c8750b9518662a58619064d19d60538519042918ce33a86328b73198c2dc40ef8a6e16343db88eb0a6e03bc3e4858d06ee1eda2dec6690192163e2c785bc8b431684023458790ee105a100c201106e0322077c5370e6614dc3d5878f0b1a1edc45b82930a6e24bc3e787ab0a721e3c2c687b7100222dc29e8587089e115c37f849505f20b9c45280ef048d161e29b892d0d8e0da429e875f03ca14e43c787ab116e08142ea85870cbe16343db88010a56144448b87c0925f14dc49686c706d21eac3c7858d0f6e22dc29e875f09ea139424d82990856113c39981e5101a143c22c87d2925b14dc2c687b706f623aa495c775125315e43e448939126172a2c5c58b0b95177e40d852a8b23177c22885910cba14aa42ec511061614ac42e83268c6318c42c3865f0a56133c26884190c360ca2493c0b70451217e289874a8c1b183415d46318c2e18c442f4835906a185a492c8730b9122a64548326923b02d41a843db87b6031247cc02302e9217e20c84db06511f76146832c8b1b14dc3ba85370f1e14e43d5858d0fba22dc42f835706c60d9c3e486c705ee04941fa485f8a6e1e3c3d588b7092a14dc3c785390f5616343ee8733123a1f0445b885f0baa161c2e4865f11f2091437f84f509ca1c640e78927089e24940a5492789ea13b4295816f0a1e05343e982a108be112247cc8f9089e118c295891b8a1e1f4a47cc7ab0d4e15e43e482f906e222e426284cd0242237242fc53d0a6e201c3af47fb816a08bc113465390fe201a2c6c5370e661b8432987d30a7a14dc3af81e5123a1f0410285d30b22177c27b858d0d8e0dd4447891b013602d43a5821504a21dd22c6c53d0a6e1d7c0f2891d0f8208142ed858d0c3a17542c385b708be0d9c15085370f1e1eac45b84f509da112422181c3092a0be426687fb055a0ac41b880230f92045c06447fb8f561a9c14682dd10be1f241b888b911c20fb2329c5370e6614f43af81e5040a17542c3865f0f1e1eac45b84f509ca143c32986c706ce14ac22784510f9e125449246538a6e1ccc48e87c10a7a1d7c37081e5040a176c2c6861d0f1e1eac45b85390ca61bfc1ba80330ff61f2442f828d05f211ac15b47fb8f1e1eac3fd86a705ee247c091849508d623e2329c50f0a6e1ccc29e875f03ca08142ec858b0c66)) (q (ReplayFast.packedGroup 6 0xc3c06b809d00fd25663b389589353005400980c68ddb181c376829f040e10d44d3c5c70bb126961fc8453082d268e24a881492c31c944b049a1810202f208fc11f022a1b624cfc73d0016002432d499d91ca16d21b2c365072a0c9a4cdc51702a6114c4cd43db814e0c2c1b285d30bb623942dd881f07b5266e1fc843887b719fc1ed8326933304dc2804107820e04341c6411d804e0474064403983a200e40cc49978e16125446c498d801218f24b8c30f064d258600580090cad256600580090cb124e61a6834f00420c5c18c800b05112366004800b0c492246150844310f713ec1a54821806e066240ac00b00121d3a347c00b0d1d1fde2f2861306891f5e28d84af08851e3e3e184570ded1e2e285884313151dfe3bf87990d3216023c3c30709991e0e257840908f91e0600683690cd51df63ed87b906c21afa3bdc1e310421ad23bbc7e70bc11d8e0fa826711211ce60fe81fb058d1c86017830500f11c2628387d68ddb079c0f4857e8da3143448d81610c591ad60f182148d27078c1094447888e13bc225468f801219ea346c1eb102919fe28c87f6801b1a6c006466d8d4619b2335c6790cd5196e341865a8cb31a2432c46578d02195a33dc6930ef5195634b86548ca31a7c32846458cf6191231ec69d0c7918b6353862c8c5719f431546258cfe1892345c53b10f519c617888d8859b1a3c16645f18d1a17c2143c021050d0a8e17882a2853f0ba413f829e859b1a2c166400b80160b32004c009059900363c0800c8cdb1e2c006466b8d6a003232dc739001919663b1800c8caf1c8400646558efa0032328c78700191916368800c8c7b1e0c006462d8f1e0032315c6ed00191896384800c8be31ddc00642c7858e0032143c28700190a26144800c850b0a14006428b851600322d9c5f10b6516662f88598808f18ac02345af8cb616ba303c65b0c0d0c4633683108c1719b430540018cda00022ffc66d0bfd167e335859e8c0719ac32245fb8cd6180a2e6c5fb0b99169e33885a68bd719c42f5407f8c5a01fa309c62d0c49171e328863c89c3195c27045ab8cb213822d3c65509c10c46309831081f7171c07d407f8b5601fa023c5a7008d167e2cf80468b47168c0234159845e0562441c94d1271200600a880087ff0a0c1ff48538516214a437c88310dd206622988188b27004c2c947f786ba1fda4aac367019124461458910825f1484097493388d624ca4a4c51b129121ee18a887a926f11443fc48d9850e2362188c2810621128617684a0852309f4148402b802600aa014c01300510a7e00c829e815b005405640ab802a02aa49ac461126915b6133856c91bb0bd446e48e185e6238201ac01b006902f600e80bc8177007405d4165803e05923ecc98d0fb10c76144831c87af0bcc1eb43d585e60f52151c287054512d617a84b4819b006c066490987f210da451c5210542110a3fbc30b014e0d0a33bc2a10fed16962d280468afb113c0c0456d8a3e150c2b640018afa00022f4c6770bd1222e116817b046521f6039887c908b0f2c416c30106e20fb23f2c677105918860ed81d300b50efe403874c87770efc1dd87068c3b0d6c1b386bc8b130e141c18566877b007400f86a70a3e08b21ddc547063e03c41de83bb0b120efc344893712b21874310856f0eea218c0ed81d30dd608cc02d8961079e13e42b488a312aa02e43b546218c3a16240788959126e151c18f83bd07761884375856f0eea2114344876303a62584418805b0fca0f3c16c856907e625544cb484583b61872310c61d0b1203c44ac89370d121d8c2a3831f077a075c11788448c3b15bc3ba861d0dd616240788959126e151c18f83bb12c2150c125461d8b1203c44ac89370d121d8c2a3831f077a0eec30e86b3045e188409488448c3b0e3c2c489590ec6151c18f83bd07760d9c484856f0e9a1dd42a1856711860e0c1f1876b0c3a25c2310c58901e2256449b86890ec6151c18f83bd045e1884422c84502b118862c4893712f6222c310874c92b3147c4bd488b845e07d4344876312f6147c445493781e2151c4cc824a9213079449b82048c43151c18f80f1077616244ac802d121208bc1c7862106e61dac18588c7918e0c9a4ccc58904ce25ea49dc751127524262858908932f0dcc3b54995894a15922eec2d905c613221a9c5fb0bba201a1a6c34d09e20d4a325c52105420d4a1dec2bd05860ef22f7c2610bde011a2d2c64b0b49264e25488ef1259217e286885e93230d8c1b386be931f078c482498d86c60d6c3dc498b8a22144c3a049898932132249cc93912e1261e4b186ae85370a1414d498588be260e25484ca93030c2c1ad88a892ff129424684c892fb078c2898457101924be1c7830b1183078c454485d8a3a0f2c1b888c10acd1876227885c8b130efc38387370c3a1bac2c484570ede124c2ba856f0eda1dd418089648b1316242eac5750ed916260f183bf0e0e0e3c2ea847f092616243b745d583c6144c2b787750602175426684c5039212a43b8863982a6172e10385cb02dd17560f1846508be1dbc3b8815307f2081c2e985d50cee19c431c85c9125e23a40e484c88c3b1cdc28981e30c392546058834e8c3b0e3c2ba856f0eda1dd418082050baa176c49b86710c5a1acc32f861d12a10efe1df897b8ade1dd20acc227044a02cc0ac49799282) (q (ReplayFast.packedGroup 6 0x85a540c4fb06a929fe4d28811100d29f643b89a494f71cb422b86e4843303dc06242118432134c1084a7987761da253bc87313490b6e26582db098d29d6330852a9307203c49b464d88b2260a023c0470c99265629f899494e7122c4cf4951863225422d8c5a50b6202b212dc7cf04b61d12538c4910912270a427c3cb06e60fba10ac84f042923e622983f90b16203c4d2841908fe0a3426682b7039223e241fc453107d29be25684c6907f0fe428b81e302a620fc21c4a6d893212344e14359872a0c2c1ac88a893bb13ec4ee4a6b81de14141d1855294d3007c010844685e30bc417a84468fbf145c3ef4581802a16021e1c2eb078515ee13e857a939f1ea44e7487594a221d24c9c51b132527be28389ee8da71474369491d8a4a247231ac4910c6926ee1ad89ba932f125c4cb46d18da2217a493c525124d288e22f8a229457123c51549b7892e26da3c1c53f0f051f5e20487d691b31c2c46c48158ea22052338c0210ce10a8e01082a294cf13b427781bf038a11f23eec38f0fba10aa532c13902c9298e33a8a618bce16aa52fc38307ad297622983f910fd1dde0f1877680e320242f04035852e0ab41598071006921360e6884c94b70e741d3800a94b31eac00580090c590aa61aa82a9069d27be14b88f388d223ca22ec45d13dd28ee22e8a3a94af08a40858224896b133425a84ca94ab150c1338564863b0c742804a538aca158c08683d494a3007400f8228949f02243b1460f83ee183a082c2430d9502260448104949b10443f24a4b85be0a6a524c28f0b25291e18284cc93e3201c0f289f0830305340c04a45895a1592521c2d51099290617a82f30ac512d623a84b4820b041405e41898c1a06242d14a3f878e15042b3425f8732097a51ec007028d249e0fc89269477100c09f8287089108ae1c788a8844708ac111444b8a42118c150844a9473150428e89ca900b0b1c32a8287003a147440240bb859a00240058289050e19541e5851d06aa0d2c1b980ba83ff002c0ff4a378012024a0ffc009059a07fc4d7485586ee2152519c32909b610523f5c4d309ba1faa331c6630e9928962878a1b88a2224a1b7c0b50a4a0dbc42549a394361d72449c9530a551ba60b78685912614aa2bdc57b0bfa0a42331c7510d0a28cc3a986e90eb611442bc87570aee15cc3ae875f0b1a0c0410587e70cbe28941ab835b06ce1d5433186b08dd328cc3a98a370dd2115c10587e70cbe28941b1875708be268a51bc4630af21d5c4d1c5770ae61d7418089a293bf0a844ef4a3381c628cc5174a35845e1f82453c339051a229a519c2470aee15cc3ae875f0a6e125c3fac5050fe928c60d581a7086d28be2bc87569133146c44c49a38ea21d7c07784a90a36242c2b184c5078e268a512c52b0aee143c288875d0eb628943aa4a2d892e091a515c4591453100c513c5030855289629085730af21d7c077875709521b4a511c4a30812228a510c4a30812111250fc29d1401238e4c28a1d11c524f622c893c919b141c4664a1d8952146c2b1810d0ac9286e2bb874c943321cc3f94a178a56197c4398936942b144c509c1e3101928460ec84c693e70d744f94a0f814e1dea4f9c0a713e528361468338907f20fc31f4a0b89be0d12504c27502dd281e0d884a0940b0454501418180460602501c0c9030a16da477c4fb09de2472428c51b095223bc226459b90a21ad216ec2dd053500fe2cf859b007d2806185834093ff0c4c19c49e58832008c4f249fd845227ee0fc81f7050d27e6127827a93ef176c2dd80c493eb133426281bb096921fe43f880293e7031c40485b68eef082c3bb82168c37105430d832493e31f942e9463983c618e24f7c403089127b6077890c93d70be417349e7837a279a4f4c2010022248a2f2c6750bca19fa4f3c139032123de0ee88f693cb0a34157403b8076137426d89228b5310dc21a81510b520a7a45cc301056d120e1d388b887f7120c1fd49e383ee07e414243c38c1a0f0c2d14581814a02842c049e183da07bc000498983b60bfc4c449df879620ea2a2c54504ce147c4ca496f89621592309c485082d179630985e490d702dc18c888e88e30d74435425f86ba25ba088c4710fc9035606a811101c9097612f825d0b452776274842a93af275c3b849db8f921f04180837107e9276615087b88b4f1ee43e282a112790ff60f883fd0b4d07ce0f9830f0b4d06c60d881ab02dd275e180898493ab129429f8562939b0f2c4e649d38a46102c0b0844493a307ac482406380c603224e7c6a50f1a21324e6c37107dd272e18b8500919713dc27688ca9393148446542bb89ae14cc29a82d10575271e41e88070e61271624f847c93871e9c00580090cd91a3e3c9868e931b123c4c649c1892a25624dfc2fb07e126363cf8495001626324dec48f0e5926ee28888d693730c041f849b7891e1c4a4dac8070e3d26ce105871c8b070b442c149b1880210e24d7c289051614024d6c02502e90b4619382d10651160e2c18629073526ae140827d0651251e194828f000118ae378800b001218aa46ac44f09990fee1fd84168c6b0a544a34187882e05bc1fb807f829a111201dc4190c6e18d441e881f11a900e610585d90ba2176c01c8199032e00f401d807e830b1f9c10540d7829a027604d822c80ff07940c28183030e183415d857f0b0a) (ReplayFast.packedGroup 6 0xa8422582ad120211d417b8a58816f144c288850f125600ec05b87c50f721d0c0ae84a9089502de28780b7043f15e43b840b786d2087c05b8579072502de01d8a6902ba1444495850b13a615e43b584630542112c05b84490ac2007454040b794d2274c49585110af21dac29b803b02ba142c23187250542112c224856109f613f420580b706a929a628985790e6d274e44c892a8bab143c28887bc843f087c2ea8577043f144c288850f125600ec285821f0ee21dac39b8773062614dc2828a9f08c212a453489d315512a7e2018a9f0a01087e287821f0a2622f401d892b154e11842548a690a1605744e9844509ea100c55485790f8d2aa64ad81dd098e125c0a44aa788c212a4534851113161efc29b8899143a09b4552c7ab0fc52a8e1d981629543099c0fa822c953f05744fd845c907709b43f140b78a1602dc4d7404f874e0dac0278009050e20ea54ec31707190bf628183ad05f92a6e004800b0ca92a661d4831306d614044f189fe82c70024005800c813b058c04e429985322a5e166800900160a1254ac00900161942293c50707660bf624d889a845707e40fb862c823f12a4369403b8a4e047c01d822b05f922ee0fa88ba85fb0bf43b48a950ee60eec288876b0796144c39b850f0ee2142c150837106960d3427b801d07da159c181879e952b14443b583cb0a1e1dc428585370ac612bc1508371120225641d682f707d90bf6288876b0796144c39b850f0ee2142c189836b132612a436985690a7e15043cf895905fa0e9c1f6422b8aee08aa2b6c301040d08ae01d811f13be047c1b8803b079615b426884d3060208ac1f649df8a22143c28587bf13161ef429b845f09520c044e989030ac6081c1e38495001219522b6c577023e00ec05f85110a1e142c2b687b50fa21efc1bb89de8adb143c2858537152a0f2c2b64a958a22143c3d6898b0f7a0ddc1d4845f11320c04254885504da26141f68a6911c115b62b1856d09521eca2b6c3cb06260dac1d4886707de02042b64a9393721e8c2b44a8b878e2072103c4a908be131208fc03b023e2a543b68a8b0f5e144c3a1850f0f8a1bdc28884d30a6e2a4c3c789d9040e1764254845f1132162c534844704da1f8c0a6882a95270d9c2878a930f892a5608f803b06d215e43b486eb072614443b5850f0ee20da426884cf09a614dc54a876f08ae081c2ed85d9103e203c254845f064e105c451838f08fe139c2a94a958a1e1dc41b48a9389a2134c10285db103e0ca41468a2a952315dc37e4a8f8baa1dca546c579151715dc3e34a8988be24b208fc11f150a1f1c543c5770ed92a162bc89c18aea1dca385c48b1381047e08f86b98dd615e437b445b892a0be4262411f8a1e047c3b8821f8af21f1208fc5130076296c1b683130a0a02fc269850b0542223c41d809b07a2116c35c821f0af21f0c38583b5023e081c2ed85bb0a4e031210fc5050a6e142c3b787370e160ecc4ac84af0812113410f85008d73113c22b8745113212a4110844688b70a8418986b908b60ecc1da87d70ff5296e2888a378ed6272e2bc87b88077143437f892b0a1a1dd451b87b7148214341b385110f820dc448d82a110be142c2c6854d13960a343e78457007528de2868775146e29062bb87d4946f14443e0831306e214141d487090f9e115c385492b8a1a24aa4e5ca230d4e140c51584030c6a29644f189ca93270074010835092b71e7c2b3856507a62536256805a87271dcc1c9876892871ebc1d886d492731f241d886e092231f1428b874291ef14dc2b148e389521112464c73f0a2e1eca440c53f138521f61d989588437264c254821b088d21d61d5883186261ae2027c04f14b51fee0278a368177013c05d41ff809e07fa3f1c04f11c51eae02788f68013013c00447a7809e24e2005c04f00151e8e027887c8f3f013c4ad479b809e23220acc04f02b1188602786208f2f013c43a4793809e24423b3c04f1061016e027805a8ea3013c3f1473d862a2962392c463054223c21c4c3890a011c2e26784d306721bc614688808d730db43844393872625022c3c10f018915b607680928a9b117c18082ac884716bc05642f5907a250a179c3670a550bc614682b085df14940fa87fa858b181c14f40cd819a0aba161c597005105de0578228809f0bd4177804f098a1d9c2c387a702ee113c2b9804f05ea1eac07787250da61fd427187970f26154c15ec38f12bd05de0bb876680b300a42cb85a280af054c108404f809e108c02780570ece0b0c385879f058a0af40c9849d00b205de2bc879a80b3073c23f80590d7211fc17782f308be0df43d183ed11d6153439e857302ed01662b6844f05e21e4c1b38a1700b115b6285850d0e4a1eaa178c2ef05e60ea41bb83ec80b3117c3d1404f80ae059c02c804f05de0bd43b3857709961e9c24b81de80af015c161c2c3092e161c5364177950a1eaa02bc6f10ece0bc402b879f08ce05da02bc2c5057a103c24e857300b2015c17982f50f5603bc3928569150a146c138856d0f4505de0bb894c85e30bc43d385878aee1d9a178c2f10f460b0c162898d0ada161a392c5371481161e3a882f10f4611fc2c38724950b147c520458787f211440f285868adb11fc3b387250ada1cf44c1c803130617622b6c2f305ea15b42b987aa85e311841784197839e065a541c1ef013e)))) (q (q (ReplayFast.packedGroup 6 0x282a565c49909992b26047800c9417282c33a4ac781c6024a562c123019e22be23587ab115d057e0af8222825f04bc1424ac385320ce20cdc1b50336077a530c3f914c2241200bc019002e10e2560c033157f0df442d45838a46057411640f581ea01ec2c1409981c6026255ec3710c95085610a84d685ab0cb416a80e69577002c4d74ab9816e0aba55bc5030e59294601d8a50807f143c55b4013802600fa22ec52308b9242628b890882b3147c0ac46ed80761bb2531c51914c527c601d89f0956f114c50b403f80be00fa4adc51f12b5166e01d859a901b00ec406490988a624220acc22f02b108a628f82289283147c4a04a0f8a32283a3bbc03b0eed1dee01d877a929700c44a546b580761ad2349c03b0d2526461ec899094cb0ea45324a998a3a2a62550c51f154122ee28f88ba8897146c225412f8a4604ba536c49714d929c62478a708173007405c805a89af0454062439b89ae0e6a483c525120d16c608985b0956b0eb42a948918a422242559c50308ce123c3c9842a94e711fc49b491989de11f242dc46b10b5218614e8918850709fc1418434882b0bc420a4779810608fa2d8c11b0b41160e00a85b08737160c46d403f801e00fa187c1cf10c209ea06ec30d061e03721c0c2d107020e6a2cac595005507a60f48a7285030a0413e83290ef126461b489910d752ac6184834a92470a3c4914aaf881a07ea556c40b03f707ec45e4aab905e1b22554c8230ee12a8e185830f01552a06245868e90f321e42f04a73861e22a2484c153121129961d18aa294b70a3c20c44af82a612ba528c52f13e128ee46f876e93fb023432c49df82ba148c51d494b88d624aa159c033045e11a409f82b5056622144f180af01a201d43cb492b860a0ad243ec3a310f9246e2b7877291ff090438048ef87f2114c30948df852e119415648bd8a7a1414280487b89fe27ec48e47d78ae215cc3b641bd837a2992368c65d11ca26ea05bc01b016d1ae624a89608cef19dc3ba86958ae21db233bc5790ce315cc3e444b3802a00644a58694895f073c37441af835e098a0b0c09102c10d3614383548443064c0a24161811619ea097c40b02c100ee097850f04421f1448d850b00761b0c2ea83730a261d1c05a83cb069a00844954229879602d41b9834f09ee0d3401088f71186071446f42218a1e087c097c5130076142c09782210452262c35786770dcd08a6285812f045212bc259815d10f512ce2578229025e144401d850b0d7a08bc0ae84a908c219c43f784fd02b112be1148221025e144401d86a90dea02d41e58373096508a62898229095e088409785130a1608a44c586e70d0614dc2548461143a1eac16d8a9914e6131a33bc375054200cc23186770fae0ad416b899f07a223fa114c03b0da20884288850b146e02d435c822f02ba08a449381f70c6f00342bc8658899f0ecc17a44af8e8615d43a442f580162942110c12f0076088417a84af06e61acc5538537023d12be25782f5044200ec1ba86b2895f0bd4110857900760dd435f42f58442144401d86bd06fa296a110c12f0a26144411082f5095e1dac2678736895f144c11084af05ea18dc427c5770e911e9e29f8541001518de0978a81099f0f2c05a84b390ce13dc08f44af85ea088409785130a1614dc26783cb0ac612bc2598637003a02d43b3884f073e0eb44cf463787960d340108767109e0eb43d344cf85ea151c4ef812e85eb0bd428987370a221dac110812f0542133a17ac2f50442144c45e812f0a2215e44ec84cf91de2a2217ac5111395088601d85110d7a27f426782210d82115c17a863708320a34150854c93fb00ec368c6d10d65088601d85130d5e144435e816704661acc097850b080627f41e584a908b21b4c222856904422502553c5770d8927f601d86d18af21afa097c50d0a221f0401d86c70eea04bc1b98928825f143401d86c70a221f0442f80b50a1a14443e0885f08be21ac368812e88bb08bc0ae89fd08b92a7e1828984942311845084a998a820f442b14a8b880611644514a51801219aa4c9c009001618f24a0c4f909ee089c2ae834e8fc31eac3f0493d896619c2495c0b506e60f2c1a784f712b60c0409483f291bf1e7c3b388de8f17131403bc077098d196e1cf8a8a8a2b24f42478a2b054a081a0b0c16108910566528879f02b1134e35e85150d8502de017805a81030f1452c403b816e02042ea891b0a1e00ec3d98367128213461c788448077020428785130e8e02dc48d85d5079600ec285836b0626264c1a780b908d60c043d583ed073a220a1c9c5770fa1020605b803b09a2134c285839310be0204289898b0e7e0d9c10285db103e0ca4146837108c60a8448087d7055a0bdc4cf40818726217c05b803b0a16262c43d851313160f2c1b5878b02ae020432d4393816e00ec285815d072624ac2888a9910f61daa54cc03b02ba142c01d80b710f62a02338c44d0ce21112027c39d009d2a062888a698aee1efa4e9c4a9088d24ae1c9850d14821dd21c9c03b02ba02dc2858393125621ee1e5837108c60a8443d84489257151c553803a889712bc204844c87271434077850d0a221f0401d815d016e1344269850b0726143428887c10d4e02dc28583a90a0a0dac54c89ff081621ac14243938f6e0d9c10289410bb60e3c40f8329051a1c942a9837108c6) (q (ReplayFast.packedGroup 6 0xeb449c839f03d2185c08a8a590b6e11b407984d7013602b42d6819903c2081445485db061a170c40f82d50c15066618084f280bf163c02f80c881eb15cc2bb809f0faa1254040c48b010220b202fc1150b1e171426b80e501ce017c07a403d813e15cc3e085770faa1d2c01e850310be1ccc3e7892903c60d9c04f8573100625f43f382770dfe197c100852b004611443e9837110b500f62b9809f0f8224a404f85730e9609443af85770faa090c370873303c608143f3865f0bb6170c08a825904ae217c1b389f70402026c295803d091612542478a590f9e0f1418b845113921f4a01ec2430dc216342a98241071e0eb41cf87191152039c52c830d007a017c23689ce8027064c12380e30026066403081cf0b250bfe2528aef02c50bc61d88246835f228424d8a28813f09dc04f84ed0da2093c5718579035e05f6185803b06ba15cc2c6851f0ace0f04424809b067602fc44c810902fa0f1c1c187570f8a27b440387c30fce11443f9417d817e15cc2c6833b061600ec1ae851f0ace0f04424809b021222641518565094a0bc40be8163092a0be427942f186ba0c2c0f084eb040a080445485db00460e3c40f855308e212e425b82f082fb226428f83bd044e08b40be894d046605540bd8787092a263400488150ca20794228880c8213147c2b2856703ea2a841de8109071611ea084c8bb04662a840bd851f03ea05f42b2856705fe1fac1ea810908f71d8c120847a8fd71e1c4a642ff83ea129428f84950a9e26a20d7c35d09da1b44127874311321d1c0d784e315ca2ba41cf8ad311361d1423f845105fb1fac40641af89da093c44c87470d061cec368835d00760c2c10782190ae616342b28a3f129a127c4dd805d0a061d1422883f90a5619743348817107a10dc40381ae82fb089c116817d0465027e1b38277013e15cc276858d0da200ec12780bf05fe1d0428f8a370aca28fc25284a915362b543de82fd092a0bec27587bb09e6114404d89150a550bfe01d88030fce28dc32f852b1132113c3de84510f760c0417e8ad312162a6a04fc579013e093c2b984ed0b1a230c34d851d0da202fc2b385651132256c1e883d3094a1f140b1849505fe2b2c4aa80c50046026c27984eb03ea2bbc2a98247025a0b943108078959700ec2db85bb0c2e199c1c7852b13da11443e144f3844e08b4119817d02f6133204fc24f0ae613b42c688c30e861b4412c8257049e15cc276858d11861a6c28e85670aca22641e9849f095a1f1402d805d013d13b6368803b0aee093c05f836709e613e427685410a7e1dfc4e18251100e1d242ed87e704ee2a342dd865f05f60314295809b089e089c116823302ba05ec3e884cd08a212443e644f38aee0d9c35186d10076093c56d81e109e62b2c102833b04ee2a342ed87e70aca08044a68307103e197c254802310da14ac1518aeb851a113c1584adb8aee0d9c35186d10076093c05f8aeb0a3e2b6c36f8acb022a15e418587c70ace159451f894d0782129442489c315e7026c113822d046605f42e7824c95b715dc575851f06ce1a8c368803b049e02fc565830b04ee2a342b38565147e0f0425288491386026c56d8af18466089a575c5770e921b444fb80a715972b2c54649f786ce200c13b89f6959715dc12788c30f7d2aee3ab82510e852a761e88a9c8da3223455d899d0a222bac38d851f0d0215cc2c6835d0616093c05f8a3f0ace15941e086d10d960454424809b129a1294565896109d61254113822d046605f40bd87869597129456589608da3147c2c685670782159451f851115e213ac2818af3046629ec113852b01361b42579c51f0aca28fc34084a515b62582578c3b10b1a154c23a86b895df12541db889a95d72aec4ce82510a32029c38e8aeb09c6146c3978aed8ae616341ae82430d96135c2db85bb0ffa199c4b5852b071e11444de855295d72aec4ce824f04a21c74082c0a70ae616341ae8567078219fc313858f09ae0412574c9bb0ad2267c245889b071e0f8c573c95f089e242a572c3ad106526ee2528acb133d26a616689a8863b29c437e84570f9904ee22b86e88087147c28886a306760c7c4a6804d0096049c18385670aca28fc1e084a50952270c3e8804313ce1bf422a852b0cba23944dd809b045a059409d800706392aee55d872895ab28fc54d8acb892a0eb444d4abb933a093c2b9858d118622324d4c009157526762bb87308eff14dc2a1875c84c703cc13145cf85fe076c5654197832e173c105416982d210da175c2eb15a908661ae833b096626744d4420f81f22b92079c0f30431027e34c87990b0a182440185db0b76174c40b81e300760314107809f087a136c20089e90efd10f614f843c95cb03cc07b884895c7200c1ae8ae1814e27da56fc30b15bb029c4244adb85f615942568567079e25343a8804313cd2b661e58ad9003a217256cc2fb075e15a41f884ad0ea12b5e3a883af10392b561748a010f2925362b38565079e25324f3c7ab15a911ee23d89e68daf1b8436c86dd023e1b5a524c06114912b5601880788ad715ac3344ad38a760e7c4864ad188d6132a42dc2a110b515ae2b58730959f280c062827b014a018418781cd0b252a5e19c829385262a5a561ca0f0e85166e08a859a955b13dc29c853b158522f655688bd03fa0a1a566c4910855282e053881311ca) (ReplayFast.packedGroup 6 0x19a432f88130bf2163c3fe8873042609ec0648a33034e2922276c4a50916242c264844f039214ac2ce827a80ef15cc02181151316107c2c68367002601dc39d8741061613b4569874504821c0c38d820b0bb61fc42dd881f0bee0ca42c8c28f159d13b63418381133e2ba4245879b0aa60c1c1c78ae680ef15cc2c6838106ce010c08a80770a3612a447b83c709da11ee23d830b153513b644c848b04761e0a03bc07703c61ca439780a715d911ee1e083c715ba2a6a03bc5730b1a0e041b38043022a004c10a80a70f7a0c0403b8a9b15a61eec228880d0e5101de485824108d601dc394441f8aee262c1b380130f7e1d2405384d70b6a16ec40982770cce084414e852b029a113c21889d30fa108e62b982390b1a037e46183cb0a3a23dc0e280df01770e0428e83cb13aa230c19d826b01760e7c18b823d07190e0624a8ab48473010c1c0884f0a3a0f2c1b380130a2615dc3ae81eb042a026c11c84f706fd08e611c88c28703213c2a186d3093e047c28e83670086004c28985770fa20e0437e81970a56197440988170fbd0e062a188c30d461e6c183826b063e1eac1c081e1108a0dc42358031099a220c15b80d314710e0628983cb06ce004c10a809b108a0dc42358867062e220a1bfc371069d0d061cf8844813f0bec254846105b615a426287a3013d08e636984ad01bf09c4080820e81a7107c52540438682010c2bc86d880ef1c3c18786f480870d0406f851f06fe00ec2b980430b1a0d9c069838f076e0e944ba80770af2058c17f89d50aca09bc1ea4077874a0edc2bc852b0d36058c18e844f12b60bfc03b890a81a70d041b3837f007615cc0218547063e090c517880703ca174c2ed87e711ca207c32f828101a60bac2bc852b07361ee44f6830b10da29343e140d3863e0d041b3837f0086090c51788070bb6207c14085d30bd2079444d85730b1a151c00985790f320e6c577848b0472058c0698a9c86830d041bf818392a61b2206ec1e5073608dc11c81830b4a16fc31480dd070222a21a0c04301be0dfc10585db0fce207c32f803b08f60d021cdc5330a6a0e6a1a0c3b11136147c57784ed06ba11c41468551078e23dc25484b709720d04151801b0561154624582d100160024166852b050e0a2c2288a890ca113b61d8889b09162bbc28f869715362b543cf83c7024e207223dc51f06760f2c47b83b1113611d457783410006001440282cc83ff283c3dc40df86fe15cc021858d0026142c23d836715de037c1c783a512ea090c2a884ed115207fc18589ca83ff00ec28e81ff094a27542b283d304e206e42638519889e14aa06fc5730b1a004c06f8579158628da06fc51d0486226c577848b03fe2a6418b83d1071a12b42b380df04e1142e55586cc88f716341d8824311361464577848b08f613c428583c7071a03a44dc450b933e283c54d447b8762226c1218aef091611ec0ff8121078e142c51f45198a3a230c1e589cd0202142e47b81c504e113b60f181e50e6911ee1d8889b04862bbc24581ff078e20e447b437f911a1b2c021837f0a3e0ec444d868115de122c4b083c7068223da1bfc0430d96004c38d82430e3a07ac1d8889b0d0226f4577848b12c20f1c1a088f71532142c28d87290e5e0d742c88674868312b425c875107e10c76245816285a3122c4c642778a32282a131c10104e1095e232890a808715dc36f8a8d0e62095c1b3851f0076010c10285d30bb61f9c472881f0cbe14ac12c86fd08aa115c0cb87d10f9a1504538856c84b30d9c295844f0d460c044698751041e1efc185847112d60a341c783f107820f3c1a0805b053a02b601882b0808707840f2877f0eba099c02180ad0f7d095e398803b00261d243bd8803141e026c2e987e70f7e204c32f851d07960d9c295844f04ae1bf44c7819711961f4212bc6a30602083c469875084a70a74544420f86020f2c49f41e98e5e283c3a341ad84ce08920ccc49112d1065e22a84570fa21f342b684a911fa29c207ac30707820f1c2b0834311ca1974295844f0fde0c7426240f388d61fba056c51d118628fc56c8880813f0b8c1f8403d875e26fa01cc751103a0e8456b84a50175004e2b98577013e1f5400984eb09c6140c3e780390e9615e407a85730aee027c3ea854f002500e604f85730e6600f405389f6802700f41ae85730aee027c3ea824f0e66004c071811515c609d43a580ad08fe125c247848b092a1c6412387cf14b207d41bf820b0072176c2ec86ff0b76203c26b893701e502b604f8573007a1ccc1ae830b0aee1f542c68553071e1842009c09f0ae600f4185835d0a221ccc10785770faa1ea437080ad08fe090c122875f0e32094c40381e50bb617642dd881f0ba209dc4aa82d113d2004a056c09f0ae615dc3ea858d0af224e42a9403d813e15cc3e0803d015a027c2b985770faa140c3e784eb0a4a15e42a780f5813e15cc3e4809f0ae61ccc1b3824f01ea1b8408a820b017e176c2dd80c50136066207ac3670ae615dc04f87d5049e090c3af880703ca176c40685bb04ee115c22880c50dfe03ce3e9809b0b0500e62b9809f0f1a1ea43528039032e082c50281ad0bb6009c2dd8262815b15e404f85730f8215dc3ea87c9015a122c24a8a59073e03d2056c573013e1f241b387330f8200f4292820d0aee1f542c6878d0f52093c05f8553071e))) (q (ReplayFast.packedGroup 6 0x10e00783670086017c2fb85b909ae15e434d86610ae62a342c680790e8612a450e8513014e14ac3dc844f15162a643c787ab098e0b6c18e405f8086003c1b38573151a163408a801304f607242bc869b00be010441d889880bf004c02181150af209ec0e4800f06ce15cc546858d01c60c7c02f87431132146c25485130ac60f0405c889b092a0c7454c8adf0f7101065468573008217d42fb85790cc21f14287852b08a21f0c4f6838f0c2e1caa020c043151a0454009827b0af21f14287804108fe123c3e18451142d0106287869b0f32072428f820d0ae6010c546858d01c602fc09681150aa60e3c03b82670f3e1d5c04e865f0ffa25ac020409d8a1e14ac2278a4680ef0e3c34d831f00ee16243dc83b912be0b6446a4079801e017c2fa87e70af21d0c401872a80bf15cc021800f151a16341b38115002609ec0e4857912221f143a1809f0aa602741c78079063e038c05c874312220d9c009851d0192017c04d859b0e5503261c7831f06120c5c19383b90ffa0b6432f8519099902e62b083830bba0ee204fc799022a11fc24b848f0e221f0c01f81cd08a214ac334865f0b1e1ff443984d7019228cc0518a48813b1a6c2b9858d01c602fc0968115063e154c1c7807700f31ee4053896b106a135a03bc51d0aca159c2c484ad07a60ee402d82d905ca133403c844f004616f4295405f90ce0d5415482a70999003e2b9800f0b1a0d9c03b851f0086038c1c0805f013a12a42b183c7013e122c2b6409d8086038c03b800f0ae6163402f838106ce147c08a8013017e175404e830709da069404fc51f153626a418581e103ea25844548247071e227204ec3810a3e0624028812b013a27544dc839f059902761c083c7059a122c27683e30aa5017e1c0851f0796230c4ea83411352002400584ff043a0d32007c0430aee0d9c03b811500261a8c00784f509f214b42a0853f0efe270c02f87bf0616144405c87d1095202744c4871701a6157404f86fd039e09ec2fa87fd12d60e3c5498a9e81a712a4288830b0aee0d9c28f8115002615a41e088490136089c2c186fd039e09ec2f985f711ca1984500852b053a113c10d409d8a3e1e7c2b483c1079e212404e805a817315dc3df87890f4a1a8405c86350f9902e6288830b06ce045400983f908a214ac32e86690cbe205c2fc858f0ffa0ff40f9827b09ae03244a38061146202942d0405f8aee150429f89c30d460d9c08a80130796017c254809f0ad21bf43cf89890e2e073c13d85f70b72135c04d8abc80bf15dc2a0853f13861dfc351820d017208542bb87d106761e243d286a109a2017a05cc3cb0f3e21742b484ad0171003e02185770d460d9c03b851f022a004c00787bf0a2206240258239153e010c08a807706ce15dc00787bf0a220c2c07182a301a607c43ae40f586ce15dc3df830700260454288804b047205a4167830b071e0e441cb82d50ac203d4265827b089e29d42fb42d5860e1efc2b189b9096e01b4158828d10da271c30f40f580ba14443c487a50d420f1c07a89c314da0294236884d0e2d0b3e23f849105be1f3401f86fd08d602b20b4c3070aee1efc28887a50d420d9c08a80130f0e1324227849f0a56257c32e86690cbe0e441cb88170bf2163c3fe827b09ae032423880a1002211ac1ff81690df908e635181c90f5609ec37e85f7032e29d20f8c0430aee1a8c0c48307001e1efc2888367022a1cc440381e50bb61f9c100881f0cbe008c2388aeb0a55062628f879f1299034e3df86a30a3e02fc2a2826703ea28fc2b3894d13860f045798848801f010c2bb87890f4a1a8c35083670a3e083408a801306760f2c46186d3023e256c4ea8267093e1f443ae800f138621141c7805f096e034c334865f0bf21ff413d8041864e137c46d804081a70c5c3e883cb063e06240698371147208744334041822a004c02041898a1e14ac22a86fd06e200c445c405f8a1e0d9c08a801303e2062426a805f11b507c62878367022a004c26e84df064e017e30a861f102e17e402f827b14620724227878683130d9c08a8013031207c413d85f50b821ff416a400f801e08561718844801f0b3c2bb87d10a1e017419d87890f4a1a841b38115002621141c7800f03121354299853511b6183430a861f0c0e205c2fc805f04f6069c21e400f8aee1e243d286a106ce0454009800e831301741b38115002607c40c4827a83e30d9c08a801303921e1c227852b008319740208668834b0e7c51f889b092e1ffa020c5e900be069411b400f89be07c4193861f0bf2163c2e2805f04f6032407381cd001e01020c4c5f30bea17dc2f485c10b7208dc06a84d70ffa0c9c4b8830d0846062203bc2390ae6010c4c5841f0b1a0e0403b82150e8210c43a388990a3612a450e856304e20f1c0df8277133d10c639d85730b1a0e041b38043022a004c218899f073e2b4c44d874508fe125c22887030a5600fc334865f0bf2163c3fe827b09ae032423881cd014a2922218c30109d9085602181151316107c2b9858d07020d9c10a88990a3612a450e88f704e20f1c0df847b04ef122c3c1421586ce010c009821503d61d6c3aa80a709ae16d42dd881304ee199c10884310a5508562b9858d07020d9c02181150026085405180a70f2a1d543de830109da2a6c1cf8ad311361eec23f849708a21c3c295868d0cba) (q (ReplayFast.packedGroup 6 0xec410585d30fce239432f852b089e115c22886ff0fa624d4180875107e2276c1e08a0f14021d2c14e88f08073003c2b98a4080570d9c00780130ae615dc3ea858d0e6600ec01e86e1022a00ac37f830f0e32090424b875f0aa6201c0f2838f0fe208044ba85f70a5605b413d402b801e15cc01e86e1022a010c3a58733007615e43e485770faa16341b386a70f52004c01c87cf060211ac45287190416176c3f887e70b76207c2fb865f0a5611443e9802b00bf1f042c88470807322b401c403d801e15cc399803b0af21f242bb87d50b1a0d9c3c687a901c60ec4121890d007a1d7c10587cf0f8207942ed883d0616207c4068329073610442d540438ae6003c39985790f9215dc3ea858d07020d9c3c687a90d4a004c401877b141e028c2e985db0fe21f0440985bb0b86207c2fb8693007a0e3c49c839f064e0cb408a8a59061a255413d80e708da01840d38a42807b16341c080810aa500e6486848f0f2611943ee402b88be0dc4150886b025e1532007c05f008600ec2bc803d06ce003c27284e309ce0c7c04f840f0a1200ac03f87c5095222642b18267078228bc40380a50ba500ae04f857700be0c2c021803b0af200f41b38039001e0c7c03f80c100ba02e440381e50ba6176c3f3892311ca207c32f82eb050221b4295841108ae27c415d839b0b3200ac50240b9801e00f4021809f00fe02e4133831f081e142401d836709ca138c3ad84a90ac6082c1e387e70cbe15b424a8550818313940c4801f12621a7a05cc07f001e010c18f809f081e14242bb803b00be08642bc803d06ce00e427284e309d6004c2b980bf077a159c4a6889902fa0f0402e87850f42045408986dd048a1c5410585d30bb617a4472881f01ba235c3ad809b021101fe0078043013e017c185803b007a0d9c22883f90a561974334807f107a099c40389b2813f15dc2bc800f013e1f0c28187c6813f15dc021803b007a0d9c00784e509c60c7c05c80c10a06027c34e87cb04ce1e7c2548759060e158c40383c70fce0b4432f85190989030627284e30d4614243e8818908b212a41838563098a0f1c53840b980be010c01d803d06ce00e400784e5085a0a8c05c85030d3a0624183809f04ce1d6440385db0fce207c32f886d0a560a342278455056200c437c409f801e139401e85030d3a0624183804b0072138c27580bf147e0b4404f40b9807210b4151857700be0c2c021803b007a0d9c00784e509c61a8c0c480b904ce1d7440388c701ea174c2ed87e70dbe239440f865f04b214ac0cb86fc8173003c272803d0aee1a8c0c4830700960c7c284803909c613ac05f8a3f14e2027e4d084f280bf010c01d857900721ee434b803d06ce003c27281890aee1efc28187bb00be14ac22884570f7a1bd425480f280bf254c021c5790e56017c021803d06ce003c04f872f09c6139425485630782103c28884e70d020624082852b0cba029647282531401027e01e800f00861444185836700be11441fc852b0cba01fc133803911ca12cc175865f0ffa19a42e6858f0bf2205c272896b10da0e3c14786810e3a062402e809f021e09e44dc83c10ac2235c07980c102ea1b9204fc7fd13560fe41858013018a09ec0528a310b0a160415d83fc80bf003c2bb80c6808700e4394403d8072262c00780430aee004c04f803d141e1a0c05c836709ca139c069852b089e114422b805f0dce28744a48aa481a700e40218953013d00f600780390086027c2bb898b06ce004c3a087bf1006140c2e987e7007a204c32f86930a56053422889310f79010e2bc80130085027e01c800f0aee031c20787290616262c1b384e509c6004c05f809f0d0208c438d80a701a6035c39784a911ee0f041a185e511ca07ac32e871d0a561e6c082c44f0fde29ea06bc0a70d020d9c228852b0cba204c33a821100ae07ac0a686e50e3a24cc3cd40d38026159c08283c10e3a07ac2f2409f93161d240538367013e0f042b184a90fa211444af852b071e19a44dc858f0b0d031e55b8730813f0864053830b06ce004c1a188490bca189c31188e5023607bc0f6858f0bce1ff432e80c7042221b44d5852b002200040b5859480ff139427185670aca0f0424f84e309d6239440b834301ae10da01ec7bb141e1d1201cc577001e139c0098367007200f401d85790f8e140c3e1809f0952226403f874304ce28bc40387e70cbe14ac22788a280ff0d9c27184e7100625f42e986f71026118403f8692813f00f401d85790072003c2bb87c70a061f0c1b38a1b0f89027602d879b148900f6446803986ce15dc19d800f09ca138c0098573063e0f641e5811f0da6159c03c84ad0216026c00e805b013e1dec01e840f0a1200e413380c90eb6201c2ed85bb09ae031436b810f0139032601d8367143500e6009877b007612b402d83670e8e00e4228850b0a56244c26b403d8796139403c809b09c6159c4ea83670172099c0648503007a1d6426b8837100d03261b3875d100e176c2dd80c5021e083a05cc7490a061d1204fc3670e621cbc281850f0e5a114429586690b1e135c3658751013b0ec440e407989d2138c1bf403d8da612b41e586db0d3a1d444ad803d103a0e844c94077908e14aa021c0430e85017e0f487bc808707fc3954041860a2482007c00f151a0d9c02f85f50af21f9c02180411132099c3ab88070e55) (ReplayFast.packedGroup 6 0x2743b7816b009e1dcc01d836712a60c040d6404f82d61dcc0f7809d0ede1da4283820b0fce197c027844f06ee0694384416b8d660f64468877303de22c204ec77308ae15bc2ba87750eda07bc04e874d03ca20340be86b311a222c204ec7730aea1db40f7856f0eea115c04e816b11621aca0b5c953009d02762a18689024a048409386b3013a062428e816b0ed507be1dd83ab0ed1013e01d80f50a561db42b7836706c21dd43b4876b079605f428e81ef009d085618b834b12020f4433b421185c20a6a100c363111e1f120ffc03b03ca14c43f241fd863202c41a840ab842e084c07b80aa83f714fc4b741378ed61bac35987710ede03ee1b0803e81b70ea41bb80ef0a0a1fd41c0848b01b60b340058009050a0a2419c40db86ee03bc1d4850506020fd43fa80ed092e11fc1f68103121a0c541e383390d4e1f3c14680db0e961ccc0f182090bb2203c20d841d07f2113c3e984570dfe1eac26584ab0ece04da06dc50506ee0ea418a8339051a03bc3fa849706020fb41e3890d0f9e1a9c1fa80ed08fe1ccc06d86ff08ae082c408841c81b70ddc1d4830107ea0fb408180db045e04da06dc46b0f5621c40198136804f073c00788070bb2203c2c585d3102e1fc40f2803b07f2114c53e8419002e05d41fd89ad02de0b4c13e802702a2053c2bd82910bfa17fc30085fb0c06128421a82e9053e167c2d885810786095406d80fa83e715940df847c83e314bc3f241bd89ca139c0a681bd138a10da0f7c56f0eea07a61e589d482d704f40b58736835b14ac2b7877508aa25943b884890922146c254811b12b105ae38f80a706c2078c406877702d627ca0a3c4570a550516037804d060a12d20a0c807053a174c4728a00827b017c3b44093800e024a09bc895012504d628f81ac82630e8c267411b8a8223f2078c3c711ed033628f822512661e7a047c7d701dd020e11d81bf031d017e066808701061dbc0a58147147a06840d1808f0eea1bac09b819f023603bc535889b0766017a047c6eb0e3e082c3f3865f0076115c29583570d121a54098856f0ee60ea43fa84f70a7214ec453895907f2120c17d87710ece12ac26440838e3e021c375820b0fce197c066803b0106023c22a8771052e28ac48d408f8a5615c42b783570eda1dcc1d48aad1219020e041808d012219642038141026609340778775081e2314535852700bf017c4ac40838eea1c7c10585d310261acc041808f01e203ac32c8141026604d444b82490a861d8c11f8737049e078c33a88310ed5020e35987750e3e021c375820b0fce197c2e98813019a00ec0498007028a06840cf81a3010603bc3ba8a6b0a4e226c3fa895906661db420280f5089e10aa041c0830e3e1a243b9824b0aea150c3b1876d01a61cdc127879b131e0c1c32687708263024c122891a81eb0da429540878e3e021c09f876f026e04f4098803b01ea082c3f3865f03de0244359857106d207a43ba41ef87b21c7c01d824d048e19dc0f4835f0ed60c4c28e81fa83d307a429540f5810e04f43b6800701ea024412683a90d1200cc56288b081eb024c07688b4810f196406680f5010e052414b8ab3091e1db447985710eea149c5358958810f03d438f820b0fce197c2ec880f011a1acc04380cd0076050c0d1876f03de1db42b883690eea14ac2288771095228420f7c3a906ee0ce4146888908c6227a07ac71f04161f9c32f808f011a1acc01d8773049a15d40a181a10eda03d43b740cd8e3e00ec28385050ede1dcc0668659029202340d086b30aea082c3b687e70cbe03d607a897a819b0334283876f0a0a139c38f81ef12361dd2066c507028e04c428287730aea15bc3b68775066e0cd41988301108a24c442a82a3019905f61b0817c83df1dcc098813d0e0e121410585d9101e24dc0e6877083db01840b8411b8ee61dd438f803b0416174c3f38813102e197c0f6809308ae14ac1ab85750eda07bc3b5811b0a3e146c39b877103c6266c0a981c7867e085a08dc301026a04cc098871f0d12046c06587670252033c25681d30f2e071c4c28737049e2aa208dc1351162120c197811a83df04d4189851d0796046c1a780cb090507b610587e70cbe1dd404886b30076115c2ba852b0eda0d841d5817c83d3113c22881a70ee103d607a876b06c214ac22889d6839b11840d3c51b11c5069614b84fb062a277431a848912b1065e1d4833882fb21143b5416d925a047a0b4c15b127904be12889d0825b249420e411f8ca2114431e411b8f4e266205ec0ff0179044e2a0838c82171084280410988ca24aa082c1290ced011e1768047094103d61e5851d13aa013c42240f38aee1ed206ec4910999035e1a9863e81a707f43bc40c7894a030623584c681730a6456640a581361dea04fc60f0c490206570880280ff251c2ca405f894a11f2021c52b103619d201cc3090a0100ae245899680270c5c1e8834e801f15cc0078367005600e428187330f9e00f400986fe807b00ec22b8892802715cc007802b00721ccc01d85790f92140c3e78301002600f4370811506ce1ea4021846b114a1c6410585db0fe21f9c2dd881f0bee197c29584510fa61c9402f4043801e15cc399803b06ce004c05f874b0462200c0f185d30fe21f9c10088130bee197c011869304f614ac0a681c90af900f63e487330076140c3e783670d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f63e389530f5e00ec3eb87c9011e0b3429587d9041600ec3b687d70f920b34295835b06ae003c34c87990ba61764409881704ea1f0c16184090e860804148827d02f90b0e407858b0d7e00ec02e8305005e0b540c483f9126e216452d847f051a0abc14e8435093e06c423784c90942072432482c302e90b5647c827d056909d601d876d0fae1f2428e82cd0a560d6c1ab800f0d7e140c232848f0b4e09c425282750e8602d42048013060a00bc0b188a1056d09d60f1898f02a609d42e542718aca158c263878b021a0e6c0dc83bd04e10b360b3845505aa1e3a109c95305e508062ec880f0b16174c4098859051e01620bec1e30a3a0d5c01d824f04261ad40a6809b04020b3427d856102f902ce059805a819b1d0c55d898e80b3054c0f1803b042e263c07b88e902e206a403080588007000c066441f8006279a205c003115d0ace00182b285cb000c17244098006256a15dc0030575101e00189e28807000c3d543ff800626ba1fec0030e710a1600182848517000c14542c780060b1a1fdc00311090b2600182c88513000c14443c380061e8a1dec0030f3d0e6e001879a872f000c3104393800623721c8c00311c10e06001876686ff000c429405b8006016a1aac39913010d4e14f89b0869b0db41a5419788aa12ba0b6c03b0cad02962bb866d0006195c01d80bf032e0a2c16482870cb2003c33d80a50e9e201c3f3865f0ae615e4295862d14ca113c44b816c814b02fc56380a4815b11ac18280ac832f000c335828505120d5c1b387810cf614140cb42098732046c10485db0fe2207c33988db0a95046e26c84df0c3101e608d8078828b10b40a2416982d201e20dec42d037904de2168136839b073403c41a7834e01e213bc27700f106be0d78078868722f403c4341946a01e2198c58300f10cbe4488078861f277c03c430d885a1752183c42d11910bee21684d285e32a7c03c42eb942201e2172c7e100f1081e103807885c315b403c42d9951201e216ac51500f10b3e22e8078859b192c03c42bd885a27d215dc7e300f10aa64518078854728a403c42a1944601e214cca2100f10a4644c80788503287403c427d93b201e20c3c18700f109ee49a807884f3261403c415b82b601e20abc15700f109ce150807884b312ac03c4255894601e2128c43f00f10936205807882bb057403c42398a3601e210cc52100f107b6231807883d3148c03c418988be01e20b2c42d02c905f62268078823f111c03c40e1888a01e2029c44900f101462218078809312a403c4021888201e200fc40900f100762018078803710b4151400588b201e2001c239000a000c126869b0752006a002c00502f9006e08f8096800b1a0400280030cb215e434d801d112e1a7429b811f003619f422b88030bb2203c00f847f0fea025a00dc003000a19642bc869b0aaa012433c802100362afa024c5790d36014c0288049001e036c42b401f803a078c010801f14fa105c34f83f70a36038208fc0050006047c12a41618912131208fc11f07621a8c2bb800500060eac33d83bb0d01047e0028003023e090c10c8658823f08e400e800500061d3c0f58513041a014c0288021003e196413886810ae60944403862d01de174c3f388c313da2144409865f0d2e047c33a852b0cf20d6c0b0411b8a3612a408d40f188aa2852075c1ed0dd10386254844c803b1a0c00e851f02f900760028003003a18da05dc57101dd007611c8189046a1a0c0298051003e007405d84f90a6e09cc11640bb800a000c075867b0d0608e405d8659001e19e431681890092008434081e501c213ac274850302b21a7433e8457101a0d5c1ad891d0d2d03863408005000603ac33d8683047202ec32c800f0cf218b40c482350092008400f838101c2056433e80f1059a112c24581e900f2154c34b825388aa0af2078c39f01e22b4c2a984a90d3a11fc53f807881c30e0412c800309fa13fc12982cd073e0f1c07881130aa6038425c812507e1094e252848b13aa11f42a98253033a0f8c4bf4259947e159425282cc81d7001400180eb04ab0034126c5790d1103ae11c8505031208d40028003075219642b9862d01de226c1c0848b059a0f1c51f8315022603ac070423984321a2210fc455101908662bb86a283131a0c028804900a624ec00e801f154205f635380bb800a000c2b98658814b090c32240798ee20e4c12a8079043e1f142aa80da80f3087c3e2872f0f6615cc3e9824d0a7a05f40c487470432230c05d83cb00f2093c0524189843e1f1429e82390d3e06242a281290cb62a541d6891e84331cbc0f187bd06160a8c10f87c5047200ec40187e71152197c1c7852b13da0862126c21f0f8a1d6c1268193047222cc12342558ae61f4a129c2f1113509362b987d30e2a1cbc40387e70cbe087c3e28537092e1fd43d982390e5e00ec34f817d0a56113c126876704a60954434421984321f2a12ac239043e1f1434f8621097e0f3c2eb4253889e253a126c1d314dd05f611c821f0f8a1a7c0be835b0ece1ef4125c4ad0da508e63b8839304721dc42b9821f01b61f1211cc7b30d86003c3b8422586ea255a10ec03b1125086e23288cc8433115c56086fa83df115c07a41ad86020ddc46f41a58a3a15920bec35b0ae61ef410787d282d70e743fd4117822e280a04ec8730cde243a027c71f151e) (ReplayFast.packedGroup 6 0x1c221f7c56f07c715dc3ba434d86260864139834d03120f8a151c3ef0f6e0a8c077850506ae0da41b08301035a1f042a983a90626122c1d0817c854700ec1f787b704161f9c32f852b089e115422b87cf052e123c15143ef8e660d9c107858d089e115422b87cf091e243400e838f0659058612a8160832308e40c843d984320c4c1ec432d944e0a34456832c80f303bc29c853b07de0e2202cc07900b110ae03c85ee884701e42d4425d80f20972210c0790c15107e03c8584881301e42d043f580f2168a1f9c07910010fc616a83a687df13d42818634871315cc4ac4387870e0e221f6c3c304590d1647288130a260d9c18580a70fca0d14219821687d71aac007870687d30bbc1d4407980f21e942bb876487cf09cc1b882ac87cb0c0415643e38602036c1d0827305420a4c15643e185aa0bb41d443d984e60d321eac3ab00ea0ea21e7c51d05de27521e6c17d0452122c2a943cb835a0f2618083a8878f0c04266407980f21c8a1e2c25909950ee628b8a6081730afc05c417d81b605f217cc04b083d07361ba81cc83330be40cc422981b608a21d8c1ad12850ebe1ec83d4801b0fcc00643ad87e200321d5c3ef00190ea61f6800c874f0fd4006412982520032090c1210019048e091800c87430f14006439f874200321cec39f00190e061ce800c86ff0fa4006436b86d600321b9c37300190dc61b8800c86fb0df4006437b87ce00321bcc3eb00190c0e181800c86030c04006437787ca003218ec3e300190c161e6800c85ff0f3c00642f787920032178c3c700190bbe1e5800c85db0e9c00642e9875e0032170c3ad00190b5617b800c859b0eac0064125824a0032093c12700190b0e1d8800c85770f84006424b86f200320d6c3a90019036e1bb800c80f3036c3b281ad001a15cc3d482e100f2122c24a824a85230954481424b801600242f8422989ee14e429d817c80a708641398052841f00ec109416b807614aa06fc803134e242206dc0db07f21e740b580df0ddd05ae06d83f902d61e7206dc03b04521e742288291102e19743b285770af215cc29587a5001a1ea4077820f0496036c3c8424b801e0d6c35b879504960e02107c7a901b6083c3c8835b0f2908a606f86ef02d708a40b586b708ce0df40198301056a006c15d87a90ae61d9215dc30111a60e04107416b82d608a600681ad8af21d920b5c0bf08ce08a4283816b052e06b41bb83a713fe006a114c791001e1d920b5c507052e06b447a801b106221d40b540df8eca11542bb85790ae61e9400687a90a6e140c44b848f0fea0e3c3c8800f12be1adc3ca822901bd0a4617482ed08690a0617c82068437119410d837f006909f605788ba82ef07e40bb41f183d607c2102c22f00660b92006ca87001908060fa813483b712144c1400d801a1caa0e6c27303f906460248562831b0bf420e8357141905f62828a65152d058e232837f1199031e29c801f04aa11f2006c00d0ed9023e12681e903ee1402006c00d0f8e023c28280c708fe123c2458495063a1f0c3c78a6501a70c5417e83570672229c14684dd10ee1072063c6f7018e15cc3e48537019b08e4024818904e1031e2b980c70a0a1f2429b889b14d6299425280cd0a3e294c20481db060a1322066c0c704821d5c43c80cc818f11542828711039e15cc3e4889b01a6299412384a5018e18e43a140c78a3e2952047c00d0f8e023c06386d90ce2034e1da85051136225c1218aef063a1f0c3ab831507f211440f288a706ae2032063c0c701c6091c282853d02c619dc2aa80d30f860fe4228817d14ca226c23f8495063a0bf418a8357114d05f633b853d09161294235837b006609c4277808d08fa06341fd41638a0a00ec2b987c901a61f0c228820b0bb21f9c407865f126e14ac23f877d113611ac28e8a65094a09c2069c7c9091e225c4f78a64818f076424b85050ce2226c0638a64811f1f1c006808f092e19c429b80d2811f023c2828163113619c20b1c08f14ca14e433880d3847209f2047c495063a023c338853b05220a04201824705e20e6a047cac902ae09340e68670801b1f1c3b6808f02fa1bdc00680d30fb211fc3eb87c9091e1f0c100875705fa114414882810736100c17840d388fe1ebc3eb87c9001e1afc16182050bb2203c2478495063a1f0c54c89370091003601d87d70f92023c15d827d001a140c3e1845101a61f6444940d38f5e00ec3b687d70f9209f43e183f908a2003c35f82c3040a174c3f388170cbe14ac1ab803308d609c424f8435053a21ba006c08f0f5e00ec3b687d70f920aec13e800f0d7e226c16683570fb20b0c235820504e2174c24f8817001a1f0c22883f9086a0a7410a896d05fe0ee2006c46b0f9209c425684a50f5e1db400786bf028604fc006816303222544123856101a50b361c7803b0eda1f5c3e4827d001e1afc4ba852b089e114401982710f8612944b987b906ea0b0c10285db103e0cb4146813f056e003417c895107060022161c1e303ca1d0c3ab826705dd0aee3d784e30a3a147c44d87b90fb224bc3a1427d809207b4138416391360edc1d28163080a090c23382ff098e04fc23e81d5031d09d62278451047209c2100c47f0f5e00ec3eb87c9100e174c2ec88e5101e24dc0f68239092a012414882810ac6100c1e082bb0382047c245816315320a7413e87d91401)) (q (ReplayFast.packedGroup 6 0x2ca01bc03306fa1102016c5730e65000e0018579006d000e0018525016a08bc1b9887b005a1e5c0e2402d805a04a40684037800608bc29280b5110e1964001871f0076149405a822f03f2249c18c814d02ba00cc1128375006e1e5c0fe8941117601d414e874d02161dbc22883f901ae10e2085c469056e10a40854003842a08bc09f87bb00060a340bb81f702aa04d43aa817907f21144329872882f305dc0fb8155042a08bc28f8a57040905de09f81770293064c0a44177800604fc10a851f045e1c3c10e81f902ee05640eb822b05be0b5c0bc84cc8457023414d421d850a000e10a822f043a056400180ad0036057210ec1f903ee195209fc215033e04fc00d821d015a05640fc8654843b085428f819f00360acc2348407055605640ee8427099908563b585730f810716019837d01a106f61c183ae824704a4091805a82b714741b9843d0ac60f540ad83aa834b03b409541859136138c0bfc5630ace056e1de839b038a098a0abc2ef02a20ef421e4151825210fa0a7c03b065a113c4bb4053849a055c02941198202016a082c301075903ce06d848281cf0c04262404f809e1b3a035c0a701460fd41f9860706a5019603580650561036601d88b681a70c04092837d074d02c63ba80210e6502a601d839906ce25d4179403988d60c0415b4037844a02d408287968053056c45540218af215dc3ea80290dfe00dc01087cf13da123c233838f05c206b41ce87b714b210141964021806e00a437f85770faa15e401087b7001e1b1c1be8038811f201c33140398f6e103c180846b00660adc1468039074e0b8414d403982460414201805b099609642288630804303bc28281ad0aa611fc24a84970916296418a82fd089e114418080db07520e9c19c82f701da0a34201820b048e132c2ec8259101e016c20d894b07ee00841a14037807200dc3e740398a520d5c01486ff0aee1f542bc89ed08ce0e3c0d6839d0f6e257c00787c10d8e04fc1808033110618b4201817f0162048c06840378a520d5c01486ff0aee1f542bc803b006e1edc007835b0d8e1f04180846b00660adc15a828d053a09cc42c83f90c5e21fc32988170e961d7c21c822f03ea116201bc0ef0a0a06b42a9847f092a122c0698a58805315dc3ea80ef0af202a404780f306ae00e43e783f900521edc28281ad0aa612542458a59062a229a014c08f00721f3c1fc85790aee1f540798357015206943a582a30d8e059c077803b06b61f041808525016a00a44ed83a9021e041409181250742016c370820b0ba6176c2ec88170b86203c49b885908fe0a34191855301ce13ac01b82e714b2129c0de83ed099100a61fc85770faa0a8c2bc803b0f1a1a941c782e112720e741058a590ba6176c2ec846d102e170c2c5880f126e216452d828d05a6061424381cf02de05d40a8814f00460abc14e84350942192432385970afe108401480d9023203920c2c78d0d4a190c32086ed0c06281a01cc5790aee1f5405481a50e9603bc28189ed071e0b840d6839d0f6e257c52c820b0f8210142ed852508ca207c47a828d045600e419540f38af215dc3ea80a90439023e2bc85770faa06943a5818503d202a415186c701de00ec2e4865f0a5603cc3db8505035a154c04684950916296418a808f04560ffa054c45508ae02a43e741af8a0a06b42a941a5841a1d2c40185d30bb2204c2c581a502a61154504898e834b1d2c40183e30faa1764407858b0af203bc05487cf08ae25f407987b70a0a06b42a9847f092a122c39e818c81e70d5c1ad87c10602062410c8273042a0a841f382b514b2008c16f882502e902a6077850313da00140d7839d14b20c0414840618e4e1cfc05487b501de037c237806081531edc07984810ea6150c030c4530e4e1cfc0a981e30f6e0c1c34880df1006208c24f85d30bb2093c0d981a51026162c25087ad042e23a40b8864f0152018420f40f3846a009e3b4802701e5067e16780af061d03ce2bc80f3033e15cc3db419f8472012429b856305e2110c14040278e4e1d4c0f2803b0af215dc2b987b50f6e009c0cf849f094a117c4f687b108a20fe440385d3101a194c40b8357051a10d414e83e588d60f920cfc19f004e15cc3db85770f6a14dc2bc84a30ac60bc417f8443080613220cfc19f0ae61edc2bb87b50a6e15e439384e30a3e1cfc12382c313da154c3d8847f1305128e2bc8300833f15dc3da8497004e15e40ec83c6804f15cc3db85770f6a14dc2bc87530de6009c07184a3091e225c22f8405094a091c0cf847c89471d4c2bc85730aee1ed4379802701c611543db872703ca1ec44038a7d07f2203432985d308fe0a34409812f0e7e147c23d870d06ae0c04251845f07520bbc17f87ad003611241b082af095a02dc35d44a3894a275417f844887630c04157402788aa1c9c0f286d5076209144f6870d0f62009c40686bb06ae0494241c301074d11ee0c9824688c7049c02d446185e2064222fc39d05c21a3a0fdc1b9036a24640fd445d8cd2197c2e6887313ca05d222cc14d120d0a060248189050209c42a0853f0d1d1136177834a87d30d5c4c883e888970dc41d44449872e1322223c3a10751111603c890c88871254540444186020ad221fc30300190f1e23583c6887b14741778566886f100c2654433873a0b841c444318ae61da2216c3150702) (q (ReplayFast.packedGroup 6 0x26c482824f038a1154295857106ae1f6c4c880ef0d8e147418980130a0a15942528131052605da09cc20114aa05640e1813902c90576282815c838b00b436385730d65069e0c48290805b00b424a848b05ea0bc40d386b301ae14dc24b82cb0d5e147c2b18567095a061c3ff41a7892a122c17a82f10a6e12e42b1851f055100b629b802d034e143c35681af0aaa0712016c5370aaa00b424583cf035e1af428882ce805b0a8c01684e30a3e226c154c6af05961aca016c5370546243422782d30322158c2b3850f093e12f425b889b005a0b0c15489870cd10b4e2aa82ef05e21af417a8511092a0a04167c6ad038b254c0e242a385460f3c227818908ca11ac17d801b0d820fe40d682a3094a122c18084c903921aa42aa82cf0d5e071428f89d505761172167c537035e0c0416782d30602081c29b81af059e242c26681c905ae1aa420182ff0546226c1d684e30786159a16bc50f02a6115437442d388ca11ac36086a912fa1ab2167c2cf0d75071635d86c706020714227852b059f18741f483cf054507163638301040e14dc48584cd038a187429584510d820a8c4f641c585de10f41b881c4859715cc36385790916125417a848f0d8211fc29b82f10322260c35642c38a560d5c1e442b385620aae15b837100350a8e1ce82a285530ef418184cd04ce1ac41e386c107f21ab40f2803b089e0c0c35488070ba6176440b880f086a106414e828d043e0d5c157806d00190a8e17082f485372624015424785de15a211ac189055108962458495071106861ab801b0fb60f92066c1c9039e1334249802a805b13942718563095a064428287270e3e003c356802d06ae0d8c017402d8af200b2017c301044900b600786ad005a197c3fe8247071e0e7417081a112c20f3c394801b06160c9414684a50a6e06ec18082af099200bc0fd805b024608d2016c29b005a15dc398844f019a114439684450af20c041ce82e112162582066c5770e6215e4066429b8ae615dc2bc87330e620334287852a848f0334222872d0a6e197c43982470e4e29cc0d742478602003c356829b0246049425682a309c6226c24b81a1048e0bc41348568854714dc2b1856505e20f0c0d084c8819b14dc0c882f10342033214dc1bb074d0a0628283b3113509f641e88030e6509d62b9877284e30c2c053867506ba1fda122c245005509360058009050d092600786c084831af400787ac8287050c015423585fe0032115c5770e3d06ee1be80db03750896091800c843b0d5c1b483610e520d9c3938215035a14141898301088e0f3210ac99d0e3d06ee393800f0d59068624586b882a30e3c1d34145873a2582084c241005502162e7802a80f305442b3404b8372159201bc4650a0601e41be8301035e154c26684c505860e7417081bb12b2048c2528291080a00340d0804b03be016c01b83050035012e232804b028a0f5c0848349068e1404042809683fb0c0420e8937051a06241f341d7835e14e429d838901dd069e11c804904e1061e090846282f30c041dd803b08ca133426281bb02f2115410383ee82f30bcc29586b306ae048c1d3415b8b9a21cc0c340c190c60302015c02b0e0d055e06d842c82a305441cd411188e60442015c5790aee15cc38b871900561c3403ac15702f100ae2bb87170af2056c38285730e3201d438183eb11fe200c2ed881f03fa069c01582f106fa0f220d3c5770e2e15cc2bc871902b61c1445f88ff00ea1c0c40185db103e07f44f687130fce197c28981a7093e012406f84510dc6075c29541a78aee1c5c2b987190af2056c38288bf11fe01d438188030bb6207c0fe889b09c627b438987e70cbe144c13a8563034e14aa102c4a508fa08ec2b241fd871e0e74170896b11b20f3c38741d786ae06bc386835b0e1e0bbc21e8301078e07161e1800c833f0c04006415b83ae15e40e2819f0a6e225c38981fd00560bc40ad81790e19056e0c8845100ea1c0c28983eb02b61c3c00d835b0a561974409812f02161b8a0fec537046a06bc386824701a60faa0e2c2350586091a09fc51d027d01de289845500ee06f62898455108105de01d88270671055e29b81bd035d01d6383870100ea15dc2b9857900421c5c29b81570e1a07140d7870508fe26dc0158a7f08c1055e38387010ae6008428f85770e2e15e40ab839d05c223644ea8177034f0bbc1ad870e82af0fac38387010ae600842bb87170a6e01d401d84450e26115c449835706c60d6c0ab870e813f0dac4ff4075813e0fac38680750e021c1c0d38717038b14f42b98579004206bc28f82670389075e2bb8716813f1c1c04f819f8ae61c6204fc6e3045e01d428f827d04ce027a03ac6e30e0e1c140eb870d0ae61c640cf83eb00060d6c38081e5006601d4406419f83ae1c3437183eb00060cec38385730e32147c389819f00360acc2bc837c80eb114403a81dd0681075e3808707049215cc2bc802101de06bc0d6851f048e00ac17885630d1612e407483ac838b159c0dec2f10055069e2bb870682f306b406d83c880a707b402941778e0e14e4165838f007615cc010851f005612944ba851904e105a608681bc82bb0e8c47d4159949e22ea09fc36b109504d617b83ac821711ac01b40d785e20e741d640d18312069a059c859051a0ec203ac15d03d2000c19d822f02b20ef427e822302d2) (ReplayFast.packedGroup 6 0xd5c1ad844d0ca9092638f8a790ee5090e0ba86fc846f013c375422b811a0b2210ec30104f1086e51681ae84331184058421789b61044194420d816215cc106835706c60d6c180876b042e1bac001846b0066011c0f182b708a20fe43784217881e059c06c420d807a15cc01d86eb0066082c2ed87e7103e197c29584510ae2011c1be803911da1daa0a3c03b028d0826092818282e30e9c52f800c802300440b8418d8a0a154c23f818c808f0dd402342018122060a045c08b030507be121818283bf0b340c141d9873225120e9c2450305073622880488397113c22883030092132a0e1c46b11cd015e02b83c68307060c36540a1814203120dec95303dd037616a80dc80e301c410141b3890a0822030c7270e7e078c0308a7c836315545358281014906a60a280790999068e362800f0f69067652582ac832b0e9c1e184c8814b002c05240f9881a03e423e419386660b720c7c50309360b8444d40438a26010a0c5c39d12b105de39b873f001e1aba0b9c1730f61029600480a50cd505ce124876e82cb0b7c171833880571124015416385d600aa041c1930105052e536802a828b0e5c015413f914a00aa097c19d005504760e9802a808b064c02240f9831600aa07ac193093903ae0c981de81bf064c0c740d98326052a061c48d005502ae24c802a80f3125c015406b834600aa02bc1d900550096289815308aa0bcc32e88130cd2173440b88e500020d9c0b880eb036200940358057042e27840d985ed0c0a003c26e81eb08720a7c33f855b01f20982038c5d310260362031c30b06b6144c138834514c61974217852a80a700ec40387e905e5011e10c81cd006607b402983fa80071cdc00186ea80431dcc29b870b035d00660e88046802714bc0f58153120a17842f185eb0cde162c11b854b032a05ba000c0210002018c399400180e2242431f85e700420004009801906e61474177871f0aee04bc38e877f00f101c6010872d0e3e008400980190ae615dc3998731079e111417081448043004c00c81e301be02ac2b98577004201c4482812f049e1dfc21e40ab8002004c00c837306761a1c3b780ab0ee6030c2b7802b0eea124c0b28769105e05e2055c48f006d0066055822b003102ae00c80ab01cb15dc3b540cd8602119426640c383c6054c22a85130c72080c0e581cf03a2174c409881701b2263c21d856f01ee10ac162825c81571154289815303c603c410185d31026205c06c833f0875028e1dd80d30d9d006600d80130002054c22a80190f7e1cc41be830101be1f3446f84650f6a0ad41ad802305861dcc066817280ef048c1f84019803201dc2b9876b00260c04000837d03c6006c0a984550a26028c2f1866501b2263c295833d0ab20d6c270876907f228ea051c1530b16171c10082a280ef0064031c5730e3d006600c87c1002603bc0a9845500ee06bc3db806306b61f3c161820080ef11fc24788190f9d006600c807708fe004c000881905a20df403dc39d05e20f2203bc01301de06bc0318077088a01ec22f830104ad01ee129844480ef004c0d784550f621cb4289835b1425018e10683f9121201dc31d835b10e601844d240198026054c22a80190f761ca440185d90b16080200cc0df0e51004e0b3801306ae0d8c1af85750032006c3d687bf0e52037c3dd848f043500662ba801306c6000400c840f00c61c9c39889bd02c5018e00983dd07be15e41af83630002054c22a851312c618fc21d829f0c1216cc3b489630cd2078c05f81530a26024410186c90ba6176c40985c3042e02ac03d80e4803315c40098363041a00643d8890900c229dc31d4019802615e41af84550a26018c04d80a3003209fc14f8605018617842f187e70b8e06f448484dd04061cb2061c15308aa144c10b882901b2278431f863b0e5a1734439817100222162051c153087618fc2f380d90e3d018e2b880130af20d5c031876f107e1c7a031c313053a0d4428e87cf121209f431f40138af20a44334883d10061c7a000c4550a26004c031800101ea004c031800106d20b0c0a984550a2619743348813102e163c414843b0fbe005408e406382a6115428980a706c2070c2ef88288003004c22a8513027e00041f782f30aee14ac3b4835702ed0006009815308aa144c32e86691026205c2e68a8310520a0c0de843b0fbe1004061845502a6173400a816f0352028c2c7829f0c0a1824000841f004a018a09fc13f0552004c10e87b5001e1dca10ec45502a6004c09f821d027e0b0c0a9845504010b0e22a85130d0908761b382a9043a1724404872685530aa40d684448553141c3df8465052e055c41888f504b70bb44e1421d86ce1ed4100c48f08ca0c0441584cc827f04fc32e80130522174c401821c827f004c100815308aa144c1068813102e1f7c41489090876026c053829d0f760aa4007825b027e1ec2154c817054724243b7429188aa144c295420188aa144c07a836902a61154289865d0cd2204c40b858f0b9a1f7c414843b002a029c08ec0a302de06a414f8609023a107a0e1c8170cba144c1b0852a82ef1dac0b2c2ef079e0f241f0815987022562061c0c302e104c62bb876e8027004c36285770d65004e0a9845502ce144c0e280130bc6204c2e3865d121210ec29586c1053a0d5c4c884650069004e35681e31016144c0a981e3042e)))) (q (q (ReplayFast.packedGroup 6 0x71403d8021073a111429d830102e2048c013807900e6023410d82650196033c0af82c680e701cc05840278602013401b839d088a0afc0eb80270312133203ac075006d01ee01b83a1062e149403b81c5016a0dcc1a7407780ee0dc401b839d074214ec18b838d01d20eaa03bc0bf006e0e741d0853b062e0e341b883ab01fa0eac1ea812a80c302f4044831b071901360108037073a111403d8061009a020c3b4836700ee0c0409a8402810715cc058407b806e0e7402680f280c3013401b839d01e607140268021016200dc1ce844500a615cc38f8769041a051417b8104809b0f0c01080b1006e0e74222804d0246049408e81b508f60184125807380a615cc38f820d0ed1018601b839d0a760ff411f838b0791013601b839d0a76013403080fd02060ea41c684c309d2154a030c0730349013603983c3006e0e7429d837f009a0184201812b00b608cc07481b7071a088c18b831b017901de3b7871f007a1baa030c3c301fa03fc1c684ff09e2222c113404d86ae008405881c5021e15cc38f873706e202043b54037804202c41128043006d012e1258076806f00840588431004202c4025838905aa10cc0268053006e15cc38f806106ae0d9c1f883a9038a040c1068189035101860268021016215cc38f804b08660e2441982d500a600dc03d86eb03da04fc2668061041a072420181c50416176c2ec881f0ba2020c19484710ed609cc1b883051561020e146841310420b9a03dc04d004202c42b9871f007a014a025c0370095013601b8021016211140258432806f0084058804d0ae6123c01080b1088a10cc20281ad071e1da438f8037038a0d9c0a7404d80f60b0424581d7004f0084058805308a2013402b8109004d013601080b100a61144026407b860200840588389092a0af4227846b0086009c084804d886202c4029857300f5009e01080b100a60fe401385730e9a1c7c37581e5043e082c2e985d9101e013203dc71f00c302c4286820d04260712029c5730edd01360ff83210831012e18081a6808708a40d7402d86c20bf2010c5370042014c0d7804d05c2063c16a883307e201ec12b804b02060bbc024812300b60c3400d802d02e6252c119808300c2003c3b58361008501862aa802702720182041c6eb001e1bca026c0950a6e014c010808312b2002c00480a5050a0a1c02682ff01a6226c271830101ad034e041809500422564052800900160a14143804d05fe0c7429b805301a6035e55c804b895a012c26440d3809a0c74041853700a606bc04a868f05de2a6c1ad82ff0012002c0b689590a3e08e42af899f099200ac20181970c55013604180950a6e014c0d7868f00f60e3c069851f0a3a267c12e835b0099034e29b8083012a256405280210ac612b4017407b80a6008429b807a812b014c010853705e20e7403dc3ab07aa0612029c053092a0084041807b07960f241ce845f001600241ad82530a3a195203dc2ef05e2002c0048a9b05120d6c0be868e80a7014c23f807b00db1144036407b892a123c010808300f6264a03ac39d079101b62878a1680a71254041853703220bc4005800905160a1c16c4021810600841788053092a1c2c1be80a480a714dc01082bb121a0dec1778357035e0df40b98207061a010c50d81ba8087286c38f402186020d5c29b8021087a159c28f808300860eb406b838f05c206b412e868f133e0136185817e80870d5c29b8021087a159c2b48043095a147c0878123005a003c06d87270f5a02040bb4043895a13c427185370322006c1868083012a034c3b783ad1066226c1fc845112b211fc25b811301fa14ac02d865f00da21cc20a40218106151c021804d025e034c1d6810f0252061c029876900ea0084099847a80a700b429b8191012a1dbc228850f06ae0c7c029826702ee14ac334858f018a029c1b8876a80a700b429b8191012a1dbc228874d00a61c7a097c12f027905fe4608960827b010c041813d049604a422f83ac827b010c1ab80830a6e04f40d880270e4e117c133890d075a1cfc0b983c30396285209ec043009a14dc0c8808308fe123c24a8079014a035c0c3847b04ce04cc393873f130605ca099c23d0d15010e04185370736010c01381ad035e092c1d68495020204ac074813d0d160292021c043025f003c0974043877a0e6c127853703220d5c041874d0e6e07ac04a876f08a2034c1d6817f0a3a1dac021812f86fa0712069c39d05c2256204ac0830a6e24340c7818a810714dc252848b0106158c271889b012a0de409740958916129429b80830ac615a4277847d0476299c28f8263033d020e29b848b094a0f3c17f81f3099207ec02d806f012a0aec041827708fa006c20281928107020c17f84a5091607cc264853703f6242c02d806f012a0aec11c83cf003611940c9408385fe129424581f30a6e00ac2b2813301050256252848b03e60bfc29b802b035e226c27384e308fa1594102808308f6001c069809483e70bfc2458537063a0c0c44d805b09ce138c0f9412f8a6e122c26481fb0ac615a4277847d047604bc09980de8327064c157424184821daa12ec39d05c22a6a12bc49505c213241f8883300960e42123c30106fa15cc058803b0dfa073c10587f10fce17dc32f852b06b61efc177802f001a12b408789f9048d046e1ae830b023622a2129c289050e) (q (ReplayFast.packedGroup 6 0x1962b78575009601ec00984e309ca04d40588049060203a401786b300c6019403386ea80c7093c089811f02021cdc3a6800d03d614bc1b880630ed5019e235830100b6100c0ac8031010e0aaa032c04b00f615bc27184e5002602c40748575005e1acc1b380490a1e115429586690b9a0194232829509220582032c5470a11004e025807b0aea15bc27184e7010604b403b876b0a220d6c009895905aa01940c48049099603840cc8119039205343b7813b0dd501962ba856f0106004c4ac82d5009601ec03b876b061604b427284e300ca04cc0cc8119049e1dbc3758067024a04543a687370a5e07ac1dc406792b20b5408c86eb03321dbc3b5835b00b6019c14d40658aea15bc03b801b0106004c4ac804b00f61dac1ad8511025a03a402d81590dd6115450c85750ade04b4074805b0096151c03284650a1101962ba856f025a020c009895900ee006c0ac86eb0096151c04288ef0ede0a54248824900ca27aa0acc40308d6021c056401382b21394271856f01ae04cc127857500ee1dac096804b00f60c0408c80d90dd605f41be816d074e12243b7812304120f0c22b8125022a0e64265874d0e6e004c0c4417d8dd615d418084e509c615bc06b8133009601ec1ad85110ec21a1c359817d08aa009429587370cd2034441e89b50e9905f637584e309ce062404984cb01c21dbc0e4814d027505660258547049104662018ad081b3030c0154067890a00fa025c5750ade019c06c83350095036606c84e509c602c406b895901b60f8206cc3810106036c08c40678aea15bc37581590106019c06c80ab0186256206cc50701b105c6074813280cf15d42b786eb02b204b4283876f0e3e115c19b84e509c605c406d895d071e019c2418393078604ca0acc71f09ca138c0588135093e03a406b804900021cdc06881130e9a016c0f2821f06060d5c1f08159075105c6041812d028a036c03382ed063a256406b84c8809715d42b7812d08060f1c2ba856f025a100c03b808302e2012c4ac41718ade13942718475018604cc0b8809500b505c6283876f0e3e15bc13d811503b61cda025c47f066e141c3b785750ade012c23582da809703a4024804b034201b2033c12d010605b44ac82d507e20b9c264806701d2016a08cc4e509c602c41ea8135075603a408c416d89ca138c27380d708fa04cc0df805b06060652081c30101e611ac1d481030106100c48b829282c315bc18080cd098a0724024817500460aca02cc45500b2057e18080490989038e071847a8257038c095409781c6025a022c0e3008904860908182824f049c0c1415785d2060a0a4c39f030504fe1da8182827b0edc0c141398aaa0f5a058c563016104d62b380b082671594058412f8ad202c2096c2ff016104a625880b0824b09a4058411f84d602c208ac26d0161044e13780b081fb0f4405840ed87a602c2074c4ad0161035e25280b08093012405840d38ac202c2068c2670161033e11c80b08197150405840c78a7e02c205ec51d016102e628f80b0814f150c05840a186da210a00bc017084500660d58018805f0df4017409583ba070a049c00502c100a60f680288083077402040918916031a03dc07b0ed102362e4816e8113061c0c1401f801e01ec00f8579006d020e17880b0803f003c03d85790042007c1ab83610112020a00fc0750af2008400f8183001e01ec16685770076082c3f3865f028e14ac2b986fd089e02c418080f311a6061a00fc075022a003c03d803b0aee15e42b980b10042082c3f3865f01b602241b08081007a14ac04687490dfa073400f8402811b14ac228821c811315dc3df82ef079e0f241f083811385021e16a886480ff04b40b7407b8af215dc01087b4806f141c0ab80db052e0c0423288df11ea093405c84fb006d01de17780b080eb01d42bc802080eb15dc3e6407384b2070408f40618ae20166010891a80a70e940c1404d85de0fba01bc50705da1fb2016c1a30ee5007e17f826f0ad1004605888030ba61764409858b003e08e4229815314ba004402c401f9006174c4098995049e1a4c411814d003e0342013c3a10895008601080b10ae600dc29d802d062a009c1ce84450ede1c7c39b81e304061764407818d08ae021c375402d806e0e7422280210162014c2b9871f0ed200b4106808c805b009c01080b1006e0e7422285730e6e1da438f8053009a0714118836712fa1bac03b876b014e11ac4f981810eed009e01080b10ae6023403d876b01221da438f8021016200dc1ce844500a601cc026820d038a009c180847f005a113c03a845108ae132c0f486eb00c20bdc1bf805b05f20844032825113f6153c1c34061804202c401b839d088a0244029871f0ed208340e2807b0ed6009c23f802d08ae11440268073060201d4227830b0d0e1d841ab850d0a76041408780610416280c2e985db107a008c47285bb103e02842388217051a0a3c0ff82b10e9a0a740fa8a010112155c08085ab00b6079c02e807e8123036c039408983d20cc45784073806e0e7422282bf00e602fc04481d700f203cc07680930291023603c8026811301cc03d8021016200dc1ce8445004e0c041d483c1086211fc029850d0ae60d9c38f876b041600b42e9844f11ca287c0ce4075889e11441e24073804200dc1ce8445038a01d4122809100e501d601b807505ee) (ReplayFast.packedGroup 6 0x92c4ac80c701ae04ec0088737017204a406a8133024604b418e814500dd04a6094800a81b304e406c86eb0d52007c37240d98272036409bc577024f057c00f810081b3013409c86b300ea115c06c848502c2077c18080f301b6048409383a900b601dc074815d0ed604dc1b080cf031214ac26581c902b50586242845700f60d9c01f80cf00920c040c484cb0392056c17985110ed60dc403b832e82b719a40ad865e81b304e406c81d30aee1cc400f815f838a1b1206cc0d90e3d057628885130ed61cdc03b812f822a04ba06cc1390d6601d422b820f00f6077c079830101b6048409383a900b6020c07480d9005602ac4ac415980421bf209cc139041201d4045837d060201141d341518042115c12341398aee04e2056c0d70055029e05380ac82731c7c104837d0602028c1d381df00f504d6053812502e104c609683ac8207040c01c411d823a051408fc12d005d03ee180837d0172029c06880ad026a03a406b812d01060a4c55c40e5816a010a02cc05901dd01be03783a681c3127c000804881a702e40688226816f15cc03040a581ae11f2050c38104b502760248132811b1dcc00f873080df00b400684c9070604e40694045808a0084228850f005a01fc037830100420d9c1ad86c50f7e01dc01780e9099206e4097407f804209d2037c56b0a550116010804504ea0122022c035005b008400482750ade0022002c0050dd50026010800901d200b41c18381005e01142bb81a2808b00b41c08021049100b600484bb08ea12dc18082e30042270c441896101b60df434780a5077500261718009027613dc06580c702a100260048381070a0e0c097802d00f60d6c18580d506020e3c010824912be113c26583c30372003401781bb118205da016c0210f7e1eb401683bb0e5100b60108a688013008400480e50f7d00260ae8009008a0c040618479004211fc016806f003601fc3e680fb0ee605941be80d500160ad409680b680ff11541c785770ede257438f406f8602132c0e4847708f2008406780e1016205340db82bb025a016c03780bb051a01fc22b813080ff11fc010808d00fe1f32046c47f071e15dc3b7809d011900b6010802d014205f2016c3010996008400d802d021605f2016c51100420c040be8119025a04bc06a83c3023e00341ab80db00f605cc016817706160fe4228852b0cba07c44d140458042057423f818908d6011409b8a910aee03ea022c18908d613042278009018611e4288802102ba0b8c23f838f02b2057c0b0817d02da03540058377025a016c022872082fb1bf40bcc5770dd505b62888075082e18bc409881702ca1dcc39b8153133618cc0e341658aee073c475874880eb01d43b7416187f204c609887cc82bf14ac32f88730cde057c3fc87cc82bf152c2bb84d50c261dba0acc38f03be257c03d400b81720454099400982ba0b8c23f838f132600242278021138625144b0400980160024142824d060205620aec30105c61224232824d001600241428159855a0df40734151849a01dc05e834b06e6039a09dc077017a02c2056c0b9015903ee36287cd01f61efa050c1ed019e02c4099831d021a10da028c0a10432033c028410180421cc2073c0a512b1035605c80b081770c040c482b68143033c27a80cb018e0146126805081230a94153815c80b315c4010404d80421dca021c0bd00ee028201ac18901cd001601d803d0d66035401a80050ede115c021821300f5010e01d89530a560d84021876b0ee601341ec400582ce00f4002803501aa00ec449844f00b100d606a847f01221dbc248848912b204ec05d40058d660d5c1b38361000a01ec3b582730069024606a803d0d66115c17e836706c201ec1a6876a809f00ec0de403d807a1dcc0488101009e05443b780050aea15bc0af41518aea15bc0678049016204cc086845700ee1dac09e807b04960c04264802b078605444ae413d8732257a027c03d009d040601e877301aa017c03d80a3007a017c124807b012203543b9839902021dbc22b856f12be032c063876b12b20dcc03b82d50751040601e877312a605e2048c03d0ee615d4048847909ee1394080847f007a1dcc09d895909221dbc22b82fd06ae05941f8807b03b2082209dc03d0ee615bc06540918122040601e8773071e092417180d50702256406184890ede115c4ae40d5807a2702048c47f007a1dcc048876f092212244ac8575017700f43b9856f0431024601e877308ae0bf42b78575019e0124058813300ee1dac1ad807b031203cc18083c3099500f6010803d00f6141404884450ede115c05d85530ae211fc38580cf009202c417e80fd06be1daa048c03d00f6059c1d1887d0e16024412a81890f16066c263403d80420d8c01e838f01aa1dbc462801d029d035601e838f00420d8c4ba8146807b00841b18445007a1dba056c0d10265022e100807a80cb20f40f783be80a704f4029895880bb022c32c404b8242016a00bc0a90e3d004e2b784e309ca004c058804901ae03a424f8135009601ec2ba8547060200bc359836700c6016c02e806512b202141cc8017008211fc06a876b00360c2c056828d084a1dbc22883f90c350356180837104920ea200bc6b307320d9c28786eb08aa000429587370cba19a432f80d1102e17143fe874d04be035419384db002d021609381490759))) (q (ReplayFast.packedGroup 6 0x90404083550e6e078405c822702f608b2007c01d0032017c03d86b3002a1a1c3b080170dd6009439b80b70602003c0168029005e039c065808301aa0eb40748088801f0c040158043098a035c07480eb00d200cc4ac8157001d00ce0418084802f006402f800b0042092405b8301002e133402284cb005e039c07480830112041200cc05f00f61acc04c801d00321bac22a820f0e3d006600583670e3e15d40468031003e0e3c02980230071005e0ea8403011204c200ac01d0a1e1acc00a80090dd6115402f807b05e6005c32f87fd06ca137c405871e802f005c026401583a6002411b4001803a078c28788030c72054c00080f10ba606ac0e88071102600544c780f7003210241fa82b9022216bc19e807d15460c42007c00f05cd007601a8021006a00dc00e804903120c04019803f00a100de2b9891a806b15c401a8a84800b0e541b18005007500d602c80cf003a00c401a803c800700dc001404581ba000a021c0cd000500fe04980028077053c0014039865a000a00ec01d000500ce0cc8002800b00144624031888a000a017c489000500ae2328002805312440014023880a000a00fc48f0005003e14a8002801711a400140098286000a002c40f0007000c2b8800500fe000a002c56f000700e4005801f000a000c0078049019e1acc1b4871f0aea1dcc08b80ef0046002404a80b1021a016c08a82310051003e01c807500061acc0028369144a1c7a001c0390062007c005802b01de000c067804900120254058810d00b604940714003807201d4228871f003e059c0178005001e000c1af8892801f01d4002801f02ce00ac01c871f0016003c23f845101de28541b1835f00f61dac28280bd0626154c071887d155e08aa007c45113060bf41af8002801700e438f8005006600e4007801f00ea1acc1b480ef001601ec282813f0aa611fc385806d062a07b40248009012a041c08c805b012201ca005c6b301de00ec39b80c90092002404a800b00dd00ee359836901de200c01f83db019e012401d876b01620a840214033840201ec03a80390e3e003c00f8005008a1cdc00f822f017200e4019805d02aa07dc52b840a808b0d8c0b3802f01de11ac01f80cf00920024023809501621dac1e0810d00b6049403981410e9900fe2288a1480631dcc2ba8004805700142bc800500ea007c007807900561c7c07781d3006201ec282855310fa035c060403188a200c200fc01f00721baa00fc00500ea007c2bc803e808703f4073403f809e1c7a01ec049001205a4058403b8092062422d401f803e00e62bc8004806b012411a401f801e001403a86b3003e00e422b80ef0e3e00c401e807b0a0a00d439b803b08fe154c071887d01ae029a01dc0b9007a0fe401d8457082e00fc53e862f06be07840f288170ed61d3405a836f01a22184116403588ae03bc50a882300020d7c12780348073007c359800f00ea115c07780050e3e00c403d8505007211fc2a9887d01ae03e44fe4039821200f453f874c806b127c3b580bd026500c61b1839512f1007e007800500ea1acc045871f08ae0d8c0b580650cd1003e54280048013033c04e400580420024002801f006a1cc2002c009154e002400780050aee027c018400f8042002403d800f154e01ec03a803900ee0dcc01a8045079100e603a8005006a00e411780330216004400d82e480731efc1ad8749042a2854228804a806b15dc00440318602010a004c0090062015a004c057006a002403a807b009a1acc1b3803880af0084004800508d60c040438057080604641e380d701d2012403380f480af04840968104806300d400280db08d60c0402b80f3075204b409580310206010202bc2ed0702015a043c14902ae015e016895901ae1312025c3010092010e0088118807306cc38f4035809a0014004854706fa00cc2358301002200e408c8403010e035c07a83c68013013402f8008805f1444289800280131c7c03d8009000a01d4431830108d6015c26580c3015603a4024895908a2020c054802f0d6500ae0248162801300144318547049211ac18080570996030c05580e912b2020c042804b07590016002815902f20016002813700ea115c00280430056092c06c80210e62026c3a480e5013e029c004808f039e17642c5880f02ea05bc011814d006a006c059409f8042035c0748123014203ca04dc07500421cc422b824b01c2200c2ec858b0012073c12188e902de008c0a6803480130c040088008808715dc002402b800a01ec00780430aee057a004c02b0012052c04183a8806b033c024818901760a6401a82df01e9010e03a8005013615dc080845700ee01ec10585d9101e0544021847f03f9026e00280750aee040403d820b0fce197c0a3835b00421efa037c11300b5001606c800500e9015601780e9025d010e1808011005e03a401540138cd2197c2c787fd018a0c9c04d88ce8023015408f4005809a1c7c22b800507f20044359820f041601ec2ec87e7101e197c4d288ef0832051c23f828d00260d5c1b083010ed601dc021809f001a0f8407f8381015a2562008c71f07f200ec22b801100de01ec125820b0ba6176440789a508320a3400985490672027c184801b14a21f9433181e301f61cda037c01108ae04f43b5807706e60f22008c0bf0a8e1c7c22b8687071e09241c082ed12ba) (q (ReplayFast.packedGroup 4 0x8bc05b800f01a6038a002c01300160024000801f004215e438f80310006001c39b81e30ae2003c1ac800501c61dac2778135001a01041ba895101da016a007c059003e07bc029802301ae029426381d501bd002600e8013000200842bc871f00620e3c1b180090dd611544bc4001803a004c00680010af2006400b8001803a1c7c3b98011150a1bac22a801b003a003c00886eb08aa1c7c39b800100222a1400a40118ee627042b780108007000c01289670061009600e800d002600942bc8027003308542b980110aee0062013c025002f15e42b980168037018400d400180c2000200ac7730ade0052012c003001a004c38f8a850ee6025c051401b801a004c02a80a300ee04f43b540198dfa11541234011801a004400c8403005a010a00cc00d003a0c041be810b075201dc00d4017801a01ac08e8042802b01ac375873701c20c0401584c4802701ec001c0030af2017a007c0bf001b00342bb800f024e0032007c579001b017c00c804d001e007403d83990d6602dc1b3850f0d0e1d8418080150dd61154012852b12be1cdc12080b900ee0dc4009810f00190056180802b00f60e6401086b30e3e092400a84cd008a11fc01780e70236009c1204015803a0084124871f060202dc359807b06ce100c096806307520eb41b8810f01fe) (ReplayFast.packedGroup 0 0xc0038009044200340048001004215e40188003000e002c00280af03f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475751 : (runProg 6 (evenMask 217) (s2475751,get4 s2475751 0) p2475751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h74 h82 h94 h96 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475751 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),(R u57 Z2503 57),Z3635⟩,⟨(R u74 (R u65 Z415 65) 74),(R u37 (R u1 Z1677 1) 37),Z2758,(R Z3904 u90 90)⟩,⟨(R u71 Z739 71),(R u120 (R u100 Z2054 100) 120),(R u121 Z2945 121),(R Z3999 u90 90)⟩,⟨Z1021,(R u37 Z2285 37),Z3322,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1384,(R u82 Z2577 82),Z3716⟩,⟨Z497,(R u100 Z1799 100),(R Z2830 u56 56),Z3935⟩,⟨Z788,Z2119,(R u121 Z3039 121),(R Z4021 u90 90)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2359,Z3384,Z4122⟩⟩,⟨⟨(R Z270 u5 5),(R u94 Z1535 94),Z2637,Z3810⟩,⟨Z551,(R u101 Z1892 101),(R u120 Z2898 120),Z3954⟩,⟨(R u82 Z897 82),Z2191,(R u121 Z3143 121),Z4042⟩,⟨(R u71 Z1172 71),Z2382,Z3452,Z4146⟩⟩,⟨⟨(R u7 Z340 7),Z1577,(R u120 Z2680 120),Z3860⟩,⟨(R Z646 u69 69),(R u101 Z1938 101),(R (R u57 Z2929 57) u58 58),Z3979⟩,⟨Z958,(R u60 Z2233 60),Z3257,(R Z4065 u96 96)⟩,⟨Z1235,Z2462,Z3574,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),(R u121 Z2525 121),Z3651⟩,⟨(R u65 Z424 65),(R u101 (R u65 Z1703 65) 101),(R u120 Z2780 120),(R Z3910 u96 96)⟩,⟨(R u71 Z746 71),Z2064,(R (R Z2998 u90 90) u124 124),Z4004⟩,⟨Z1038,(R u101 Z2316 101),Z3333,Z4099⟩⟩,⟨⟨(R Z163 u36 36),Z1391,(R u82 Z2587 82),Z3746⟩,⟨Z512,(R u100 Z1852 100),(R u120 Z2837 120),Z3940⟩,⟨Z802,(R (R Z2141 u10 10) u58 58),(R u64 (R u60 Z3069 60) 64),(R Z4026 u90 90)⟩,⟨(R u7 Z1137 7),Z2367,Z3390,Z4130⟩⟩,⟨⟨(R u71 Z319 71),(R (R u94 (R Z1548 u90 90) 94) u96 96),Z2644,Z3821⟩,⟨(R (R Z572 u10 10) u28 28),(R u101 Z1899 101),(R (R u120 Z2909 120) u128 128),Z3960⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2213,(R u64 Z3160 64),Z4048⟩,⟨Z1182,Z2412,Z3509,Z4152⟩⟩,⟨⟨(R u71 Z363 71),Z1594,(R u100 Z2689 100),Z3864⟩,⟨(R u94 Z681 94),(R u37 (R u7 Z1971 7) 37),(R u121 Z2933 121),Z3983⟩,⟨Z976,(R u60 Z2242 60),(R Z3261 u128 128),(R Z4070 u96 96)⟩,⟨(R u57 Z1245 57),Z2468,Z3589,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1362 u28 28),Z2544,Z3670⟩,⟨(R u74 Z479 74),(R Z1734 u36 36),(R u120 Z2791 120),Z3921⟩,⟨Z759,Z2086,(R u60 (R u57 Z3002 57) 60),Z4010⟩,⟨(R Z1072 u69 69),Z2336,Z3341,Z4114⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1443 u90 90) u96 96) u124 124),Z2604,Z3776⟩,⟨Z523,(R u100 Z1867 100),Z2847,Z3944⟩,⟨(R u82 (R u65 Z840 65) 82),(R u74 Z2159 74),(R u57 Z3118 57),(R Z4032 u90 90)⟩,⟨(R u7 Z1148 7),Z2371,Z3427,Z4134⟩⟩,⟨⟨(R u71 Z327 71),Z1554,(R u60 Z2649 60),Z3830⟩,⟨Z597,(R u37 Z1910 37),(R u57 Z2921 57),Z3967⟩,⟨Z924,Z2220,(R u94 Z3204 94),Z4055⟩,⟨Z1194,Z2420,Z3531,Z4160⟩⟩,⟨⟨(R u71 Z367 71),(R Z1600 u96 96),(R u37 Z2712 37),Z3875⟩,⟨(R u94 (R u74 Z697 74) 94),(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121),Z3989⟩,⟨(R (R Z994 u18 18) u28 28),(R u100 Z2254 100),(R u64 (R u60 Z3270 60) 64),(R Z4074 u96 96)⟩,⟨(R u57 Z1253 57),(R Z2485 u128 128),Z3613,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1366 u28 28),(R (R Z2565 u18 18) u58 58),Z3710⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1755,(R u120 Z2795 120),Z3925⟩,⟨Z772,(R u121 Z2106 121),(R u57 Z3015 57),Z4016⟩,⟨(R (R Z1102 u18 18) u30 30),Z2348,Z3359,Z4118⟩⟩,⟨⟨Z261,(R Z1470 u30 30),Z2618,Z3784⟩,⟨Z538,(R u37 Z1885 37),(R u120 Z2888 120),Z3950⟩,⟨(R u65 Z849 65),Z2164,(R u121 Z3136 121),Z4037⟩,⟨(R u71 Z1163 71),Z2377,Z3434,Z4140⟩⟩,⟨⟨(R u71 Z332 71),Z1559,(R u120 Z2674 120),Z3841⟩,⟨Z606,(R u101 Z1933 101),(R u57 Z2925 57),Z3973⟩,⟨Z948,Z2224,(R u64 Z3215 64),Z4059⟩,⟨(R u120 Z1221 120),Z2435,Z3568,(R u120 Z1221 120)⟩⟩,⟨⟨Z386,(R u64 Z1626 64),(R u101 Z2734 101),Z3896⟩,⟨(R u7 Z725 7),(R u120 (R u100 Z2049 100) 120),(R u121 Z2941 121),Z3993⟩,⟨(R u82 Z1000 82),Z2262,(R u64 (R u60 Z3283 60) 64),Z4085⟩,⟨(R u121 Z1277 121),(R u57 Z2490 57),Z3619,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3642⟩,⟨(R u74 (R u65 Z418 65) 74),(R u37 (R u1 Z1678 1) 37),Z2760,Z3906⟩,⟨(R u71 Z740 71),(R u100 Z2055 100),(R u121 Z2977 121),Z4000⟩,⟨Z1025,(R u101 Z2304 101),Z3324,Z4092⟩⟩,⟨⟨Z141,Z1388,(R u82 Z2580 82),Z3718⟩,⟨Z499,Z1817,(R u120 Z2833 120),Z3936⟩,⟨Z791,Z2128,(R u121 Z3040 121),(R Z4023 u90 90)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2361,Z3385,Z4123⟩⟩,⟨⟨Z288,(R u94 Z1536 94),Z2641,Z3813⟩,⟨Z555,(R u101 Z1895 101),(R u120 Z2901 120),Z3955⟩,⟨(R u82 Z903 82),Z2193,(R u121 Z3144 121),Z4043⟩,⟨(R u71 Z1174 71),Z2395,Z3456,Z4147⟩⟩,⟨⟨(R u7 Z342 7),Z1579,(R u100 Z2683 100),Z3861⟩,⟨Z652,(R u101 Z1939 101),(R u121 Z2930 121),Z3980⟩,⟨Z961,(R u60 Z2235 60),(R Z3258 u128 128),(R Z4066 u96 96)⟩,⟨(R u57 Z1239 57),Z2463,Z3577,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3663⟩,⟨(R u74 Z467 74),(R u101 (R u65 Z1704 65) 101),(R u120 Z2781 120),Z3914⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),Z2999,Z4007⟩,⟨Z1056,(R u101 Z2317 101),Z3335,Z4100⟩⟩,⟨⟨(R Z164 u36 36),Z1392,Z2588,Z3756⟩,⟨Z515,(R u100 Z1855 100),(R u120 Z2839 120),Z3941⟩,⟨(R Z805 u96 96),(R (R Z2142 u10 10) u58 58),(R u60 (R (R Z3076 u28 28) u58 58) 60),(R Z4027 u90 90)⟩,⟨(R u7 Z1139 7),Z2368,Z3408,Z4131⟩⟩,⟨⟨(R u71 Z320 71),(R (R u94 (R Z1549 u90 90) 94) u96 96),Z2645,Z3823⟩,⟨(R u74 Z573 74),(R u101 Z1901 101),(R (R u120 Z2910 120) u128 128),(R Z3962 u90 90)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2217,(R (R Z3183 u30 30) u58 58),Z4049⟩,⟨Z1183,Z2414,Z3512,Z4153⟩⟩,⟨⟨(R u71 Z364 71),Z1595,(R u120 (R u100 Z2692 100) 120),Z3866⟩,⟨(R u94 (R u74 Z684 74) 94),(R u37 (R u7 Z1973 7) 37),(R u121 Z2934 121),(R Z3984 u96 96)⟩,⟨Z980,Z2250,(R Z3262 u128 128),(R Z4071 u96 96)⟩,⟨(R u57 Z1248 57),Z2472,Z3591,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1363 u28 28),Z2553,Z3699⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u100 Z1749 100),(R u120 Z2792 120),Z3922⟩,⟨Z764,(R u121 Z2093 121),(R u60 (R u57 Z3003 57) 60),Z4011⟩,⟨Z1076,Z2341,Z3351,Z4115⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1446 u90 90) u96 96) u124 124),Z2610,Z3780⟩,⟨Z525,(R u100 Z1868 100),Z2850,(R Z3945 u96 96)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u74 Z2161 74),(R u57 Z3123 57),(R Z4033 u90 90)⟩,⟨(R u7 Z1149 7),Z2372,Z3430,Z4135⟩⟩,⟨⟨(R u71 Z328 71),Z1555,Z2651,Z3833⟩,⟨Z599,(R u37 Z1911 37),(R u57 Z2922 57),Z3970⟩,⟨Z926,Z2221,(R Z3205 u128 128),Z4056⟩,⟨(R u120 Z1212 120),Z2427,Z3563,Z4161⟩⟩,⟨⟨(R u71 Z368 71),(R Z1603 u96 96),(R u37 Z2714 37),Z3876⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121),Z3990⟩,⟨(R Z995 u28 28),Z2256,(R u64 (R u60 Z3271 60) 64),(R Z4077 u96 96)⟩,⟨(R u57 Z1254 57),(R Z2486 u128 128),Z3614,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1372,(R (R Z2566 u18 18) u58 58),Z3712⟩,⟨Z493,(R Z1763 u66 66),Z2796,Z3926⟩,⟨Z775,(R u121 Z2109 121),(R u121 Z3036 121),(R Z4017 u90 90)⟩,⟨(R u82 Z1103 82),Z2353,Z3372,Z4119⟩⟩,⟨⟨Z264,(R u94 Z1475 94),Z2619,Z3786⟩,⟨Z540,(R u37 (R Z1888 u5 5) 37),(R u120 Z2889 120),Z3951⟩,⟨(R u65 Z853 65),Z2170,(R u121 Z3137 121),Z4039⟩,⟨(R u71 Z1165 71),Z2378,Z3437,Z4141⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1560,(R u100 Z2676 100),Z3854⟩,⟨Z611,(R u101 Z1934 101),(R u57 Z2926 57),Z3974⟩,⟨Z950,(R u60 Z2226 60),Z3231,Z4060⟩,⟨(R u120 Z1224 120),Z2439,Z3569,(R u120 Z1224 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1627 u28 28) u30 30),(R u101 Z2742 101),Z3898⟩,⟨Z728,(R u120 Z2051 120),(R u121 Z2942 121),Z3994⟩,⟨Z1001,(R u100 Z2264 100),Z3317,Z4086⟩,⟨(R u121 Z1279 121),(R u57 Z2493 57),Z3620,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u121 Z2519 121),Z3644⟩,⟨(R u74 (R u65 Z421 65) 74),(R u101 (R u65 Z1692 65) 101),Z2771,Z3908⟩,⟨(R u71 Z742 71),(R u120 (R u100 Z2056 100) 120),(R u121 Z2978 121),Z4001⟩,⟨Z1028,(R u101 Z2310 101),Z3328,Z4093⟩⟩,⟨⟨Z155,Z1389,Z2584,Z3722⟩,⟨Z500,(R u100 Z1845 100),(R u120 Z2834 120),Z3937⟩,⟨Z797,(R Z2138 u58 58),(R u121 Z3041 121),(R Z4024 u90 90)⟩,⟨(R u7 Z1132 7),Z2365,Z3386,Z4128⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u94 Z1546 94),Z2642,Z3818⟩,⟨(R (R Z569 u10 10) u28 28),(R u101 Z1896 101),(R (R u120 Z2906 120) u128 128),Z3958⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2194,(R u121 Z3149 121),Z4044⟩,⟨(R u71 Z1175 71),Z2409,Z3458,Z4148⟩⟩,⟨⟨(R u71 Z361 71),Z1590,(R u120 (R u100 Z2685 100) 120),Z3862⟩,⟨(R (R Z675 u10 10) u30 30),(R u101 Z1940 101),(R u121 Z2931 121),(R Z3981 u90 90)⟩,⟨Z966,Z2236,(R Z3259 u128 128),(R Z4068 u96 96)⟩,⟨(R u57 Z1242 57),Z2465,Z3578,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1341,(R u121 Z2532 121),Z3665⟩,⟨(R u74 Z470 74),Z1712,(R u120 Z2783 120),Z3919⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60),Z4008⟩,⟨Z1067,Z2325,Z3337,Z4101⟩⟩,⟨⟨Z184,Z1393,Z2594,Z3763⟩,⟨Z519,(R u100 Z1865 100),(R u120 Z2841 120),(R Z3942 u90 90)⟩,⟨(R Z807 u96 96),(R (R Z2143 u10 10) u58 58),Z3105,(R Z4028 u90 90)⟩,⟨(R u7 Z1143 7),Z2369,Z3424,Z4132⟩⟩,⟨⟨(R u71 Z321 71),(R (R u94 (R Z1552 u90 90) 94) u96 96),Z2646,Z3824⟩,⟨(R u74 Z583 74),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2911 120) u128 128),Z3963⟩,⟨Z917,Z2218,Z3192,(R Z4050 u96 96)⟩,⟨Z1184,Z2415,Z3515,Z4156⟩⟩,⟨⟨(R u71 Z365 71),Z1597,Z2700,Z3868⟩,⟨(R u94 (R u74 Z690 74) 94),(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121),Z3986⟩,⟨Z989,(R u100 Z2251 100),Z3263,(R Z4072 u96 96)⟩,⟨(R u57 Z1250 57),(R Z2482 u128 128),Z3608,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1364 u28 28),(R Z2562 u58 58),Z3707⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R u100 Z1750 100),(R u120 Z2793 120),Z3923⟩,⟨Z770,(R u121 Z2096 121),(R u57 Z3013 57),Z4012⟩,⟨Z1080,Z2342,Z3352,Z4116⟩⟩,⟨⟨(R Z188 u66 66),Z1447,Z2615,Z3782⟩,⟨Z529,(R u100 Z1869 100),Z2858,Z3947⟩,⟨(R u82 (R u65 Z845 65) 82),(R u74 Z2162 74),(R u57 Z3124 57),Z4034⟩,⟨(R u71 Z1158 71),Z2374,Z3432,Z4138⟩⟩,⟨⟨(R u71 Z330 71),Z1556,(R u60 Z2656 60),Z3835⟩,⟨Z602,(R u37 Z1912 37),(R u57 Z2923 57),Z3971⟩,⟨Z945,Z2222,Z3211,Z4057⟩,⟨(R u120 Z1215 120),Z2430,Z3564,Z4167⟩⟩,⟨⟨(R u71 Z369 71),(R u64 Z1615 64),(R u101 Z2729 101),Z3877⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z3991⟩,⟨(R (R Z996 u18 18) u28 28),(R u100 Z2258 100),(R u64 (R u60 Z3276 60) 64),(R Z4078 u96 96)⟩,⟨(R u121 Z1274 121),(R Z2487 u128 128),Z3615,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1379,(R (R Z2567 u18 18) u58 58),Z3713⟩,⟨Z494,Z1765,Z2804,Z3928⟩,⟨Z776,Z2112,(R u121 Z3037 121),(R Z4018 u90 90)⟩,⟨(R u94 Z1104 94),Z2356,Z3375,Z4120⟩⟩,⟨⟨Z267,(R u94 Z1476 94),Z2620,Z3789⟩,⟨Z541,(R u101 Z1889 101),(R u120 Z2892 120),Z3952⟩,⟨(R u82 Z891 82),Z2174,(R u121 Z3138 121),Z4040⟩,⟨(R u71 Z1167 71),Z2380,Z3439,Z4142⟩⟩,⟨⟨Z334,Z1564,Z2677,Z3858⟩,⟨(R Z621 u5 5),(R u101 Z1936 101),(R u57 Z2927 57),Z3975⟩,⟨Z952,Z2227,Z3253,Z4063⟩,⟨(R u120 Z1227 120),(R u64 Z2447 64),Z3570,(R u120 Z1227 120)⟩⟩,⟨⟨(R u1 Z402 1),(R u37 (R u1 Z1666 1) 37),Z2748,Z3900⟩,⟨(R u71 Z733 71),Z2052,(R u121 Z2943 121),Z3997⟩,⟨Z1005,(R u100 Z2267 100),Z3319,Z4088⟩,⟨(R u121 Z1280 121),(R u57 Z2497 57),Z3632,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),(R u121 Z2523 121),Z3645⟩,⟨(R u74 (R u65 Z422 65) 74),(R u101 (R u65 Z1698 65) 101),(R Z2777 u56 56),(R Z3909 u96 96)⟩,⟨(R u71 Z745 71),(R u120 Z2057 120),(R u121 Z2980 121),(R Z4002 u96 96)⟩,⟨Z1032,(R u101 Z2313 101),Z3331,Z4094⟩⟩,⟨⟨Z158,Z1390,(R u82 Z2586 82),Z3724⟩,⟨Z503,(R u100 Z1849 100),(R u120 Z2836 120),Z3938⟩,⟨Z799,(R (R Z2140 u10 10) u58 58),(R u64 (R u60 Z3058 60) 64),(R Z4025 u90 90)⟩,⟨(R u7 Z1135 7),Z2366,Z3388,Z4129⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u94 (R Z1547 u90 90) 94) u96 96),Z2643,Z3820⟩,⟨(R (R Z570 u10 10) u28 28),(R u101 Z1898 101),(R (R u120 Z2907 120) u128 128),Z3959⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),Z2207,Z3158,Z4045⟩,⟨Z1177,Z2411,Z3463,Z4151⟩⟩,⟨⟨(R u71 Z362 71),Z1592,(R u120 Z2686 120),Z3863⟩,⟨(R (R Z678 u10 10) u30 30),Z1957,(R u121 Z2932 121),Z3982⟩,⟨Z970,(R u60 Z2239 60),(R Z3260 u128 128),(R Z4069 u96 96)⟩,⟨(R u57 Z1244 57),Z2466,Z3579,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1358,Z2541,Z3666⟩,⟨(R u74 Z473 74),Z1732,(R u120 Z2790 120),Z3920⟩,⟨Z758,(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60),Z4009⟩,⟨(R Z1070 u69 69),Z2329,Z3339,Z4102⟩⟩,⟨⟨(R u100 Z185 100),Z1428,Z2597,Z3775⟩,⟨Z522,(R u100 Z1866 100),Z2843,Z3943⟩,⟨(R Z810 u96 96),(R u74 Z2150 74),(R u57 Z3112 57),(R Z4029 u90 90)⟩,⟨(R u7 Z1146 7),Z2370,Z3425,Z4133⟩⟩,⟨⟨(R u71 Z322 71),Z1553,Z2647,Z3825⟩,⟨(R u74 Z584 74),Z1905,(R u57 Z2920 57),(R Z3965 u96 96)⟩,⟨Z921,Z2219,(R u94 Z3202 94),Z4052⟩,⟨Z1193,Z2418,Z3530,Z4157⟩⟩,⟨⟨(R u71 Z366 71),Z1598,(R u37 Z2703 37),Z3874⟩,⟨(R u94 (R u74 Z695 74) 94),(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121),Z3988⟩,⟨(R (R Z992 u18 18) u28 28),Z2253,(R u64 (R u60 Z3265 60) 64),(R Z4073 u96 96)⟩,⟨(R u57 Z1251 57),(R Z2484 u128 128),Z3610,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1365 u28 28),(R (R Z2563 u18 18) u58 58),Z3708⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u100 Z1752 100),(R u120 Z2794 120),Z3924⟩,⟨Z771,(R u121 Z2102 121),(R u57 Z3014 57),Z4015⟩,⟨(R (R Z1098 u18 18) u30 30),Z2347,Z3353,Z4117⟩⟩,⟨⟨Z247,(R Z1469 u30 30),Z2616,Z3783⟩,⟨Z535,(R u100 Z1870 100),(R u120 Z2886 120),Z3949⟩,⟨(R u82 (R u65 Z847 65) 82),(R u74 Z2163 74),(R u121 Z3132 121),(R Z4035 u96 96)⟩,⟨(R u71 Z1161 71),Z2375,Z3433,Z4139⟩⟩,⟨⟨(R u71 Z331 71),Z1558,(R u60 Z2662 60),Z3839⟩,⟨Z605,(R u101 Z1932 101),(R u57 Z2924 57),Z3972⟩,⟨Z947,Z2223,(R u64 Z3214 64),Z4058⟩,⟨Z1220,Z2434,Z3566,Z1220⟩⟩,⟨⟨(R u71 Z370 71),(R u64 Z1616 64),(R u101 Z2732 101),Z3881⟩,⟨(R u7 Z722 7),(R u100 Z2048 100),(R u121 Z2940 121),Z3992⟩,⟨(R u82 Z997 82),(R u100 Z2260 100),(R u64 (R u60 Z3277 60) 64),Z4083⟩,⟨(R u121 Z1276 121),Z2488,Z3616,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1381,Z2573,Z3715⟩,⟨Z496,(R Z1787 u36 36),Z2806,Z3930⟩,⟨Z777,Z2117,(R u121 Z3038 121),(R (R Z4019 u90 90) u96 96)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2358,Z3382,Z4121⟩⟩,⟨⟨(R Z269 u5 5),Z1499,Z2632,Z3792⟩,⟨Z546,(R u101 Z1891 101),(R u120 Z2895 120),Z3953⟩,⟨(R u82 Z894 82),Z2179,(R u121 Z3142 121),Z4041⟩,⟨(R u71 Z1169 71),Z2381,Z3446,Z4145⟩⟩,⟨⟨(R u7 Z335 7),Z1565,(R u120 (R u100 Z2679 100) 120),Z3859⟩,⟨Z629,(R u101 Z1937 101),(R u57 Z2928 57),Z3978⟩,⟨Z954,(R u60 Z2229 60),Z3254,Z4064⟩,⟨(R Z1229 u96 96),(R u64 Z2454 64),Z3572,(R Z1229 u96 96)⟩⟩,⟨⟨(R Z410 u10 10),(R u37 (R u1 Z1672 1) 37),Z2753,Z3902⟩,⟨(R u71 Z736 71),(R u120 Z2053 120),(R u121 Z2944 121),Z3998⟩,⟨(R u82 Z1007 82),Z2276,Z3321,Z4089⟩,⟨(R Z1282 u90 90),(R u57 Z2499 57),Z3633,(R Z1282 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475751 ok2475751)
