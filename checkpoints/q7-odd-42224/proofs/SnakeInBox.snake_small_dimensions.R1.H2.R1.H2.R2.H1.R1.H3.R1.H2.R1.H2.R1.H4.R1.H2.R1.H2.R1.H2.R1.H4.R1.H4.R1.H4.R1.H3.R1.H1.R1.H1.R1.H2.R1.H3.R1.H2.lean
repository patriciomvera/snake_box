import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2339955 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138554572243056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709974640019669132) (lf 121510733455517) (lf 3178789)) (node (lf 1187857) (lf 35738222026781) (lf 131407143297191) (lf 3219847)) (node (lf 119307280507017) (lf 55530236715013) (lf 9298240007367613317292) (lf 131952938975276)) (node (lf 106113677861009) (lf 132506252353737) (lf 208915598770236) (lf 1695939))) (node (node (lf 4630814725) (lf 35737416605713) (lf 53332690001951) (lf 3350935)) (node (lf 1543675923) (lf 68723570745373) (lf 132506789404901) (lf 12886007872)) (node (lf 120409073868947) (lf 57729796874249) (lf 13577312604388730732592) (lf 126455917625396)) (node (lf 10773348923200854310916) (lf 1761367) (lf 141304359002353) (lf 131954818023496))) (node (node (lf 1122313) (lf 16174817457) (lf 1585320401457250336) (lf 3424597)) (node (lf 46732801122309) (lf 9298010295745849426076) (lf 7315742763) (lf 102264782405656)) (node (lf 2214846491) (lf 1794253) (lf 9445818464106941382832) (lf 15435874358)) (node (lf 127005338427555) (lf 136903762043081) (lf 141303419248833) (lf 17047347326))) (node (node (lf 24740957888517) (lf 31339772813337) (lf 9445746397716005126304) (lf 3457381)) (node (lf 30238247673875) (lf 1441187618913386528) (lf 132507057873125) (lf 10469425180)) (node (lf 53330676293661) (lf 1695823) (lf 991287) (lf 138550948364346)) (node (lf 58827831877675) (lf 14832853147) (lf 3178765) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 139654889193596) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 123709890928797) (lf 3457325)) (node (lf 9731940489) (lf 68723570860085) (lf 127558852591782) (lf 3441021)) (node (lf 972865490711134356) (lf 117111478853765) (lf 140203907735783) (lf 12080037940)) (node (lf 1335331) (lf 8855446076609906966728) (lf 1711436585126035516) (lf 15301640259))) (node (node (lf 11074183301) (lf 11879702701) (lf 140202833862871) (lf 3547567)) (node (lf 10403111059) (lf 103916399665309) (lf 132506789404873) (lf 14227767303)) (node (lf 18143888236565) (lf 12101532530700077006856) (lf 132507192107185) (lf 139650057355316)) (node (lf 99517413499043) (lf 122060287959238) (lf 141304358969569) (lf 14227767375))) (node (node (lf 84122371432581) (lf 31339638464533) (lf 123710025212065) (lf 3244383)) (node (lf 99516339626131) (lf 17114341551) (lf 1941613) (lf 13892780056)) (node (lf 1319071) (lf 1794243) (lf 2040021) (lf 17046683702)) (node (lf 11879637129) (lf 123709622493337) (lf 3162371) (lf 126458065109076))) (node (node (lf 95118293082253) (lf 66524279136281) (lf 59930430971941) (lf 3408241)) (node (lf 118207768879251) (lf 12953559201) (lf 139104127639725) (lf 13892812828)) (node (lf 88521357631641) (lf 1695943) (lf 843863) (lf 13893107776)) (node (lf 129205167038635) (lf 68725987057755) (lf 3260687) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 11745452199) (lf 121510330736797) (lf 3391797)) (node (lf 10805715081) (lf 35738221977645) (lf 62129454243941) (lf 3383707)) (node (lf 1269787) (lf 8412670172895966150788) (lf 140203773452463) (lf 13087703092)) (node (lf 11476983971) (lf 1744981) (lf 1153060608667254972) (lf 16913031292))) (node (node (lf 73735) (lf 132504104607919) (lf 140202699579551) (lf 3408201)) (node (lf 29139004465171) (lf 106115557138589) (lf 15638257865) (lf 16643981319)) (node (lf 121506572230797) (lf 8560262142083443769540) (lf 132507057856689) (lf 1597494)) (node (lf 12148056197) (lf 122060220711062) (lf 141304358772929) (lf 15301640271))) (node (node (lf 110511187370117) (lf 1387139475112755220) (lf 123709890961569) (lf 3408225)) (node (lf 99516071190661) (lf 105565599940766) (lf 68726792478765) (lf 125354526933016)) (node (lf 1302679) (lf 5167947789) (lf 2072757) (lf 13893058618)) (node (lf 127555161342116) (lf 136904298930377) (lf 3293443) (lf 139652204838996))) (node (node (lf 9961593105864873607174) (lf 66524816023577) (lf 1603338648727093284) (lf 3375481)) (node (lf 963857191810515078) (lf 565315) (lf 132507057627309) (lf 138548935098396)) (node (lf 123705863954585) (lf 62128917192777) (lf 8121032761) (lf 125357211287616)) (node (lf 90673421238059478307651620) (lf 53332555767837) (lf 3277079) (lf 136354743648356)))) (node (node (node (lf 2483101701) (lf 1958063) (lf 9298154428528259072156) (lf 3522869)) (node (lf 14027071633) (lf 68723839311917) (lf 66528037642341) (lf 12080701492)) (node (lf 10404368998033204142098) (lf 7896134315035445444742) (lf 1974385) (lf 116560312827956)) (node (lf 55528894275619) (lf 186922681532436) (lf 17249067231) (lf 117661166649416))) (node (node (lf 1122439) (lf 106114751766673) (lf 1843297) (lf 3195211)) (node (lf 29138736029701) (lf 139101174472861) (lf 16712081641) (lf 17046757502)) (node (lf 8117414157133615939732) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 14227767350)) (node (lf 1368103) (lf 119311441764505) (lf 141304224686305) (lf 16643981391))) (node (node (lf 13490069641) (lf 12685058213) (lf 123709622460577) (lf 3539297)) (node (lf 117108525670533) (lf 35737953509409) (lf 68727060930605) (lf 138548666662936)) (node (lf 35736342749209) (lf 15906513101) (lf 1135043460841767092) (lf 125356808634426)) (node (lf 127555161325704) (lf 8265118743802991411352) (lf 3449251) (lf 131955757547606))) (node (node (lf 1695889) (lf 12550758555) (lf 1062977070777794724) (lf 3473785)) (node (lf 10330428900450345598984) (lf 1613893) (lf 9298240007368016167084) (lf 102266124582956)) (node (lf 123705863938201) (lf 114912724066449) (lf 16712016089) (lf 138551351017536)) (node (lf 130304812884133) (lf 68725718556701) (lf 3522841) (lf 136354877866086))))) (node (node (node (node (node (lf 1106053) (lf 139654083887216) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 139103053766813) (lf 3309861)) (node (lf 2214731785) (lf 68723839311931) (lf 130857454854342) (lf 3375485)) (node (lf 88520954912905) (lf 55531042086981) (lf 1957999) (lf 136350985551916)) (node (lf 123705863905425) (lf 123709085524113) (lf 208915598639164) (lf 14227767363))) (node (node (lf 10000343173) (lf 62126769446957) (lf 105785658223678075989245982) (lf 3408193)) (node (lf 1812111379) (lf 106115557187757) (lf 136904835916005) (lf 13422878792)) (node (lf 981871590655615122) (lf 12101532530700077023300) (lf 132507192107241) (lf 131953475846196)) (node (lf 11611185315) (lf 122610110881991) (lf 141304359002337) (lf 136352864600136))) (node (node (lf 40133852209157) (lf 16174686353) (lf 1585320401323032608) (lf 3473749)) (node (lf 86321931657363) (lf 12953542831) (lf 16040960235) (lf 105563317338136)) (node (lf 6375612447) (lf 1925325) (lf 9445818463007429755056) (lf 16107044918)) (node (lf 1035923583015338118) (lf 119311441666201) (lf 9482770506747171700960) (lf 117661971955796))) (node (node (lf 9887797112474236461060) (lf 66524279136309) (lf 9445746397715736690848) (lf 3506533)) (node (lf 47832447000599) (lf 1441187618644951072) (lf 139104396091627) (lf 102265050841116)) (node (lf 35736342700049) (lf 647239) (lf 1040487) (lf 139650460008506)) (node (lf 102816082665643) (lf 122060556427418) (lf 3162383) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 139103322218701) (lf 3522861)) (node (lf 10805715085) (lf 33539064438813) (lf 1071984270166769830) (lf 3473789)) (node (lf 972861642219094152) (lf 117111747289221) (lf 132507192058031) (lf 102266661453876)) (node (lf 2617548835) (lf 8265082710607389065360) (lf 17249050861) (lf 16643981379))) (node (node (lf 13221666949) (lf 132503030849709) (lf 123710025162911) (lf 3211591)) (node (lf 84672462880915) (lf 103916399599773) (lf 16175145191) (lf 14228185172)) (node (lf 51129237069845) (lf 119310502125765) (lf 141303419363537) (lf 12482723894)) (node (lf 12148121765) (lf 999917878962077846) (lf 141304358969537) (lf 14228774996))) (node (node (lf 9731907717) (lf 33538661720085) (lf 141302345490641) (lf 3318163)) (node (lf 86321931657349) (lf 17114341535) (lf 62129722712165) (lf 116558433779736)) (node (lf 14966595743) (lf 1925315) (lf 2039989) (lf 105565599039546)) (node (lf 15637815463) (lf 136903762026697) (lf 3195139) (lf 131955623329876))) (node (node (lf 95118293049477) (lf 35737953542169) (lf 57731139018789) (lf 3457393)) (node (lf 118208171548823) (lf 17248559265) (lf 132507057823917) (lf 116558702215196)) (node (lf 106113677910173) (lf 1827023) (lf 843831) (lf 116561118134336)) (node (lf 1053937981860438178) (lf 68725718605909) (lf 3326223) (lf 139653010145376)))) (node (node (node (lf 1597603) (lf 1433771) (lf 139103053652125) (lf 3424565)) (node (lf 11879456905) (lf 35738221977629) (lf 66527500755045) (lf 10201653272)) (node (lf 32437673631771) (lf 1630279) (lf 8855513644349823500462) (lf 109963242962996)) (node (lf 93469629776035) (lf 51132995510293) (lf 2089087) (lf 17047249022))) (node (node (lf 188423) (lf 12953460909) (lf 8265145767599913156766) (lf 3424585)) (node (lf 46732801122323) (lf 139101174472885) (lf 16175145189) (lf 16644104312)) (node (lf 121508719730837) (lf 8560226109437932765320) (lf 141303419347153) (lf 13422362678)) (node (lf 15369412773) (lf 123709622509781) (lf 141304224751857) (lf 15302516836))) (node (node (lf 13490004101) (lf 1387141674136010772) (lf 141302345474257) (lf 3440993)) (node (lf 117108257235077) (lf 139650460401822) (lf 68727060930661) (lf 126454038577176)) (node (lf 14966579351) (lf 7315628109) (lf 1876181) (lf 116560715481146)) (node (lf 1044931881714614408) (lf 123709622395033) (lf 3326211) (lf 123159664394326))) (node (node (lf 1187975) (lf 172627352576042) (lf 1603340847750348836) (lf 3408249)) (node (lf 1253401) (lf 581699) (lf 130307497500845) (lf 139648446742556)) (node (lf 123708011454623) (lf 53331750363153) (lf 206716307046456) (lf 126456722931776)) (node (lf 90673421238059478307602444) (lf 68725987057741) (lf 3408153) (lf 138553766936676)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 9298167940976408625308) (lf 3359031)) (node (lf 14027202705) (lf 68723839311901) (lf 62129454227529) (lf 442375)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 117659824472116)) (node (lf 55528894341157) (lf 1531274456545656852) (lf 17114718431) (lf 123158724870216))) (node (node (lf 1237127) (lf 132504104607917) (lf 1585320401457348688) (lf 3244363)) (node (lf 46732801155093) (lf 103915996946589) (lf 16175145161) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 14362001462)) (node (lf 10847144907794593103878) (lf 123709622509769) (lf 141303956250849) (lf 16644694136))) (node (node (lf 13490135177) (lf 103366241058964) (lf 9445746397716005191888) (lf 3375461)) (node (lf 7822230218758660702340) (lf 11806208974138999439392) (lf 68726792429645) (lf 139648178307096)) (node (lf 53330676293663) (lf 14832738501) (lf 1040505) (lf 126456320278586)) (node (lf 1400875) (lf 9150562459341049888920) (lf 3514795) (lf 136353804124246))) (node (node (lf 1433759) (lf 103366643761306) (lf 1892455) (lf 3506553)) (node (lf 10330428900450345582600) (lf 46734412161093) (lf 8855504637150434525356) (lf 105564659515436)) (node (lf 106113677893777) (lf 132506252353741) (lf 140754200363224) (lf 139650862661696)) (node (lf 6936768500368374268044) (lf 123709890978005) (lf 3277083) (lf 138553901154406))))) (node (node (node (node (node (lf 1204357) (lf 138555109113976) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 123709890928845) (lf 3227943)) (node (lf 5435957257) (lf 33539064504365) (lf 130857454854310) (lf 3391869)) (node (lf 119307280490633) (lf 117111747322053) (lf 132507192090855) (lf 138550008840236)) (node (lf 123708011454617) (lf 132505178546321) (lf 1711436585126035516) (lf 14228676692))) (node (node (lf 11074084997) (lf 62126769446929) (lf 123710025195735) (lf 3440961)) (node (lf 10134659219) (lf 139101174472891) (lf 15638257893) (lf 1695751)) (node (lf 981886983952621714) (lf 12101532526851584983048) (lf 141303419363565) (lf 136351522422836)) (node (lf 12148056227) (lf 122610110881943) (lf 141304359002305) (lf 138551887888456))) (node (node (lf 40133852274697) (lf 132504104607889) (lf 123710025212121) (lf 3490133)) (node (lf 99516071190675) (lf 12953542815) (lf 15906726059) (lf 13087473688)) (node (lf 6375596055) (lf 1794255) (lf 2072825) (lf 16643981366)) (node (lf 11208532105) (lf 136903762043033) (lf 9482770506746634698944) (lf 123159530176596))) (node (node (lf 86321394720901) (lf 35737953558553) (lf 9445746396616225063072) (lf 3539301)) (node (lf 84023517438318590189256710) (lf 11806208974138999439392) (lf 132507057873069) (lf 105563585773596)) (node (lf 53330676293657) (lf 778319) (lf 1040471) (lf 13087801408)) (node (lf 129204361732267) (lf 1810525) (lf 3211535) (lf 131956428636256)))) (node (node (node (lf 1335431) (lf 1450159) (lf 123709890863261) (lf 3211569)) (node (lf 11879456909) (lf 68723570860077) (lf 130857387475110) (lf 3506557)) (node (lf 972865490711134344) (lf 125907840311429) (lf 140203907735727) (lf 105565196386356)) (node (lf 2885984291) (lf 8855378520966094717072) (lf 17249050813) (lf 16644595832))) (node (node (lf 13221798021) (lf 12953460911) (lf 140202833862815) (lf 3227975)) (node (lf 1220629) (lf 139100906021021) (lf 136904835915977) (lf 14362402902)) (node (lf 85837127663781805736280084) (lf 119311039013063) (lf 141303419347177) (lf 12885426230)) (node (lf 11611185285) (lf 122060287959190) (lf 141304358904033) (lf 14362992726))) (node (node (lf 110510650499205) (lf 1387141674337476644) (lf 123709890961617) (lf 3342687)) (node (lf 99516339658901) (lf 17114292399) (lf 68727060930667) (lf 117657945423896)) (node (lf 10671579287) (lf 1925339) (lf 2072805) (lf 13087752250)) (node (lf 11879620745) (lf 119311307448473) (lf 3227907) (lf 136353669906516))) (node (node (lf 112711552966797) (lf 66524816023605) (lf 1603340847951945796) (lf 3482023)) (node (lf 711652314142883974) (lf 141300197630113) (lf 139104396091597) (lf 117658213859356)) (node (lf 123705863954589) (lf 1958095) (lf 712759) (lf 117660629778496)) (node (lf 1053944579064422562) (lf 53332555767885) (lf 3211543) (lf 126459138850916)))) (node (node (node (lf 873787397950718084) (lf 1433767) (lf 9298167940976811344076) (lf 3473717)) (node (lf 14026940553) (lf 68723839311925) (lf 57731273498697) (lf 10470088732)) (node (lf 32437539397651) (lf 98531217821735768159698950) (lf 9372026984762365821102) (lf 12080242740)) (node (lf 1351717) (lf 186923151433796) (lf 141304358887647) (lf 13893173320))) (node (node (lf 319495) (lf 11879686289) (lf 9371954918371161129118) (lf 3457353)) (node (lf 29139004497941) (lf 106115557073053) (lf 16712016101) (lf 16912449543)) (node (lf 121508719730829) (lf 8560262138234951729288) (lf 141303419314385) (lf 647222)) (node (lf 15369281669) (lf 119311441764553) (lf 141304224751841) (lf 15436734566))) (node (node (lf 10268844169) (lf 11363464596172608667668) (lf 123709890896033) (lf 3490145)) (node (lf 117110136316053) (lf 1581121) (lf 62129722662957) (lf 131951596797976)) (node (lf 1826975) (lf 14027432133) (lf 1876149) (lf 117660227125306)) (node (lf 127554490237064) (lf 136904298930329) (lf 3350935) (lf 125358687682646))) (node (node (lf 1302673) (lf 172627352576026) (lf 13134568226422339960868) (lf 3424633)) (node (lf 18143619751945) (lf 1614019) (lf 139104127393965) (lf 98967589650476)) (node (lf 88521223381137) (lf 62128917192721) (lf 17249018089) (lf 131954281152576)) (node (lf 95119232770189) (lf 68725987057693) (lf 3424537) (lf 139653278580836)))) (node (node (node (lf 4630618117) (lf 35737416622125) (lf 1826911) (lf 3359035)) (node (lf 7674638256168252833928) (lf 68723570810925) (lf 66527500738633) (lf 1105974)) (node (lf 120409073885339) (lf 8486466157489704943750) (lf 13577312605488510992432) (lf 123157382692916)) (node (lf 55528894275589) (lf 121510330671253) (lf 140754603065566) (lf 125357748158536))) (node (node (lf 1368199) (lf 132503030833297) (lf 1585320401457348640) (lf 3342667)) (node (lf 46731190509573) (lf 139100905971869) (lf 16712016073) (lf 98966247473176)) (node (lf 8117414155484147122316) (lf 1695949) (lf 8892402629997261095088) (lf 15033172022)) (node (lf 15503515811) (lf 136904298930391) (lf 141303956250817) (lf 16912449615))) (node (node (lf 7379382255801213173892) (lf 1396146674501730326) (lf 8302034753247350751392) (lf 3391845)) (node (lf 7822230220957683957892) (lf 1441187618913452080) (lf 68726792429613) (lf 94568469331996)) (node (lf 35736342732825) (lf 15906480325) (lf 991335) (lf 131953878499386)) (node (lf 32438747504683) (lf 6376087579) (lf 3547567) (lf 138552827412566))) (node (node (lf 1695903) (lf 1548349) (lf 131407277777095) (lf 3539321)) (node (lf 119307280507029) (lf 55530505183301) (lf 9298240007368015970476) (lf 13892943916)) (node (lf 123705863938193) (lf 123709085556881) (lf 2072701) (lf 13423370312)) (node (lf 8707709976289488486564) (lf 139103322218715) (lf 3326235) (lf 139653412798566))))) (node (node (node (node (node (lf 1335429) (lf 139654620758136) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 139103322218709) (lf 3309863)) (node (lf 5436219409) (lf 33539064504349) (lf 1071984270166769830) (lf 3416479)) (node (lf 720660063086346376) (lf 112713432342661) (lf 140203907735787) (lf 139649520484396)) (node (lf 123708011454609) (lf 132506252353681) (lf 1711436585126035516) (lf 14362894422))) (node (node (lf 13221568645) (lf 11215908654132681342992) (lf 140202833862875) (lf 3522881)) (node (lf 10403094675) (lf 103916399665325) (lf 136905372803303) (lf 1695879)) (node (lf 1286173) (lf 12101532530700077023240) (lf 132507192107217) (lf 138550545711156)) (node (lf 15369281699) (lf 119311441649815) (lf 141304358969585) (lf 139651399532616))) (node (node (lf 9739988966106397196292) (lf 1482805) (lf 123710025212113) (lf 3539285)) (node (lf 117108257235091) (lf 17114341563) (lf 130857723322538) (lf 109961363914776)) (node (lf 10805829783) (lf 1925327) (lf 2040037) (lf 16912449590)) (node (lf 15637733541) (lf 136904298930389) (lf 9482761497348356702400) (lf 125358553464916))) (node (node (lf 95117487743109) (lf 66524816023607) (lf 1876069) (lf 3285391)) (node (lf 87421443301523) (lf 12953559217) (lf 130307900350637) (lf 13087506460)) (node (lf 53330676293649) (lf 1712335) (lf 1040439) (lf 109964048269376)) (node (lf 102815948431523) (lf 53332555817045) (lf 3244303) (lf 136354475212896)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 139103322218653) (lf 3375413)) (node (lf 14026940557) (lf 68723570860061) (lf 1908841) (lf 3539325)) (node (lf 972865490711117960) (lf 8412670172896167502018) (lf 140203773485287) (lf 12080144436)) (node (lf 11208532131) (lf 8855446076609906966672) (lf 16980353213) (lf 16912449603))) (node (node (lf 7231862348606289805445) (lf 16174686383) (lf 140202699612375) (lf 3342663)) (node (lf 29138736029715) (lf 106115557138605) (lf 16712016103) (lf 15301640199)) (node (lf 85837127663781805736230924) (lf 128107132035271) (lf 132507057856721) (lf 548918)) (node (lf 15369347237) (lf 118761685827734) (lf 141304358904001) (lf 15034081376))) (node (node (lf 10268778629) (lf 1387141674337476628) (lf 141302345474265) (lf 3375457)) (node (lf 117108525703317) (lf 17114292383) (lf 68726792478821) (lf 123155503644696)) (node (lf 1302683) (lf 1053962173398220994) (lf 2072789) (lf 109963645616186)) (node (lf 96768164659336) (lf 136903762026649) (lf 3252619) (lf 138552693194836))) (node (node (lf 253969) (lf 66524279119897) (lf 1603340847951945764) (lf 3252619)) (node (lf 963857191877664902) (lf 1153027620096835744) (lf 139104396091565) (lf 136349911810076)) (node (lf 106113677910169) (lf 1712209) (lf 2039929) (lf 123158187999296)) (node (lf 1417261) (lf 68725987057749) (lf 3227927) (lf 131956697071716)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 9298167940976811344028) (lf 3506485)) (node (lf 11879587985) (lf 35738221912093) (lf 66528037642343) (lf 12080021511)) (node (lf 50031738724379) (lf 127008023060679) (lf 9372022478413690945710) (lf 13893009460)) (node (lf 29140078338083) (lf 186923151433748) (lf 17249067247) (lf 116561655005256))) (node (node (lf 581639) (lf 16174686381) (lf 9371950412022486253726) (lf 3490121)) (node (lf 46731190542357) (lf 139101174472877) (lf 136905372803273) (lf 16912539772)) (node (lf 6936696433977169445004) (lf 8560262142083443769480) (lf 141303419117745) (lf 1695798)) (node (lf 8412526040113556504708) (lf 136903762043093) (lf 141304224751809) (lf 16107823216))) (node (node (lf 110511187435657) (lf 103915996881045) (lf 141302345474209) (lf 3514795)) (node (lf 99516339626117) (lf 35738221944865) (lf 68727060930637) (lf 136349643374616)) (node (lf 1318945) (lf 14832771277) (lf 1745077) (lf 123157785346106)) (node (lf 127555161342088) (lf 136903761928345) (lf 3416479) (lf 126458199326806))) (node (node (lf 1433745) (lf 172627285327898) (lf 15906676933) (lf 3449251)) (node (lf 10330428900450345598996) (lf 1630403) (lf 9298240007368016167116) (lf 11543167020)) (node (lf 106113677893785) (lf 123709085556937) (lf 17249018073) (lf 136352327729216)) (node (lf 130303739125925) (lf 68725718556749) (lf 3490073) (lf 131956831289446)))) (node (node (node (lf 2483200005) (lf 62126769446959) (lf 53332690034775) (lf 3440955)) (node (lf 1204243) (lf 68723570810909) (lf 66528037642313) (lf 12483354682)) (node (lf 120409073901723) (lf 1646665) (lf 13577312605488510795824) (lf 125356405981236)) (node (lf 10773132750418740527108) (lf 990910679573102740) (lf 141304359002361) (lf 126457259802696))) (node (node (lf 1630343) (lf 12953460881) (lf 12986944728738600452128) (lf 3391829)) (node (lf 46732801187861) (lf 139100905906333) (lf 1925227) (lf 10200989720)) (node (lf 8117414157133615890572) (lf 1679555) (lf 9445818464107209818288) (lf 15301640246)) (node (lf 15503581351) (lf 123709622509721) (lf 141303956119745) (lf 16913129596))) (node (node (lf 1155085) (lf 35737953558581) (lf 9445746397716005191840) (lf 3424613)) (node (lf 1237015) (lf 1441187618913452064) (lf 68726792233005) (lf 98966515908636)) (node (lf 53328528777241) (lf 15906611405) (lf 991319) (lf 136351925076026)) (node (lf 32438613270563) (lf 14967087323) (lf 3326217) (lf 139652339056726))) (node (node (lf 927837191354318982) (lf 35738222026805) (lf 128108608413863) (lf 3187075)) (node (lf 88520954929289) (lf 55531042054213) (lf 9298226494919463764140) (lf 116559775957036)) (node (lf 123708011454621) (lf 132505178579089) (lf 208915598770268) (lf 1695811)) (node (lf 8707709976289488486540) (lf 123709890977949) (lf 3522845) (lf 136355548954736))))))
set_option maxRecDepth 524288 in
private def p2339955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe41ca43498afa0e440f784fd07ca0d2414e88e1091e1a142c148e192e2065414e847905f215844bb489d8c8a22742c4467591c219d24b8c29d12e2162434288bd8ac22042342c6890cee190434286870ce615cc124839686930e4445e834892e3137426c87ee86930f9414e861304c61d0c40884d90bb216241298689015a19dc32f8348917b0f9414e861304c615f41c88417067e1a743a184d90b121a2433b865f12e6069c0da8015018615c41a4c97108f6157c45e433f867e0d2420a497387ca0a7430982630afa0e440f784fd12e60be44bbc74309b216244bac6890cee19041ca497388f212944b8c55d0e8113f61af84fd069a105245ec57d082e05dc39887370d3a1d0c3a0873b09b211bc39f84a512d625b445e496f86e214824b6c1bf0a2212124b5c23f00aa041c0ec818f01d206d400a46138c26093220dc5610e79105e20d8341082d25a614e80bb04de093c1f280bb1285259e12786138c262386470858292cb037c20e83ac92c7068c0f381fa92c3068c0de895f83ce064a285c1bf0a1612124aec6890afd172633f85c90001256e0ab844292b3254c493495787ae12f402d833892ab0e544a9c6450cae2546346857e918b08a411a88c4929f1424241494d8ffa15ac3a4494b8fbe15b43a4461184d618422ebc5d70d09040e0488023020601724a4c3bd0759251e2a28808928b093c4a1c863072d25062bd85450b8924fe25c85b30af524f61fa85828c7b0a543bd433b8c7a0cea49dc5490fa1184605d80fb0c22093a477c49909a623bc2b9493987de249c49bc8d50b0524d6144858292670a0c2c0489186e215cc448867492630ac412d492f81860052496c89f08d924ae1eb84bd1253016c19a492787de0e5a492c4b707a215ea491c317090523d614188f492430bfc236491f8b02247643985209237198423648a58afe198645286608bf3134c2c045f58cee17d22eec5dd0bf104b6111827102592466135877a8bcb17940384917906a094a096c12d0ae516d62da87ea922b0dc4221491388e2244644f8398921f15843a4463b8c760cea486c15d05bd219e433863e92170bfc24d84749213059407b4907817e24161f8890385fe0e6a480c16505bd23fe05d839891fb03fc0e748f991f215ca47dc06d04050646108819103d917de32b85f68bb3184c2ec86890b0d216e0b8885a85a701dc16948f9903e093a427c2b505de0b2c42748f7894a074247ac58110720b72479c16510ee160212ac0bb04a923c614e824c91df208c2c0414b8296025c03f48ed8a12120c2ce84290631109621283a891d7055c16f48658b02219430e422f845e01fa184c05106120cd2474c5610dc1239e122823100fd23961c2807e841f025c107807e86eb08941ba852091c70c74258831891c319dc34448df8176093a46ec47111b720d412648d98b06235e41c82e091ab1a24469c6770c810b1611982c491a310ac03f48cf842a075a466c3170761232e08d80aa8c7318e419d48c98e560a1437b48c7859a2316167807e858b068c0e742c385860b12456c27b029222b2461c5511009230625e88ae917f0b2445ec2cb00fd063e0eb818f03b122ee1f784429173218c1cc48b7852a1b6245ac1e703f922ce11781d691630a4414a8704915f0f5c2bd48ad842601fa455c1ab046e0762454c317075d04b609682e4914f13742c0420b84160752410c1f310421602452c66d0d15228e00a88a185ea0bdc19a42c5858a01fa44fc6610cda190a44ec6570d19226e106814900fd17fe2ee85fe90431a2c304c66d0c111976410865c913308b403f48978d0e197244ac1d903ae063c0db45d78bae19442214893866e0cd41aa83109123110c2ec8652911f0a6c2c4488d853e0fe42c3488b835e074a43ac8750c7d222611981ab039d1c063808233046e1dd2380c6fb04821c02443c81d0c45221641886728f0b1e1400a48838cee197a3a6c74d0d3e0052440c3d3030a043243fc5d90c820e6a43ec3d707861f6a43dc2410a8121e6038833b0bca1a0431c487790720b9232ac6570ca921d6343865090e720dc334487187e2058421e486f822209d2436c6770ce9053625284848153053405480ec90d710341ff834e90d3177430c46118c22219e34385f290cb1a4434148638bb6185a430c3f90b05217e0ca81d890bb1ccc2b5879e90b7060c03f485987f20e5a42bc069040517ae31785d580e217542f5485587ea10f2429c29d03360932428c1910385213e0bd807e909b05cc0c3807e90530b2c120807f00aa20a2425c5690f3121261e28798908f209c34448458b0e210e34683970bb7176c32248418972150a41fc165107520f641c82de90770b7c2c188398c4620de34386848c370e1c230412f8d22186a096c6750cee1892030c12f025a018408a81130b9f000403885cb0d0217922e6c0010b9e173241ac615106719b433046278bba189a418c6870c7d20be03a807705a120b6000833b0b9a19bc31d482b869a1062414c1d703b2063c0e148278bb2184a412c387048615022e9c0010baa174a411c68510431a1c339481f8ce620763438610903708dc29d4819855609e40ff481782fa05b403f48158e9e1d643a9881385fe0e521a5c34b0029125e40987ed092e1fba409c49909261fda408c73f09321d0a407c22305b9203612f82670e49202e12f82650d79) (ReplayFast.packedGroup 6 0x87c26688788d230e1c2d685428d0f0aac42b464d8baa1932342c50f098d1a061f0827a8cff004432541e383c6079c179807e8cef17242e686010c76136c0d0466f859220a200ac6b7002919b6349866e8cd71acc33646678d3a19aa32ec6a10ccd195e34c865c8c971aac3c246398d5a195a31bc6950c95188635c8638869f1a8c31b41bb86d206ea17bc03f05ed084601e8210863b0da418e431986d20c6218dc36906350bce353862081cb0d8c17980e48027004c1a7400980120d3a008c011069d00563c880148cdf1b1400a466d8f1a0052335c7310029199e3b280148cbb1c4400a46578f0e0052325c6e7002918e63c980148c6f1df400a46218f02005217bc2f7002917f631085fc8bbf18842ef40018c960002302c66f0c0917be33785ee8c5b19bc31646298d0218e22e5c6810b9501c633f80708c1718a430546338cee18ca31ac6570c6d179e336866a8bc719b431a40718bc601c22e8c5e700e100062e8800080c30a2c030464585062362169c23905a5190624f8890884722844494315894a2602184c3cd061106ee17b88e2806b00d40dd404786ca108a018c031008d039601b8314806700cc072450b8956142a289c5bb1249083e1b6820e82970dac0a5405d807201721c6c36707190e2e1b3838a871f0d9c1c740f1807603c2076c03b01d903be01d80ee84230844428443586da144a0e1c03d03850c3e1b5843485eb0bd4187451586da145221bc36b086d10ce1b58432863b0bdc18e431985ee0c6228bc36d0a2d0c6e17b831a820700e408140a9807602a231fc5b10852117a30ec317125117a62f480708c33129424145cb8b960002309c0550589170e348861c812f025c44d453587f2266a115c23d045601fa275c23500fd139e10c807e88d7013c08644538a1a14fa20bc8430b050e26411857e867f065405d894304a104d6275847880cf04d4033898c854701540834131853e0a243714067867e199c1f2806704c613f42b087330d3a1cdc35f80bb12ce09f414f82890dc21cac4cf838880cf0cfc33383e5072215f427e897f0ac21ccc033872b051224d434786890c5219dc30c864102621b8405f825307360654342846b05f2123c24f85c30e7d04c609882b504660bba098c5b1121d019e39b869d0afa0e444bf8247054604c411982ef0586114c227805512f2043c0868067133104c615187370d3a1cc443581e90262267c17782c308a625e21c4c7370e6221ac0f48131071207ec26484e509ce06543a188110e7e15cc32e890a871321ac0f481ff02630aac098433f826a26342be8391082e13f415a89910cce1584487869d067e098c119897f05de16bc45f806912f20d5c1c4433f8ac215743a0873d0cce1ccc48784fd026a0f942be8535124e0e5405d82f905fe1afc39f833f0e560a2449a8613032a1a14247849f0b8711e427587428a6b18fc32286870cae19cc34685730afe123c24f84c90e861c04299c5af0a1214ea19fc69d0722105c4c8833f0ade25fc15a823305de0b1c16185c300d201544bc89630a6a14cc0ec8819035a24bc09b48ed8a06146a333c4fd0cce267413183e50ac223b44cd817f0dc1267e11c82c2933b0e442be897f11db1584440890f0d3a1cdc476499b853e02fc4b34999814a0372333c4fd0cce098c1f28561121e1afc05d8967132f0a24163872a8ccf04d44c684fd132e26622f4c6670bd1266611989990afa0e4420b82b512f615f41c8897f132215bc45f85c305dd26662be8391082e0ad44bf833f00e601dc11c805700d202741ab841507c204dc06180cb002a068c0c782c503f612c442849978976156c2b0855d11021d243a08995862e253a4c9c35f0829264619e83450829263e034813685a701d40c382d305460bba131c26304de1afa188c2f5062126362b086f6931712a44c4c5090a81261e093841891db0eec4764985862e0ea2098c13104f5260e07483ac930306bc23c497f82ee061420b4135826a243e2ad890e92fb0d6c1ab833092d3016c08748ed8b6210a42318383117d226628485b1094212144a7803d05ee0da4476482b88520ea21a4c5610e8108b611f8898826b0d2409a85b109f904d6415834912d204d44b884fd03de15f4123822d1103157c2b0873a8cbf02b4127422d889a1154116823f00aa0bbc08782c702660b02116c35708aa0d9c32f838d045a016c440803b01d601fa09ac96912e20d240f784fd026a08fc4bd896b117d25ee2b0869c826b15f4123818505de0b1c160813512f2197c4b5c5610e6d20ae1a4896903de15f412385ad09fa09044158971030a0bbc16382c1081a04d44bc865f06da0d1c3c0853f12d613fa4bcc055013920ae12085ad0afa091c1b3838708aa197c34988be8cbf0bbc16382c905960b0403f813312f115c61a1882a869325a41a4857109fa15f41c8833f082e197c4b8896b8b5e09041778133026a25ac4bcc03b0072041a4b5c5af048212cc4bb82cb059201fc414896b00aa253c087809d065a0c624bbc36d06ce15024b8c5610d7d197e20b817b02d605dc34986c9059201fa2b8c3e50ae2158439f4571853a066c26e86130b121a2433b865f0ae211ba1a4c34909fb158439643498afa0e440f784fd07ca25a414e83490daa13642c489710c26098c35f4973893211ba4b8c6890cee19040ca819b0d0a1b44247847911c3)) (q (ReplayFast.packedGroup 6 0x124423749e193c21b0a505c54b0d79281650286cc9413152c4f0c9e10d79281e2a486ca940b159436d4a038eea09ac391491992321ca2500c5ab0b7a200a4ffc76d04d61c6a4fec54513f7152c39382610e8d27e639d82610e3527d62b389f493ef159c38449f58ac61d024f9c71704c21cda4f8c5ab13df152c40549e58576096a405c80b13ca1cb232ec65704d61972405c26b101527b61b6836b0b3927ae39482610e9127a63a182610e45279e2a18541042e130c28b49e58e1a0984361480b90161c224f1c5490a961c624f0c26b04be1afa4efc4bd13bb016c0ec45fb897a145602c81d88897059c139818d040a173a08cc5e90bf6046413a40438172010c07d430f862e22a428a83a901d60d34187442b88fe0c6a026c3171152248c1d484890a2a00ec1b682170856112c1a1807f066e0cc4026831083ab074404981d493b302fc05a86ca93ab0a7c149877893a709ac16f49c5836a069c17b84888dd3207412646378dd218da4dfc875087526f63dd84ed09c61aaa245c4b1062e122a4dbc213042a064a4d8c28b04e923c6008801305ee18e421483b107520efc07644cf899e160240fc19b0ae6207c478496787ea0a7c13780b512cd23962848484828f043c0a3810a90ef04c43af88678ac21caa417c4ab129d1d660cc85cc8d3f05ec34f47578482074234fc16b00fd175e1da83a88b0b262c04288e489cf12844a74441885216b42ce40858a1205542ce4083810a020c22044218bae1622098c72b084204c413089d882631cac2b385450ec21d4434f876309ce09f44dc874b0b5622fc4d3813113b1139e3b189d913621cac273874b0b56108405d88df0c2e18542ed88330b0a15ec1cc85470ada27543ac44e789ce10840b2883d1362151440a876089cf139c3ab475582ca0b92273c2d50b521cac3a8869f0ada1d541de84290b3a0eb4417815109cd20561f785828f1b08fc45f4585896a1d6424789bf0b091d761f789d68d2b089426b86948eb716fc2bd474f85922132210c54b0eba1d6c3ab84210e9e1b04460805b097a0f5c39585450ec21c2c3c689dd0ec616ac3a589b704be26e43478869049a093c0ca80ad03b2043c10d815710ed1e3636084210e9e23044ef85450ec2169c4e2475d8eb61d5c2a289e10ec11d6e210874f0d8223042d489de88431b0421089b08ea711b43c68322884315143b089df0842169c3ae85a90eae20544de44218a8e1d643a9875d097215ec1e2875508421d6a3a9c5490ea60c7c2a287610d3e20543ab83d50af612bc433831b13a526fe2a289bf0ec127861f789b0937f12e425a89bf0eb927164e2875c93bf1d8c4eec5670e55276e1f9863b89ae16221a9c5830b020d4c1f4863a938320c41ca44218eb20c7c34f83a1063215143b083d5079e1d5c3a988150eba129c4a789c0883f108420f887893b3152c385492d8bca172c057824e923b24742c4481585fe126c18f84d308ce0e441f7892d1029275e05d89669337266c1cc49d585fe1d541e0874e93a720ac3aa4585924216124e8c4b90af51d6e2b4875a91db23b4344858091db0bfc47649cf89a616044e6c68f139721a446f44cd899a16024e4c6950b01271e05d89268047008c01481d4804f009c01681d483db06b4035820303f613140f6485582be21524e2c4d31379270e269849b123d27062b28762937f134c3ac49bd8a8e1d624ddc6610b1126e62a589a0936f15242a58753134226d61f7858893670a6416e49b18a921d4a443c887120117861ad831080e30c741e0831a80c701c42f08062935f029407849ad86e2110243ac875072926ae1898041064d26a617f88fe910f221c12749a782f6269611f82ee90cf15a4433487388da227c1ca4867895e1d6a07bc86701ed161625e874e8a3f1614439851e9347056c16f49a1852a0a0c385499f817609844cec9271337218c127461182ca184245cc88711bd00861db83a8803702e400c80fb0be620744188251004223fa00cc019003622e2117c243045d266605b815d04d60a4c07b89810be526461de882a9303207446f48b99172094212ac471106a09524b2c5f70caa03dc4b2843c92ff0fec213845e90ef21dc2c4497990661a2c2c049638b0221cc28d487f908e09322fec0b707f221fc471423b84760abc17744c184e609d426081190bfa0cea497c6df056a1bd2494c6e101ae199a492c3ef10fe15fa435c5b110d523b6441846c907f0fbc41f487f90fe1a2242bc23910ad05060a082de91c70a3c4304141828209d246cc5070b39228614182890e191b7615882af0db9226e1fb84d70afd224e178839491231ec43c486af10f121ae214846090a31efc00980090022005233fc7ab0cfd20a604682ee904715b438d48198b4616843f240db899223b2053c0a701b51e4e443824c8cff002433f47018ed21c023c8c88705b918de00486368f1b225c3184787906611ba388c7170e211e1639b8013001200443334781816e0fc41cb45158906122410b85148efb0bfc23847658ba60fb61f383ed06751d3606f825c8d8b0024362473186de1482355c0090d551c4600980110012195a380c0130022002432e46e781ae032433546c5802600443a646378026004431b467f802619fa356c3e7008d1aae00980110cd517ae2a2854b0e4d0d8e1b185eb01c91a8e28784828d430aac03481fa8d2b) (ReplayFast.packedGroup 6 0x7b2497c4a51389215e24a892085fb03cc17e475f894e253a1b1c2b510ad00de01b83628dbb1b7449746c58ea21b12355c7bb0d5510ae01e842a80e300fc03841bb807e06ea18ec03f06390c6e01f831a826304c43af4943817e0fc44a1825292a328b44e84947828e03c249fc1e904f51ae625c85bb0af50c0603a805501e2043207bc301033a11c2071c0f300e6038c2a2875d1011038e4a380e302ae09f449f82d50d721f0405d80f300e612f41f78289053a04c4383823305de28b41618515032a06bc12887f5104e134c4ae40e3927e0b543a480bb01e601cc25e854510120fbc07187df0a8e0f043fa857b145a2594269895081c702ec4e380e301ed24fe3bd893f052a251a49fc77b02ca1d2421c80bb01e601cc25e856d049e1f7c30b83c1128224fc40483ef12c915c61f7829513ad10d621a831b0706118c22d817d0ae1256e24a846e924b0afc274859082430484007834d144609ea482c54d1009145611f851490eb066c38147878f0e1852422c54f100920b62528488863300fc18c480b83361354506477d81760fbc26988430afd09be11f804b03b109863be826104de1d123bec72504d21c223a7c5470e3d1aee26985470e7d1a4605b89048bfb06f42424517804a0bf2282c4950ef90dce1b98167088510de155811b02790d4e267835285fb152c12442d385fa0c044164249901627820fcc2ff07de12545134025897216f42bd8241000601cc2a4854b0a8e00941de81f913d628844fe8a1f13ee0fbc13080bb0e661cfc48182ff11a6249434486530992160c2a1827d06de256c17741f980061b6a0dbc53b0a820d6404c838a804b01cc00185470a9615142a484b9048228742de89770af60f6418c8025090612242858505037a21340db807f02aa053c0fc837b089a0f8c388878500120044130866c83f316f4177827d0a8e152c2a285490a86118426483e506be13fc0f782b503f21b2c36c86bd0d76276442241f984fa152c2a48a2113fa211405d80b7125d06de03a82d3070e150c27f834106be10dc2304025848206dc0e881d7004a017403b8825070e145c2618542836f09044f38387042a070c003805d031d000e12489fd049227bc00189f10a8e01cc2a585fd09720904164857b143a15244f688bf14720f6443a831b0d22150c2a0874f038607440eb81f9004a06da3a7c075001e03b45044691848202540eb818f038517f62a585fd13d20922001c54b000617f412489f113d215f42a384b904820b2450e854913da213445f874f104a0e1c3488a2104fa166c283846109920f941af884509fe02ec05b82b50dbd000e2fe824913e201cc2a58003140612e42bd8a39077a28ec2b489fe934f0bbc164869e922f0ac44d3469389aa066c48b8a0c8bfb09242a286930bfa27ea349c54b0492151c38f82610e7d17f62a5824900e617f438982610e6517f62a58549049228844f889ed0a96092417f86930d32292c526878d05de0b24163869f026217f436f4a4d8a96202c1244a4b84fa283a524c2ff093611b2513c91b0b0d2706321883312411a4e17f849b09a61a4c23649118dc20ad437b4693849202ec48842d9853a066c129424993e2151c03986930d8e1b442a485450a961b2c36c86bd05b21afc36984af0af628e436a84d3144e0bfc469888304920e62334c37107de146c4e086689473253c284831907461672369c56b0da5289e344827d0b01283e24d84d311d928262cd83b085b327c42a586c90d260b6436a89e110eb12e43c682c905de22fc04c80910a82075c0c7850903850b66364869313e20b643678a090d861d3e3c6874f05dd0926124890a85b3151436c89f10a8e1b4426980730d8e126c2a486cb05fe152c35e837110ea1b0c14a82d890eb0fbc36486930f1a0bbc0ab8874937726ec49049f18a9627c2210c3f502c2108216cc37105b127c64f88a388cbb20dc2c142d987de24742c482d90d1a195445d40038016000c006865c93f30dc44fc487590ea22ea4fcc15f07ea10824f9c1d1004a075a44ec235009617ee0d681d886230f442d4857a80e7289c2fd854b097a202c4f989eb141e16ac2a485450a8e15ec51083c113f229240398077047e0c444f48a4704c222743a3873f109e134c370829f146529262fd854b144e27ac25e880b0a9228842d5857b078227e42a38545141e27cc5248a1d117d2926120823313d2291c44ec26101761d1c39f86f7124e0fbc269829d1139291e2b68708944f17ec2a584bd141e202c52082610aca1cec1e085470a9215142bd873f14421d1c2de80bb07de289c4f44a458a8a1d1a521c5490e3129062a589f6947f0a2414686f4947b1f742b487fa94771c841358772946b15943e94a0f8bf6152c25e8a1f146a202a2fdc5fb0db7283c36d45fb8bf6152c51cc5ab13c117ee35f84bd0af60f042c2c56d0d990c4625e85a70af60f042a385490592090445f858500b20e142fd831d0666150c0168310946f12f451ac3d10eb528ce05b83f9108928c6400859f10050c461ae8310945f134c4528a10945b28043bd85a70ee928ae3b685bd0fb128a618b8334944f134c4ac4a258d12229a511c21303d5288639c82610e31287e38e82610e79287601c803d03ad286e2b4877294331f0c2b487c8942f20242b287dc942b13742c34a1389a625e4508c4d31419283e2b386be941b))) (q (q (ReplayFast.packedGroup 6 0x239a337c02110b513ce010884c86eb00844274345804222b2161c02105850cfe010866e80ff008403f430d8042205a06cc5710fa1014e1f785b2802b008435b8801002a06b402987a5061a1fcc24d80d9118a23ea06cc4c906be03641ba87ce861b13cc186405380a60c1c514401580421adc0368343001a00542cc88c7075a08d4052843707ca0d7c1a2833f11f51a96428842f075a047406f83e5068a173c2f98831072d1a5651287468cef11e414a83e08c7b1cb42b5877287c31cb42b6876c824b04dc09f83e1024918de370856d0dd911e63a3856d0fb90c2e4588779053a1bea06cc0d906160e7a186c30d08f118664ea86f1052a1b92301c63d101109262ad856704921d12200c40111bd0d8649788f685e30cf4178890106c21fc405c80af0c460fa427388370dd2214c4bb84cf033219da2e7c0bb04d62422273c82709471894480440190c626a21e3c2b905dd09262b38a450ace09242b2873b076e1ce405d83bd078e1cf2124c0210aca159c2b180f3048e152434e87410e761ce425784010eb6092439685450e8e0a5429a88df0dc2209c344858312ee0f9435d87430b76142c40b846508be0e1c46844018ace152439c80bb0e7a15143a383c787de249c20b88d304fa0a5414f86890e5a1b842bf80250d761d0a1bac9c113510db61ff811c86d7218c46f4369900a1fa41de87dc86cf27444004361852a20ea1a3c79305c90d163e786f108221004428433d8a9a154c40285710f990ab614a8844804325ac3dd80210ace1cda010c02111b61efa096c1650259078e148880e833f059c11282e4804300840f1407989a62292010c36906da008403c87b4804300843b485630f820db41b585ab0b3901e62578482804301e4353802081470004301819e80f3078c14a8a5280431cdc38b82ad00f21d4401087b309a6160434788690c4e1a0c2e1877f0d4a0d8412f88f5049e29340a08275044a087c00f81990146173a010c0210f6a0da41b686188043008452a87b28043293c38b82ad09a61604347862714be294401087af0b5223ac19e40218e2e0ab403c875109a6160434185c314be1a3c31381410d16179c4348a1303320674248877f0d4a0d841ba80210d921d5410f892c80430ab424884d30b021a24441846d05f20da41b3836b12ae1e5445287ab004215a43d642f387d21a5203cc71700f20bcc39b433d86ce0dac231846107aa0f1c1f286c913ae1eaa179c5670f8101e61b4836b0e6e097c273807905be15842b689ed0f761eb42d487af0762059407486c880f30ab439b84e70f6e088c37e825f0afa1cdc1568519068a0d1c19e85610ad627b43dd87b505be16a425189610f5e13dc1798161035a18dc155807889cf1cdc1568623106e15842b585810f761ed426984e68f6f097c16e45b385fe134c4aa44e78f66128e2518a5a855b1edc0f1836d06ce139c15687690b7a12e429c42ad855a1ecc0f184e70f6e0d9c1b68a61097214f429c821b046e16cc37e88a70f7d29863538a5f8e2e097c39b46a78a96078a156c54703c725ac3dd407d881e0ab42c840798d4e0d1403e8079068e0cf416e82df043605840fe82030c6e01ac0f14a5d835a282252cc1ab04b5295e1dc83a8914b0fbc452885692ef0a542c044e78f6e139c11b896b0f7612e44bb85a70f820da41b585650f5a15dc1d444e78f6e29743dd8a570f660da42ad87c109ce296252bc347067a119c27f855b14ae1f0252eca5d0a8a1efa52ec347067a15f42a384fe94b70da41b6848294b315743da4757896606cc3ab46298c52087411085e494af16844f64a558a8e293a529c54b0e2d29462b187c0949f15743dd48db86da0dac3e0859f0b39202e148825f1016066c46d4a4d84be0932453c299136620e445344ad895a248a525c7cb0e461b542b887e49477019c3b54893912602cc2e54a25852a1cb20ffc1ff03f613240ca846e89d71fc43ff84d3100900360068a25041a28ec0a784ea916f22dc1714a3b83ce0aac13d48b782ca0b7445b86bc944b079c00682ab03461a8413d89b7029e01fa23ac4d308e9288e1e283d7063127ee3bd85a90edd27be3a485a90e7927a640387e70b5a1ffa498c2b5027601a445f439781760e5a1c4c3890ae5245e48b85570e71245e2a58745121e152c3a285510e8e155439f802510221d0c26989310e7a1a7439b85b1122e22fa498c3ef0afe1a244698883124e11bc05681951261009601289ef02d7152c3a240258e6e27ec0bd869d117e27a4384873713f605ec34e82c30e561a7c10c82eb02ee1afc0b588e7144613242a287470512160434788690a921ce401288de944712e429d4a2186aa0e7a4f7c69d0e6e27bc48743598a820d6429d4a1f904e28924c4c4a1131127ee39b869d13de09044fd82ee93df16bc4f74a0980d6080a501c1b10ccd27fe1778245117d27f61ea857a937713744dd49fb8b7a27a24f8c8370afd27be164869f13cd27a6487874493cf090417749e18aa61cfa4ecc4e30f0900e601c842908c6025445f49c98852260a374c2950dd1271e2ef862e938b10a41df845e92cb15ac3a3450187aa1ae208ec11d07c510d603b8434807b00f401f848689f313e41a1850092bb08944e4404d8776013221ac03f0869107e4f688be85e309ac44342d385e20b4a1b2c365083d0066060801888430a6c21041ed800e) (ReplayFast.packedGroup 6 0x9ae1dd8462828b0c5c415407980120044009863880e71424220404787762612021c787049900f620583fd0d55006e41b86e90eb20d4a00ac24901e615142a38549002a006c28b800300e6200c40487f50f4e134c3aa401b803600542a485470a8a00f4021831b008e26443ca8a190efe28f44d48647083e272a023c0470086006c01e85450fd2107c1354047803600f400a85450aee02ec3d783ef083e2512021c01b007a16ac25e8a370af60f0400d803d002a15242a2878907a21eea01ec0150492253200dc24901e6091c00d8015007a010c26b863d002a15242a38295008e10e41de836b07cd011e14a80150a9215143ae826a8087005401e831b0a92151c1ba8145008626443b6879514321dfc14a8400808705141ba803d002a15242a385450492010c1d080470ed61dc43b9876f0ece01e44a887b0808f15242a38545052a09ac2b88797008e1f2c25c85ba808700542a4876d008628620a2c375002a00f418d85490a8e15143f98a3d0ef21f3c3d28991075e26a43f480df0c8e17742e7403d897a05141e08375007a16ee2d3857a807b05141e0837506d200542a485450b7616a44c88429007916ee26b8145078215242a385bb0ed61dc43b7877d0ee917161f789588b7712f42a480f3048e292c2bd82950a8e09242bb857111be1ff42fb4577802a139e2a487ac89af00542a287ae86eb15242a2824910121f443bd84d70ae21ae43f54145897a00542a4854504921db40a28a19147a15c4188878886d300ec01f83ae808715c43c4403d929216740a88219086a01fa00ac24901e6091c00a800313d500563d98015095e00f42bd83c1077a15242a2824906d2142c1208043143a28e43f587c104fa0a7c4f3869f0de50da63d98015095e00f42bd83c1077a15242a385450492038c1b483750176107c4ce826a883f15bc3f04375849215142a38549002a12bc01e857b0f660ef41e080e306d225b42b787c70f961f143cb84d309360dc43f089f90b02247c375868f043621a450e837510a61bfa1b4c4af007a1ecc00a857b078215242a385450d6e1fcc3e787a50fb202ec4d4827d0c8e1b9443482ef083e0944048885e81c720243fa87d1100618443f5403d802a15242a38545049228042d587bf01c6202200ac24901e6091c00a801b8006246200ac4af0f6615242a28249002a15dc1de83c10036010c1b48509007a28e21b4c7d10c061fac4cf87488087202435b8a38803700543d983c1077a0e842a485470a8a010c34a84e70a92151c2a2856f0f1e1ef435a87f30ef21f3c40083690f4a059405d849b13520bfc00d86470c86234c43485dd1066194c12885cf08da24540cc80e101b3132c3b24015895e15242a282490af6005428c85bb0b4e28b43f580d910110056257857b0f6615242a38545009a135c2d48043002a139e14a876b0ee21dd43b380530edd00562a284af0af6135c2a385490f6601342d480430c32275413e856f049216d451887f30ef21f3c3d2827f1162126c4d482ff06e204c432180150bc61a9419183130d45135e2a485470a8a092440487f50fa2180c4e78802809b0c5c25683a90b2a01342e240438fb2152413580430ed6267c396404384d61f642a480f3048e292c2b8804284d715242a3826b0f35010e3ec85490a8e1ea43c186a90f8e1f143cb84d30bf2059426b84e711e61a3c2fa824d043e089431380430332268c49647d98a92151c2a287f30f9e10043d247b3849203cc3ef87dd0a92151c2a28249095e15ec3ec894b08f21e343e480bb07a2237c4a2861707de176c3d989a90f251f663ee85490a8e15143fb832d0fb11ff642385f88fef09244a543d18ade1f8423c432d894e14244a780850af6167418c832d07a210cc4c5853906820d3427f803d04551f8614482c702611f7612480f30fba1f7e001894a8fbb15242a385450492252c2d585a70fb319dc23c875b0f1a134c2c0868f10d2237c3e4c7c30ada1ce23aec7af0eba1eb23e0c24910121d743e847bb94321d7451e47b18eea1dc43bc876b00f21dca3aac7fd0fea1f4442b889f13510dae50c84010efd09ae3e2836b04d50f9e3d8879b077a1e52135c7c513521f82023c16504d6011c2b883e70f8d011e13587cf0f7a1ad4023464d80a61d9a071c2490fa2038c3fa861180a61e9a2fbc7f50b521f821f3c4d30b021a3c31389d2828b1eec3fe404782ca02ec1248611049e25140228617104e0f9c2fb86550c4a173c4d68755028a011c10f864c8f7f16fc2d587ea8f7715a43ef45b58f7616d440447bb8b3e16a43f447b78fa2167c3e747b58fc615ac39e47b387820f4435747b187820f443c447af92ca1fea3d6c7390ad61f223d5c4e711bd1e7e3f6856b0e7d1da639b87688edb286c3b6479590961e7a3c9c7330ada1e623c6c73f0ada1f523c4c7e30ad21f4a3bfc7d50ad21fb239bc56b0e6d1da63a0856d0fad1d6e3a1856d0fb11d463a1856b0fed1cde2b4873a8d5f1f4c2b6873c89af189434487550b02160c26984d707d21ec435787891346257238bc8df0073209c31282de8043008401c422d804208b237ec021134d1bee01089308de300844ff400d80420032376c02111e11b96010878c8d3f008434f422f804208ba004c0210011004601080108027008400940978042025a364c021118d1aee01088be8457008411546a78042)) (q (ReplayFast.packedGroup 6 0x81c00a825100fb01f400d801504920dd408e81bb0ac2220439c88df0c2e176c47f82f903da1cfc4d48733077612c418b84250d460cc41bb878483db06ec08e85610e7201f446f86170bb623fc17c88270d122204124801506ea006c2a687470b02132418a86f709b207b20ddc11d049200541ba807d00361d143e688df0c2e209c2ed868906c61fc425281bb090a14243ff88ff05f20b4c4824363802a1d142b687db04920dd44d487a3028b0eec0a241bb8372237c307812f003600542b687db0376120421483628377237c41386890c2e176c00d8429002a23fc17c81ff100a06ec169c5810992136418a870283ff168c2ce411d849200541ba807d003604742b088810a9e1d1c2a9873f11de07b60398742823b092400a837500fa006c3bb87450ada1f6c214854f07660ea440283170f4604742818509090211f43ff85530fe213ac24d85f90d1e1a2c43485e7149a14740ca821b03a1047600a87450ada1f6c00d83b304920dd421483a9062e1e8c2a788050eee1ac43c587b900fa04740a684410fe21ffc24d85f90d1e1a2431388691106293407b82dd13a60664112821f02b224b208ec0150e8a15b4124837500361f6c21483b3075a037c2a7880500fa06e42a987f1023a17e40ddc4410ffd0476341812f04b902e624681bb090901f600d807d0c7a0a543d78207017101f600a807d0d2a15843bb8295100901f6124801506ea006c2d180b90ac22204396842905260a4413f859d0dc21bdc395850f081e01f427a811d0f0902e6124801506ea168c3bb874505260a4413f856d0dde1c0c09887db081e249403e842909ea047435540a7848e029c45082950e95029e1b58778804b103c18685910a9a11841be809b011e13ec09f813b03da029a00dc0b90ac21cf416980b90ac2006c0ff8739017625141f783f10e8e1b8415c80250a9a204447c41ff81720b4c2b083d103fe09de4cb874683ff006c05c856107a20b4c39c869d04fa0b2416582c70d7608b439588c9050e1534370873f004a1a7c03488110ae619c433985c31062225c1cb81ff07ca076c37d811104ed0b4e05c85610e7a0b4c05c856100361cb43d5873885a702e42b0855d0e8202e42b082d30d290dae13f876086b71dac14a87ce85a709f405c856100360f44440872d0d3a1ce4149829104fe02ec37086f70e56258436482d30e660d6c24784a50ae60dac39f435b8e6601a411a889d0cce046c13d81e9067a153421b813b0e7e040c24e82ff03b2065448942d38d3a1b24034823512c212c418b80590d4622740ec833d05a6199a19ec40308261e1205cc0150172094605787f8817300541e8801b0f9a02ec3f380b90fe20cf412888df128a183c30b83ef07e204bc2ed88050dde26a42d282b90f460b2425887450ada1f6c18b86a309120d6c0dc83638e9a0ec2128c33d002a0f44128835d8fc22012128c01507a2006c3e680bb0fce0cf43a2856d0fb602e43f886b301e60d743d189a905fe191c3218869106609440ca819b0e060b1c35d8131050e1bbc1b184c909de11b424d87fe86bb0b2413e86b3048e12c418b86a305960b1c35d822d02620a1c14286ef0e061a7c11381ed00d21bec053813e86b71acc218842f00fe1aac02c837906660d741ad8590867b00543f3801b0f9a1ddc0b28717002a0f443f3801b0f9a1ddc3a2856d0fb615c4402816501721fc405d86b304fa0a4c148827f0dde1c0c09886c9046a0cf43d189a905fe191c32188690bba20cc12880fb032a010434381d90992123c236433d8d661b24034823512c212c402c8317113a0764351866b044e0b4e21b811b04f602940fb88cd0b321642113c40308261aaa05cc01501760cf43bb854d100a0fbc3f089448037006c05c82078aba0d22070ca1f10a502e600a801b0ff20054057c56b0e890116022855d0abe1f5a022c7db0ad21fe200dc0450ac21cf402285610946006c1e880af12ce1b842a9873f132e23bc3a184ab0a12009449189110e66127440f40af8aee0116251801b07a200543dc86b10fce153c40287450fc2154c3f880450b5e090425585090a660d642ce8923090a1324163842f0f4606e409886ab097e1394381819b10a6183c30a8827025e170c419868904ba09cc239858701c2077c1f482d2808b00542a987f10a9e20143f086b10f160e8423d82d50ffe13ac2c0868f0d1221a4319824f10a6093405c80af0332174c2e5862f0c1a039402283b5062e12c4491859b075101163d183710936270c1938963008a081c11344a3910211a600a83e78fb60bc62b6874480370bc42b0872d0b9e0bc42ae801b0fc605942ae82950aa61fb4251882710da09342b98469107a160200dc5cf05e215841e885210bc612ac284873d0d361cbc39a89230e660f9c05c80af13c20a5424e8573003619ca2f1c5cf052a0bc42b0874311de2782290c88105e1121e290851b08de086c2818195090e26ac0e945178a2e1fbc24e87a08b9f0bc42bbc5610a9e1d1a28bc49f09321e7226bc07f08620eb21f3c295110d0bc600a87770fce0f9c14a81650d621e2c3dc82f0867b005419e4305852a0ed42a9831709620ea43f886a3085e17e4355868f060a25f4434865f073d107e25588e4807300e412743e7802a21121a3c19b04460d1a1e8c01504920dd6487880686d722144d44353885221ac1be83e30d55) (q (ReplayFast.packedGroup 6 0x1824419862503e611cc200801c8073058405f803881ff132427a84e90d5610bc1d48313062e1e8c24d837105fe1d4a04fc1e9044d018e02687450ada1f6c2b587f90eee097c00a86d70d620474252854d100a0a542a987cd00c60efc3f385c706ee205428484170d061a3c344814d018202cc097862710d2234c0dc89a3149a0e540ca82f904ba04d401987030bda065c4494063809a1d142b687db002a1b5c08e80630fce272404f81b5034e19aa04fc015009a1b5c35987450ad61fe408e84a512da15b43ed80630fce10a41d680eb00fe01544e4859313d21534402877704be154c3e685350dde0a5404f8a4d049e007c05680b301fe11dc0a0870309b21604347862703c5050611a868705a103fe2b587f9094a119c358878b05a60194347866b0c4e06240de85c903a6180410d89b30341027e04085530f9a15ac3fc86b10f161ee430788270b861894344840105a616042c1889b099a11dc26c83eb0e0621e411a81410d0e21da031c04d0aa61f343bb854d100a0a5408e80150dae1d142b587f90ada1f6c252896d04be205407f868e809b047400a804d0c7a1da402b85470f3e018c2a4854511821eb43d7831b10ba26440f687b480c7151c3cf85a90b3e1ed43d7806310ba07b427340638b3e1ebc14a85a70ea2005402b87690a8e1e7c2fc868b0bce1a24441868f09a6018c12f8741141a12440ca846d13be0be410d873112ad018e02d84bd10d20f1412680ff032a082c4ef40578da61afa026c11d0b26005425780570d860f841e285490a8a151c2bd876b0ef21dc42d389fb145a01343264057895e04741858057013e151c03183c50af5018e04f806300ae005436886c70a8a1b642a486cb03da0bfc36784290b3a142436a85f909a606ea04fc06300ae0e84257847b0b26169c2d4859f0a8e0c441e285490492097c4b683ed01fe1a3c04f83d10bf217da04fc815013d03fe1b4862710d2093c12680ad032a100c0ab82e50436076402a80ff09ad100e084810f01d6015403f4401843e0b7204fc25f0f961f1c3cb87a90f061aa42fc84d309360dc4179868f12c6247c0ca819d0332189c281821b044a087c4d18483090a07642e881bd009e173404f82f687db16d43c786b50f7a1e943f988010f6e0dc424d82ff11ba06740cc899b0166172c2e9862b01ca1d4c19184cb0c620d461f6883110250c4600a86d90d9e1b4436381ed140d018e02b84af078215ec02b83170ebe15142a383c1095e15240264057895e00541ad854508f2015c2a487930f920c442a3857b0f1a0f5419681ed00c60922188c5490f92015c3c9854508f2164c2d4835103da151c3c64057895e00541ad854508f2230402d83d70a920c442d385470f921d6c3c685f912da1a3c434805704be1a7420089390e79100600a835b015a02fc0a3810f0c6e0e5e0ba807e80af00541ad8535049e18dc0568057028e042c01d807e86b7161435f430b895e04742c98015052a100418585470a8a1b643d287f3078a15242bd835b0b4e16d417f880106e2126c125863106460c4c1c7c3970905092e41888970732092c238430b895e00542a383c1062e151436c830b00b624ac2a48311066e0d54211889d0ebe0e3a200c5450ced0f462d385a90fc90bce12683d1104e189434489a30b020bcc2c141e983d21a121e8c79104990ed600486ec872f16541d4435193de018e2b687d2803b0d4400e80628173144405c43798a72026c29d437787de0dae2a987cc86bb016411a81d883db0a540f64065836a0194017405780ae0d721b1c15b08950d760ba810e823b047440382778ace1d1208ec14500fa005436d83c5095e151c2a4857b0a8a047421c8501009a09242b387f50fa216d430187a7141e200a124c73f0e721a543a38733141e1d0a0ddc49b123504760a284af002a1b6c03e83c50a8a15242a38941037609243f587f50fa2180c40487a707de047446a88128493159c39e873f0e721a543a3873303db0fbc49b8812837712bc1e2857b062e016c256852b066d05164fa894c823b160c1f7893a80fb252c2b385650e75006e25784bd06350056123801504c2006a012c4dd0bb1006e0f6855d0ac21d0403e801b049207b42b080f3110205143998025023a1ce446f8617103a176c33989a90e7e22643a1849f0ae504760f6856100fa092400d80f3110209dc3a38025028a1ccc0dd85530dc21cfc05a849d11de093c3a1811d04820d4e25584c90a6509de079801b00fa07b42b08249110200940a287330a9e153439c84010e7d009613b85b108520d4c13e869d048e07fc164850f0a120b1c35d872b004a0a1c37043538a9e06ec3a3829f0dc1092648781ed802a094403e801b0492005440380f303da1f341f381450f460d4c3f889a90c8e21a446f835d04fa201c21485b10d66091c0ff82c90a1e142416386bb0262009414386ee86a700540f687cd00360924403807d07ce10a435984a512da13cc2a688050fc2237c30786170b86176c1cb83e50662143c16386bb026221bc1a943318b6216720f6c07d0036092400a88070b621acc07984690a9e10a41d9880507521f8418b87a30aa606ec37780b5049e07b42558509104a1aea0f6c7f1100a1ffc275849b023906ee1d9817f081218fa08ec42907660eb430a882710661a24236858705f20f941cf863f014a05cc076407d80fa) (ReplayFast.packedGroup 6 0x15c2d288050b5e1ffc2d887e7002a1b5c35987cd013e1fc427580b1077203640ab818102ee05bc17686ef00fe0fd4288857f0d121a344418655037e122c3d18371093610fc237841d032a23f41d640d98032000400a86d70fe21acc3f085810d1e21a406c80ad01a6031c16c866b0e0606f430986ba81b30ee435982c9080502c600c83e68143013c087409f80320daa03ec28910fe24d202bc019100e013600c8276807b02b4083403980aa0432019c18102de01fa00cc001003200cc0a28039007a0f544fe81850ed210a44c88463065e0c6a01ec019007200cc01e83c50ed100f601c80330a9215142bd85470f3e1eb43da87af1182217402984b90ea100e600a8057006700f401c83c5006500e62578545007a00e42a485470af627f44578a23065a120c281875b08f21e343c987c90936134c17f86690d5d00f62a38039002a1b4401e84af0a921b2c2a2857b0db20ef41e080630d9e1b1c28483ef0b661b5201ec01506b500e600a807d007200ce257857a803300042d58145002a00042d585b70b7a16fc16a8547003200cc01cc3c50db500ce5028a1700660f5c1e780e30aca1f0c51587d500a61e6200cc0010b7a006450085670e85006600c8547002a16ac2db85bd0b7e15242ba804d0db60c3c01e80830ace1fd401c87a681071cfc39980530e71013640485670e8d00f639e85670fd500e602987d0806728d43f5401d832a145200cc5ab00f9000600a811d0b2601343dc878b0d621acc36b87770e8a15ac2b687f90fb6000400e83b907860efc3e687a30fce00cc3f880190ffe00e451c401985fe15b412f856b003100ce02680150dae1d142b687db003a0efc3f383b90f9a00042b587f90eee097c358878b0f7204742a6803d100a0fbc40a809f128a1a0c34787ff018202cc097862705e6067c20089a30bd217942f8803280c716741d18482807b0a54482401d800201343a2856d0fb615ac3fc877704be005436b86b3023a00743f38429003e20142ce83ad0a1e1444075866f00fe118c4e2837d0d560ffc4bf86ef0a6a1f3200fc4290d6607fc28785110cde00f44e2401d800201343a2856b0ff21ddc12f811d00c60074402801f0ffe027c3f880e1009a1fc4041811d0e8a15ac3fc85090002026a04fc5090b3a10741bb85830d1e1a34313865508760b741b7821b1311026e255881a8107047402687450ada1f6c000856b0ff2142401a877704be13242c0868f10d2214c38184f109ca1aaa037c4e10d5500d6217859c803f01343bb801d100a018c3a2856b04be1ac43c587b905e6007c3f885f9033a0664341868f025e189c434819f0802268c12785e50ba2172c30280a10069007e026877700c61ac43dc878b003a20143a2825f05e615b400a83770aa6160c3e686830d1e04bc3138869033e10044d1824f0bca174400f80b30bde00ce2e580330316097200ec001009a1d142b687db0ad61fe4359811d003a1ffc28480850b3a10bc4de8039090a14e429d8215013601fa01cc04d0e8a15ac25587f8803b01342a787cd0a9a1fc403180010e8a15b43ed856b0ff21ddc12f86b10f72047400e8703007201bc07f86ef057e089c2c8406f8a1e13a434281e90b3a07940aa82d080c7000402687450ada1f6c2b587f90eee047413e829505260a4413f82ad100a1bbc38181310f9a15343f8806309de03fc3ff4063813e1642000c04d0e8a15b43ed877704be15ac00a86d70d621e2c3dc811d0b26018c3f8800107720f0c1df87cd0f461f9c17f81ed100a16843ff801989360dc400c881d1062225c1258a4d049e0e5423680f7033202cc06c4019802a18c432883230652039400c862f0c5a177c324803100de0dcc35680828003013403187f10e8a15b43ed856b0eee097c358878b023a164c12381350fce27a421485a30b5a201427582950bf21a0c3478689025e189c434888308022934127819d033202b40a087a3093611b42ac82f9075a0e7c06f84090dde02c40008607006b00d412e4141809a1d142b587f90962013408e81350fce168c402859313d2018c3a2856d0fb615ac3fc877704be005436b831700b60c1430e84250d46108c18386aa826b013403187f10e8a15b43ed856b0ff21ddc12f80150dae04741238439026a20142e38559052a1424255850b1246121407087450ad61fe40de81b90956142421c856d0fb61ddc11b81670a7a050437780cf00ea06b40e2866b031303a4085414182c220f449e4075819e01d41c58411144101d603a814082cf15b43ed84c909e213942c086ab0d0610bc097874d075904d602680630fe21d143bb86b10f7204742d087ff026a1c0c148801c826b01342a787cd023a16843ff858b0b1a018c3f887450ada1f6c2b587f90eee097c00a86d7026a00e43778167075e0ea41c780e90b2a12340de81cb038e28243354167809a1d142b687db0ad61fe43bb825f0d621e2c3dc8313062e1e8c24d837105fe23744cd83230ea606740cc80b30c62132c2e98350826b01342a787cd023a16843ff858b0b1a018c3f887450ada1f6c2b587f90eee005436b829304fe1bbc098800d03d204d41d783a9071e03a421785950cd61aac24681cb035a23ea09ac04d0e8a15b43ed856b0ff20c4c18b87a309360dc417f824b0c620c8a070c0e10e05007612f819b09aa0d1c111824d02b6059c0b08615104e))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c00f873900ce163c3a3401f8266101c06982c10cce06f4309401d80021584396826d0032220400a86bf00621ccc01183bf08521a7428c849f003a007c39c82490b4607fc01088f90a2202fc33786e1081e271200fc0010ac2007439f872d04da153c3a3869511dd007600085610e5a006444080150d7e00c4399849f04da008c1df84290d3a129400f896d0cde15343a385530e7215cc47c86730cf620dc31a858307520f941c98313003a1172011c0190002158400a824711021afc34e8031007200f401187430b5e142412084ab0a660d640db8541006a1e141c5809509ca0b240ec889500c600a420140238002158400c8881002a1afc0188733007a1cfc24e80390e7a008c3a3808309a60dc44cb858112c6247c344868b0a06086c31988830bce25cc0ca819b0dee013402b8033091a26ac0e7403387721a740df847f00660ebc20180e901a6199a02bc1bd058a26ac246404d87721a7424381d9037a06fc02780330cce031c201403d807200042b088810032129401e87430b5e1424120853306b200d42708784807b00042b08019002a1afc011874700721a74252896d0066265c39e888100621ccc1b8849f0aa61ce41f784a500621ccc34e8583082e1a24056863311a603841ca82f9007a120c28189630992136418a86f6807b0c4c1d383270082041a01cc0010ac21cf400c8881002a1afc018873300461d1c34e87350e5e1a6c396869504da013439f803d0ae6127c3a18509029a06f42a98739102a0fbc29a80390d12105c370872b11a602b4364839500aa0be4032866701d2232a026c0010ac21cb413680230d2a1cf400c8881002a1afc01887330e8e12740f688ef0ae6207c39c87430cfa19cc37b83b90a1212ac4348837046e093449e85810a16065437084c900ea14f201ec0010ac219cc41b8553102a1ce201cc295000209b440a83ef0d061a3c4a2807d0b86189c06080b305ba0d8c16f40238002158400c8881002a1afc01887330e7a00e43a18371093e1a74011872d0b4a0b2401982cb058e1aec116872b00aa0bbc13e82b705721bdc370803d0e7e13540cd846f0cb6199433185c310d2195413a8253025604a4221403d80021584252855303b21ce40ca8942804700042b08019110200e43a180150d7e00c4399873d0046153439f40398d3a142425585a1010a08bc1ac803513b214ea011c001093a09b42b98673112e03dc33d86350cfa189c00a85610abe15741b8854f0e720bfc125819f004500c61e1831700b612c430e86a3066e0d543c2842f0751008e191832901ca271c01840218032168c000856105262204214859d0a1e144434e86e1067a19bc22f401f8a9a1a5200ec36f0645006648780018032094400a80190dae1acc000804d100e00740c086ba803b00640268807003e201404f80150dae1acc00080b1074200e43f8801d10fa0ee41df87a30f9a1f9c1f7805310261ffc46986f10d1209f42c382e706a500760588019009a201c04f80150dae1acc000801d0ffe1bc416486bb05ce015420184ab021a07640c780e901f9007600c80b1009a201c04f80150dae1acc00082470d7600743f38429139218fc0108463021e0cc41be850f0d5610944bf83ff090211f401180dc803b006400f88050002013440382c702620a2435986bb059200e43f884d3002a1b5c05880d90b021f343478053080621a43d180ad04a612c400e403981620e8400c804d100e007c402809f002a1b5c35986b10f161ee400082cb058e1aec0988081051200e43ff803d10fa0ee41df87a30f9a1f9c1f78371082e160c05f80b30d061a2434685c311a619541398275072a22ec21d82fb02860f7408c84c1040a082428f40398d661a9c01c403d8032000402688070d660b2c1168019003e000402688070d661aec058809f002a1b5c17785530f9a00f407480570fce10a431f802108c6043c198837d02661064212848106c1015e00c804d100e02c4000801f01c6201201ec019002a1b5c02688070162000400f8805013e0434010803d0fcd00e628484a1006a14ec1ac806e803f027c00a80190dae1acc0008057059200cc2a687f10e8a15b43ed80ff003e21f43d182ff05960b1c35d8039015a02fc04986ef01d20ae441481248073027c00c86b300020e643238869045a0bbc13e82b710ea094a00fc2470002006400a86d7013e015c35982c9006615343a2856d01fe0e443ed801f0fce1fc416586bb007203a4116840305de02b413e82b705721c0c37780dd033600a4129826f0c2e12c42ed89070f4500e600a801900721b5a07fc54f0f9903f6014866a812702b405f81070dde024c1e3409f8032094400a80190dae1acc00080570b6216bc2d287e70ffe201404f839101fa1fc402987a300b612c43a2856d0fb621f418b88a90c3a108c075802d045a076207ec0190002015c2d887e70b4a201404f83ef002a1b5c07e81770dde02fc14f841681fb006400080570b621f9c2d28805013e0fbc00a86d70d6602c407f803d074e03f408080eb01d21f842c184170d1202fc46986ef072a0be4252896d105a01fc0de80650cd500f61f7801500321b5c00087e1082e00f400c80150dae1acc00080550d7503fe02b8019000216c43f385a5100a027c05880e381c602b41f787e1082d038e00c80150dae1acc070c4a512da100a04fc0190002) (ReplayFast.packedGroup 6 0x1b7c34c8391006a12f41e0804b0e460b343648059009a1c741f7835d032a00b451781f2809b0f042d4838308520c34231404b878212f42dd403581b600dc14a870903e21b7c34c8725003e007413e80f30e2600d4391804b0e3a0ef4214836d075a0b3c03680ec806b003434c8725072212e411b85a700ae1b240e580dd035a195c08d804d04f610bc01a81f70a12150c0388099014a01ba06ec4b90b4e1a6436481cb00d208dc10186a109ca1c4401a85090422075202bc0570e49036e01b824700e60a6c14180dd026101b608d8129009a0b34036404b87de059401b81f1052a1b7c00f801d04fa03cc48a864f0cb2194409786270bba225c45b821b0096097407c81b90082036c0d1871e81b712d4445404b87de003406f80db0cae012c52e40db90620fbc34c88cb01b602b40d789030e3d036e3648687009713244f8402f809606b40174037806e243c01b81a1100e068401b854b044900de0f18036807f152c0a64037807e00dc440403f800200fa039c0730bd6230a01fc037007e02ee523871a80af1a64364817d070e0b3416785ad0972082441284c30b36081c02b409f8ad21c6a02bc25f0e2100fe2a587450a9600dc01dc56d0fb500de01b803f0076027c00087230e4e153438f84990ae619f433c86270bce0b7c16e815702ba059411186df0e3a103c02b84290b4611840ff859106de036a04fc03f006e0004039c5eb0e4900ee000803b006e011e2b087088077146401f80370076011c2f585450a8e169c1b380bb0d6e1fa43f98579078205943d28a3905fe1fec4c084950c4617cc16d80fb043601040ec819504a9011e01b81c6807714642d6803b0a8a0ef41b3403b885201cc0d385ad02a200ec220850d00fe037c46c8725008e2664377403f806e082c01b8271013e15f41c8842901c626442d483bd1292054401f859d043201fc21a847d0af5038e04f803704ee1c9204fc09f01c501c61d680710761038e01b8270813f00dc03981c71322144c18d40478d660c3410381b50c3500de2a5855104d6093c2a58551049610a404f85550a9615441d080e508f6011c01b85170ae619f43398627106e0b7c16e80e302b2058c09580f58ac21d0a01bc6b10f721e2c3f884eb0ffe1e8c17f849b043e188c31882df0802059c0ac8037026a0c9434480f50245087e44b8a4881cb027c2aa80e5092e15cc33e86730c4e20dc16f82dd01c605640b1875102571334095821f11de2242072c54b04a1027e2a8854b04d6093c2a585510496152c03980e5013d09ae41f824a849f106c3f3409f8882143412783bb04d60da4186809e849f143421485ad07420c6c1d8803b02a201fc127809e852702dc42c40e582ba03920d3c3b1034e0eb2072c0e505bd0a260cd890a815310bc054427f82920b4213bc7b90f161ac43ff88b913ae0b7c16e83eb07ee05644e6895c84d716b41c0842904d509c641f80010e39082e2b0820a84cb099444082f084df000436f426580021c6a005c11b0252002a12fc3ff0c35093e186861b07fe081c28383b484972014124c5610e8d089e2b08804844b000439441cb86fe08f40e5420b80021c22104c22f1081081e186840d0c350816284804481bb0a6406e41f58a9619aa0f1c27104ca078c3a2413581c6133c43c83f709b6162206ec54b01b904ae1fb863a8017002c0648437025604d20f8c29b03e107b625d81ec83e71c8418b871a83e30a4c39341ed80b622aa0f4c0010e3102a61d880a907c5079626f84d1067504ee3e680010aae1c92036c06d0275050603481410d41078e16a82fc83a70a6437b41cb89e2150a019c0c70065071e0008724836f00040db41c580021af20ddc5570f9906de2b38a410e8906d61ff86aa834f0eec18d41a18002159c0d087088347134c52441a18ab6159c0b5419f8002067650586d680cf0a64033419989620662033c29b00cd009614e802480470aac0114135855604d20a2c54b028906661e1861c82530aac094403d854e00f2026c2ab0099065e14d893c83170ac448b417783020a8a010c0cd0041007616a801c82df0abc52c416782c60894171414d8aaa1fc206ec6ef05521c0c06e8a5880cf0b54141801d00ce03ac371414583560a9c4b0801904b5050e024809c828309e409b413b861a04ea09ac11b025204e2095c069068904a61ff840d00990496064892881cb20e407240f7893603da091c8d3073104761b789568233152c36b41018e66099c3d140ff80aa043a010c0c3004103f62a587f881ef0bfc269897908e903ae0d580b081cb0a6c43040e387d6160a070c6e70ddd037638186ef001a1b9a06cc2ff12a903060ed81f081670c0c1cd40a79346029a058c0cd13c9029e31482dc804b0094429409f91d21bba049c54b003d020e2a8870c80fb15443924077835a068c3334075834a280a037c137027201b40fa868108290196032827a80cf1c1414186f880cb053c091406381d60eaa02bc2bd057e1bd2026c11b127e004201ec1a9116900b6211802d066900e605f824e8067034c335403182d20e5a011c00b0236263c03f40218196195a00fc8b10e4e0a6437a401d9342029c3934019818a03443354015834a06c433540018002081c0008561002a091c00c802311021afc34e8429077e00c44e480730e86007416a85b1030a18fc2318357071a01dc11f840305de)) (q (ReplayFast.packedGroup 6 0x14ea131c26304c21af2131c24704c2098c36b402f931a00ba1d6c1a70a810e9e16c8290874716bc164817306750e7e0b3815c805f1c0c2a5802e873702b4493439986420ea205ec4bb01790e5e015810e86e70bd4194833a817b016c18b837280c3173405e806086c3045c0898360872725d440a438f809e17ea1c6c87d10921e8a1c5c05b062e04321c3c5690fb500ce01987cc850b0a143494385830605c403f427f8b3a08b410c827e861b060c186818c86b70c3419640c3844208741ad4023818608b416682cf02ea008a1c1c33b06620c2c1ed4381862e25a20c5c70903161b8211cc27d05de08ac1638239147e04c2047c2bf0af5010e26e80428113023c04483328087066c021423b85b208ea1bfc4bb06160ce21bec1bf11650dee24e892086eb152c1ba436785e6095e14983a883d30ddc0f441fd84ae07620a4c20303fa022c0a4836686830d041a684f686f30a6c486421f843e14fa0b9c173030e01fa1bbc7390a9615843e6437386160cda1b6c30f03190dae187853e86d3157413c4367842601fa148c4bb05210d96117854086a310741a84349921e220417982df11b10b9e17383250f0907961a481e4814f0d240534363869225721b0c34910f10d761a485d486b70d242e84061869201821abc2ed06590d5627e877686930d243dc85610e690d26000834886a70c3c11543518386175a1a5c33101320cba1a4c54b0e290a46185854282bb06f40ae428989aa0a22077c3c301dd0136148804c80cf15f40334347887210521a2c43907b10cfe21c838a867b10e4219418d88c6063219dc46103190cc622f818c865f116c0c6432d88ca06320c1c1830319061e0c3818c82db05b40c6417182e206320b9c17303190cae1ff818c86530ff40c6432788ae0632192c3fb03190c8e228818c830b06140c643218766063218ec3bf03190c6e1dd818c862f0f4c0c6431588aa0632189c44d03190c4622c818c861f0e1c0c6430d87060632185c38103190c1e224818c860b111c0c642fb885a063217ac42703190bce214818c85db0dec0c642e7880a0632172c40d03190b8e205818c85bf16b40c642dd881206320bcc179031905f60be818c85b711140c642d98b82063216ac44f03190b4e1e4818c8587101c0c642bf87aa063215ec5b903190ab62d1818c854716fc0c642958b620632149c3bd031905fe0bf818c846b16a40c6415d8386057209ec13d0b4e071c511857a810f110c21e808706c908a611a822900fd093e25d89dc830306f40f940ff830203fa0c6c0010e3a152c12740a3831a028a143c3f912a60a4a077c1c301dd09e60ac859c84ef146440c827182b2069c2ce853b06f20554116820d05a1094e143825284d706fc03f4065801e079c0068064827707bc27c40e582760392018c13b0061097e09d840284bb04ec37e41d38276074a12ac13b0d3d08be09d822e84a304ec451424d82760d2a04bc13b012d08b609d86c8845704ec35d421f827608aa107c13b041d084609d86a6829704ec0a5420982760b0a0d6c13b035901fe09d807e840f04ec11641ff8002154432b41f78016192c00085570cad03f641780fc80b3016407e41f3883e03f20a2c14501f907c62fe80fc808b11ec022409b813603f20eac47b0c7906660cc80fc83a728e407e41cb924603f2042c08501f9071e3af80fc8383070407e41bf837e03f20dec1bd01f9070e18b80fc8373144407e41b58a1e03f20d7c47d01f906b623d833e834f12ac07e41a3895e03f20b3c4b101f9059625480fc82c711ec0e1415d891203f20acc50901f9050e23d831c828311ec18d413d894e03f209dc13b12f6152c359413b80021a62072c2a501ca08fc1614135897a15ea01cc5d9007104be014810681fb03f40008720825708f40a1412987d215fa092c3f91375048e089827481fb0d2407e410b91a6204a07cc86504e903ce05c877681df03a41d740ed87ea0372072c2ef03020b0a071c4b7115d037e0c082ee819320d406440b98a9602e206ec4d90542162206dc3850a8103662ab86bc81af137406c40c983360a1412640b980021c32038c341069a13fa037c837032d01b64a3810a80b306fc05c40578ac21ce2026c19b1499012e26e819b12b500de01b800b0002278a01bc13b001700dc0d0800b044900de00580370342012c3b182830099012e00581a1006e012c379829b0099012e0d0800b009601362a8880880970684005803704fa0a64383800d14b2035c06486208017078c00540358aa2082a017c0010de900b600087228017015c2a8800b005e0924016402f805a00dc14d88e88017002c0168249005a00dc14188668017015c025802d0016092416782cd035600340168555006e09f41c880f300b21cf434e83ef00fe08d403486870d421324262827900da01344c9835f07be13dc01780ab01be03bc4f881650be6194433980f9088615cc2ae848f06421d044ca8732805f0e440768667005e0bd42af80350e7501b609381248017012c0d5803704fa00b400582cd059e25ec03f830d046a050202cc5610059002e01b827d00160034093802d0ac224a2025c037005a15840254057841600b2026c13d011604e2025c1d30e8d00d61d6832b076100b6000802d0afa01ca016c02d000201ca016c03701b60a5405d83a1006e0a5406d87250a8e1c7c00f801d03e2) (ReplayFast.packedGroup 6 0x1140dec5510297000400140b5816e02d438c40a9837a064a04fc385063a097a042c18505dd01e613989b103ba0d82022c90f003a027c04284ed008a0bcc17a80790abe26f2022c0a9008a0d4c1d140a9810a13b404f83290026002400881fe810b074c0228085030a027c15e837301520b8c00e86ab0ac21e12054c2bd008a0e8c17d82110b3614fa042c0450a9e0af40e980a902e602141d1814b05f608441d3408583a60af402280a902e60dcc04f801d05c61aac2ae808483a70d4c022414b803a0e8c19682f307b502a61188452808b007402280a905c60bb40ea814b05e60812054c20d013e074c17980790ad202a413b41d383aa0af413c809f041a0024009801105ee01141d481d283ab011415e81d4841b011415e820c815302a402282bd003a08344de40a98aba02a205ec0130012004402082f70179083617a832903ab0cc41a5827e815313b404f82bd04f20bd4009800900220bdc07e4045813e007405482f5008a13b4009800900220bdc0ea80fc808b09dc00e80a905e60112054c2bd003a09e4054831d008907562ae86aa81530af413c81d5057a09e4106830b02820c4c176809f008202a410682bd06260c4400e854f07050836106801d0eee0af41b440838002020a106c20d057a09e404f8239001602ec18e81830676074e2b481d2841b083411cc54f03d1083604f801d041a002c05d831d04720ca417181d30abe1aaa11cc2bd0471083615e809f041a08e613f833a841b0ca41718700813f0af404f41d386520b8c03c414b857a13b4171853f06ae08340a5400380061c9208bc70d14761de2089c61f0d1209cc13a858703ba045c08981d2846f066439d40d787de035a0bcc17904dd029602a80a5060108ce0fc827105dd033e067826e82bf057c137422d878603420fbc2dd04dd030630580c082ff05fc13741e58976036a077c299142903460b3805b073e03bc12840a181a202820ebc2190709074e1ae81e4824b0a8409240218042075a020c013008100ae1ce802b0bc10236396873900161afa020c0110012010201ec03d011a074a020c1f70cd900be020802e84530e3c017421f843e00ba0a4c149005d0196032802e83df08a4017409b813600ba038c1ef00e108ae52c802e81d703ac01741ed83da00ba03bc077005d02c6058802e803f07bc00f416f82de00ba090c1ef0241084e162802e840722ac0174201911200ba034c069005d07ee0f784fe83cf079c01741f9846600ba0f5c1ef03d5074e100802e838f080c01741c583de0b020d7c4e5005d06b6153802e835306a401741ab846e00ba0d1c1ab005d057e15a802e82bb0aac0174145857600ba09ec2af005d00f601e802e81eb03d43ff402d8e8600b42b087fe826b0514017402d8a9600b2095c1fb005d047607781c300b6059c1cf830904a1029608680a5021d03ee11d802e81c70ddc38c40c981920a2205dc5510389027e2718507098e236410982fb00fe08bc1b5409d82ca072a049c37109a61082023c003008e1c92035c0030e4a099c384405187be0632020c95f0cd500de19482e30d55008e366800b0f8500860c78162803b152c0008002801b0a8451940038082000c35e801d0a8e003200ec0030d7a008415f85450039008638983d70041007652180230e461c9c029874e8007000c00e85ab006e068c2bd40378ad61c22001c70900060a4c4114003800600dc389400380060072024c4d312dd00762b7801c8047169c4e880230e1a1c2401b87130ada03ec38d4037878202ea011c5a7006e008c0248319038d012601b809e80470f2c0718022806f0edc1e280238e32002c35e401d806e1c32006c71f00421c24006870d00060a8c2bd856b0345003600680210ade06dc3948051104615bc0db872900420c7c17983670b3a05040d7857a801b00842b781b70e5201444f1807300a61c8c00e800d083a15ac13c401d8ade01cc4f183ef05fe151400e8392801b15142b7807313c606dc394809306de014c39183ef009219743288871087a1b7c0ab800d005e13740fc813c801b00340118657045a01ac09540498536007c11686df047a01a40ba800d00460274024865681270fbc17f89be80a3278c2b7807300a208d4029872280a315bc2d381b70e51008638984bd004100c619b8423066a02641cb40218ade01cc2a3871f02be1c340db8729026a169c39184d313c608d41f7800b0d7a1c4c02d80310b120144344868d11a619540498021072a110c17c811c8127016c007815d073601b2010c15702c2043c01086de806315bc039815f0e1a06dc39489b9059a00c2028c49100b6134c2c4868911062844236819505f207644ab821b06de2472018c15f0e1a278c00586bd0ade01cc2a281b70e521c4c049829b0dbe00c4011800d0042195c028810e82bf1c2409a85ab0ace1ca209ac1350e2503ee14980038ade01cc4f185470e3e014c39185bd063e15244e884b9008203ec1a2800303a503ee2b7807313c6151c38f80530e4616f418f89d1097201040d681d2808327dc39440038a8e1c7c4f186bd05260f041f78713092a014c391822b048a000c11c86df02be02dc34886470c86177441980fb0a0a010442f42398592151c38f89e30b5615bc093825504ba08e44dd86dc84df23a4377854b04dd09c615b802e844b0dd41124085810a05640d38271040e))) (q (q (ReplayFast.packedGroup 6 0x1fa031c31d03ce018a02ec0050275010649984d301e9001e00e8226800b00142ad800700820012025c0010096038a027c7a50fe61f3c24e804b85fe21ca01cc03d03dd00ae01e8398800f00142ae803f02a9001600e8005036e0d7c35584c303a602bc0aa4005836e011400e8805064a1f3411483df03a6001426483e503de001c001829f0071001e1af84c3008a00ac00340418aba0562003c5290986148c1af8045009e012c10b800700820c941bb808d0ac2014600e819f00161dda027c5290986148c1af8045009e085c025c04b03a1013e1c2801d01fa149c292852306be0114101805d01aa0142002c35f008a007400285230a4a130c294852704aa012c0e881d9042e013c2aa81fb000e0974100838500da0146066810500a2261a036c0050a4614a4022835f0986095402581d1042e00742aa81fb000e0974027805d813e2202027c0050a4614a4022835f0986095402581d1042e00ac00e800f04ba001e0b980fa800b090c2ae801d000e01141af800509920f9440286ab00060c9411487cd017e210c44640078486013c022835f000a001c0d5802b8aaa07ea003c02b0486001c022835f000a012c12781410a820744182830f0626085403f815107561cda025c1b303f6068a015c007000a090c1af8045096607ec2ae800e800f0014121835f008a007412e82d90482001c0b983150a82085408140078056090416c804501f607ec25981b30eae017410a800702c500161af8045003a0d34002826304ba0b6412081ff005f05fc0f982ee800b0d7c1a6804504aa00140ff8178800b090c002852d0a5e007403d818d069206dc01e8386805307040df807e800b138401481af069a090c1af83e5008a007400282d9048200bc0c2854104fa0c3c1898209018e049c099810902a201fc0df855b100a1e8c3f88003142a1984025400584860014027c563007d0016002830500d900161228005098a01142a0822f009e01ee16d806d834207ba027c18d02a6079c084810d036e03140e481cd03260932014c01d097600ac12e8251005100ae25d830b05b221ea014c31700b60e04015837e800b095c25d82570a5e14b4002834d04860d7c022801d028200a412e804f00da01ec169831d130e032c083815101e101ee12e8005031a11ac08b815301e206dc01e406d84ba013c002830702f20c8c4c380d314ae01b2014c24304ae14c4296834d06be011400e802902fe06144c3855704c500a600382ef00f6058c11e804f0052073c0a8812e847b0d341af8045003a08f203dc34d06be011400e807b042a08f4014c005009e073c014810f020e0c740784257800e090c12b824113e608540b14257869a0d7c022801d04ba013c12b832306260b541698541130e08bc0658151020d097608f86c30d7e099c36b4257834200fc12280a104ab0004023424582e20912128c171064e091618a8364822f013c050810f01a6045a121c243034200fa121c1a102a908f613180c783fe07ca062c0c5018e045a0aac1a703de0c140aa836484030c9417382670e0101762a081d9061e01720ffc557130d01060208700822f028c08b410389761d5c0fd816f020608020b2c1ff1009036e0b280da817302e41aa41438786050a11dc557000508d601e8256845703340a2822a82db0cc41a5816d00fd071628181ee82fb05f4114833a824f049c0e24137826e09ba09cc13904dd05160a2826e82db05b4137417d82fa09ba118c2e504dd08a6195826e82d305a4137406980d209ba065c0cb04dd04ce099826e82f705ec137417582ea09ba112c2b904dd07ce158826e819b0334137411b823609ba0f7c59d0449079e17d822483cb0a5411241e3846a08920dac1b50449076e167822483830b2c11241bf859208920dcc1b9044906b616382248353143411241818a0e08920acc159044905762cb8224829f16bc112414d8b56089203cc28b00f1044e146811282470a04091404989360122021c29d008500660d180188293090c0f2414784820e9a09ac317061904ae0d3837c812f025c0a4411f83c6047a007c54b001d047e39682fd04d21dda08ec01d0f4503de00e86b081d70bd411240e7803a1e2a068c2ad044902c600e880481530b3411240a384da01aa032c15d04dd0166154826e807f0b7c112403d85e60892018c3cd023900be12082d90109009e000871e803304f40fc812a802f1f6c1cf81c302ce006402d887d0332051c01880d104d6009a007c551100a1d142b5800f0032005c13e822a802f003c00c816f0afa003c00c80fd0ffe06dc3bb82250aae155401f87cd09d603ac0d1813504de04c41fc801701f219ac08880ab01d2039c02c81ef00fe16cc02a87a302ce076200bc01701fa003c00c87ff0d621e2c12388e30d061a3c2e1862704ea09cc08a802f0f46053405180f6805f013c0b38229043607bc170814702c20c5a007c1a9016209bc2a8880501fa003c098828f0aae15543e684eb07f2161c34185c304e6076c054400f83521544003800f035a15540f3802f0382019413d811f068200f403f40fd81fa06dc11287450ad6060207ec1ed036e089400c8745035615ac0f980fd034e06fc18c820304520154335807f01d2053c055413f827e09ba106c3d705e10816141881483ff0a340984191840207e40c8812a83ab23bc39341d3803a14640db89e8808b) (ReplayFast.packedGroup 6 0x1fc1a18175068e00fa001c299000620340268827004a189434483f307d2133c0534009829605ac0a58557029603cc0f4800b0232009c0f4814b01e6001c1118005019a002402c81310a9620141f780530c8a1e8c0ab805b021e15b41c64009800e03cc0a580cd0012009c0f4822309aa001412d81950362069401781310a9620141f780f90c8a2084088815700be04da017c25b032a091c03981f5136a046c34780c104f50026123829900e5001e0048007005e002c11c402f800e00d403b40098106001e05c8007001607a40008557008d001e00382490162001e05c8005004e001c004807700021584033402b87ea223a004c077005a00740f4820b00121324018802f093a00aa018c03104ba07b4080403184ce0fbc40988d30d7e1a240cb822a805f068c01681ab0ae619cc41b8205005e08ac0a286c1038e01a407d402f8ae601bc339400980ee002424e820b005a00ae4b881ed02a1002603b81e907de007400482670aba157c439873b05f20bfc12e8199020100260088076800f02e4002802700ee15bc003825d000e002400080d8801312640f483ef01d5001e000800700d608ac00480138aae07a2004c26709a6157c39d856f00a610842ae810106de070c02d816707860cda003c49909a60044003855d0abe158439d80310e65001e24c856f09a614642b980930ce619e411580cf106e179c3878697008204a4024870b000e056c16b8008802307a41f783888013276c1b1400780ca19041f2807b00d90016002801105d2001c2a78005000e004c01380110566082c00882b3044a02d4152887704e2011401681e50006151413282610f9a00f401c80c900121e8c18d833080270014013800700260044159820a8027079405d80e50022089443b81850466151403e80130f9a0b4c1618331007a0294014401383361514022802d017e094c142861510660a243d1804b07160e040f3803d135d00460f280c50051002601b8003050a06d2003c009000e1d1a004c02b000a002406f802c8013002400982a1004e137401980050052061c0d6802b03ca126406281271102004418e831b06420ddc00681250d8d004e002802b01be00cc0028029030e00ac2b781e5004e00b424c84d31102031413e813d00220c74131800103a900461a5818d07ca0dbc2c4868b0bce01e2004c033000a00a40c381c1040e06fc0d6802b03ca009c02a802f005a01d418780cb067605f40c083e5046201740fb80090cfe1b140098011028e0a344dd834e805f081c2b7849911020314017827d0102098c02181d481030c7404f813302d9015600281e500aa00a203cc1c50a3501560af80c4806700ac01e88808057009c00281ad038200a4103802b010204c400e86b10f160794062827d0066052c09e81bb09ba02dc1fc81130b0e234c34185c304e60784059807880670794017814a8057007436b83e7004e0014047801d0052079409a87a30382081c042827d00aa06b40df831d013e054c1a580ad09d60f9409985870d12234c48180330f9a063c06a802b024e10ac109408f811e00f400e87da811f00741784077801e052a03ac48f0926031a007c54b001e1b5a00dc62706f1001600d8001000a019e2ab87088037158400280010475001600280350036001405c81e9001602ec2a28045005a0344013874500ce0c7401c80bd006e06d4405807c80cf00142a283e68097151406881ef020605c4084401b800a02e40f480350016045c05d4005817207a400280010036002c4b8401b80160672002c00503d2006c12480270172008c025820b063a00f44c181510ac201d42ae810c80470a6426e849d11d9006e0f4800500960e8400d80b9004e1d1440280010006008c3d1856b002d008e18e803d063e019c016810502a600e407a81a902b2008c1684067807a0c744c1801b0446005414c831d00ee0fe406e868f0d12189c46982e11206055c056806680ef005418e8179019a019e050809f136e19aa025c8810095018e0ac83ac80970004001854b07cd00fe02c825b0272046c00a4005817200140f4800b12e204ec0f44005804e02e408b80050491008e0a08062800b008c08b803d063a260c0f48005007e00b4269808f05360fe42c486891106158403b837b025d001618e803d03d204fc01681ab01c600141fc8151093a157402584c90135001601e831d005a054c07a806702f208ac0028331014612741f280fc82a7060c1b640e38616038c1484005805a00140a8c5610e6504fe0f4849909a604fc04783f9009504fe01e831d1306158403b812f8e661574086820a811f08ac105401b83c6023c00d8234804707a409780230abe04ee005819e825f220408b400582f20c5c0024117801e052a07ac0f50071043602d831702ce08b40e181cb03b20284031820e821305441c5410789a60a1a04dc159013504160f189e882070c5c0dc81b5070a01fc01b835a81fb19d42b940eb89a60e2205ec0d1007a00e40eb8330800b00fc185818d065a079c0758231000a02f40c0821e81f702a4078406d83b602a4036813e81eb0864078c1db00fd036e0a780db0051037e2ae80de81c7001419740df8482069c063c1e5018d01ee0ba8169015201fa013c07b004d034e10880de81970cec002853e80f701ec39f40c782b215041878028818b061c4d2407b8a9615843f8406d80d2)) (q (ReplayFast.packedGroup 5 0xc2a08029012a07f400b401180020954003800b848e15840c54007802a0954002801b005a001c008854b0015004600d802d04aa00542a58745100a06ec002802704aa004c1c8805300221e8a003c01b04aa000400a8013000a009c0168007029a1d142ab87cd100a0fbc02987a302ce001c0a6880503e613540d6802905d60574098816503e203e4070895502220be409b80890ada070c3ed401b84aa0004009814f02b2069c12085410052026404a82ef04b2076200bc013000200140a781a702b20904031835901b614ec19f8071038205dc07f81ef074a0cf2009c55d0049002e36b880501da1a2446987810375001e003823f0051001e0f982ef02f600a2001c1c101a600a2000c0b90006009c12a80070aa2005c12a8013000200141f88391004e001c12a800300161544027802302a1002e0018255003e002c00182550002001c00280270026157424c84d507e215842af887305f208da005c00b0005005e26e8248801700b42ae81590015000e12a8001000e0014013801500060074402811d00261374015868907ea042a001c015000200140038027000600740cf8805023e1374015801b0d1d000e00380030446001401384d5002a0954000829702c2152c40288d70055000e12a8013000a009c0038015003a201426e800100561a2446983f50e8a09541c88021000600462b68016800700b425d805b000614dc4708010800700b425d805b000500860038001000a058407380f7003a0054402802707ea137401586830b861a3c2ff80210262016c016802502b204ac0a480f0804b00740574021852e191413982750246087411081df022a018406140158aa20952008c33902860cca001c8cf004100060008551041606f4000c0010492000a000c027000e000c000802d0022095400980230ac215743998159013a157c39d400b813a2202000c0270006001c002800b002212640008015003f155c2b0808c802b007c09686bc802313f4001400b800a000c0038027017200040238557049207a424c84d50532004401183ef0abe099c513873b0aba002617c81990e65000e0038005004e03cc00e80e701ee20143a28003001201440094009804e001400380f30012007407380f7100a1d14001855701e6007407380f7100a1d1400180cd053200b40f483ef01de1a0c344868d0b86234c32a800b00b204c413981dd03c2035c08e805b09760094322821b03b2005401787db071a0622017c3950606021a012c157021e08341c6400b803a201407380f70e8a000c066829909ba096c00a800b026203e408880ab01d200ea005c0cd04b600540d28121023609ec0ed80a903d6) (q (ReplayFast.packedGroup 3 0x36000800304aa152c004857d000a155c0b7800d0f9a053c27580ad0b89001e00480050006095400780270002004c0168971002e014c2ae856103f2068c00387328027053c006401187ea03aa006c1a303f204f417781ad0052025c0458091003213140c8400984aa152c2a8824a800f059c4ee4003804e005400d802d09aa001c0088013000a000c12482a101da1a3432a8009001a158435f89f90e6500362af85610d7e1cec39c835110a900260068970800700440098255004e001c00a8005000600b445e84d504920a841fa8009002f155c02b400980a6289c2b080091101000e12a80010026053c0ac81a70482) (ReplayFast.packedGroup 1 0x2550aaa00042ad801d0e8a159c000c0070002000c12a8009000a009c006800b002622f42ab8013005a041c00882690e71002e00082550016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2339955 : (runProg 6 (evenMask 217) (s2339955,get4 s2339955 0) p2339955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h44 h58 h59 h64 h84 h91 h92 h95 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2339955 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4163,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1127,Z2362,Z3488⟩,⟨Z334,Z1503,Z2639,Z3868⟩,⟨Z581,Z1728,Z2805,Z4013⟩,⟨Z801,Z2054,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4084⟩⟩,⟨⟨(R u1 Z45 1),Z1196,Z2389,Z3613⟩,⟨(R u1 Z389 1),Z1520,Z2674,Z3910⟩,⟨Z644,Z1837,(R Z2885 u64 64),Z4029⟩,⟨(R Z887 u20 20),Z2170,Z3292,Z4110⟩⟩,⟨⟨Z141,(R u84 Z1226 84),(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨Z460,Z1551,(R u37 Z2710 37),Z3944⟩,⟨(R u7 Z707 7),(R u101 Z1891 101),Z2910,(R Z4045 u91 91)⟩,⟨Z956,Z2257,Z3310,Z4131⟩⟩,⟨⟨Z264,Z1397,Z2485,Z3780⟩,⟨Z496,(R (R Z1630 u31 31) u64 64),Z2780,(R Z3963 u91 91)⟩,⟨Z774,Z1958,(R u59 (R u57 Z3003 57) 59),Z4063⟩,⟨Z1032,(R u101 Z2311 101),Z3372,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4167,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1145 7),Z2368,Z3531⟩,⟨(R u71 Z361 71),Z1507,(R (R Z2644 u113 113) u123 123),Z3876⟩,⟨(R Z595 u92 92),Z1753,Z2837,(R Z4017 u91 91)⟩,⟨Z811,Z2058,(R (R Z3184 u58 58) u64 64),Z4091⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1209 84),Z2414,Z3620⟩,⟨(R u65 Z424 65),Z1532,Z2679,Z3921⟩,⟨Z653,(R Z1844 u44 44),Z2889,Z4033⟩,⟨Z895,(R (R Z2217 u105 105) u123 123),Z3296,Z4114⟩⟩,⟨⟨Z178,Z1302,Z2465,Z3753⟩,⟨Z472,(R u95 Z1588 95),Z2753,Z3950⟩,⟨(R u95 (R u71 Z739 71) 95),(R u101 Z1898 101),(R u122 (R u121 Z2975 121) 122),(R Z4049 u91 91)⟩,⟨(R u84 Z1002 84),Z2262,Z3317,Z4135⟩⟩,⟨⟨Z287,Z1404,Z2554,Z3827⟩,⟨Z523,(R u95 Z1635 95),Z2788,Z3970⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),(R u59 (R u57 Z3013 57) 59),Z4069⟩,⟨Z1058,Z2332,Z3386,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1167 71),Z2373,Z3564⟩,⟨(R u71 Z365 71),Z1511,Z2648,Z3881⟩,⟨Z599,Z1763,Z2850,Z4021⟩,⟨(R u65 Z849 65),Z2117,(R Z3208 u125 125),Z4100⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1217,Z2427,Z3653⟩,⟨Z446,Z1538,(R u84 Z2683 84),Z3933⟩,⟨Z687,Z1865,Z2898,(R Z4037 u91 91)⟩,⟨(R u84 Z904 84),(R (R Z2222 u105 105) u123 123),Z3300,Z4120⟩⟩,⟨⟨Z182,(R (R Z1312 u25 25) u58 58),Z2474,Z3759⟩,⟨Z480,(R u95 (R Z1600 u91 91) 95),Z2762,Z3954⟩,⟨(R u95 (R u71 Z748 71) 95),(R u37 Z1912 37),(R u122 (R u121 Z2979 121) 122),Z4055⟩,⟨(R (R u84 Z1018 84) u92 92),Z2266,Z3325,Z4139⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1413,(R (R Z2565 u49 49) u58 58),Z3858⟩,⟨(R Z545 u91 91),(R u37 (R u1 Z1666 1) 37),Z2795,Z3978⟩,⟨Z791,Z2028,(R u59 Z3061 59),Z4073⟩,⟨Z1098,Z2342,Z3427,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u95 (R u71 Z1175 71) 95),Z2380,Z3570⟩,⟨(R u71 Z369 71),Z1515,Z2658,Z3904⟩,⟨(R Z621 u5 5),Z1813,Z2859,Z4025⟩,⟨Z873,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u95 Z3247 95),Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1222,Z2435,Z3663⟩,⟨Z454,Z1542,(R u84 Z2691 84),Z3938⟩,⟨Z701,Z1870,Z2906,(R Z4041 u91 91)⟩,⟨Z917,Z2253,Z3304,Z4126⟩⟩,⟨⟨(R u84 Z186 84),(R u122 Z1332 122),Z2479,Z3764⟩,⟨Z484,Z1623,Z2768,Z3958⟩,⟨Z764,(R u101 Z1934 101),(R u122 Z2998 122),Z4059⟩,⟨(R (R u84 Z1022 84) u92 92),Z2271,Z3333,Z4143⟩⟩,⟨⟨(R u71 Z322 71),(R u95 Z1487 95),(R Z2590 u113 113),Z3862⟩,⟨(R Z571 u44 44),Z1712,Z2801,Z4001⟩,⟨Z797,Z2050,(R u122 Z3092 122),Z4077⟩,⟨Z1120,Z2348,Z3439,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4164,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2365,Z3495⟩,⟨(R u7 Z339 7),Z1504,(R (R Z2641 u113 113) u123 123),Z3873⟩,⟨Z583,Z1729,Z2806,Z4014⟩,⟨Z802,Z2055,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z63 65),Z1197,Z2408,Z3615⟩,⟨(R u1 Z392 1),Z1528,Z2675,Z3916⟩,⟨(R Z647 u69 69),(R Z1839 u44 44),Z2886,Z4030⟩,⟨(R u84 Z891 84),Z2201,Z3293,Z4111⟩⟩,⟨⟨Z156,(R u84 Z1227 84),(R (R Z2461 u44 44) u64 64),Z3712⟩,⟨Z467,(R u95 Z1581 95),(R u101 Z2729 101),Z3945⟩,⟨(R u7 Z714 7),(R u101 Z1892 101),Z2911,(R Z4046 u91 91)⟩,⟨(R Z969 u91 91),Z2258,Z3311,Z4132⟩⟩,⟨⟨(R Z269 u5 5),Z1398,Z2486,Z3782⟩,⟨Z503,(R (R Z1631 u31 31) u64 64),Z2781,Z3964⟩,⟨Z775,(R u37 (R u7 Z1971 7) 37),(R u59 (R u57 Z3010 57) 59),Z4064⟩,⟨Z1051,(R (R Z2325 u105 105) u125 125),Z3382,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1161 71),Z2369,Z3534⟩,⟨(R u71 Z362 71),Z1508,(R Z2645 u123 123),Z3877⟩,⟨(R Z596 u92 92),Z1756,Z2839,Z4018⟩,⟨(R u1 Z814 1),Z2059,(R u122 Z3195 122),Z4097⟩⟩,⟨⟨(R u65 Z70 65),Z1212,Z2415,Z3644⟩,⟨(R (R Z436 u89 89) u105 105),Z1534,(R u84 Z2680 84),Z3922⟩,⟨Z659,Z1846,Z2893,(R Z4034 u91 91)⟩,⟨(R u84 Z901 84),(R Z2218 u105 105),Z3297,Z4115⟩⟩,⟨⟨(R u84 Z179 84),Z1305,Z2469,Z3756⟩,⟨Z477,(R u95 Z1589 95),Z2754,Z3951⟩,⟨(R u71 Z740 71),(R u101 Z1899 101),(R u122 (R u121 Z2976 121) 122),Z4050⟩,⟨(R u84 Z1003 84),Z2263,Z3319,Z4136⟩⟩,⟨⟨Z290,Z1406,Z2557,Z3829⟩,⟨Z526,(R u95 Z1642 95),Z2792,Z3971⟩,⟨Z787,(R u101 (R u71 Z1999 71) 101),(R u59 (R u57 Z3014 57) 59),Z4070⟩,⟨(R Z1072 u69 69),Z2335,Z3390,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u95 (R u71 Z1169 71) 95),Z2375,Z3566⟩,⟨(R u71 Z366 71),Z1512,Z2649,Z3896⟩,⟨Z602,Z1765,Z2855,Z4022⟩,⟨(R (R Z859 u89 89) u113 113),Z2135,Z3211,Z4102⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1219 84),Z2430,Z3654⟩,⟨Z450,Z1539,(R u84 Z2686 84),Z3934⟩,⟨Z697,Z1867,Z2899,(R Z4038 u91 91)⟩,⟨(R u84 Z905 84),Z2250,Z3301,Z4121⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1313 u25 25) u58 58),Z2475,Z3760⟩,⟨Z481,(R u95 (R Z1605 u91 91) 95),Z2764,Z3955⟩,⟨(R u71 Z749 71),(R u37 Z1913 37),(R u122 (R u121 Z2980 121) 122),Z4056⟩,⟨(R u84 Z1019 84),Z2267,Z3327,Z4140⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1469 u25 25) u31 31) u61 61),(R (R Z2566 u49 49) u58 58),Z3859⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),Z2798,Z3979⟩,⟨Z794,Z2029,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4074⟩,⟨Z1102,Z2343,Z3433,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,Z2381,Z3572⟩,⟨(R u71 Z370 71),Z1516,Z2659,(R Z3905 u91 91)⟩,⟨Z631,Z1814,(R Z2880 u64 64),Z4026⟩,⟨Z882,(R (R Z2143 u44 44) u58 58),(R u95 Z3257 95),Z4107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1223,(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z456,Z1543,(R u84 Z2692 84),Z3939⟩,⟨Z702,(R u37 (R Z1888 u5 5) 37),Z2907,(R Z4042 u91 91)⟩,⟨(R Z940 u20 20),Z2254,Z3307,Z4127⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1335 u89 89) u92 92),Z2482,Z3775⟩,⟨Z490,(R Z1627 u31 31),Z2770,Z3959⟩,⟨Z768,(R u101 Z1936 101),(R u59 (R u57 Z3000 57) 59),Z4060⟩,⟨Z1023,Z2273,Z3337,Z4144⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1498 u89 89) u125 125),Z2594,Z3863⟩,⟨(R Z572 u44 44),Z1723,Z2802,Z4002⟩,⟨Z798,Z2051,(R (R Z3103 u92 92) u123 123),Z4078⟩,⟨Z1123,Z2356,Z3446,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4165,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1132 7),Z2366,Z3501⟩,⟨(R u7 Z341 7),Z1505,(R (R Z2642 u113 113) u123 123),Z3874⟩,⟨Z587,Z1749,Z2833,Z4015⟩,⟨Z803,Z2056,(R (R Z3182 u61 61) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z64 65),Z1202,Z2409,Z3616⟩,⟨(R u65 Z415 65),Z1530,(R u84 Z2677 84),Z3918⟩,⟨(R Z651 u69 69),(R Z1842 u44 44),Z2887,Z4031⟩,⟨(R u84 Z892 84),Z2203,Z3294,Z4112⟩⟩,⟨⟨Z159,Z1228,Z2462,Z3713⟩,⟨Z469,(R u95 Z1582 95),(R u101 Z2736 101),Z3947⟩,⟨(R u7 Z723 7),(R u101 Z1895 101),(R u122 (R u121 Z2973 121) 122),(R Z4047 u91 91)⟩,⟨(R u84 Z999 84),Z2259,Z3314,Z4133⟩⟩,⟨⟨Z284,Z1400,Z2487,Z3783⟩,⟨Z515,(R Z1632 u64 64),Z2783,Z3965⟩,⟨Z777,(R u37 (R u7 Z1973 7) 37),(R u59 (R u57 Z3011 57) 59),Z4066⟩,⟨Z1053,Z2329,Z3384,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u95 (R u71 Z1163 71) 95),Z2370,Z3546⟩,⟨(R u71 Z363 71),Z1509,(R (R Z2646 u113 113) u123 123),Z3878⟩,⟨(R Z597 u92 92),Z1757,Z2841,Z4019⟩,⟨(R u1 Z817 1),Z2060,(R u122 Z3197 122),Z4098⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1213 84),Z2418,Z3645⟩,⟨Z440,Z1536,Z2681,Z3924⟩,⟨Z675,Z1849,Z2896,(R Z4035 u91 91)⟩,⟨(R u84 Z902 84),(R (R Z2219 u105 105) u123 123),Z3298,Z4117⟩⟩,⟨⟨Z180,(R (R Z1310 u25 25) u58 58),Z2472,Z3757⟩,⟨Z478,(R u95 Z1594 95),Z2755,Z3952⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R u122 (R u121 Z2977 121) 122),Z4052⟩,⟨(R u84 Z1008 84),Z2264,Z3321,Z4137⟩⟩,⟨⟨Z293,Z1407,(R (R Z2562 u49 49) u58 58),Z3830⟩,⟨(R Z540 u91 91),Z1652,Z2793,Z3972⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),(R u59 (R u57 Z3015 57) 59),Z4071⟩,⟨(R Z1075 u69 69),Z2340,Z3424,Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u95 (R u71 Z1172 71) 95),Z2376,Z3568⟩,⟨(R u71 Z367 71),Z1513,Z2650,Z3898⟩,⟨Z605,Z1791,Z2856,Z4023⟩,⟨Z864,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3245,Z4104⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1220 84),Z2432,Z3656⟩,⟨Z452,Z1540,(R u84 Z2688 84),Z3935⟩,⟨Z698,Z1868,Z2902,(R Z4039 u91 91)⟩,⟨(R u84 Z906 84),Z2251,Z3302,Z4123⟩⟩,⟨⟨(R u84 Z184 84),(R Z1314 u58 58),Z2476,Z3762⟩,⟨Z482,Z1606,Z2766,Z3956⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 Z1932 101),(R u122 (R u121 Z2981 121) 122),Z4057⟩,⟨(R (R u84 Z1020 84) u92 92),Z2268,Z3328,Z4141⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1470 u25 25) u31 31) u61 61),(R Z2567 u58 58),Z3860⟩,⟨Z557,(R u101 (R u65 Z1692 65) 101),Z2799,Z3999⟩,⟨Z795,Z2031,(R u122 Z3089 122),Z4075⟩,⟨Z1108,Z2345,Z3434,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1184,Z2382,Z3589⟩,⟨Z386,Z1518,Z2661,(R Z3906 u91 91)⟩,⟨Z635,Z1817,(R Z2881 u64 64),Z4027⟩,⟨Z884,Z2161,(R (R Z3258 u123 123) u125 125),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1224,(R (R Z2458 u44 44) u64 64),Z3670⟩,⟨Z458,Z1545,(R u84 Z2693 84),Z3942⟩,⟨Z703,(R u101 Z1889 101),Z2908,(R Z4043 u91 91)⟩,⟨(R u84 Z947 84),Z2255,Z3308,Z4128⟩⟩,⟨⟨Z189,(R (R Z1362 u25 25) u31 31),Z2483,Z3776⟩,⟨Z491,(R (R Z1628 u31 31) u64 64),Z2771,Z3961⟩,⟨Z770,(R u101 Z1937 101),(R u59 (R u57 Z3001 57) 59),Z4061⟩,⟨Z1025,(R u37 Z2291 37),Z3339,Z4145⟩⟩,⟨⟨(R u71 Z331 71),Z1500,Z2626,Z3864⟩,⟨Z576,Z1724,Z2803,Z4007⟩,⟨Z799,Z2052,Z3158,Z4080⟩,⟨Z1124,Z2358,Z3449,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4166,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1139 7),Z2367,Z3505⟩,⟨(R u7 Z344 7),Z1506,(R Z2643 u113 113),Z3875⟩,⟨(R Z593 u92 92),Z1751,Z2834,Z4016⟩,⟨Z804,Z2057,(R (R Z3183 u58 58) u61 61),Z4088⟩⟩,⟨⟨(R u65 Z65 65),(R Z1203 u20 20),Z2411,Z3619⟩,⟨(R u65 Z418 65),Z1531,Z2678,Z3920⟩,⟨Z652,(R Z1843 u44 44),Z2888,Z4032⟩,⟨(R u84 Z894 84),Z2205,Z3295,Z4113⟩⟩,⟨⟨(R Z162 u20 20),Z1288,Z2463,Z3715⟩,⟨Z470,(R u95 Z1583 95),(R (R Z2748 u113 113) u125 125),Z3948⟩,⟨(R u71 Z736 71),(R u101 Z1896 101),(R u122 (R u121 Z2974 121) 122),(R Z4048 u91 91)⟩,⟨(R u84 Z1000 84),Z2261,Z3316,Z4134⟩⟩,⟨⟨Z285,Z1401,Z2541,Z3823⟩,⟨Z520,(R u95 Z1634 95),Z2786,Z3967⟩,⟨Z778,(R u101 (R u71 Z1988 71) 101),(R u59 (R u57 Z3012 57) 59),Z4067⟩,⟨Z1054,Z2330,Z3385,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1165 71),Z2371,Z3563⟩,⟨(R u71 Z364 71),Z1510,Z2647,Z3879⟩,⟨(R Z598 u92 92),Z1759,Z2843,Z4020⟩,⟨(R u65 Z840 65),Z2061,(R u122 Z3203 122),Z4099⟩⟩,⟨⟨Z87,(R u84 Z1215 84),Z2420,Z3651⟩,⟨Z443,Z1537,(R u84 Z2682 84),Z3927⟩,⟨Z678,Z1850,Z2897,(R Z4036 u91 91)⟩,⟨(R u84 Z903 84),(R (R Z2220 u105 105) u123 123),Z3299,Z4119⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1311 u25 25) u58 58),Z2473,Z3758⟩,⟨Z479,(R u95 Z1595 95),Z2758,Z3953⟩,⟨(R u95 (R u71 Z745 71) 95),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2978 121) 122),Z4053⟩,⟨(R (R u84 Z1017 84) u92 92),Z2265,Z3322,Z4138⟩⟩,⟨⟨(R u7 Z304 7),Z1410,(R (R Z2563 u49 49) u58 58),Z3854⟩,⟨(R Z544 u91 91),(R Z1658 u92 92),Z2794,Z3977⟩,⟨Z790,Z2011,Z3052,Z4072⟩,⟨Z1076,Z2341,Z3425,Z4154⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1174 71),Z2378,Z3569⟩,⟨(R u71 Z368 71),Z1514,Z2652,Z3903⟩,⟨Z609,Z1799,Z2858,Z4024⟩,⟨Z869,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u95 Z3246 95),Z4105⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1221 84),Z2434,Z3658⟩,⟨Z453,Z1541,Z2690,Z3936⟩,⟨Z699,Z1869,Z2905,(R Z4040 u91 91)⟩,⟨Z915,Z2252,Z3303,Z4125⟩⟩,⟨⟨Z185,Z1331,Z2477,Z3763⟩,⟨Z483,Z1620,Z2767,Z3957⟩,⟨Z758,(R u101 Z1933 101),(R u122 (R u121 Z2982 121) 122),Z4058⟩,⟨(R (R u84 Z1021 84) u92 92),Z2269,Z3331,Z4142⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1473 u25 25) u31 31) u61 61),(R u122 Z2584 122),Z3861⟩,⟨(R Z569 u44 44),(R u101 (R u65 Z1698 65) 101),Z2800,(R Z4000 u91 91)⟩,⟨Z796,Z2048,(R u122 Z3090 122),Z4076⟩,⟨Z1109,Z2346,Z3437,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1191,Z2383,Z3593⟩,⟨Z387,Z1519,Z2664,Z3908⟩,⟨Z641,Z1818,(R Z2883 u64 64),Z4028⟩,⟨(R Z885 u20 20),(R Z2165 u105 105),Z3291,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1225 84),(R Z2459 u64 64),Z3708⟩,⟨Z459,Z1546,Z2700,(R Z3943 u91 91)⟩,⟨Z704,(R u101 Z1890 101),Z2909,(R Z4044 u91 91)⟩,⟨(R u84 Z950 84),Z2256,Z3309,Z4129⟩⟩,⟨⟨Z247,Z1395,Z2484,Z3778⟩,⟨Z493,(R (R Z1629 u31 31) u64 64),Z2773,Z3962⟩,⟨Z771,(R u101 Z1939 101),(R u59 (R u57 Z3002 57) 59),Z4062⟩,⟨Z1028,(R u101 Z2304 101),Z3359,Z4146⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1501,Z2630,Z3866⟩,⟨Z577,Z1726,Z2804,Z4008⟩,⟨Z800,Z2053,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4082⟩,⟨Z1126,Z2359,Z3458,Z4162⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2339955 ok2339955)
