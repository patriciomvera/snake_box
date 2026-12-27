import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885549120) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 125908377182341) (lf 3326231)) (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 1400875) (lf 14295793812) (lf 3178833)) (node (lf 1237015) (lf 3959857203) (lf 108203214782563847118569510) (lf 13422878792)) (node (lf 12819112095) (lf 35738222026805) (lf 13577312605488242360368) (lf 116559507521576))) (node (node (node (lf 2483200005) (lf 14362894422) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 936859236700815496) (lf 3375401)) (node (lf 82209907429036952849055752) (lf 792728653582860428) (lf 6510256153) (lf 3457381)) (node (lf 6715326495144419672198) (lf 12349513892) (lf 57731139051561) (lf 1106046)) (node (lf 53330676293661) (lf 35738356211759) (lf 1720444884563640414) (lf 131952938975276))) (node (node (node (lf 1237127) (lf 123158724870216) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 1695823) (lf 3473717)) (node (lf 10403111059) (lf 16040452267) (lf 69825364418591) (lf 3457393)) (node (lf 1269787) (lf 101167352037526) (lf 128108474212521) (lf 125354526933016)) (node (lf 106113677861009) (lf 105565935485086) (lf 3227907) (lf 12214288438))) (node (node (node (lf 110511187435657) (lf 2031823) (lf 110511187435657) (lf 110511187435657)) (lf 10920940892388331929636) (lf 101553310987325458780586000) (lf 3440961)) (node (lf 117108257235091) (lf 35737416572945) (lf 6913024035) (lf 3473791)) (node (lf 85837127663781805736230924) (lf 101716973658265) (lf 62129722466349) (lf 117658213859356)) (node (lf 93469629776035) (lf 811075) (lf 3178765) (lf 548922)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 56630687899719) (lf 3391773)) (node (node (lf 1302663) (lf 15033417824) (lf 1302663) (lf 1302663)) (lf 58827831894059) (lf 14899929286) (lf 3391835)) (node (lf 47832447000599) (lf 3691405347) (lf 1071984270166769830) (lf 14362001415)) (node (lf 14966579355) (lf 33539064504349) (lf 811091) (lf 126455112319016))) (node (node (node (lf 13221568645) (lf 15435874371) (lf 13221568645) (lf 13221568645)) (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 3522857)) (node (lf 10805715081) (lf 96768634421388) (lf 12765570287955625000986) (lf 3424615)) (node (lf 2214797335) (lf 1499191) (lf 128108608659657) (lf 98966247473176)) (node (lf 53330676293649) (lf 69823350956063) (lf 2040049) (lf 12080070708))) (node (node (node (lf 22541129293829) (lf 16644636744) (lf 22541129293829) (lf 22541129293829)) (lf 127004935774371) (lf 909391) (lf 3408183)) (node (lf 29138736029715) (lf 8781505959783715651750) (lf 1843297) (lf 3391859)) (node (lf 50029859659795) (lf 101717107974313) (lf 9150666052579048063176) (lf 10201579544)) (node (lf 8265006124671624773776) (lf 1441187619047702576) (lf 3318163) (lf 109963377180726))) (node (node (node (lf 7379454313395251101828) (lf 123159530176596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331913224) (lf 5839167571) (lf 3547567)) (node (lf 86321931657349) (lf 97318524526761) (lf 13134568226422340206628) (lf 10469212167)) (node (lf 86321998758028) (lf 136902151184553) (lf 69826572574823) (lf 131951865233436)) (node (lf 55528088969251) (lf 55531042054213) (lf 3244303) (lf 1695802)))) (node (node (node (node (lf 1335431) (lf 16644571200) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 8486430125394151096454) (lf 3178785)) (node (node (lf 1695919) (lf 15301853284) (lf 1695919) (lf 1695919)) (lf 11678343330) (lf 122060220711062) (lf 3293535)) (node (lf 100615582834835) (lf 1482805) (lf 62129454243941) (lf 15301927012)) (node (lf 1318945) (lf 35738221912093) (lf 8523800663) (lf 11543199788))) (node (node (node (lf 11074183301) (lf 2031683) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 5436448837) (lf 3309867)) (node (lf 14027071633) (lf 3154468903) (lf 53332555767837) (lf 3244399)) (node (lf 101715094462613) (lf 11437512780695877238806) (lf 136904835915977) (lf 10201096216)) (node (lf 123705863954589) (lf 69823216705583) (lf 1974465) (lf 116560312827956))) (node (node (node (lf 40134926016521) (lf 15033172047) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 1958095) (lf 3359035)) (node (lf 29138736029701) (lf 35737416622121) (lf 6510223393) (lf 3449251)) (node (lf 87421711769747) (lf 106115288719513) (lf 7449960547) (lf 100066027552796)) (node (lf 2617548835) (lf 1441187618913386528) (lf 3416479) (lf 117659958689846))) (node (node (node (lf 24740957888517) (lf 16644735060) (lf 24740957888517) (lf 24740957888517)) (lf 128105521160357) (lf 1744981) (lf 3227975)) (node (lf 117108257235077) (lf 106114751766697) (lf 15571132580) (lf 12214255623)) (node (lf 2080595991) (lf 9150449853405433594024) (lf 110620845065368920025317422) (lf 100066832859176)) (node (lf 24741763391493) (lf 55531042021381) (lf 3457297) (lf 15301640250)))) (node (node (node (node (lf 873787397950718084) (lf 1695811) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 4899512329) (lf 3211559)) (node (node (lf 5435957261) (lf 16644964464) (lf 5435957261) (lf 5435957261)) (lf 90673421238059478307651620) (lf 6510272585) (lf 3228003)) (node (lf 118209782161559) (lf 11363464594523139899412) (lf 62129454243881) (lf 16107233392)) (node (lf 53328528793625) (lf 35738356244535) (lf 7986667575) (lf 116559775957036))) (node (node (node (lf 188423) (lf 13422420040) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 7315496973) (lf 3522861)) (node (lf 1812127763) (lf 12819243183) (lf 69825498701915) (lf 3342703)) (node (lf 828750302635278484) (lf 105015642742935) (lf 132506789388489) (lf 13892780056)) (node (lf 106113677893785) (lf 106115691372719) (lf 136355549806784) (lf 126455917625396))) (node (node (node (lf 92919001325701) (lf 15436734566) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 62127843418129) (lf 3244349)) (node (lf 46732801187861) (lf 26941055115281) (lf 6913040483) (lf 3359103)) (node (lf 18143888236557) (lf 136901614297241) (lf 62129722712109) (lf 13087506460)) (node (lf 87650737709102135901454371) (lf 869299194036617376) (lf 3547567) (lf 131953610063926))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 12544200348022960848916) (lf 3244363)) (node (lf 117110136348821) (lf 132504104607913) (lf 1892455) (lf 12885426183)) (node (lf 6375858207) (lf 11584834534455804051498) (lf 62129856716849) (lf 13087604776)) (node (lf 55528088969221) (lf 125908377215173) (lf 3211543) (lf 1032250))))) (node (node (node (node (node (lf 286739) (lf 13893107776) (lf 286739) (lf 286739)) (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 3195163)) (node (node (lf 9961593105864873607174) (lf 126458870415456) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 1761367) (lf 3244369)) (node (lf 17044108140563) (lf 3557187619) (lf 128108608413863) (lf 1695751)) (node (lf 14966595743) (lf 35738222026797) (lf 13577312604388730732592) (lf 117659019165736))) (node (node (node (lf 78582687194285503361908741) (lf 15033172035) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229436549) (lf 8560226109437932765320) (lf 3408169)) (node (lf 9731940489) (lf 96768634470564) (lf 5704851481) (lf 3539301)) (node (lf 7895918115861830975622) (lf 12349513876) (lf 62129453998121) (lf 85772107743256)) (node (lf 35736342700049) (lf 35738356211743) (lf 1720444884563640382) (lf 16644407340))) (node (node (node (lf 1368199) (lf 125357748158536) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 663631) (lf 3506485)) (node (lf 84672462880915) (lf 12819226791) (lf 105784551419033653416149022) (lf 3482023)) (node (lf 32437673631771) (lf 855785096552431766) (lf 136905372803241) (lf 126454038577176)) (node (lf 123705863905425) (lf 1581121) (lf 3252619) (lf 105565330604086))) (node (node (node (lf 110512261177481) (lf 1032271) (lf 110512261177481) (lf 110512261177481)) (lf 89464347790445215167578120) (lf 123709085556937) (lf 3473729)) (node (lf 99516339626131) (lf 62126769446953) (lf 106993846205060452603936802) (lf 3539327)) (node (lf 720662262378037388) (lf 136901614280873) (lf 1957999) (lf 123155772080156)) (node (lf 1351717) (lf 1614019) (lf 3195149) (lf 1597498)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 98530627489893313900199942) (lf 3440925)) (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (lf 10994736874783114616866) (lf 122060220711062) (lf 3539291)) (node (lf 30238650327059) (lf 3691405331) (lf 127558852591782) (lf 14362402902)) (node (lf 12819095703) (lf 33539064438813) (lf 811059) (lf 131952670539816))) (node (node (node (lf 10000375941) (lf 15436636262) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 1679555) (lf 3195179)) (node (lf 11879456905) (lf 3288719403) (lf 53332555817045) (lf 3457383)) (node (lf 1677910025) (lf 11437260579116744491030) (lf 128108608659625) (lf 100065759117336)) (node (lf 87046200935750735069642768) (lf 34638576148527) (lf 2040033) (lf 105565196386356))) (node (node (node (lf 22541666164741) (lf 13422805064) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 1712335) (lf 3424567)) (node (lf 29139004465171) (lf 1450033) (lf 6510338129) (lf 3424627)) (node (lf 50031738740763) (lf 101717107974297) (lf 8855486620552901755048) (lf 92369446043676)) (node (lf 8265006124671624741008) (lf 1441187619047702560) (lf 3326211) (lf 12214460470))) (node (node (node (lf 1155085) (lf 125358553464916) (lf 1155085) (lf 1155085)) (lf 97318121824421) (lf 5704933395) (lf 3178821)) (node (lf 99516339658901) (lf 106114751783085) (lf 13134550210374361710628) (lf 10470088732)) (node (lf 87971467526284) (lf 136902151184537) (lf 69826572574767) (lf 16644276252)) (node (lf 29140078338083) (lf 46734143692805) (lf 3260687) (lf 14227767354)))) (node (node (node (node (lf 1335443) (lf 12885934144) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 8486466157489704943750) (lf 3359011)) (node (node (lf 927837191354318982) (lf 131956831289446) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 6510272597) (lf 3318163)) (node (lf 118207768879251) (lf 1387141674136125476) (lf 57731273498697) (lf 15435874311)) (node (lf 18144022470681) (lf 33538661785629) (lf 8523800631) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 2031811) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 7315529805) (lf 3326251)) (node (lf 14027202705) (lf 7449468971) (lf 51132995575837) (lf 3260783)) (node (lf 88520954912905) (lf 11437512784544503480342) (lf 136904835915945) (lf 13087473688)) (node (lf 106113677910169) (lf 69823216705567) (lf 1843393) (lf 117659824472116))) (node (node (node (lf 40134926082057) (lf 15034081376) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 1712209) (lf 3391803)) (node (lf 46732801155093) (lf 62125695688745) (lf 15101321377) (lf 3187075)) (node (lf 10604470418) (lf 136902151184567) (lf 7449960491) (lf 10469457948)) (node (lf 2885984291) (lf 12953575601) (lf 3449251) (lf 123157516910646))) (node (node (node (lf 42334217805837) (lf 14228111444) (lf 42334217805837) (lf 42334217805837)) (lf 128105521225897) (lf 46734814781461) (lf 3342663)) (node (lf 117110136316053) (lf 97318390276241) (lf 127558718357668) (lf 12214919222)) (node (lf 6375596059) (lf 9150449853405433495704) (lf 131957436039342) (lf 11274764328)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 3490065) (lf 15435874362)))) (node (node (node (node (lf 1089541) (lf 1695939) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 110514274869385) (lf 3227943)) (node (node (lf 3288473609) (lf 16107159664) (lf 3288473609) (lf 3288473609)) (lf 90673421238057828838834188) (lf 6510272537) (lf 3375461)) (node (lf 100615985488019) (lf 1387141674136010772) (lf 57731273269289) (lf 2031623)) (node (lf 53330676293663) (lf 35738356244527) (lf 16712016057) (lf 117659287601196))) (node (node (node (lf 319495) (lf 13893173320) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 100344827939109294114897932) (lf 3375413)) (node (lf 82814444134824463330082835) (lf 16040468655) (lf 69825498701911) (lf 3375473)) (node (lf 828746454143238280) (lf 855785096552431766) (lf 132506789388457) (lf 116558433779736)) (node (lf 123705863938201) (lf 106115691372703) (lf 3162371) (lf 131953475846196))) (node (node (node (lf 110511187370117) (lf 16107044943) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 62128917192777) (lf 3350935)) (node (lf 46732801122309) (lf 62125695672361) (lf 7181475939) (lf 3383707)) (node (lf 51129505521691) (lf 106115288703145) (lf 59930565189677) (lf 109961632350236)) (node (lf 11208532131) (lf 565315) (lf 3383707) (lf 16644489270))) (node (node (node (lf 95118293049477) (lf 131955757547606) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 1745092) (lf 3293515)) (node (lf 117110136283269) (lf 132503030800529) (lf 108203214782563847118798918) (lf 12886007872)) (node (lf 86441664369572614550798358) (lf 11584834534455804051482) (lf 62129722499121) (lf 109962437656616)) (node (lf 29140078338053) (lf 117111478853765) (lf 3227927) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552483) (lf 8412670172895966150788) (lf 3244315)) (node (node (lf 1302673) (lf 131956428636256) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 5839151175) (lf 3342673)) (node (lf 30238247673875) (lf 3557187603) (lf 130857454854342) (lf 1695879)) (node (lf 10671579287) (lf 35738222026781) (lf 974947) (lf 123156577386536))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (lf 8412526040113757855906) (lf 1044945627757707400) (lf 3424553)) (node (lf 10805715085) (lf 96768634470540) (lf 6510157849) (lf 3359079)) (node (lf 7896026205551422750854) (lf 101167217803412) (lf 132506789404901) (lf 92369177608216)) (node (lf 53328528744465) (lf 69823350956087) (lf 1720444884563509310) (lf 11543756844))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (lf 96218610196643) (lf 647239) (lf 3522869)) (node (lf 1220629) (lf 16040452263) (lf 123710025162911) (lf 3539313)) (node (lf 32437539397651) (lf 104465886920854) (lf 132506789159081) (lf 131951596797976)) (node (lf 123708011454617) (lf 35738356162593) (lf 3260675) (lf 12214362166))) (node (node (node (lf 110512261243017) (lf 1695870) (lf 110512261243017) (lf 110512261243017)) (lf 10920940888539839889416) (lf 132505178546321) (lf 3506497)) (node (lf 117108525670547) (lf 62125695639569) (lf 1876069) (lf 10200743943)) (node (lf 87971467575444) (lf 136901614280857) (lf 69826572574827) (lf 125354795368476)) (node (lf 24741763391523) (lf 1630403) (lf 3162383) (lf 13422362682)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 127008023060679) (lf 3440927)) (node (node (lf 1433759) (lf 131956697071716) (lf 1433759) (lf 1433759)) (lf 10994736881380318601250) (lf 14899929238) (lf 3211615)) (node (lf 47832446984211) (lf 3959840803) (lf 130857387475110) (lf 15033171975)) (node (lf 14966579351) (lf 35738221977645) (lf 1666396739890462770) (lf 16644374568))) (node (node (node (lf 11074117765) (lf 16107044931) (lf 11074117765) (lf 11074117765)) (lf 8412526040113757855876) (lf 13826097346) (lf 3244331)) (node (lf 14026940553) (lf 3288719399) (lf 53332555816989) (lf 3539303)) (node (lf 2214797321) (lf 11437512784544503578662) (lf 136905372803303) (lf 10201022488)) (node (lf 88521357631641) (lf 34638576148511) (lf 2040001) (lf 109963242962996))) (node (node (node (lf 40134925950981) (lf 14362001487) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 1695943) (lf 3473719)) (node (lf 46732801122323) (lf 35737416622125) (lf 6510338081) (lf 3539315)) (node (lf 50031738707987) (lf 136901614297269) (lf 9150666052578913616040) (lf 94568469331996)) (node (lf 8265006124671490523280) (lf 11806208975238779502624) (lf 3350935) (lf 13893025846))) (node (node (node (lf 24740957921293) (lf 126458065109076) (lf 24740957921293) (lf 24740957921293)) (lf 128104447402149) (lf 6107619411) (lf 3227973)) (node (lf 117108525703317) (lf 106114751783081) (lf 13134568226422339960868) (lf 11274616839)) (node (lf 2214846491) (lf 136901614182553) (lf 69826438324327) (lf 10470015004)) (node (lf 55528894275619) (lf 55531042086981) (lf 3293455) (lf 14362001466)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 1646665) (lf 3227941)) (node (node (lf 1187857) (lf 16644882534) (lf 1187857) (lf 1187857)) (lf 33538393350187) (lf 5839167561) (lf 3342687)) (node (lf 100615985504407) (lf 1387141674136125460) (lf 57731273498665) (lf 15436144742)) (node (lf 35736342749213) (lf 11658630518499585654812) (lf 7986798679) (lf 109962706092076))) (node (node (node (lf 13221798021) (lf 1032259) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 5436448781) (lf 3391789)) (node (lf 7674638256168252833928) (lf 7449468967) (lf 1826911) (lf 3285391)) (node (lf 6789122479188201341064) (lf 93696104730988573316399126) (lf 128108608430249) (lf 109961363914776)) (node (lf 123705863954585) (lf 69823216672815) (lf 16712081601) (lf 123157382692916))) (node (node (node (lf 79791760533807327459983364) (lf 15302516836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6715398561535624495238) (lf 62127843418185) (lf 3440955)) (node (lf 29139004465157) (lf 62126769446959) (lf 15101206689) (lf 3219847)) (node (lf 1286173) (lf 101717107875993) (lf 13355938164705535475754) (lf 105563585773596)) (node (lf 2886000675) (lf 12953526449) (lf 3482023) (lf 125356540198966))) (node (node (node (lf 9887797112474236461060) (lf 123159664394326) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6789194545579406164104) (lf 5704818709) (lf 3162443)) (node (lf 99516339626117) (lf 106114751766673) (lf 15369535652) (lf 475143)) (node (lf 4228112407) (lf 9150449853405299277976) (lf 1974385) (lf 105564391079976)) (node (lf 29139809902597) (lf 117111747322053) (lf 3358995) (lf 16107044922)))) (node (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 128106595147913) (lf 3260711)) (node (node (lf 3288604689) (lf 2031742) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307602444) (lf 5839069209) (lf 3391845)) (node (lf 118209782145171) (lf 101716973625493) (lf 62129454227529) (lf 2031751)) (node (lf 35736342732825) (lf 35738356244511) (lf 16712007864) (lf 123156845821996))) (node (node (node (lf 581639) (lf 116561655005256) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 14027432133) (lf 3391797)) (node (lf 10134659219) (lf 11745452199) (lf 69825498701855) (lf 3408241)) (node (lf 828750302635278472) (lf 104465954168998) (lf 136904835899593) (lf 117657945423896)) (node (lf 106113677893777) (lf 105565935550638) (lf 3187075) (lf 16644472884))) (node (node (node (lf 110512261111941) (lf 16107823216) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663461) (lf 62127843385361) (lf 3375425)) (node (lf 86321931657363) (lf 35737416605713) (lf 6778806307) (lf 3408255)) (node (lf 15944730714125) (lf 106115288703129) (lf 62129722662989) (lf 10469629980)) (node (lf 11476967587) (lf 581699) (lf 3227913) (lf 12214845494))) (node (node (node (lf 112711552966797) (lf 16644751446) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 1745044) (lf 3342667)) (node (lf 6641530511650192507012) (lf 8855301943827497287824) (lf 108203214782563847118798886) (lf 1597575)) (node (lf 10805829787) (lf 11584825526706189451290) (lf 13577312605488510992464) (lf 11274936360)) (node (lf 55528894341157) (lf 125907571875973) (lf 3277079) (lf 13087801408))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 99517145063587) (lf 1630279) (lf 3277083)) (node (node (lf 1433745) (lf 16644833376) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 6376054807) (lf 3490133)) (node (lf 30238650343447) (lf 3959873587) (lf 130857454854310) (lf 14228185172)) (node (lf 12819095707) (lf 33539064504365) (lf 974899) (lf 125355600674856))) (node (node (node (lf 11074084997) (lf 15302418532) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 1044949476249747592) (lf 3457321)) (node (lf 11879456909) (lf 95119165653132) (lf 6376087579) (lf 3408231)) (node (lf 1253401) (lf 12148048020) (lf 136904835916005) (lf 94568200896536)) (node (lf 53330676293657) (lf 69823350956079) (lf 1720444884026638398) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 778319) (lf 3359031)) (node (lf 15944596496403) (lf 16040583343) (lf 123160269275294) (lf 3359091)) (node (lf 50031738724379) (lf 106115288719541) (lf 136904835670185) (lf 16644243480)) (node (lf 8265006124671624773784) (lf 11806208975238779502624) (lf 3293443) (lf 13087719478))) (node (node (node (lf 6198790635083801870468) (lf 117661971955796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331929608) (lf 8855446076609906966672) (lf 3522881)) (node (lf 117110136283283) (lf 62126769446929) (lf 13134568226422340206660) (lf 10201653272)) (node (lf 87971467575436) (lf 106115288604825) (lf 62129856929839) (lf 126454307012636)) (node (lf 29139809902627) (lf 1613893) (lf 3211535) (lf 647226)))) (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 7896134315035445444742) (lf 3522847)) (node (node (lf 1695903) (lf 16644866148) (lf 1695903) (lf 1695903)) (lf 96218878664867) (lf 14430027926) (lf 3277151)) (node (lf 84023517438318590189256710) (lf 3959840787) (lf 1908841) (lf 15033491552)) (node (lf 14966841503) (lf 35738221977629) (lf 8523800679) (lf 11275321384))) (node (node (node (lf 13221601413) (lf 16107724912) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1679437) (lf 3260715)) (node (lf 11879587985) (lf 4228259887) (lf 53332555767885) (lf 3359083)) (node (lf 84122774184073) (lf 11437512784544503578646) (lf 132506789404841) (lf 105563317338136)) (node (lf 106113677910173) (lf 69823216705591) (lf 1974497) (lf 13893009460))) (node (node (node (lf 22541666230281) (lf 14362992726) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 1827023) (lf 3522871)) (node (lf 29139004497941) (lf 62125695688749) (lf 53332689952801) (lf 3252619)) (node (lf 10404368998033204142098) (lf 106115288719529) (lf 7315742763) (lf 98966515908636)) (node (lf 1335331) (lf 1441187619047604256) (lf 3391749) (lf 116560447045686))) (node (node (node (lf 42333143965709) (lf 131955623329876) (lf 42333143965709) (lf 42333143965709)) (lf 128104447402121) (lf 5839151123) (lf 3211591)) (node (lf 99516071190661) (lf 132503030849705) (lf 15571132612) (lf 11275395112)) (node (lf 6375612447) (lf 7084382990303170461848) (lf 69826438291503) (lf 98967321215016)) (node (lf 29140078370853) (lf 55530505150469) (lf 3326223) (lf 15033172026)))) (node (node (node (node (lf 1597603) (lf 13423370312) (lf 1597603) (lf 1597603)) (lf 99517145063557) (lf 44535120437257) (lf 3162407)) (node (node (lf 1140957193) (lf 15436071014) (lf 1140957193) (lf 1140957193)) (lf 59926672416811) (lf 5839167513) (lf 3514795)) (node (lf 118208171548823) (lf 1387137825643986964) (lf 62129454243913) (lf 16107044871)) (node (lf 35736342749209) (lf 1564735) (lf 7986798647) (lf 13892943916))) (node (node (node (lf 73735) (lf 1597566) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 7315497029) (lf 3440941)) (node (lf 1204243) (lf 11879702699) (lf 53332690034775) (lf 3309935)) (node (lf 720660063086346376) (lf 101717107859607) (lf 136905372803301) (lf 10201194520)) (node (lf 88521223381137) (lf 69823216672799) (lf 16175079617) (lf 125356405981236))) (node (node (node (lf 92918464454789) (lf 15435874383) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 62128917192781) (lf 3522875)) (node (lf 46731190509573) (lf 35737416605737) (lf 123709957996704) (lf 3416479)) (node (lf 18143888236565) (lf 136901614297257) (lf 62129722712165) (lf 10469531676)) (node (lf 6644097059) (lf 12953526433) (lf 3514795) (lf 126456051843126))) (node (node (node (lf 95117487743109) (lf 125358687682646) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 51132995510293) (lf 3195211)) (node (lf 117108525670533) (lf 106114751733905) (lf 127558718357668) (lf 1105978)) (node (lf 6375596055) (lf 34638576050203) (lf 62129856946225) (lf 11274838056)) (node (lf 55528894308389) (lf 125907840344261) (lf 3490067) (lf 2031674)))) (node (node (node (node (lf 4630618117) (lf 14362001475) (lf 4630618117) (lf 4630618117)) (lf 125906229502117) (lf 1044949476249747652) (lf 3309863)) (node (lf 5436219409) (lf 97318390243469) (lf 6510256201) (lf 3424613)) (node (lf 118209782210711) (lf 101167217803412) (lf 62129454227497) (lf 1032199)) (node (lf 35736342732817) (lf 69823350956091) (lf 69826975227967) (lf 126455380754476))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 88858040197222780681601030) (lf 13758931085) (lf 3424565)) (node (lf 10403094675) (lf 12819226795) (lf 69825364451415) (lf 3441009)) (node (lf 828750302635262088) (lf 104465954168982) (lf 136904835899561) (lf 123155503644696)) (node (lf 123705863938193) (lf 105565935550622) (lf 3195139) (lf 12080627764))) (node (node (node (lf 92919001391241) (lf 2031695) (lf 92919001391241) (lf 92919001391241)) (lf 10920688686960707141640) (lf 62128917192721) (lf 3408193)) (node (lf 99516071190675) (lf 62126769446957) (lf 7181492323) (lf 3441023)) (node (lf 85837127663781805736280084) (lf 136902151184565) (lf 62129722662957) (lf 116558702215196)) (node (lf 11476983971) (lf 680003) (lf 3326217) (lf 12885426234))) (node (node (node (lf 918820095555379332) (lf 14362329174) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034107016) (lf 14295793812) (lf 3490125)) (node (lf 7822122132367603810436) (lf 3691421747) (lf 108203214755541699262988326) (lf 13422362631)) (node (lf 10805829783) (lf 11584834533905444192282) (lf 13577312605488510992432) (lf 13892911144)) (node (lf 55528357404677) (lf 125908377247941) (lf 3293463) (lf 109964048269376))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226c3fc836d12be04c43c7816505c627aa4f4c50f0a62151c2cd88970f1e07dc17183130c7a1744311865f04c2146c1e4822f13e21f720c2c89d0b56127c44440c1818206124f3c4d9112d278e2d6889c93ab0e044f740bf93c622743df87f906020c4c31e85d10c46197c4f4876d017e031406987490b5a204c41b8865085a27543c7853f09e213bc10a843f0b521e940b5889b03220b7c1e849d58ff22754287853711360b8c1e48261072e0e6411787dd06b20cf24eac83710ca10b4277843f02d606442d483d105c6226a4afc19106b21f741cc83ca817f20dc43289e90eda1efc3fc830113c60c4c31e85d10cbe188c44e842d13aa22242d685a91026226c4f6878f05c6279c1e4895f09de0e5c1cc8191034e10fc3ee816b02ce1d2405f818513eb0d6419f49ed913a2754444883710ca10b429f84ef07ee27b24f9c119067d279e287852713ce098444b81a7045e08e43a487dd07920d644f8c397067927a644e89e913df16b440949ed893e212a4f4c7bf01b21fe418089e3062618f42e8865f113a16a42d589e91136222417182df03421e3c3d2892d13cf14dc29f889b0f1e0b8c4af49e3913a1efc3fc8301106e219421681e309e213d429b853f087e226c3c781ef0f4a16b4409838105c6279c18a863b0c7a176c2e886510cbe278c4f5c76d13d316ac1e881a11111279e06280d901a61db43a482a7055205ac15b81b705f927960dc816a93c701f415382a905020b2c1be83d1028206440b349e183c623440fe878f1122150427849df82320d5419f49dd849e270a4edc07d02d20a9c0a0828106f9276641b8865136a10b24ebc247067927562d5889c93a70e0c1e449d1913a273e2d589cd894222224e5c10112c1272603e82a8875708d41d5832c938f0af40ef8290830b06140a949c5870e0c0446841c3836a070a4e1c1190681270620685290a1526fe2cb8239065922fe01c803b0661146e28a823904c108b617f838d117d089611c851b04c9002e112800b045926f6294891a91bb237423d49bb822a024a4dcc3a507911b6636c86db0c750bbe1778092936f03c423f405b80b60fec21249b587ea11ea4d9c11912c126c62b484bb0b4d26be1808381062526b6173845f0b0526ae2098535081d07362c983a50ad2146445341c7838e02140e649a98312131a4d3c5870b492696459831293471ef40fb888e89ab05fc26a49a185e2264a4cfc593075e0cba4cec2c304f9266e2b4857c9333103424846778cee10a24cbc0f908f9265610281e09327081413a49918cba263e2ed865106f5263630084290b9b173433e498b897616924c4c361130f03ac19149858bb61b642d2498387021dca4c0c0e306452296419871d114925fe2a3896492fb0e04396497b871a0e043c8497987021d4a481c27d03b609fa352c9030d4925de125809292eb1dac4b9c0ed08f925c6104827a8d4313ac35085d50c820c6a4b7c20b064d25b610f84f092d7082c19046098dae18224b4c24f04f5259e1c7895e92cb0d8c2ce496386da16724afc31b12be18f24b0c40d091d257e2e8865f07a1257646384ec92b7084419044d589aa0722122c20505d2091413c49598ad2204a4abc24704e9255617f831692a724dc00c4951862e22cc275494f85fe0cb24a2c24b1289253615c894b8302024a4a4c5ab1011251e1238340928b0ee419d49438baa19024a0c44b089a109a49fc2ed012524f635e893b8dae1a72452c361114a24e61038320926f0f8c1f28424926b13b434e85d10d7a160a2ffc5470b3917262e485fe880b109c212843d080924ce1b5878c92630c8419180df11c924be206850a925b0854278492b8bf224a636a8602924f1b5c31a463f8c7e1b4431b492581be0c8a491c3690e8d231e463869c924314f42ce491f837e197a48ec0e10275246e1fc84f2923317e448bc6d50c55207640e8018922b0db41b087bc92270db41b3881092230fe4277490f8da21a7a3f1c7e30dee0062317c6070d6a18ba486c7ab121716b43de461d8d6a1872484c8d90799241e1cc88c0920b191c31049038db61aea480c3af0b4923fe04184290bce1b5433b48bf874a22fc1e448fd86ca167247dc8ed0d7523e6073832291c30f3c46cc8d90db1199e33388e10b4923de47484fc8d531b44354464f81e60c8a2ecc5d90c9d23d61c788f383420f2a478c53f09e123be0d083cc91db1b6c36c48eb85c60f3a474c6a90da21b7a473c52b0a0d239610782230031238e25a85a091c3176437148df8dbe192e368864a91bb0ffc21648db834e0f3a46cc6db0cb919162ec864491af038423e41c38386024a363c6c70b19235607c832691a719cc2f7c0830b9a17ba468c1ef0625233e0fe8312919b077c12c48cb83ee0c4a343c1a70795175e2eb868691930aa415281dd0521231e36b865e918b1a6c461c6db0d4923062cb82d704720f1c45fc32d117b1974323c6db0c8d22ee00c8257017a0d0245cc0090026089a45bc6d10cc1057e0b0815f00e205140a188b5800a020c2df86d50bcd170e00285c18b861702459c64111631b0c35048af85fe0c52456c5d90ccd22ae00284290b821b3c33c48a98ba618fa0dfc6d70c7906c60df81b1012514be297824f04f9229e11c84fd0b160cb2452c36106420c8c10b80df0031228e1fc847a91431fdc3d1889907060e6444fc2df0791) (ReplayFast.packedGroup 6 0x62349c82100311a4641580188d171d6400c4689904e006233fc837003119ee3bc80188cef205c00c465b903600621f2c3e5003110ae215801887c70f8c00c45cb8cb6172a300c65b0c01177e32d85de88531a4c21440838d26020a002c693000919c634986908b8b1ad42e246698d6a1aca261c6cf0985186e367861a8c2b1b3c30a45fb8d9e17ea329c6cf0ce118e636a86768b7f1b542df45e38daa178a2e7c6d30b9d05ee334817a8c5319a431446138cd218e22f9c6d10be517c636b85f08bdb1b5c2f640238dae008a307c6d70ca510ee34b843a81771a5c05d45e58d2e1792050c6c30141183636186c08bef1b0c35545558db615520ecc6db03b11636366858c8be71b2c2c645f18d9216322aac6af0aa9130e34c84c289531a2c25445ed8d1212a221dc67f087510a633d842883b3184c0ec417b8c1e05ea2f4c60d02f502ee2fb80ba814317c405045e58be60282041c5ed0105173e2f280828b8f17a404140238b9e008a002c5c7000917162e280048b97172c002493786aa25da45dc015117518f601c863c845b164c11649078706241a202c937080923362a289d08ae30f944d544d581621352271c307133d090e01d8242847f00ec11f424180760902261c3e109c5119e224857087e7111c261405587b60fca01bc03700a9102e01e840a88c3110c230410f8072043a034c03f00d1019e01f80668897112c23341238082048a092c041024904860208120857b0af446642578086095a12ac04304a909660218258898f113c263440387c6100a2b9c4510ae5104e1f28412881f0f94207441187ca10424d4c44f135128862b48a1f89b213f22f5c5eb010516fe2df800480af015c13a4a1d8ca61b5c36e4a1b8202123a4a6c5630591195e33486568ca31b6c32846c7815e2532319c58b09d118ae08e833e8c0b1b6c36345c1819a22d21dfc14f000a170430243bd877e02341de45cd851610a42e686328c0712d424440038daa180c315814f00060a2a50cc11f067d285e032813e942b1c940fb8740942707dc44646118c22020a508c0c5026d283e2b1850c8c23179436986108bd71ad42f54a0d85fe26fa505c7ef0ff212ec3f64a09881a1222503c3170bb60982239c58908e613aa4fbc113091927d608c848c92ef0cfc19e811512ed27b61dd83b9012527ae17f88d0927f0bdc49f49e7823204f205ac05f0169278e22d858293b304044eac4b50919274617d806380c609f24e7c079036e05aa2ddc6d30b760012336c6cf0cd926b6032827c8bbb1b3c2ee4945869e25124a5c8970b2e1f724a1c363063d166643f85990fb924c623e887291cb0d6c18f467d8cfa10a246ec1f70a3e09a241ac4d90a2a146c4fa84e88e3f0c041c083148d7b025c439469f86820cfc161894a8d3b092c19e46758a8e019421243c787320c1c1e388bd0ba118f60838105116918d60fb89548c4f0fa44f545f5820212d424845db9286189a2e8c1090b320cba0afc09702be21cc0798749113a16ac2fa888882bf1efc44e809710e620dc432842d02be0fd442587f9060203142d685ab0b52275440988891136129424c874910fe03b43b681a1062a18ec31e85db0ba2194432f83d1079627dc1cc81190fb918964328837012e2374439461793b2212a305c4a50e91179e2f380828beb025c439883710ca10b40af83f5094a212a2eac34d067d102620485d389b213ea2dec8b3063106260d3888882bf025c23d8872817f06240a94097817e227404b832106ca273c3a4414d80fa0a9a04bc09713a21d2204bc097017e0d9444e4097817e057c0aa81e3140e1e3c4f18813106e2194216842f0ff21c8441a871f10c60c8c06280e301d603d447280190e9222440e7820b03b61e941c182d7029a16f404b889b0b5e27322dec9e30792204a0a6c3970732282204bc55f0a3e197432f86610bb617442e985f50c6a1a743128299053a13a4276826904c20a0c1438097003e16242c584d900ea17842de85bb0c2e19d40028243085204140a680ba82bf1db444e85ab1112057c4f641858baa189a0afc9e3102616ac44481a109621fe41c281e3140e1e3c0c2884b017e1c8441a871f106e218c1b2832312621674062803101be22442d480191136073c10582e30f4a157c4f3869d0d3e17442e9865f0d7a182c1e6839b0a1e26b40af4a09867a1f72503c185109602fc4bf889c940b093c19e48bb802602f445d834105860cfa501c6d10c49280610c835b064127fe10f832693fb149427848b784d20f3c45b862493f704741a049f9870a27e233cc679085127e60ce83ca93eb24ec31149eb89b2139a4f4c119091d279e287853113ce13a24edc3e90a3a13b24afc22f04c102fe3fc883710ca10b43df889d13aa0c0405f889113c6204c2d485ab113622240c2884b13d2276c2e886230cbe27ac4af83150c76176c32889f707a20f240d3839707321d244fa87dc93ef0b2c17182df0f1e1e944fb837907960a040d082a500fa1db24fbc39707321f741ab833e92bf031406987490b3a0db44af878f026e07dc171851f13c3011c13449db830a212c4f188130ff220dc432842d0f7e22744ea83010c7a194c4d7831503c6278406280d90f4a276c3b649eb8f7e1fe4180889d13aa02fc44889e3102616a444d8185109627a42d588890cbe16744f589ed89421d224f5c0c10b52)) (q (ReplayFast.packedGroup 6 0x197c47681bf142226bc3a181e3142a28a629384f093a71ca439589d30e59289e2b2863893a716b439785a90e8a0b8c3a4839f069a274c32e88ed1422289c3a1498b8b22262a513c5ab0e7e0d345118a25893e1cd2511c5310b3928462c785690b45274e41383c90e4e0e14190820b043a0c8c39180e30d5d1ff62cb82390a2a136427f400d801a1ff236dc5310a0d07c60f886db13a51f1e00687c693a71d1c43889d1902216cc4d5c4a1110d267e25c84bd11fd2646029852304d125de43083271392005c48346db83e21b6c1b941d9850a13840ec42d985b201b414e49498b522212495c017002a003434b49298942201236dc5ad100a1ad625087788cd3129c0a743eb8b2608d42b5832d11be168a1b9c5ad0e5d07c60f888710e8e1fdc1cc837301a60e0438f81bf0cbe0f241e582e3034e22642d7888686e707c43fb874710e20dcc3d1838307d61ad43b543eb8732209c32e88ed0ca2191c331866911390dce0f887bd06520f0c1b989190db60faa48cc96b0646241e07a80e30d55241632f81bf11a1230606983148de716a43b4462f829e18bc14546b78abe276a346c5a306fe0acc2a7c55301061adc23341f18d1a1bcc0f8873b0b521d1417187490b2616ac39f83990a9e191c325865d0dbe0f3c26685a48a9f16a43a282e30e92164c2d5873f0e6e1b941cc8307052626fc271832d0e86040411a823111821b8c37088ad0cae18341e781a90336020c2f586310bfa124c080873d021e258405c873506fe148c22d828b0a9e160a460c7490b561cfc2d284b50976123439e48bf8f6a25ac347c9810d6507c62d485ab05261a3c0f848378202138a347c3990c921934323864b0c1e061432e86df117e1a3c444883711351a3e1cc85930b461694250844907321c3444282e30ad615941e781970346020c2f586310d1e2304475c49707e5230618384a706fe0a2c11881d3025a097a45fc869106e21ba0f8c6bd07320c1c4df85d10b56138c08081f109420c1c1cc84e3020226fc2e888751106258445dc4a3108120be298883e9037115c47f41f190d2219c0f8886c8de71fac40d872c8db708741904005800a18c4145468d8d1a1bca334c39907061b6c18389bf0ba2164c27188bf0b46169408281070cd11a3634681550e4e1cb416b8383060e0e641e4865d0c8e23b42d5873f0e92164c27185a5105e05dc25d84b9017220ae0a7892b021d1a362d585a90d1a20aa419c4a10f6920ae40b87ea8d1b0e643d0865d0cc6191c32888ed10561a344e688728d1b0e6418389bf0ba2164c27188bf065a168c2d28101020a041c11a86690f3625843cf46698892055416b8383105e0de40a084a7050e059c0a7806b0c0e24a433485eb0d1a119c02781a30142117c1f9482b87321e8432e8647105620cc04b47a1904e1e743d08837834e23aa419c59307320c1c27185d1020220cc251883e9067123425a85a50dc622b44138795094a1e72417c2d7070626441e4482b809a21a2413c2d713a51bce19486f2904b26fc387c90504c10fae1e183eb0e1e1d1c3fb876b0f7a0dcc183839912d627e4355865d0c8e0c8c2e889bf094602f443e889510432584424470f85261c3c3968723060e0e641c285ab0b521cfc3a487450b260b8c4dc865d0c8e194447684e3065a0dec1bc85a30b4a08d411881450286154c14584bb103b2464087470f8e1e206e2d5881789421fba3fec017002a1f8a387c70f073227e425183070cba191c2e889bf0b561bac250887511061bbc44446eb894221021f5c7eb0e7621c43af8307073227e432e86470ba226fc37541f192c20136252883c8047035c03883eb009a07c40114721846a1c821dfc4a7077d1f1e00b80150d551de62d689488eb30a0c45a47338b4a237c4df4721846218f238cc1f310691c1616d85828de71bcc38287db0e561c5625087118b561f4a382c7010e0a1dac391870f894216ac3b147058e0a1c943c6870b894216ac3c247058e0a1e8c39384a10b561e72382c2d70e0a1cb43a3830707320f2432e8647137e1d0c2d5873f093e124c39a873d0dde1d22382c4a10d6a1fdc2d587ee8d6b0b5c0ce83d10cba23b432384a1092e128c1cc86b50e0a1c2c43e8895081a1c3c245810109c62272387c4b5113a164c2d2470b892e128438584e3012d1c2e08085ab10ea1c1e4b088828e0b21242d588408e031c043a683830ea51c061c283910f211bf614283788de71fac43887cf0f321d7c3c0873b0de61bee2d688048de70e2c183839913f2067416b865d11820f1c32386eb90da219c375883d10e61bbe4e584e28dd712942d588688dcf164c19646db860e0a0c1bc46d78202284236ac2f106ce0f62369c2ff0d920c54368c1bf0c911b3e18183050b851b3615286cb887e1202364c2ff065d1b0e017807e8d83003c45d46b5860e241a00cc71900311ace38786b28d5f1b9c35746ab8e3a1aaa34cc6f30d311a5e37d86968d271c1c40e46918e161a4a345c7150d211a26375868a8cff1c44344467b8e4219fa33bc6ef0cf5196e38086768ae311342b8442d8e0a10b21f2c04507c90af602182bc88271134209440f889a103a208c44d08211116382865a881711141ee840a885b1bf42164017802e10b2006c00d0859005600a842c803320bc00c46b3904a0062357c73300311aae41980188d331f1c00c46978ffa) (q (ReplayFast.packedGroup 6 0x102a55bc239137e14042fb864c937711ec23e80330805156e1a889ed067a0cfc12989ba873b156c1ce4ab586960d02559c46d08de22aa41ac1f305b6157c41a4ab186120c2c2df4a9f869a0c8c51f820b153d2abe2c884bb0b410b162858505058a0952556c53d14892aae08e896081c7038c1934aa9881a047a46fc3af060e262c46f85d0954f1eb429887b8954b0c1c1d789bf1547237c5084aa19082103443a439d89b629420b6c39d02da0f2a54fc0f501c61a4a187c30f08d617c20b6c16d06f50eae18383aa875b0c1c08383ac953b08bc19e4a9b8cf213742e14a9985a20e9c1e44a978cf2194c47f84c108152a561d785a295271d8c07180f50d6507a626e81e8952314a42784a8f83ca08c41304721865a1c841974a8d8346171a545c04b03f209a20e8c26903a2099a544c553051529ee53d8506875b0eb41974a87873e0b8c1c083c8950b0c044604a8385b60b8c3c94a81876e0ed42f34a7f897a16920f4c1e909d129f61a3832094f708bc0f18260941f160c507845f0bcd23ce1c288f294f3082c4e4801694ef038c07a86ae8acf16fc2e185e70ace19e253ac39f104d29ce0f1832694e30d1c1914a6f8b7e1862533c529146d0e6e168839b07912956069871e834b069452a410382ee040a531c3df07c2181252ac04f05ca117c2f24a27897a040a507c5830afe115c51349d1876207c62b585a2809b01340f8878c923327542d2461d8ac6141a2f9c5f30dbd0e6632388ed065a0ad62d1822f141d053e10e831e820b164c1cc830707961974323865111da138c196837906f602642d285a3020a041c15a81d5094e053c120861d0c0d1c2e06986b587021ad20f8c7810e161c92063c4a30ef502661cf8a10809b07c402687f70132031a40bc60d0c81178e2b4858f0b41135e43884cf89421d1a063c74710e21ef406980c7113216c42d78811110e205c44e40c78f7a1d1c43880d3018e2742231c55709b613a2148c581099e169a0c4c5650aae15fa081c3b30b49031e1c082e30e3e06fc32f8189079102663a388710132274205dc3f70a5213ba04cc74710e2026444c85af135502663a387db0fee217c38d887110620b8c081888f0a3e0a443d1838314c6157c0f9865f0cc2198c33289271276280c306829d053213a427682610b0610d404c82850506162c2c484d907e2090c30c861f0bc616fc0418075018e02ea148c103111e147c17185750e8e0f0c3fb886110e224643b58385033a0f4432e866111da280c2518849012e16e43e3839f08c6299c14884d70a1a158c2d185a70b2212d4244887c89af103426b887d096a2952148c22f04a60944130829103c60a8c15380a705f925de2c8887c923315d41e1891910c21f1c03e816b02ce0c74071815312ee29b6046808505f929ae2b48a11149723ec2bf41038aea1d1c1e187f710e2040c3d18a4b03c61d1c430887109ea1f1c1fb8a6989462122532c2c70ae5292e171838314c619845018991109229942948a4b1129299e518889494cb0b8c531866114062644424886109de0fdc3e34a63904e06261cf889c8207218410f832709ea1f1c019843f054e0aa415b829105fa004c042815302ce03fa026c1f102061fac39d87cf009a06243d849d3923e0c4a0c4c5ad0b5616a4402886910e621bc1c082e3034e28c41e8886d0cbe06fc0c4871583c607dc514886a831326bc402404d8fd61cec1a685ad0b5616a4402886910e621bc0d3839f05c60f3c32e88ed142221b4511804c820707c44e981890e2902ee0a28103017524ae401892a8d6b1c7c1cf86b494c3176c134418981a616b42d585a90312226c3fa880f110a205e1cf871f0702069c35ac91f079506260c486b4823f047c24741898b56034c1718189102d297e32e88ed0b4d297651683ce94b723b45084a598ca61b3c205831709f617dc320400d801a1fc23f4c3a70752171a006c7e909de00341fb84a50fc9062638f8381037e197c1e483d1073e062252bc4d90a2a13a252ac5910b49294e1cf898a94a307cc2744a4f867a0d040c58123817a048a525ca31012d27360d3819d0ec51c560f889d30b5616a438a84a111091c562d581f113a61c5440b48bf83b6095a38ac1f113a61c5435a47a1927a15fa08fc11f098e122238ac9d30e2a1e8445f47b78586095a3d0c2e30f6e292c3d081e3147d1e863db82e314960d344e68a230b5620fc42087a110952936293859c949716ac3da87bf0f661e861cf85910976199c3d047b78f6e22fa524c4a1110522fe2d588bf05c616ac3d0865d094223b44448a1111051ede2d587b709422922523c531148d29260f18a3f0f69291e5118a41881a0cde2858337091d1ede52085ab139a1edc29886ea8f6f1edc52349cd85c616ac029852304d2061433187a1117f0e7c4e647a18b5216ac3d083cf13f2069c3da8763069a22fc07a83228f6f0b8c511840d069a1ed43df87b7034e0e7c28f83cf0cc2280c4af4a478f5a29161a6859c9483290c2518a409487288c4e0833712c129062d586ea947f0d341904a3d89421f4a51dc98b0fa128e62828a2b0a1528de20689c10a0a28ae162857293a71cb451589d292bf257c285493585b6157c22d8934946b0fa42754a338ac615fa518c39f145f0f24516c8d9142117060d481e703ea1702515c5ad0b521cbc3a4874507020e7c17183c90cba) (ReplayFast.packedGroup 6 0x1fbc025877306da1cb456e85ab001a1f942d487f5045a1fc428887f3081a2b22116c5ad0fbe134402587730b561fbc1b6872d0fca166c2d487f5045a1fcc16282df0f22085427b83f915d10b162d487f50ff216b43ef84d106ae1f041d285ab0fde0db439681a714b908b6268804b0ee60d5c3e083630f521f943fc85a90fea16b43ef88e313821e4411782df0459012e00687e509a2166c2d487f50a32147c3f987f1009628dc2d687df0b521fd4171825b09a2166c3fc85ab0fde1fb42c88ae11152192c26f86e3115a13ec0c881a70e5a0d941ac88d10f521f0456c83a505fe2a4427786c9062e083408080c5058a106c09b44fb89a21fe42d687df0b561fbc1e783a512ce1f0226fc5ab0fde23dc3fc404b8b521fd400685190fe6147c3f887e509a2166c2d587ef0ac6141420687ed09de0fe424987ea801b1f9426887f90b521fd42d687df0b561fbc4bd800d0f520d8c1b2834d0ee61cb43e082e3034e0e941e7865d11da2b1c564400d92f61f94268859b0ff216b43ef8509074a1f040068a410fe500362d687df0b521fd43f2897b09f60b8c26885ab0fde1fe428483a50f820d64396870f0dbe1afc1d383a909061bd43f087e70ad2163c2c0845f09be171c35686450c52257c006826104d208cc02585c301922962006c4d10b3616ac3f781f700191c3e3fc87e512f613ec2d687df0a120e943e08a030e1e1fcc2c785a90fea15a435488a90b561fbc26883590e5a0ea417184830b361bd43f3895f11a6013c46e800c92bf13442cd858b09b21fc427884ef03c60fe418b80d30fd5137e2c7856908be115c46984df133e1682284c5ad0fbe16a43fa87e512f613ec17184d10b361fe42d587ef0a120d6439688db0cba19844768a0314161c3e2d687df0b521fd417184d10b361034573895e8a131fd417187e50ff21f042c982ff159a2adc55c86bf0dbe28443f98a370fe207dc14885630a1208bc387832c956f164c203840d0fe615a455b4acd85fe164c1718acd079e1fcc330840d157113ee26885ab0fde1dcc1b6872d15d21fe42d687df09a20d5c3e083a50b2616ac2d487f51592101c20687f30ad22b1c37085f709f613645684ac7881a282e50887f292f713442d487f50b5a1f7c2d587ef0fda25ec171877306da2b924bdc6f7158e104c3f685ab141625ea573c4d1069a1ea41ab877315bf07dc56f497b8ff21644268859b0b521fd42d687df0b561fbc24d872d11fa0d643d487c1074a25ec325894f045e141c2b18afb0b4d25ee3fc85ad0fbe13442d587ef09361cb41ac87c1074a25ea563c7f90fda16442d584d10b3616a43fa85ad0fbe1fbc573836d06ca0d643b987a90f820e944bd8ab9874a192c354894f039a08bc5634a9d8c9625ee36f898a91a31e4416f836d06ca0d643b987a90f820bfc4bd88d1123e26e24b3c35915c91786127834080eb173c2f0807491ef2abc3f648e3842a28a23a9c0ed027d1a9635486df142113462d585ad0fbe16a43fc87f50fde167447b88e3153a1f042c987530fe615a435284d10fca12944b3872c89a315a42c9850f0a7a151c3f8877309b20b8c11c8ab909fa134446186bb0b01259e2d5848f0912045c26347538b5616b42d4859d0fea1f7c3f785270a6214cc3f887e50ee6129424f82e30e5a1fac23e80c501e603b43d4875303ee06844b34af981e211fc014813a953b16ac2d687df0b521fd42ce88f711c61fe43f78a9d0a621f942528b010e5a140c4e14a9d8a1e1fcc2b4858f0d4a122458084b50fca169c2a386e30dc21dcc456860d05c62be2352c7f30a1e1bdc203841115fa14f42a386ad0fe21dcc45684d905c60f3c26886a491c71fe43f78397074a1f0454e87f30ad21fe43f78397074a1f0454e87f30b1e0ea428786f711c61aec582840708222bf429e85470d521fc43b986df09b20b8c35284cb0b412c162c784830a1e1bd43f38489096a2c043f2853d0a8e1fc43b984d905c6160422f88d316071aa436f85a0960312944f4872c91c71fe43f78397074a1f0454e87f30b1e230c4768afd11c6122257ec7f30a1e1bdc203841109f614f426c87f0953b14c43f284a50e5a04644f48503068523de28787f90fde1fb424c87e50a7a14c42a387f10fe61dcc26c856905c623dc3e08afd072e2a743708aae95ff0fec4db481b88be206a54ec56909b216442fb8a9d09f92bf62b489b115f71b8c37088ad0c1a2be61e784d10b0123de2b48591074a08e447b89b094af07dc52b4acf959e197257bc49f0fd52bd628581db05892bce252872c8d4b1a942c04af1879e22f43644aef88b6148c2c04aed8abe15fa465c2ff11952bae250872c95d312843f546a58d4a13ea573c7ef15cb126c3964ae38d522b8636f8aae95bf2b643f84add89361fb256dc4a50fdd2b660f18a2895af142c16281db064d2b5629e84ee95a7083c1904ad191461fc2567c8ed13152b364df88bd079d2ae628c82e30ad22ae23dbc7b70ba92b2e171899095931224247818d098d2b1e28587f2958b14ec27843a387462b0e0cd83ca95830f342c1860d0cc52a161e5891f15091b4e100831685f7164c06c86d285df0bec17746d3871e0e943694abf85fe0e941974abd87ce108255cc58f04720e9455c4abb8baa0d041cb822f15730f3c27e85f70cc527c611789f08ca7102c329867891a713f427d823711a6)))) (q (q (ReplayFast.packedGroup 6 0x2b1a12ac86510ba1f3412a8b7110b10a4636f829084ab096c226809108a22d8c2cd896b04aa14325b0c25716c12de6077831e96ef03ac5b6481991be1fda381ca310fed172e1cf87f68883149c5b1430390ba0b8c1e486630c1a1984501865f127606fc32e88ed10321c0c22081f711ba0624189831b0b16269c1818305003a13a425c85cb0aba19f25b9c2e310ca0e945b9885916c6149c42a8b3716eb0e043fb4b7390ba2dc655287f696df1134227848890bb21742d4886096db0d2c1914b6b806e17742e34b69835217ba5b3c23906552cd61838b34888b082c10e844496cb07dc132494180ca25025b1c44d08a21412373c2ff074a1b9a1e3c19d078d2d861a080bd08890d7e1af832095e715a457987b50f3a2d7e16f87a095e715a45918af30f422d7c3cd4af387860b7c5798b5f89321e522bdc57b11011e862af8b150a221e825aec36312712cc65988ae096b7247c4574b5981d60c7a199c88b03ee1ee2195c3330b0e0caa025c251009604c419e4b578b221eca5aac51f1662295a5a9c8c311da137c2f184070c052d4632388ed133e2d3e4ec85a4969b0aec2b94b4b86b2270a5a4c0d30e8d0a4633086bf05220f3a509c78b14261eea5a3c7bb05c61dba5a2c78505c622125a1c809168312643ff4b3f8f0a1dec24c8782967b1eec50887b8947728ec3e94b3b9676147c291884296772234290884696730e043f74b378792247c465408182ca05a40528080966b0ebc37346cf81aa1b3a599c2e505a6194a598c5690f4116ee1f485ba931f05044c74b0d8c5209a23e0c3a5073e1f02568c18b067a078415f83c0957f07d40f385c28c230d4419f41ab8c2206aa55dc4d90b2608e428a84ff0d5a1aa42ec86df152f269c4df499f8b262afa30ec22f0c3924d61a68aba87bb0f744cf45bb83e624d2221c3dd0b750f1622183c4933f111c54b45678892159a49ac5231269174e22485d29037110c40d48a78b2e229a329c447133d13de10d84f68b77111c32943db87b616ea559c3df15651b0612d804c8d3f2c3434f44098a2210220ecc30d03b1189e00486c080af0bcc02b45138a26189a02ec54100b929de2c98ad094b30d5c52c455586da15523e3c0eb14ed1b0e43087c68ae310fc3614045808a15c2209c045082510460228410965f06a42e34b2d8a320b8c1304b2b8bb60c4a594c0ef042e0c92593c0a900d11356032813f084e135409d4125810a017c092813c964b04e423f813b01520fe40344b238f5a12643d9457b9086126443b43c58af60f12590c38100192c7e25284990e8e27a443e44f78a820ff427b4b1b849e2c6a58ec0f70d552c0e2c7856916062b3202bc21300ad2c2e5858277040a1aaa335c24f0cd5194e25d84b90ca52c6e295850a96330104022848e962f23b42d1493d8abe2c5449e899a881f01142074a1993da28640494b1583fa157c570411f8b3a14cc208811e962709242834b11830e0f02248c11d0921062e1a0818b06792c3e2af81fd0b7a2b82586c04100860d02585c277004e09f2584c56314952c1e03c8166960b093c283833d0682062c284456f8be21b7455743a78b1e0e9c2b785a280bb017410d827e81eb03d44a14b01875e262a57eca2d07992bee1cf800c9287085c4a14af78b5221ba579c80705be1e6a56dc59115b52ba62d685a9101d2b9e206842495cb16b434b4ae388fa11ec07383e294ff164c5408a7f0bcd2b8626c851109d12b7e481825895bb163c2684adb8ad22b8c5664ad1860e0ebc19a4acd89b2144427e4ac7958e2b34434849b10cd2b36250849710e92b1e39d873f09261cf22aac54700ca09fa1e2c81b0af21552155c1a9078a0de40e982ab11690a2633c82890b8d2ae61288340804b04e4012813c956f1e043c28a9b89261e0a542caa10e7e128c4344a6587022a1213dc009002608a2055c277015609ea52ec0d9019e1cea52cc533049e141c12785a914ca0cf2525c24f0a66141a51bc0cf06292886299859c94170b8c1e4497b86ba24922c4c38b06f503260fb830501920c5a273c58909cd25a6088834089b7136c54d46f589d6031437a49678ad213f2176c36705ee0bb44f68093068704541a1495f82222472335c535125d16ee2dd866b00a923ee1aa896891ef0d5408a813c91c704fc0bf813a8d4311f423d80c507ce1a82469c61b0b8d1fde00687f691a307b410086cf0b7e1fd606583148fe707b42e147f18a4a13ba3f6c1f709d906be0de81ae8237046c1a141af835e024a3f3c2ff06251f9646c86868fc70f9c23d47e1820212323c8ca4b0b45097617f88ad0c8a176412e83c88e1f14fc2ce425d865a097418946338c660c4a37bc51f03ee098237ac3e70901174e2b5856511fd145e22d85171335142616383c089f712341a082c3031e0f0226fc5110b1e15a42e944d18a222882204c5910ad21022162c0c508f908b610e87e2809709441a2400d8b561fbc268800d00961ea41b28af2809716ac268800d0fde137c396804b026211f457b404b801a16a43fa84d109be1cb41b687730a4616b43ef82e3058a1f0417f87f9074a164c2d5859b045a10543f786f7091e123420884b50096158c283822f065a19340c28adf04c1137e2d58adb001904862478489031a02f409042c58b56134400687ef06b22bca116c7ef09321fb2025c5a711f62bba006c4d10b56) (q (ReplayFast.packedGroup 6 0x204c3c788891136224417181f70e321dfc0c881a1008e1d4c3b64a0b8f0621d4403887b10ee0b8c0fb87190efe06440d080470ea61d822cfc0c70b0e1c9439f87490e5e1d1450a82e3062619044548a230c1a198439a8aef0b3e282a281c1190b3a140c247499593c226542ce89310b222904521c9e90a07140c5a54a419642201a50cc9e1018e29344f6859502322484208848e8b2b16542c7859110f127b63a4858f0e852656063899493c3031c1ac8995018e0d643a485910e7a163c3a1872f0e7e1b9439887370e4a166c2c285a90e8a0b8c4f0873b089a061445889ed0e82285428f88dd09d6011c1f383e915ce1cd24f6c73f14862892226c5870cc61904505844d062a0c4c3f480cd157d278606383590e4a16a43a287490b221cf42c787430b36290439a852313a61d0450a85da93a70ffc277499592fa1cba315c62b0d55011628680450a0d25e60728b1c92c7258c1c789788ff3204c1c087f88fd720141c087ea92c71f7c1c4875485430dfc14082a087ff10041ff842d885a254600a801707c5010e02080430675250642585470f1d144e4408513110516562ca8896927f078c27845958b2a21fa49bc2e303ee1c62063c0c71263025c0af8930811f023c49f42ed811e0bb2469c08f143106be04781ae8ab7023c2ad42ef811e0bba432c08f14f100560478014802f023c00b46c7811e27b234fc08f0d8d19ae047893686d3023c34f41c3811e070a049c08f012506c604781b081a72c2c3d140c78b26031c3ed858f112a034c3c6859110fa0da43358a6886d3164c06387db0b1e2254069878d049e164443e858510e20da423d811f10ca27ec35586c30fee0ffc44785b3160a2044568850f0702078c3504865818e0da441d80c701a61e342c987db069e2044438811f058a11f42c78895049e161c3fb839f07021c7c35a863b1152067432886610ed60de422780e505021e8c4ca86aa86d3031c44380c710e2129442c411f88f600cc23e40c78b56164c08f80c70f9e1f4c2d682550f85031e2d5858f018e220c08f84a110d90cde05680b304f9031e2c785930b22034c19b8a47023e2964063878086a712943e4411f823e16ac2c980d30ee2163c3eb85330b3a0da43e1847d018a1f4c0d38738823f16ac093858f0b26034c2c8833708fa219420a83530f1210441ab848f0082047a1a9c58f0b261644069833708fa049c43283530a661dce252878486a7034c23e80c50b3a12441a987750f0a069c35a877290cb21943eb87c911831034090486590ca1e2445dc845113f0d5c2ff486586ea16742488a410ef50dd629985310ef50cde3c1887914b21f42069c0d3066e223c18889a306ea218642c85210bb52176252888690b3212442ac85308f5176e2c2858708fa11ec06283e712a1034e06987790b261644069858f10aa12942d585da90ab16b440645db8b5a176a427c5ad0ffd176e3e1880715521ffa19bc33706ea176c23d4711894a21222edc3ff0d850cde06985910b26163c2d6880d0f86201c293859d066e10342d580d30b5a1ffc252880886eb176c2d683748bb70dd406985910b26163c40687c3100e20142518a470ffd0dd6438837513550afe2c282be89a3147c274437581a616cc40842bf8abe147c52842b9881a14c428540d389a2163c15c80d30b56220a069c4d104b616442c981270b0e0afc2d4837508f616ac43487d312922d1406985db11022a140fb851f09460c5c42086410a6210940c289e08bb7290c29384f31082078c2c383170bb62b2a262c8a90cc21f321bac4d10b220dd215fc4d10b220afc1bac5ab10e90afe26885930e220f9c26885850b0e0afc06985ab129222ec521888103ee147c4a842bf89a216ac4a4886908fa03143f7871f123e2a1a15cc4d10786096c2c885930b1e049c1888887112a21f41ba87db109e21c423e847b057204744fd848d067e094c26283c0857300cc1ba86ab04a20cf40c583c10d862b4415f82b907fe10fc152800a90a70fd4361484f96ea13444438587118222a433087cd107716bc44c480385c61bdc4f88a0a8f9b2a1c3fb47af8b5214c44234797894621ba3bfc587165609a2268c5910b26163c26484a5094213443bf886d10ce1f3c523883c8eff069c23e80c50e731ad43fb47198b0e274c1e846cf912a21f442489c1111d134644a887d0fb62aa44244459873e0e041e5408f90c2023c2d58852844f14cc4b1408f88b2126441d808f044d12461ab859c811f023c2a3894088b32dbc427445181b21c7a227c38d113d11360d482e707a10aae0cd82aa811f023c3bf444588b2160a047c08f10c1110611c84d086071b3c18d424391a6090a048c1910d81023e42e808f0f5e02443e685ad16e6200a048cb6f012109560d3870b0fed0246048884e844f126c39c409181221ce42d5849b10a502464328359011e1ebc2d585ad0b3a214c401850f0122215411385cb0605089e2d68803011e2c843d740918a7a126441d408f84b602440478441044e0d3451f8ad30646088c5b0422790ba023c220885910ca2dc43e6408f90ca16ac42982550f2e21742d6880305c6096c226844f10aa147c2af808f0f9a1c6442c8b630a6220ec22d85830d761224476884f14a61fda047c091011e0d3451f83230062089c0ed83c106790956226844f0b5609541a68a3f06461114073849101be) (ReplayFast.packedGroup 6 0x2aa2025c7bd0096153c3b581a10fee0e7c22c865d11da294c2d2887d096a27d2279c8ad0c8a13ca2a7c47101da247a025c8710f1a1ef409888950e3620c442f87390ed626a406280e901ba1aac025839716ea1fdc18086b50e3e17040cd81a90c7622a437186510cc2168c1bc8a99150e153a39cc8710e721ef24d4c8710f1a1ef438d883110be1fdc1d4887d023226a255ac52912211ea63d48a530f6526a624689a9098e06b40b247f5873e1702098c131110d13ce1c784f30fd32b4c18287f489e72a6457383cb0fd20f42098c811026213cc3fb839f156a03b43b5833f146a21f255ac471123d13ee1c28b1c867f046427d833e93c329d43cd44f390e213cc48cc49310f913ce09889190fee0e7c438878d09f20464247841113c22aa45bb8ab5067e25ac3b5822f03b606043d18701034204f416b8047083a106c1e684f30cc2223c501851503e6098a4f0c39f0f1a1c6c418885f018a1ef45ba871f0b820c0450586b513c218ec371819b035203a406e86510b460e9c04186ab06f215b431881cf05152466098891906461ef248cc13110be20c438d878d10e21fdc1d4887d0153046409d813901520da2098c81112320d2c43887f7073e247c09880ed0ed62cac32e88ed14a6169450cc9d510f9247e23e8870923320441a584930f1a21f408c87f70f7a124c43e871b1062217c1cf85c10dc624622e0c381060222b4322865714320f2a232c5a5099a0f2a211c7bd0fee0ea61c08a530dc622b4322845915320ea42e089ae85e7247c22c42e9840a09d417482f301250ce608a806506aa0bbc13e827f0672108c232866a8a7f14fc2a18881081222123e6c33f030306043e683c096fb0e141c0874e96f721dc579887a96e7081c10b869696df081c10b869296c7168c1d3856d0ca52d8646c845896af27143ef428f851e07821cdc301070211641cd816d03560e7c04e83c88bc300fc2f04b2f8a7213c2595c1a111e60f2c58ec9630f512c2e1c682d707912c16163804495f3087435947e985c21fa2573c195033e171a569cabf06052b0e1cf87ee87530ea4561430386060c4a565c8ed14a528664d7871f079207d450c45c18b821c7a155c2ab0791260e4c1876e9553037c07786aa950b2a1c48fc91f135d28e62938a3894f30e7c51ac8f311b2294a505c1ef1415286606682aa941726bc48f8a7493fb0c041c0839f06f61954328860f1152197436e831315320f2c5138abf165d27863b587398342036439c49dd840e085c355499592720c8c4ca83208847009c01a842293a721cc2c8886692ef25dc44e49c1818e2d5c3df49b7823227a457c83e4848700ec121433b86aa093c19d4401880226da176c24f05d9265601886aa92971584039829c86671aac128833c818f0ccc2d9894b0666031c3a3889d0b261f6c2c8887d023218441dd84c70919264e0e081b3012525c644d859110f5252e2d68332927f22242c888749073086c10486aa8fe704e409f811700be024a37fc6ff102a20e442187f30b8d0e861d082d5079114961718523030a1834130861d0a4924de2b1852490c303a406e86aa8513161c1bd8379028a051c0a185c3051121361aa83409043015c17989930d55200e12389708f9b021c0e446238c46124c24f883e8c47219c24c883c8bb701842ed45e180c2024a2edc1b7027d14961718aee86670ccc292889d0b261f6a292c54b018e0fa4113854b0a5a16ac292454b9296163c2c987d68a5b204c2c987c28a4b24c42c987710a4a164c28785270a5a14c43ea87d90f9207dc2ed854b0d4622b4543800c8a4b17842c987710b5216642c987d30fb214943ea81f70a3e24bc3e4849f0bb7176c3e745258b2614943ec45e18b261dc411786230a1e149c29687d50fb207dc17185e104c1188e2d4822f0b261dc43ec82e30c46164c3ec87710a4b149400646238faa07dc37b85e18c4606fc4d7800c8b3316642c985910fa10fa63a485930e550cce063833307d222743a3858f0b220d5444a89dd10f913161aa85e0804b0164012813b0d3e00c413a43e987d213142cac119091e12442c2c5330a8e1042262c0c714b227b21f4ca590b290cce19988110f1a0fa40638747113a164443e81190b1e2254188858716ea131444789a306261904458886110e220842a5c5850a95131641d80c70e8e161c5ba83ff10e213140f787a30f9a197c0df8315018a03643b581bb0fe305ac03e86c2898b161c262831287ff0ffc23d477f83421ad238cc49f10e11496543865f037e24fc4d743e9866622742c8858f112a20443c680c70e8e0c442c385b916ea149444789a30626190445883e88a97148451a43e990fa16144d988490a4213ac1f383e908f621c2292c89d0b1e22543f8852513fa00d444e88870b2221f42c7889513a621c42a5859f893e21222a5c9c11556094435543338b560cca226c8130b22201a199c9e1018e16a450c844d13da165408c859d091e152c20e813d0322167c199858f10261e3c44d893711210cce1888789101a224c19982e30e31167e2cf858f1261167e590880c889b28642d489e1132a167c281844c8ea71dd437d877915d21ffc40585bb0f2511364f085a9143226542cf8753089a2224439849310fd11362c3859110ce1e0c43a88070e12213440f887b10ee07dc2268313030a22a433088028ea716742878a0b0b22))) (q (ReplayFast.packedGroup 6 0x66c5b4443391e61fda01cc03900760caa201c0ef12d61a22017c02f0805107610e869287fb0e0412e43f1871a241458543e5912a2834323864b0cba1b7c38d88310b4a1fdc3618459085e06a45b1439b966a18742d1433b942221ea194c3af0fbd08fe1f884ea846f191c4768a96804b009449841c9883a1042025c025009621ca098c1fd0635012e01280968083083427a403388a62af2012c04b06aa00943bb803312fe1c3c52c8a45082227a42bd895b0c46220c434884110ea1e744a4853f0abe1a9c49d8512806700940258355006600fc02f8777008227d4127866b031608fa020c04b0066019420889e9110e01943114033804a012c1aa8033026203cc09d83251652010410383e308fd04c60258355004a00cc0988739110d04c61aa8119015227a44a3813081e3091c568403381be044409d40258096009401983550bfe296419440338096009452c80330b2a21d41aa88830b3a17fc2a18841110a14fc045c6a90dbe08da044c49f0f5900ce0258355004a00cc044859d04de0d04097847c8113012c01980650e2d00ce045804b06aa0094021870f006616742ff80890a8615ec19d8111022a072424c8845108e2bcc078839b0cb507261aa870f0bfe16742a1857b10f22dec43d83e501e315a4078813f0392015c1178acd0d521b7c04c800c80670d543878595082600cc31143e58d220e6e12382e886770d5409d894701c203c434884990cb500ce2a3867509aa00cc20243398b0a1672045c04b011600944b983550bfe188a012c025110d08de04c87ee81130d5408c80a9128e03844db4025902208dc025808906aa010c012824f0f7a21f43b589630976068424c884900ca14d419e88fb04fa0e5c0f182cb0d3e0f3409f865d0cbe031447681bf134e0c6211fcb05012508de025808906aa010c012887d092625cc4384025849e0d5408c89e913f60cec4a3802507c9022e1aa80a901ba022a058c56916bd02263de804b06aa022411b8065016208fc39c84130086225443e876b09b206841c7839b02221fdc1cf830114a61b8c36e86e1115a17c42fb83cd090a0b2c26f88990a8a0ce21cdc06506aa251c09d891d06d303c435543398672240c4a9423f80960d540588119046e01943e6813c8163012c11b806501120d5411f808b12e61ef444a887d10e2136423487f7060217cc529408980960d540218089046e0e6c209888f00ca0d542a08803084e10941fe8953022204f4058836887370d540328119027a06044ef423788222c7c424408980960d5402182370112223a045c355023202a44f4894701d20f92044c35500ca08fc2a0880309ee254a021c08901160f04021423f8222037409d4237882227a44b98622833f26bc31d88a90ca219841cd404b847e20243c2804b06b216744a4846f16ee1ddc3b188690fde067c29889f5153621020cfc385073e0b8c287870d10a2220c2b4809914d61b8c37088ad0bee18341e68581033e06542198aa7082a14f423088810d022b3411b85ce954f210420889e91537125443a446f847e1e1440487b500960d644a4846f149a275644081f70f532a143f7446f8f0a25244418b3915a61fba11fc04b047e2ddc3bb846f100a15bc3d489098926201a3bbc0f308f911be025823f0b522ddc522800d073e1ddc29887a908de262c37188ad121206841c283cd09261e041718af69213124c3af446f88de1e0a3d4ca4506b204644f485d5083a060409e4777847e1c5c4fa86228e2f10444f4862288df0e7c43c887b0ec2026417181a1070a242211fc23f00960d642ce8717100e11bc2988b4088df08fc025846f0e2e201c25d83590b3a143c57487ab0eea2034194853d101607dc26c87df0602178c37186dd0c8a24ec27583e708fe25cc0628963063111be02583590b3a08fc3d588050fbe0c0423785310adf127c3ff446f86b22ba42ce880d0ad20ca429e880b09b20ea440384690add0ea608c89e9080e137c35486df13aa178a194c411168627a4403423f80960d642ce871707521e0c11f849906e908fe02585a907521e2c38b87830ede1bb43bb83590b3a143c1948b3f0f1214f42b4878709b200344c1839f0602262c37186dd0dc2195c49d85f10bee0de458a846f159a0ac40ea823f0c32245c2df828b0402118a1d4c04b07521c5c1ac859d0f5213e454d87b309322a9a54dc04b06b20ea438b87a9149a16a4006839f153621dc477c87b03ee2a1242dc22f0ded1ea62d4885b168e00343d4839f0dc622b44b9874f16fa23ba54dc98b0dc622b43228a87142626ba520c3cb0cba197c47681bf134e0c4a42dc5a910b600341cf898b0dc622b454388f312e61da2470c4990eb5216e2d4887910f62904569800c8e2f0d6419f43a980960d642ce83a90f021c5c24f83748e2f1e0454d878906b216a43c5859d13d200342038411013214f437087170f0d0ea60258359075216742988a430c451c5e2fb84de8753238438b87131052215c3dc886d10f20ea400647178b52003438b87b1105b124c3d9471787022b4c57b887b0e2e20b442d83a895a70b8c51848e186b216a42ce8119015227a400680c5082210741cf813d03221ad45a388e11679012e025888693eb0d2c08c80a9091e2ae44d4c0df026303bc1f2404b902204c444a804b0696193c2a7873990fa170624988708a9f0d2c08c80a91572) (q (ReplayFast.packedGroup 6 0x45748001009200943e18775100a127c3ff8433101a0ae41178669129d0006024802501121dc43c083a5000206841ee876f06ca1e041d285a90f16066c25a84bb0f06167424f877b06ea24843c4878714221b842fb84df080e12220e6ca2d11e5066e3c085a90f160d941d2849f0ef6288c3c485690b4e1b8c4568484800302243a58025009200040cd84cd0ee212d425d8311074a07343c187e1133d000602480890e9600040cdc23f0edd000604480250ee20e943c080010f122adc24f877b0cd2066a0e6c6470cba07320cdc9cb133d00060448781004a1dc402483a50dda1df409385a90f1615a42d386e30dc222b432285d90bee113c4cf86e7020208f411d820d033606a423785c70ce617ec30a84930522043c2058001019a137c101895485a311a4235810e852313e420a8411091e2cfa106c311039b260c1e54089809200940e6820d074a0a4425a84bb01121214433866313ee18341e687b106ca16a42ce886f05a2143c171886d0a62293441e886b08b6160c2af879912d6107419043cd874a1214331860d0cbe06fc32e8647071e267c50686e711960404436822f10d626642d48527107a21bc49b850681130a4425d84b5074a06841ee85a905a202241b2859d079a224c24f87ae879b12ec1b2859d03420e941ee849f079a20fc2988878879b06841d282e3079e198c306865d0ca2191c25d83650b3a143c25e84b9088e12d409389f7079a29342988843102a062400684cb060e0e14271837b0b0605142ae898d021d0f361b2884507fa222c26585830abe1e7c4b58423064102261d287b90f662d1c1e7865d0b9e0222168c3a50472003429f88f285230e943338484841b073402480250f9e068410687a706ca16a43ec82e3001a0e143e083cd0cba23b450887d70b3a14c411bc49f0f910886171856914be0f3a106c1a101b21ad400641cd80920b441ef875f039a12d425d876113ee0e94106874f06ca16a43b484c30ece293451187650eb616ec3a6896b0d12053e077814e841b12d425d876113ee0e9417f83f10e9a08dc3b385a90ed20b8c1068765093e1d6c29885cf0c42216c497420d945208841068688846f0a4437941cd87be1d7c1688049046e1d3c1b285a90ed207343b38a23093e1d6a11bc75f0eae1d7437483a5046d130e2b4851914222a8c47488a688cf19a459a43df85a20e9402483df001a119c37185a514a612d4433823f0f622bdc3468a8688cf22b42d4886f150e08fc3d843df80920b4427483df0ada12ec233823f0f65119e17184b5074a119c323865d099a0f3a233c68100190ff6490858506ca1ee21efc4e9097612f425c844705a20e94024812705fe00341fe86e30b4617ac30e803909c62cd41d589bf0462119c2c683df08d620ac4fe44678aa2119c35886b9098611bc0fb82f28c3b0e041d282ff07e2192432381bf0c1e197438f87e706f60de454c80cd03ce154c31745eb87020e9417f83f1150e2a141f585650cba079c0fa86470ca2298c01c84e306f60de4002c0b900090a4617183a5141a15a428c864b052113a602482d1074a00342d286e309d20ff42b6c23f09fb16a43dd44e9874a169437185d909c6040418389bf115a0b8c54383cf032213a441687b912c20222274c0eb06ca04e20e6c3a50ad2169c37186e10bb217dc0e64433941a15a432586df0b4d0b4602480250f9e1d44012823f0f4e1f2c3e286f1001a1fd437182d10faa07dc54282e18b521f62168c5a90fb202645428ad90fad08fe0758365064508de00685a50fea1b8a024c0491021028611c8a1e80df08e459a40498f1a21c42498049111e0b442bd83a510e21c6c418812710fa127c424806f0cba191c4c284b5097a173c11f889480df0e94219404990e2124c16880250af60e9443881a10866197447686470cc61c6c418885f024e21f424f88490b0a225411b89bf16ce12e425e84cb0616168c1d3810f0ada17e42fe86010cfa2ac42f5806f05c20124050443790e21ef41eec38f01b22d6c1e542d18ed621c448c878d0af621c416880eb024e187433784b507ba127c504884887bb12f425c84b5111e21c438d8831074a225411c851509b2127c11f86490c9a192c49d81850bee1b7c27e84ff074e15b453984e909d6098421b82e107b908fe26c85150472120c4df8b6706160404087848b0bf2101c55884ff118a08fa337c88f074a21c438d8831090619bc44a849f109219a43544405880a00d421246a98dde1fda337c3a50a2a136411b8abb0d36127c205866f047e2ac4399423f83f208fa30ec3a501d6187425a87f713fe1e8c413868d8cba191c340c7e109c518761d2861c8cd3192c36f85a48447083c11186aa8c3b03ac4ff87f70f46199c4134607969e138a2e7c8ed0c8e10344cc81010569108e10e868a87cb276427142d18f1a0b4442f88310e3621c4211887c85a31e342bd83a510be20c438d88710f7a127c42483e5111e268c1688515141a136432481bf127618d423a84ea87cb0e9401283e485a3225420687f705fe0e941c089af05e62a143fa8b370c76066c0d486e305a2191c32885eb0d1a0ad42d28607017219a22cac40d13960ad615a832a87cb0f942c2c40d0a52299c57a8b2e8af700943ed454383e61adc46384f68a7f22f459a45138a5225b227bc2d707220f2226ac0d9115d1216479800c88df) (ReplayFast.packedGroup 6 0x2ce225808701662b7c19b41ad835a0004092836d0bfe15ba0dbc55f0f2100fe17f8483074a0db409383bd007e00320d6c049074a0494000836d093e28840d681a107ba06dc5ae8925033617fc32d41b78bfe1eb20d6c49f06da06dc4c481ac836f17fc3ad41ad86da127c24985ff035a1eb2042c36d0c46104c04241ad85fe0db42d481270bfe1c3c4238845108613640068381026e0264518863b0cba1b7417382d5135e0c7c1d1830f0dfd066e0778942810b01942a38675084e10f4042844a807f04dc31d865d0e3e11641e480c503220b2c09f8139007e09bc08087f30d921924325860f0dbe0de42d18281129904964388811024a229400041258f7a246402483a504ba1dac0008483033604943d1419b8e3620c442f82ff074a000409381b7111e1fdc1c081370c7619743f388af063e0f241e583a303da03342df81a9099a179c1568466826f0e0417f83a50c8e1944476899f06f6289c2d280b9094e20aa092c71b1062217c1d2838d024a18ec32e88af074603340cd4125871a127c1d288ed024a223c0fe87e71152198423241258c8e1b9c117899f020223b41c6884900ca1c7438d883110be0e9409384e50a821b3c092823b0fce22bc0f181fb018a033413c85bf026e17e40d6810f05de12f444c85690b4d0aae1c08459055626ba18fc0db0da50b761b08939124a1a4c5b78b78859b24e44928b290d2d0ae65548322836f08540db425d834210da0f5c449088e169a0dbc4f10a7616e20cdc38d0c76197445787e70792036c0f582dd059a22d2092c71b071a0e9431d88a90c8e19844cf86e707460f24117823d05960b742e382790bf6086c104810f016e1aaa044c5690f4102160db85db01ba0492024c57b00020db401287cf0bfe08da014c5330492142a000c029000201243bb87b4805300044348085005220243c280250fa60e9402487b506ca0224440819b0f3a25ac148894905c608fc441859d0a621fbc2078307070a0f241cc865c847f0e94261419b86ca20240cd88830b5208fc442419b906a2522044c3a5149a066c4414049800200a44048785009202244404049800220243c280250fa60e94014819b110616a451480491109066e2618948810b00a4241800110d220243c280250fa60e9409380851102066c3da83650b3a252428782e304ba1e744b587ef060e0fac14883850792197433186470ca223b4306832d065e0de41bd81890462040c145814510390a463b18a9313022be418f425d86ca20d4441823f944621042a189870ec5066e3c2808983ee16a43d48884810b00a400088090f0a00943e983a5129202143da8365149a130c441408590121e143e983a50986220c514804983c61ea2014c8870003000401480490eee1eaa024c089009200a401287c300020ca44b988070eea1f0c0cd85a908fa03144b1898b0dc61914465831b1016078c042419b900e20340cd8ae8811300a401287c3065200a43ba8025000201243bb87ab12e61f0c11f80c512c601a431d88cb0636202c0f18088847f11f40004089945213c440685370986203a034c64711da2d3c3644049902200a601280290ee20e94000804900d21e0c0068a3512e61d2a034c3a512e61ddc3a580890edd00a6014804900020094034800d0f8208fc4b9825d052228d43a780f306ca25bc18f88f9043a1a22148c7b301e60d944b7831f11f20874348425d84ba0a445298a350dc61d344568a7485231ecc3cd876110f20d9447e82d709ee16a4526850f0a62198c43d8877107e18342af89e284bb0c1c11c89bf08ce191c25d865d13c108fe3e887a7146a0d944c3875080d300a40248069001a0e041d2825d0dc6294c2d185eb0b5221ea042c9bd081e28e2034c029000200943e0808500d223d2042c9730ea101a632e88ed147500a60008777000225cc024802500521e9c1d280690cba191c4768607001901a6595874e80a30e945a84029804a00040248051074a25cc01485a9001a258c3b4825d0bd61b8c2d14029874a06841c783cb0cba197c32381bf133e22bc08080c5091e123423f84c7010a060c09b8029083601a2106c53d122101463e086f10f9625cc3a887c509e61b141c781a10796197c33281bf0fd208343eb85a90fb20b8c11f84b5097212f4244840d0f922bbc291845b0aca15ac50786790b8e10e402885e4847f29040f181f714521f52106c7c512e61d441c786f10796197c0df87e90c5a197432887cb09e61b8c27c85a5096a12244fb841115fe1a640e7800d0602282c1bc85a3074e2a22024c00100921ddc3de420396ea21f44c586e3115a0f2c0d0897480931e3402480250fb60e94188820303420e3c1e5865f037e268c3f3420392ea00020a7c76b01132dd40d083cb16a21972024c001080200944b987db05fe0e9418883710ed606841c783cb0cba197c32381bf133e0c5408080c51649000601280010f860ca40248001100a1dd401287c301121eac1b28ae9040612d425d880713ee167428787df041a20345268a230ea625ac0a78696841b12d411c85691546284453b86e1020217dc24584070a01080e01287c306ca16742d286e10bee127c3ff853112422034220880a833715a44d885190dc61b842ec85f7114d02260008025009202243ba87c3096a12ec4038ae90986066c4068a090ffd066e24f88048113000440289090092))))) (q (q (q (ReplayFast.packedGroup 6 0x23b430685890b4a160c0a3817308ba11542e9429189ce11e208bc1170279097e02f813e842f093c022418b88a61082021c21704be093c021833d0682062c0888045058e024c52c884913ba14d4055425f9176225212ac291008629344248255149a097c192825312d2088a148c895155a211210ec21d04161aaa12fc1c3027204fc08a85e084ab037c554822304a22b420e3c00d0b5622542a781c6842f046405489e9128e26a20e3c49510f9066e4b582b8825707cc2af8b30809b27743c6400d825600343c283c308e200fc3da804d03c6221c1b18320825b068c2f3400d82560034443411d8c8e23b41cd400d82560f0c238803f0f6a04740f18a3f0fa604b4012873f04b6003418385a9110a2d1411f88830d8206441e7865d0c8e138c2e884a3020221d44b08840825b2b0c095c3c3004a11c401f812b09421ca2095c4a1078600943a384a107860094096834d0e560d8c392812b001a16a43a282e308e2066c048c091079d066e11f87430cba191c47684e314a6040439e8961144904b608e81e3064104ae1e18025073e2baa08ec3c308e2013207ac11d09190136012819b04aa0ab410b80f502aa071c57d804d025a04ac16f8948825704ac3e985a9110a0e440ce83cb0cba23b4328864704b61fbc1838b35075a0de41e3809913a20dec2d28285028e0904103c3f30ce2187a096c36312b61e72095c30f14b216a43ce8883110a0e4416f870282530b0446440f5842e0ab412a876315f604a45ae836301ea1a3a094c2ad04aa085c0cd8025025204b43e9878505ae2b1c25184970256209c006412b908219743308a03040e0404095825f04721c1a103c8ed0c8e2d9c4418aa1056904b61a681a9147e2a4c0ed818b067a0f0404381cb009904a63c2879d0b52081c4428b45069a1f4c11f88830946125c4208aa10a26220428f8291079e04a409682690c42191c47682b485231974330864711da280c15a812b04d1085e1568886840f25ac14840c3864a085c10389dd0c5604744fd80c305862c4218ec1eb14fe2ac4390430f8692256a181c981132a1e3216ec98113290ab6250819a84ab066c01f8832844f02f43db89fa8337009411387450b52066a106c2550419089e01f819b004a1cfc3948ac7093e1cd44bf8725055a1d0416e8227147e1c94395823f11821d0a16ec97f0e4a06a4395823f0e8614c42068ad6855b1c94490834d0e56161412ec23f0e8509565ae87c6844f147c17180250e7e0c740188a230e8608fc2b484d916621cac2af872704161f1c3578723017a068449a420d86c60c8a0d4c34d0645066e0128746807f009401f880912521cba059c5df0d0900fe01f80b315ee02cc4348025007e06a43af819b001906a601f8afb02aa02cc43480250e76069c01f800d0fd6116432e88ed0132168c436856303521e040828a4b0f9d06a643481a708b21974476809910da1c54542413794aa0e7c4548661089d02ce09b803f129200fc57d8025026e1cfc386885101661fbc52a8a65060218ec0d181970ca223b41bd89d10b4a129c2f7869511d504de12a803f15f602cc01f80250e5a066c39181370405066e52e877e826f055410681e3044e23c43a081ed03361c7c09b863a83371b94398873701b603342e285c30bfa0974371898b144e27440cd810f0b8e1cac0d482e715e10976180825c844f078c3928a1515a628a43a1420d935e2a1431d8725026f23b409b819b0e55080e2d48744826f2b2c09b419b9422168c584874281672c8401fc0250e8e221c12a8870804b00fc01287bf012e1ddc4394025804a00fc444819b0166080c12d836d029e167443f84991281080e10185a91135080e3c787f90fba204c17f82e312e61db40d083d10cbe06fc465889104060834425420385c606841e88661140619743238663082a080c0f18a29112e104411c84990662286c43f42038406225c2938524840708e4596419b807e2272059c03f0d79022e50e8378807f066c01f8809004a0004101836d044e16a419c814f11062214059887510821c3c440808b08110aae1c783c907960e8404e8085832a021213cc205049209e20cdc03f0002080c155819b0f690aae012800104060db42d48a21007e220c442886910121f4c1d2870d10a2049c17f87ef024b0e0404c8a310dc60b9c16a88ad0c8a195c1e5831502da0492101c03f110d066e1b68b5d03362494359412581b206aa01fc125007e000401282ab100e080c1b682270b520ce40598b4285570004101836d029d080e4088125807e0004012812504060db411385a90672053c0598777164509be4798a350cba21e452d887a8407080c3bb803e8307060c2634203824a1ef20d6c15509f5049601f8001004a04941b682270b520ce40a780b3035a0e944b9820311ea1974476898b074a23d432e88ed0b520cec43c420391c225cc3b041ad8fa212643e440b386da01942a38675084e0fd4059414f86722b22092c03f0af60e94101857b074a00fc4b9814e810b179c2e388d10605012648a876b0f7a08445ac403f800206b416e81ad000204941b685a910de288443685690672012440283a50f6209bc000812506da16a451081ad004a1d7c01f808484df23d432e864711da267c2d389b1020212d42458866807f06b4000812506da1ec44028049004a16743f5803e84bb22b432286570555) (ReplayFast.packedGroup 6 0x21f432e88ed01ea093c15c80c281eb284444a402b8056008c07a800d0b2628f207ac02b01ea164c2d587da81eb00ac01182e3024e11c415687db074a08fc44a807b10fa1fdc3608191079e197432388ed166a168c117815a80f7125c011402b8046010c4d585cb008601ec38e858f112a25dc2c8802305c6049c238802b0d8206440d883cf04a6197c49d80f50f460afc25186ce81eb1c740d8825309a603d410e8327051e241a015c07b0046010c4bb858f112a172c3fb8587024e11c43b589f9070a128c32e865f1092194449d8aab06f20a040a8888f057e1e8c10e832701fe00ac153415184462a4203dc5cb001a010c01182e3024e11c438e807b020605443b586c1032206c41e782530cba23b42d1815b8ac629a4206850c82a3010c2e5807b02061fdc01189f90946197442488ed081a180c2d241038046024624b887c80f7172c021802305c6049c23888950fee026437188ad0121010e01182ad069a163c03d85ab1446010c375407b8b562922021c4a30047008c063858f0b26010c03d87bd01af1e9c3dc8359138101ee02180230b2601ec2a587db06ca16ac51182370fa501ee02180230b1e01ec4bb80b38a9e225203dc02300860d2c2c8858f00f5010e01185930e56031c3948747069a16ac39f849f008501ee2d583c316ee01ec08c89f3148a123c4fa8181016501ee43c8875093e20bc03d40b3839204f203dc8fd10f9010e4f6874714461cd2011c5cb004601ec021865d0cbe194447681bf055a1fdc3a3878d114a1ef41c080b2808701ec0118043001a13242e582ad013b1f6c3fb8049070211641e483a1013a049203dc0d70786010c1de80230b960ab400687f70e8e1c743b583070376040c32e86470ca223b459a85a3045e158c0b880eb02d605940a0837b06fe0e0c14087a3139e25bc03d80e302a20a7c164809282071fdc2ba88a1150e1ef407587f081af010c15687da80f7218403d40b9860e138c4e880a70206187c2e4837b0172043a01cc6470ca223b401c81eb15ce186c04c80a7860e0cb459a40238086172c15687db0fee1c6c418885f060e0e1401180a70cba197c323865111da182459a84e306f20dec4e880990b46075405c8553028e090430c861b122e16fc31c8ae7051601c425980d702c1029e01187f7070a0ab42e583c90796056c0244023855a010c3ed87f70b960e1417183c90cba23b42d18171060e19441bd814706f20a0432384e301722cd411f80a7004505c615685eb0f79029e28f81708047055444780230f46087c27a82a70546029c2b840238cba23b42d28231045e0c1c42f88310e36008c24386ce82e3172c3fb838505c60f2432e88ed0b4a12d415680430fb6191c271823f112a217c418871b03f221241e3848710f905be47681f082db23b4323817302e2269c197415b832a0b541c780d90086172c15687db0e36217c17f82fb115e2b9c31d86450bf6186c32382d10dce23b4508824103ae163206dc3ed0aba0a42024c78d0e8e22943de40438b960f3402180490cba197c32888ed037e056c5ba80b3860a0ab43fb871b10620c0438f89af0b4a0de41bd80db03a602ca0adc2ad0ed62ddc3de404980922dd42e580490086003426482ad07920b9c16a812587961fdc38d885f02d901261e68043055a01240ad87bc8093049402183cd0b960ab41e482df00921e8a0b6c1ab02de0c042d28a1d02d9056e5bb83910e01049602183cd001a13242e582ad0fee1e3438d883110be1dac5bb87bd07022a1c0cf83010cba197c0f381f50ca223b40df837b0b4a0c14059c173077d010e1e682ad0166049432e865f11da06fc3fb8099008611443de41598a5624b2092c3cd035a172c1e482df0796065404e80b3001a132415687f70e3620c442f87a3061e1ef418080d9024a0c5444a863b0c86093c32888ed06f6168c0ad814702b2158c2bb85790ba6239c21d83ed111d06b60aa83850e0206b41a5822c8167172c15687f70f1a0e1417183c90cbe06fc22887f7070a172c19283cd001a132415683c30f7a0d2c0e3837504aa02cc44743cd855a1d1a0b7c3cb079202740b74085871e0212095c2db025502862cb80a086b30d6428141ad878606b2034c0c700d101460638050878f164c2e743b58a222cc21d5cafb111109be1cf826e874f0ed41f543a387c2136a1b0c51112790b361b082cc8143145405042e980220ba21cdc58f08810e6606386c8805f10fc017439196ee0d2c5b6892508050dd63d187bd0696066a182c0cd060a0c52116c96b0642249411641a383460b9c1e7404386c20f0c0e3804280f705ac03d86aa86770e9419d88ae825b065c0964085915a19141e483cb05ce0b540424371942223a420442ad8b560032059c1f305ae0e7c28f855f104e197c3308663124e280c30682d9053a09a42c18071086a00dc05984608047197447685a30aca197c29182ad00461584455425d8e8a0974395433b80d218ea19cc5d902022d9a0b7c16f03550cde0cb8a8c83f30c1c17183c90cba197c33186470ca223b449d860d03122cd41d584e306f20dec2d185a50462040c25380b903f215742af85cc83f3276c2c181f908ba11542b3432d86f2075412043298a4e29ec514412b8a3204aa092c301073e0492192c2e3145d0b061cf838515f90ae61a080bd13290ad64eb862a855b1e4432e86630ca2)) (q (ReplayFast.packedGroup 6 0x7f405887a30fb61fdc1c08085112a14d413c82450596070c4dc865d0cbe191c0df84e30dae22ba042c001001a1ef43a380e300b200e406383c3004a2bfc46b86ab00821e340f1808b111e02c43ed83a50fee0e04264885f0e3620c404c8a310dc60b9c16a88ad010a0492020c7bd134607bc1fc80410f45022e2a0891a80b300343a380010f7a038c02c8b75011603c43c687f7014e0e7c18087db013a056444a897301321dac37188ad0c8a195c1e5837b02ae22ba04ec00d0002038c3de805916ea03c43c68747018e022c05387db0fee0e7c0e7857500721c6c41887a3114207ec16f865d1462191c32888ed0172138c4e8809c81e300343a380e300021ef406380590116073c5ba80390e3620c40f789730fee1dac1cf8301150e197432888ed06f20dec4e885a30aa60a2c0a28abf0c59029e006803903c61d1c1e1835501e1022e20088d70d55016601c81e3001a1d1c00087bd018e0f0c071885f0e3620c444789a303fa08040f6878d0f46235c4b9876b071e1fdc1cf80590fb60214371809913a2022c323865109c602e404ec0a7021a29ba045c63b0cba0aaa02cc8490e3a04141aa887d081e0dc444a824f109a045409b805900ae09d404982bb008900e600680010f7a1d1c06383c3004a20ec000800d0f7a04b412d808b0fb60e9406383c30e8e009426487f7070226bc179863b115223b433089d100720272045c00d0e8e038c00087bd018e0f0c01288d70e3a04b41aa808b15fe019435580f502a22264058888f0a82200a0a8c54505de240a058c00d0e8e019407180010f7a031c1e1802511ae2bfc355824706aa03d417487a301620cfc44a82170a120cca07ac1b511ed022e096800d0e8e038c00087bd11ae041420780f516ea100458d86ab112a091c1048ac503c2226414085cb0fee0c04045809881eb00343a38001078603d40a8889881eb1ef406380f482a304b42e5800d111e1d1c07183c3020a103c43e884906aa235c1b88895049e213408a811f026f0ccc1e082c70a1904b600680010f1a1ef406383c30e8e00943fb8a85107504164f48119098a1042081c03507c503d62d7802481c700343a380010f7a031c1e1802501af21c4001883a8057031c021400d8002003401583c30086163c2c980d68057031c1e18042801b0004394800d0e4a038c4be80c7055a1cec2d5873f00561cac23e80c5115e18ec4768a530e59038e000872912fa000400687250e52031c156873b00561cf439580c7007b00f423e402b913e0d5c015403d818a0cea006c729007a25f406382ad0e7616a43a282e30b561cfc0718743020603d4291800c82072a1c39640f58cc618343308a0301ea158c19440f595de003201ec5a904b6285401e40e395a61cb201ec745150a1cb2006c8a30e690006188800d000200f443887770e8d01ee28f81f30abe257427b403d86ca1cec23e83650b561cfc1b18725069a03e4391820303421cac1d283e905c60f3c32e864711da0e943968a7909c616944ec873c8047158c11786da80030c44006803d004600f43bb80008097157c0f9865f0cc2198c49d8a030c1a13b413484170b050006188800d007a00041e187cf0b26010a01ec0010622003439d8747007a1c9451085a9041a1c8c39685ab0e7e053c137403d8e560e9402587430b521d141718a4d0b3a16ac3a0850f0a621cfc39a845b132e1c8c0d083cf0cc618342c1855f0e4e25ac01e404b89f216a412e40018622003403d802300f60004188800d07861ddc3c08a590b5621b42c7804a80f700043a387250bfe00ae39a85ab0e7e053c24c873c80030c44006802b0002008e3bb8870800300ac12d8311001a0f0c03d85ab00021ddc436802313a501ee1e1858f008716ac012402b8622003439d874715f616ac39f802b0e8616a43a282e3132e16745118a4d0e46143c39a87410342116c021803d807a11f2021c96b0e4e1c042af8ac0807b03ec07386ae8057080c2d5873f05c6265c39181a105821cb200dc03d007613fa006c00d0b1e164c00d87bd0e8e25dc44a854f0fb5006e00685930b22163c00184fd003616a43a2887b1126008e5218a44801b0ab400188990b5e003200dc2e10fb5000e00d80c7055a172c01187f70e36217c52a870b070204dc180863b033a065c32888ed06f20dec4e885a30b4a129c09685650005006e00d80231066006c2d587bc803715d4021807b00561e343ed801b01c61dac18180f50dc622b44508211064e040c4838b4d10c903d6011804300f600ac3c687db0b26006c071876b06061fdc27c83a513a2168c2b180f50f46040e1088327120e054458940f58fee0e9442f871b0aea0a4c1c188a1020a197419b86470ca2186c05340e3803613e407a8483008601ec3ed8593001a13241d2802300561fdc18389f9070a1974323865111da0eb41bd89d10b4a051c10380a6803703d4241804300f61f6c2c983a5004600ac3c6885f10621c6c2ba889502061dac18184a30fee026437186e1115a17642fb81a31142138c1d68b350422038c11d823d0c7a17bc00d86730d56102c0ad84df111d056e10884f102a309cc4324103808601ec44a87db074a008c3fb809911b227e207ac04300f6040a061c593162d01ee01582ad0b26152c3b8853312c9010e011804300561e341a482dd0ed606742e5830f0f460b7c1e1807b079e) (q (ReplayFast.packedGroup 6 0x2940b2403b83fa276a01cc001012d009e05781ca8047147c0f982608033079411981d8802f20c438d885f0d8610bc47f4013808e062a006c3a309d500160fd831a8003000c0008855000900060018871000226ac06b8003801a000c002897f020900360428004800700140008127078616ac00180130b52005c5648407081a00343c287710f121e2c1d2801912420dbc4cb874b039a1fda00cc78b0f121e1c35284de801b001400188a3000216ac00280130b52005c564840d001a152c20387c100320b8c46d87f70cba191c4768a5b0b4a0f943eb4019911a1f640338892801b003444240178006004c00285a90b56000452380190f0a1e243c581a7002e1dbc2e587f716c2284200bc34d035223e400b80fb0ced00660018005114600042d585a90b96006401387f7026e0b8c46d865d0cbe23b40df8099167a054444540198006172c00285ab0b5200044cb834d035223e407d8023002e006401c867e802f26d400b4039932e0b8c46d865d11da28443b3868b12d61e7c3f1807a804700044e68885168a220c3b182c10fed004e01185ab00261e143c180010fee260c0784013800600140098531122216ac2d48001004600ec2e5803900020b8c46d865d11da262c2d48023024a1fda01cc5ab0b52008c01340138b56001400185a90002008c09384130026172c01c87850f061e243c589b10dc622b44c18686807300040138039007704dc3fb403980020b8c46d865d11da262c5088878804f22144ea87b48047001400185ab0002049c02985990072009c2d487c1004600ec24d887b156a126c17188db0cc2280c32e816f11da191c33288770e12207c17181a70786147c545831d012a013c0d28051116e01ac3cd81e3054e0aa415b82fc807700043e887d905c62b3c46d40238002049c002800300a616ac01c80270f8216a443a8b450fa6008c1e789971399008e084865d0c8e030c011832a80731e1424d8782804f16a400189970002049c00280030826004c02985990b56273401387c1007200ec43d889302122a745b3403b85c608fc46d885710f220a43898059111500e63e887d90fae12ec11040278b3221d4386882310a20eac4428b4511021f4c02c83ce802714f4013400d910608fc3e940038b560f0c0068003007600fa006c5ab000a00342d480010072022c01e88690f9e2bdc1d2859305c6236c32e864711da1652001c005001a00e40008127069a28fc57d81a9148a16a44908a230062143c00980ff00062bdc435886d153e0b8c2b4858f036e1e62001c003055a163c4494013869a004c113400d800216ac08e803915f616a4006810d055a0b8c43388db0976199a042c11f08f60fd4216406795761ff425a86ad06721232013c3f9084a107c0568067004e246a02cc51f0cba1984331864711da030c0b78a030c1a17442b28a8b0612269c18585c3097e13042e386790aba1112029ca3f069a06a45118a4f117e0d34527808d0586048c2ea403d811604b201cc0530f01001601c83ff000a00e423e80c508f600f43de87f706020e041cf8001005e02c418a86b50ed618ec0c8898f02cd00f60008005109200f442e404b828612f44d38588807b00142d78899000621c41ff8001000a16bc44c800310e2265c3b5847b0e3a016401787f7073e27e432e88ed1422225401e87a312d6082c15382a903be2d3428382730a9900f6002803d0b5e22640018871132e1dac23d89bb0fee0e7c00089f90cc6183432f893b0cba19441c2842f1092223c28e83e70e3a01640e7885f0e3620c416f855f009613b42c1878d03fe117405c808482af0c3437e4085851202143ed40f1873e056205cc34901e1014616b81f3116d00f600288490002127443e4039800a212400084a310e10016000800502ae00e42d5814f06ae056c2e587f701720e0401e86870cba01441a9403d818e00f43e9415b800a0d8c2d5814f0071001600283ff02ad00ee001803b0559055e2d480010b56056a096c86d10de08fc3e74005800a00042d587730ef5014e00185a90f1500fe3d880c7007d00162d480048077031c27e4005800200e42e585ab0fee001409b803b0f5a210c42081f7025900ee1718053094a1ed40ab8880800b2cec0ad8997000a2104423875b11e6197401d87c90b26021201dc9970eb6210c58c834d08f601641f3896b00f61e52002c005094a2212002c997094a0b8c02989cd079e19845018267007622dc0f1888110461d8c1c28005147e1f4a0adc15b0f2e000c2528868800b0c1c1d382e300a626e432e86610cc6012c323865114061834271837906f62a2c0e881890009056e41e8003108d00e601c800082b31f94529403f807e1ec20abc1f70a4229840a8c1f7135d04de3dd8885142604b60d382f2824b21dc47787b2807316ac01c411d927e0ab4434410d801a0ab443741058786041406385ab007d04163d8800309f903d607d80e70d5503c647c899481c700bc24040b98f5a12943da40398072210401c849b107d02c60ce80cf0d69029e2c9811c813b031c01f408b80060ab42c987d8810b23b4323860680b3047c571401981f6039c00c4039894a127443a400d93a6000c4b840018786000400687bd0e8e031c0128039107501060708368807300e40f1800d0e8e00043de80c707860094071871d00b2235c57f86ab00821e34032808b111e) (ReplayFast.packedGroup 6 0x4b40a68a11094e0a1c2b181b50cfa08bc300810f0669061e250887080d318ec034887c82e705cc0c381a5044625ec0e3417383ca143c0d2821f0432078c31287f704461e343d1884902e614e444c82db03fe068c3ed41ff860e0ebc11c882483470d1c0d18a7083cb069410783ff09de040c00a897b07ee21c40e38848834b0ffc3128001034a079401cc5ad007107c61ff80bf0e3221220f2c6c309ea0fdc42483ff0c4a00044088871093e02fa0f0c9e50ed502d642480b5038f128c3a341a58c4a00040d2890d140223c440841a58c4a00040e3890d07fe0694190835f06ba1e341eb86c0834b1fdc312800110221dd43e18ae9154a06920e3c6250002071c53e8a3f1021071e3128001121902d605a81ea838b16b4438418787fe21c20c1c191091105fe431885f000216b44004175871607c20b6c59302d904861b3812081fb06e407e403b8abe00ea013c545004d054e1b381fe816b070405a414d8b262a52096c5931201001e1a88006802316c400841058992131a07dc1c502e9037e2db8174817f16cc0ba40118b5e0042057c19102a102a62d685ab0021029e2d58174813b16ac082402785f207d2012c0011261004600880010056185c00880c7004a000430581748023204c4088ae9018e009404e87f700220ffc405806b004618ec320877511622c540be81c706ae1f0c1d780a6802305d406380251022027401387f700221d5439780cf0602204c1ff880b062a18ec054849b100e1cbc4098ae916a6129407d87fe81531f0c05483af00d2201a013c027070e1fda013c9630023031c012809d0f261fdc0ba88130e5e24ac03e847d004e03944e4814d056e271c00880df02ce030405f8187015d037e0ba88130306037c0bf80af891a0d1405488068023054c00880af02cd04860f2812c8133064409040558862015404c8460832b06540f041ff8382097a0fdc18b069e23340fcc11f036107d61b389ac8187030c24040e78322039a0f8c157001d07b602f813c83d7047c04941e786020e2418941e58362017c08f4131872604c20efc101034105d60ba888683bb0d9c1e98343011d076608a801083af0e2418c41d387ee2b520bac88900021de204dc23905fe031c1988a0d02ea146c5b282af01362daa05ac2f7016904761ae864e800f001c08e40c3800e030a081c007020506de00381b683a3001c4c9408f800e023a0e7c00711a506be00381ae834f001c0d341cd800e254a0e5c0070855047e00386c681bf001c34f4093800e19aa008c0070125003e1c580de800f0044003800f0e3a047c57240fb948e03ea053c0a701f5072658980fa838f288407d41c3963603ea0ddcab901f506de17680fa836b239c07d41b1940a03ea0d6c33301f5011602280fa835726cc07d41a9944603ea0d3c55b01f502ee05d80fa834b28a407d41a389f2189a0d0c96101f5067e12980fa833b093407d4197849203ea0cac25101f5064620680fa8317093c07d41818a5603ea0bec53301f505de29a80fa82e714a407d417189f20af20b7c4f904ad058627c825882b7143407d41598a0e03ea0a8c50b01f5053e28280fa828b13e42a4413789f21042096c52f01f5047e0088007001e047a092c8cf11662c52091c38909a9034606886d2823f000433d411d80ca04644f389451325044e22f82e50b0504160638104821b08244ab410980ca0d9c13f41058b5a009207dc0fb0b5a2252025c3b3009503ee07d880c808716b402140fd81da05aa07dc001112d008e2af851f00462944351864516ad008e40884d9101a157c28f82db0e5e07bc5ab8641030a18344c880230ffe08bc51986da81e7147403d40f1818e0c0430240ef83de0b6c18c863f0539039e089848e81bf0dec1bc8143028a1d6206bc0f306d60c8a061c3fb07ea254205ec4a50e5d02c63ff80a509461cba056c4a50ffd027604e88128153237c3e140a5814a16ac1b28025089a02a429640a581be03bc34b85ab102600942c7844d0a5a20341288b4a813319b4341409787660dec0b985a480d70c040fe8387062500e62d5809d13dd00ae000803910e500a61d883790566168a013c81115d20ffc0358031004e025c115402783c601ac3d5802b1016009c489872f01321ffc06282050f2620441ab87c312aa19044588b15101a00a420680ac812f009c40580990ffe01ac3d5803103c6025c1028697017a03843978811014a20344b080ad900e126c3bc40a589b21444350409990220ffc035803103c6202c04c827b0eea14743d580c7018a1be43fd80a501da1cbc3ef8301062e18ec32088ed030a22c44c8846302be022c2ae85770b422ccc3bc40a58f56031c02180fc813300ac1b6872f094a1de2015c02b102217fc3ff85ab1012053c24c8806812f01ac3d58031040a1a5c072896280570ffc013c57500d600c4005822904f6077401580ed125601f440885ab054a29b40a9802702cd00ae3d580fd00562042046c319121e162c268406b83c603cc035803101ce1a5c107820b03b61e4c03d87751506202c2af872f1022147c04686a3121e18a435f89910afe1ffc2b186db12b22032046c51f01171f8c276407b95d22042035c0e716e5008e16d802280cf230c4768add13e2284202cc0f701ca1a5a029c0010f4616b43c9405182d605f40a9403f82ee0e62006c4af095611dc006403d82d2)))) (q (q (ReplayFast.packedGroup 6 0x243c46188ed00421afc26f85a1078a12dc037407780c601dc03180350f7a212407c8853090101de4cb85ad0f5501be2b4840b0ce601bc4cd857f013e05bc1db8a1080df15642b084430b4100d601a80638df621c202ec6411162022a01ac0350b5a0174001841501da038c07e405d80ba017e252874680b316c444c4051800a1f6a01ac05d004e00d43d5847d102201640768003101603cc574815f08b6157c01183610eea05f40e487df0ac601ac40b857c806b03e424080f900ba017c46a80351256000c037843f1172014202fc2cd0179017605f80a71021015e0ce81f4804306641db802080a706442fa4021820e05b425e817a803b00740108264809b1534094403d82ee02ba014c191034212240c68104804f014c3d2400f860e003a00bc78d06b623e449c804d01ea2392002c143017e00143c681570172135a002c00500221ef2002c89d0f1a055c00b8029028600f402b8871045e0d3c3a38899004e02fc002805d056a21f40018adb111d01763c68143017e017443e8213069e01dc0b4405d807a08bc3c68143069e00a400b84990976212402e8b03111d009e1258057113221c41a78747000a009c0d783d8804f1e8c3de876b0e8e1fdc0678026807b050c0ab803d10e2015e3a38045894202fa01ec0450f1a050c014801702ae1d1c01e834f067900f63de8011000b1ef43fb8301023e0e5c44c805f0dc61b743228657127600143d1805707121dac0de807902d600f44bc8141040a0a8202bc30106f6050401e8a370ed500f60de8b06800b1fdc180811f012a0e5c1a7871b10620e1c58a837b111e0504002876b037a059c01e80a3021a25e2002c3870602033c0028174804f009c02b405f872e284444e40458f1a011405c8870808b055c3a3878d02860d3c022804d13f60242022ca7d028500a60a180170f1a0be417888990f4601141358a7d005101163c68017011e0bc43d182f911320d3c08d804500531ef401480578006223a022c04d14f900a61888b150d46191401487f6802f050c3c68045002e2122022c34f031605dc0d8834f0776047c0478062802f1e341a781b10f1a1054043888f00ae017c02287a301721fdc44e811f012a0e5c44787bd018e0c041c38029002e18ea014c06b0f79005e32888ed06f20dec01480970b4a0a1c2538016810f0d3c0c581b1030202dc08f88390155015e0ab88710f1a017c02287a30fee062c02b87bd069e125443e89fb1329015e438830103fa0e1c05a85bd007501161a781f905e20d3c0c58057008a27ec3558821040a028c15440458316021c2ba804480bf1e3444c81570e8e017c40881fb1092129406f41578f1a001c0a1c05f1021048600087be81e3051c0a181a2812700043b6405f80022272013c30102fd001e2d6805f06aa212404981b9000e03b450b40078126096c0e98157009a1ef441c888f0242136402f8849000e21f4438846901e221840ed8205004e1e8c44c8b15036e1a6a078c0930372017c4248355142d024e12d81d302ae01343de8839111e048426c805f1092001c43e81e30ed61fdc049887108d2036408a80f10c75024e12d81d302ae01343de83011072223c02f8849024211c404980c5034a076c10280270f4605fc44c409383b2054c1dc809282af017c4248355022225140e8813c826f19143fb81158602075a02fc05f022a07040f5411583a60d5409f803102ae04540478111082a048405f81370b5a1aac0ee8902826f16d40908415026e2c7a0eec6ab041205120abc355128a07440ee400f82ae003a09ec0650279074e05f81d3048e092c0ec81d103c207942d68493034907962d6887c83c30d5408c81ed02d1077602f813c83b307441aa815303b204e20e9c35503ba09d402fc05f03d506de07887f6834b0104438417f870e2c3a090c18b06aa270c0d38087036e0484022c573008902be0cb80ae80ef0bd403b82a882d3047c34e81ce80ab183445884ed00aa160a08dc3bb0235053e11789c28253103c0a74103900a000443940b182520a92040c5d909c501be04086cb02d100562e180ba800706940e9820f002a01bc312800302fe040c058417f87fe01bc31280030df5040e2d6806e802b01bc0d2853d02fe13bc00a810283a701bc3128003121a0ffc0378625000600e20bfc1d300df01bc40880010c4905d60bf8174813705fc04d41cb82fe090a007c17f001d00360bf800c838f05fc1d1407582fe01d20e1c17f156506d60bf8a80834705fc47f417382fe10a20b7c17f0bdd020e0bf8082817705fc2e3406f8d860ffc05f806f09ad02d65a4887080df05cc31280bb016a06940f1816f0fee1f6c0378649037e25544e281e7018a1e8c3b5807d13c905be05f80bb016a096c0d283ff02de046439c417382e61ef20b7c351068218441dc816e81771b0c05d81f082df076c0b740b5816a1b0a05bc1c3031627ec20740b582e6069431280bf0f1a086c104821503961fdc3d187bd06020e1c05a850f0302150429d826d04e2212444c845b0ad2126443e89fb0fb60ebc0a686e30dc2195c30683790a2e0a5c2c040b582e61ef406387f7034a08543d18387060220c41ff8871043608240e580b7017e10bc0f1862509de10fc1fb843d0022226405a87db030e1d1c0da83190c7623b458081a2836b031406c81e0834705fc1d786470ca223b41bd8379144e) (q (ReplayFast.packedGroup 6 0x157c0f9839305b6006c31b829d00e20a6416c865512620c0408a8283050a05d432083b3030a072c37b400f812e01ec2af81f307260b6c00d8637053a01c414c82d9015a195428f893113d60bfc50380bd0c76190411a82310c8e061445888dd073a003c146862d0c62245c2ee85c3010605cc0da8037021605240c9803f0bd1006603d80970abe01bc38d883100321fda00dc8a90119004e4988001014e004c00b80131262000405380bf001601bc1c980510036007c01cc49b005221f200fc78d00a201bc0058393003624c417f809703fa000405381090e8e00f402b887d018a0c6431d88ed16021fda00dc07b05fe049404b401392620004053887100260c440228048802721c4028800b00f6025c03781fd07260bfc06c83190c76190432388b1162a006c00f89310f1a014401c80130e8d00e600080a701f604f441b87f6803f1e3403d809700de002c1c9805105fe07f443880d9063219044588b1502ee124c43e81870175006e03d809700de002c1c9805105fe07f443880d9063219044588b150c76191c4988001014e0424009c49710fa1fdc0ef84e2801724c400080a7017e002c00980a50185002e4988001014e16b404b806f03fa031c0098471126201ec2af88310e36008400d825b05b6147c095800b02061afc31b86df015e02dc089818905320a7422b856b0502194c2d2801f0fb6030c07b80e5032a1aaa00fc09712620bfc1db80bd003e01d200dc06f12620004053807b012e014400282ff0036049c092849b013211f200dc78d02121d1c0788134802724c400080a70b5a24c400080a7002621c404784ce8027004c0c381570942004e03789310002004c01c8746802701ec0748415012e03cc00d80ed01161ce4045807b012e01bc20a84830322028c3ed80ff05fe0b6c0fe855f13d602f4081864107ce1afc0c280af00262372079c51f01db03cc3c640e980de03a40378415022e006c0bb80bb01d9006e04b806f03fa031c498807b0abe0d842b484d915c2022422f869b059e230c47684df00360574557840a82bb19cc0b784bd0bc5045e037807b012e143c28880bb01d203b604587388177064405d80e981521d1a05dc9310002029c08b80650809003e498800f012d006604b81fd14ae006407686a28033032c06a830112620e4c04b81fd14ae1a6c35186510032184c07485c305b20a0c0ba83b30175018603081a680f724c4000807b013f16c404f4099813221f20acc0f70d55055606f8040821304e4491872481d705dc08440a18472136417f851f03ee18d4503863b0c82230c45880a10aee1342047c35d01d60c8a02bc06502ee285c471808f00ad04e61b38932816b01bc02880b512a904d60588a1681d30a6c0ae837c8123267404840dd81d2037435540f381161c92060c02b02621d1a053c0a71021025e04b85ad111d01ae0788135018201aa03fc07d02b100b607980e7005a01fa04ac899111e1474424405780ae0742007c3af001e0fbc04a41039152243c31940ff8fee0e1c037403186420c8c09c803101fd02f60fb89a50fd9029e05380bd02061ffa05ec08b0179040e0aa810308f60fd4495415580561eac238803881c701f407140ff82aa03fa03fc15500fd01ae0b1806a82870594035407980f201aa074c0e900d503de07b806a81e306e403540dd81ba01aa072c0e500d503ae075806a80fb01f40354095871603c2007c38b001d00d62c780948013002401a40ad872602b2057c51f015d02de28f80b680ef163c03b4131805604c201ac0e10069045e03289130212023c0d98116826304c41ae814282b305ac0354053825a014c53b4123966a1b44091406380c601ba0a3c1c1034d04460cf815881af0de41bd828b028e035a078c3790b120a0c07840f9818e164c3d340a581f201aa01ac1110069022e04584711262000401c85ad014a01ba076c6450229035e0b98630811724c400086fb12620274000812700de035c04540b181da01aa010c38d0726008403540ad85b607bc4a540938fee07dc0f3406b80d6024c3aa401d8a2a0072048c09104f900ae05685ad0056022a056c0ad0162055e08183c30df502c625080a6805700ac056c0a7004a16b40458085015900861498020804f02c4013413b92d6009a09cc293117104c60cd802682531b5401341218d9a009a08fc9a1004d01e603c802682370bac013410d85e2009a083c8c9004d03f6153802681e70a94013407d80fa009a005c2930015039e151802681c70aa401340df840a009a05cc2f5004d027e04f889881371a9456e405b84ea09dc0328144807f05e401f403d81ce06440328177007a016c0e6401d847202840fb86ad0c8a17643148635003a026a055c74701560dca05bc2db15d902be2af8704815700043a440a3909206ac43e409f91360004574409791220004405409589b217cc2f1409192060582045c0a50e5d021e18383af06f101de270823312cd01be48581210f5501ae2d6876a80c7033c09840438972168201ac139164e04ea010c063006a008442c4023893621f2010c07700c600d401380210b5a1ffc57481a907fe202c58a86a30c8a01ac3ef4021804e16b4409800310161ffc57487fb0df2031c02180a70b361cbc011877509221f0c0108029100e237c3ef402185fe031c2b48089162a13641b08511024a0b3c14a869b0d46) (ReplayFast.packedGroup 6 0x10407080df01a605c40174021804a1d1c49880010212004c00580590ad2005c037878d021a025c00a80650fee0e241d7814d01361b8c1178657023e021c020828102a604840164013926200040188931000216b400b806f002624c407c8015007a025c04987f70c760ebc32388ed0732262c2d281011431006e01e84a500722122009c01700de02a44988001007a1e3401281090e8e006c43e80210932004a010c9310002002c02b8155007d006e0058931000200f423e8041003604cc097812900421232012c931007a005c03780150fee0ebc1c480cf11be01a445740179262000401580170fb600945b88058804b002c01587db018224c401e8025103221f2012c03d001600ac02280c0801324c41d48096800f001c1a881ab023200240dd89b68043063c08240159262000400a85ad10610056005803d1262025c01b8021004a027c01987f700de0c0406385ad0e36001428f89a3004e00a45708b550d361a8c16982e5118623b43228077144e034406480148053025c26c851f018e0c04498803d0076289c014403b8dc61b74322893b0dea0c5a014c0970aae157449885690a3e00f44e885e300862ccc329881b0b02013c58686c4804f00842d6800504b6027c2ba8025004e021401d4027801600842d686c300fa001412d809f0aea00f4014854d004e02e408d83d5039d009e0138111020d0086018809f00421fdc01b8931007a237c55285ad10fa0116014871080270f0c00940218016009400685ad0f1a1b0c08680e301be008448f40378156009400580f10162022c03f86c2804b003400cc15710e10036007803d0942002c060806f001a036401e84710032268c3a38931004a029c04b803706a21fdc0088115113218ec24f8067008900de00580c100de00f42388019001a20c404b80d90fb618d431d86510c86175c01280a70b62226428f84b10c8222c406d89a308c600dc3fb40458e8e00f424980a2801b00f424f803d08e2006404b8747004a029c00687db0b62226428f800b018201bc3fb830106a2031c4d18849008a06fc49d8317018a11cc2f884d900c201ac03c81a6808b1d1c4988471004a029c2d8889906a200f404b86a70b8221f4051814f15b9003601280a700b2002c060806f05fe24c4238803d0032268c38d80970a3e011c02487f7154a01140df893b0c6a033418f800c808b24c436e80450259012601e8471003220c438d800b018201bc02380970a3e0bfc4d18931004a170402481bf12760c7c31a8313019a11cc23a87ed09d6157426e81c70b8616fc25c85ed0cb217e41ca812d02961b8c0878080809324c404b86a70dba0e6c022812d0fed011e24f803c808b212401e8931096a12ec0c1887c80771534026840f007500de18083891262002c1d78123010e0ac401b403f821a03aa01ec931017e000201dca2b02a100de0ea80d6806700ac5388347027603d2018c5ad0fb500be005847b005e03f2000c001014d008607281588033003c00c84d68037065c08f4019804a029c00c849f03890066005813100de006404e887080330094009800b026201bc05381270926006c00c8177011602ec43e401b8b5a1e3200cc0250026002c098806f014e04e400c80d9004a029c09c809f0036001c005810d0aea078c2aa805b02e2039a00dc931004a029c09c80190016027c2b4813100de006c2a380510fee045436c814c803724c401280a700160434098806f012e07d41178add026e1ab200cc0a7000e002c08680f10252004c032813f0122151c06e80df01c61b0a009c84f1091002e4988001014e16b44988001014e02fc009800b109224c400080a7003201bc08e805e8033025c03d855f0016212422d8575012a006416d85830d7e07cc00984710042040a00cc01308e2002c03d8575012a24c400080a7012e157c028801700de07f401082ff00ba0c4a009c871001621244988001014e01ec04b80130b7602fa009c00b109221c400c801312620004053805110e2002c424807b012e01bc0fe803b05fe1a6c35186510c8a02d407d87f701fe0ebc18c837b018a03640a08142803321c4005859e80270c442518048801f003c498400b9262002c007c0010b5a029a005c0851262000405380bf0fee025c00981f300f6157c49882db076a002c00080a7001e096c00c87db068e00c40598738803324c404b801303e601ec2af82db076a1ce4009893100f6025c2af859305b6147c1d787910ac607cc0c8815b045e0064310869b0d76098c27680af008e00ca00cc64711da014a007c01300161054037801908e2003c3fb82c506020e4c04b807b0a3e0b6c0f9855f022a03bc320807100da0152007c01300321fdc03d82db012e01bc4988089082a002c418871b08e2003c1c980c70a3e07cc2af830100361d1c0678063140e040c07786410caa1b7c03688b1009627440f481ca803701ec16d80971262022420a800b10621c6c238800f0fb60004053835100c206ac43e801b003f03140a3813e803724c425d830100f60e4c04b80c70a3e0b6c0f9855f0036045407786550d7e18dc36f864500e201cc036804b02ea062414c89d103460ddc256846d0951003e1c9809700f6147c16d81f30abe27ac17f800f020602f432080d5019618dc0c280ad151e0f6a00cc00b00de004c43880190fee105400588310e360364007809700f6))) (q (ReplayFast.packedGroup 3 0x191449d85f70632295c231807701aa15740e1400f800e00444988001007a01640118931012e00140058001006601bc00a809316a618ea003c00f12620004008803d00361d1c003887d002612644244013801624c4000803300de025c00a87f706020e241a8800503ee018400986e30c8a007c18c4013926200041a8806112be00f4003887d13160e5c57f81ac800b003c0024011801a0064008893100620002008c00f012e004c26c801700de24c400080150e3600440fb851500b202841cd8569019e1ab4353801d0c5224ec112841909d50046009801700de24c4000800b0f1a0434008802502121d1c010814508fa) (q (ReplayFast.packedGroup 1 0x16b40038011000a003c3a340059262002c00080590ad200f438d8097000a1454019806f03ee00543fb83890602002443e84bb155e00d437186dd0dc2) (ReplayFast.packedGroup 0 0x18931000200340e289310002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u125 Z3186 125) 126) 128)
  have u110 := (R u128 (R u126 (R u125 Z3187 125) 126) 128)
  have u94 := (R u128 (R u126 (R u125 Z3188 125) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4068,(R u1 Z5 1),(R u1 Z5 1)⟩,Z884,Z1758,Z3430⟩,⟨⟨(R Z296 u69 69),Z4147,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1023,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3689⟩,⟨Z493,(R u57 Z1242 57),Z2619,Z3916⟩,⟨(R u71 Z739 71),Z1501,(R Z2884 u64 64),Z3990⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,Z909,(R Z1866 u108 108),Z3508⟩,⟨Z360,(R Z1123 u94 94),(R u44 Z2236 44),Z3780⟩,⟨Z540,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2663,(R Z3938 u127 127)⟩,⟨Z774,Z1558,(R (R Z3232 u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4107,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,Z1958,Z3568⟩,⟨(R u65 Z424 65),(R u71 Z1171 71),Z2401,Z3829⟩,⟨Z599,(R (R Z1391 u89 89) u123 123),Z2689,Z3954⟩,⟨Z801,(R (R Z1603 u93 93) u127 127),Z3321,(R Z4034 u93 93)⟩⟩,⟨⟨⟨Z185,(R Z4127 u60 60),Z185,Z185⟩,(R Z992 u28 28),Z2033,Z3616⟩,⟨Z470,Z1199,(R u57 Z2503 57),Z3884⟩,⟨Z678,Z1434,Z2769,Z3972⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1678 1) 37),Z3372,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1773,Z3452⟩,⟨⟨(R u71 Z327 71),(R Z4152 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1038,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3735⟩,⟨Z503,(R u57 Z1250 57),(R Z2643 u113 113),Z3923⟩,⟨(R u71 Z746 71),Z1506,(R u57 Z2926 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,Z914,(R u37 (R Z1888 u5 5) 37),Z3515⟩,⟨(R u71 Z365 71),(R (R Z1128 u94 94) u118 118),(R Z2299 u61 61),Z3787⟩,⟨(R u44 Z553 44),Z1341,Z2676,Z3942⟩,⟨Z778,Z1563,(R u128 (R u126 Z3301 126) 128),(R Z4018 u93 93)⟩⟩,⟨⟨⟨Z153,(R Z4111 u60 60),Z153,Z153⟩,Z947,(R u37 (R u7 Z1974 7) 37),Z3574⟩,⟨Z443,Z1177,Z2435,Z3835⟩,⟨Z612,Z1422,Z2694,(R Z3959 u127 127)⟩,⟨Z808,(R (R Z1628 u28 28) u64 64),Z3326,Z4038⟩⟩,⟨⟨⟨Z190,Z4133,Z190,Z190⟩,(R Z996 u28 28),(R u57 Z2067 57),Z3620⟩,⟨Z477,Z1209,(R Z2563 u58 58),Z3897⟩,⟨(R (R Z703 u94 94) u110 110),Z1438,Z2811,Z3976⟩,⟨Z868,Z1726,Z3385,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4076 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1814,Z3469⟩,⟨⟨(R u71 Z332 71),(R Z4157 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2222 u105 105) u123 123),Z3755⟩,⟨Z522,Z1288,Z2648,Z3928⟩,⟨Z758,Z1514,(R u57 Z3011 57),(R Z4001 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4097 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,(R u37 Z1906 37),Z3524⟩,⟨(R u71 Z369 71),(R u7 Z1141 7),Z2342,Z3821⟩,⟨Z575,(R Z1365 u28 28),Z2681,Z3946⟩,⟨Z788,Z1568,(R u128 (R u126 Z3305 126) 128),Z4025⟩⟩,⟨⟨⟨Z160,Z4118,Z160,Z160⟩,Z958,(R u101 (R u71 Z2000 71) 101),Z3589⟩,⟨Z454,Z1187,(R u44 Z2453 44),Z3861⟩,⟨Z626,Z1426,(R u37 Z2712 37),Z3963⟩,⟨(R u1 Z814 1),(R (R Z1632 u28 28) u64 64),Z3331,Z4042⟩⟩,⟨⟨⟨Z264,(R Z4137 u60 60),Z264,Z264⟩,Z1011,Z2117,Z3645⟩,⟨Z481,Z1219,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3905⟩,⟨(R u7 Z716 7),Z1442,Z2829,Z3982⟩,⟨Z876,Z1732,Z3395,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4082,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z905,(R u44 Z1833 44),Z3500⟩,⟨⟨(R u7 Z338 7),(R Z4162 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1098,(R u44 Z2228 44),Z3769⟩,⟨Z529,(R Z1313 u58 58),Z2654,Z3932⟩,⟨Z765,Z1554,(R u57 Z3015 57),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,(R u37 Z1915 37),Z3534⟩,⟨(R u1 Z398 1),(R u71 Z1163 71),Z2385,Z3825⟩,⟨(R Z595 u108 108),Z1384,Z2685,Z3950⟩,⟨Z796,Z1584,(R u128 (R Z3315 u127 127) 128),Z4029⟩⟩,⟨⟨⟨Z181,Z4123,Z181,Z181⟩,Z969,Z2027,Z3601⟩,⟨Z459,Z1194,(R u57 Z2490 57),Z3880⟩,⟨Z654,Z1430,Z2757,Z3967⟩,⟨Z833,(R Z1653 u94 94),Z3339,Z4046⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,Z1019,(R Z2142 u58 58),Z3665⟩,⟨Z485,Z1226,Z2594,Z3909⟩,⟨(R u7 Z725 7),(R Z1469 u61 61),Z2869,Z3986⟩,⟨Z880,Z1752,Z3424,(R (R Z4064 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4069,(R u1 Z15 1),(R u1 Z15 1)⟩,Z887,Z1761,Z3443⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4148,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,Z2170,Z3691⟩,⟨Z494,(R u57 Z1244 57),Z2630,Z3918⟩,⟨(R u71 Z740 71),Z1502,(R Z2885 u64 64),Z3991⟩⟩,⟨⟨⟨Z61,Z4089,Z61,Z61⟩,Z910,Z1867,Z3509⟩,⟨(R u71 Z361 71),(R (R Z1124 u94 94) u118 118),(R u44 Z2238 44),Z3783⟩,⟨Z541,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2666,Z3939⟩,⟨Z775,Z1559,(R (R Z3233 u61 61) u64 64),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,(R u37 (R u7 Z1962 7) 37),Z3569⟩,⟨(R (R Z436 u89 89) u105 105),(R u71 Z1172 71),Z2404,Z3830⟩,⟨Z602,(R Z1392 u123 123),Z2691,Z3955⟩,⟨Z802,Z1606,Z3322,Z4035⟩⟩,⟨⟨⟨Z186,(R Z4130 u127 127),Z186,Z186⟩,Z993,Z2048,Z3617⟩,⟨Z472,Z1200,Z2511,Z3886⟩,⟨(R Z699 u94 94),Z1435,Z2806,Z3973⟩,⟨Z864,(R u101 (R u65 Z1692 65) 101),Z3373,(R Z4052 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,Z1787,Z3454⟩,⟨⟨(R u71 Z328 71),Z4153,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1046 u5 5),(R (R Z2218 u105 105) u108 108),Z3741⟩,⟨Z505,(R u57 Z1251 57),(R (R Z2644 u113 113) u123 123),Z3924⟩,⟨(R u71 Z748 71),Z1508,(R u57 Z2927 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4094,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,(R u101 Z1890 101),Z3519⟩,⟨(R u71 Z366 71),(R u7 Z1132 7),Z2330,Z3789⟩,⟨(R u44 Z555 44),(R Z1362 u28 28),Z2677,Z3943⟩,⟨Z780,Z1564,(R u128 (R u126 Z3302 126) 128),Z4019⟩⟩,⟨⟨⟨Z155,(R Z4113 u127 127),Z155,Z155⟩,Z948,(R u101 (R u71 Z1988 71) 101),Z3575⟩,⟨Z446,Z1182,(R u44 Z2440 44),Z3837⟩,⟨Z615,Z1423,Z2696,Z3960⟩,⟨Z809,(R (R Z1629 u28 28) u64 64),Z3327,Z4039⟩⟩,⟨⟨⟨Z247,Z4134,Z247,Z247⟩,Z997,(R u57 Z2074 57),Z3632⟩,⟨Z478,Z1210,(R Z2565 u58 58),Z3898⟩,⟨(R (R Z704 u94 94) u110 110),Z1439,Z2815,(R Z3977 u60 60)⟩,⟨Z869,Z1727,Z3386,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,Z1817,Z3477⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4158,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,(R u44 Z2224 44),Z3756⟩,⟨Z523,(R (R Z1310 u28 28) u58 58),Z2650,Z3929⟩,⟨Z759,Z1517,(R u57 Z3012 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,(R u37 Z1908 37),Z3525⟩,⟨(R u71 Z370 71),(R u7 Z1145 7),Z2347,Z3822⟩,⟨Z583,(R Z1366 u28 28),Z2682,Z3947⟩,⟨Z790,Z1569,(R u128 (R u126 Z3306 126) 128),Z4026⟩⟩,⟨⟨⟨Z161,Z4119,Z161,Z161⟩,Z961,Z2011,Z3591⟩,⟨Z456,Z1189,(R u128 Z2471 128),Z3866⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1427,(R u37 Z2716 37),(R Z3964 u93 93)⟩,⟨(R u1 Z817 1),(R u128 Z1641 128),Z3333,Z4043⟩⟩,⟨⟨⟨Z267,(R Z4139 u127 127),Z267,Z267⟩,Z1014,Z2126,Z3651⟩,⟨Z482,Z1220,(R (R Z2591 u113 113) u122 122),Z3906⟩,⟨(R u7 Z720 7),Z1445,(R (R Z2856 u117 117) u127 127),(R Z3983 u93 93)⟩,⟨Z877,Z1734,Z3397,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,Z906,Z1848,Z3501⟩,⟨⟨(R u7 Z340 7),(R Z4164 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1101,(R u44 Z2230 44),Z3775⟩,⟨Z531,(R (R Z1314 u28 28) u58 58),Z2657,(R Z3933 u60 60)⟩,⟨Z768,Z1555,(R u128 Z3096 128),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,Z1931,Z3563⟩,⟨Z410,(R u71 Z1165 71),Z2388,Z3826⟩,⟨(R Z596 u108 108),(R Z1388 u89 89),Z2686,Z3951⟩,⟨Z797,Z1585,Z3317,Z4030⟩⟩,⟨⟨⟨Z182,Z4124,Z182,Z182⟩,Z970,Z2028,Z3613⟩,⟨Z460,Z1195,(R u57 Z2493 57),Z3881⟩,⟨Z656,Z1431,Z2760,Z3968⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),Z3341,(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z290,Z4143,Z290,Z290⟩,Z1020,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3668⟩,⟨Z486,Z1227,Z2615,Z3910⟩,⟨Z728,(R Z1470 u61 61),Z2875,Z3987⟩,⟨Z881,Z1753,Z3425,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4070,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z891,Z1763,Z3445⟩,⟨⟨(R u71 Z320 71),Z4149,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u44 Z2172 44),Z3696⟩,⟨Z496,(R u57 Z1245 57),(R (R Z2641 u113 113) u123 123),Z3920⟩,⟨(R u71 Z742 71),Z1503,(R u57 Z2920 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,Z912,(R Z1868 u108 108),Z3510⟩,⟨(R u71 Z362 71),(R (R Z1126 u94 94) u118 118),(R u44 Z2241 44),Z3784⟩,⟨Z545,(R (R Z1338 u89 89) u122 122),Z2674,Z3940⟩,⟨Z776,Z1560,(R (R Z3234 u61 61) u64 64),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4109,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z944,(R u37 (R u7 Z1971 7) 37),Z3570⟩,⟨Z440,(R u71 Z1174 71),Z2415,Z3832⟩,⟨Z605,(R (R Z1393 u89 89) u123 123),Z2692,Z3956⟩,⟨Z803,Z1614,Z3323,Z4036⟩⟩,⟨⟨⟨Z187,(R Z4131 u127 127),Z187,Z187⟩,(R Z994 u28 28),Z2056,Z3618⟩,⟨Z473,Z1201,Z2541,Z3895⟩,⟨(R (R Z701 u94 94) u110 110),Z1436,Z2808,Z3974⟩,⟨Z865,(R u101 (R u65 Z1698 65) 101),Z3382,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1799,Z3463⟩,⟨⟨(R u71 Z330 71),Z4154,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1049 u5 5),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3752⟩,⟨Z509,(R u57 Z1253 57),(R (R Z2646 u113 113) u123 123),Z3925⟩,⟨(R u71 Z749 71),Z1511,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,(R u65 Z67 65),(R u65 Z67 65)⟩,Z916,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3521⟩,⟨(R u71 Z367 71),(R u7 Z1135 7),Z2333,Z3792⟩,⟨(R u44 Z564 44),(R Z1363 u28 28),Z2678,(R Z3944 u93 93)⟩,⟨Z785,Z1565,(R u128 (R u126 Z3303 126) 128),Z4022⟩⟩,⟨⟨⟨Z157,Z4116,Z157,Z157⟩,Z950,(R u101 (R u71 Z1997 71) 101),Z3577⟩,⟨Z450,Z1184,(R u44 Z2442 44),Z3841⟩,⟨Z618,Z1424,Z2699,Z3961⟩,⟨Z810,(R Z1630 u64 64),Z3328,Z4040⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,Z1000,(R u57 Z2076 57),Z3635⟩,⟨Z479,Z1213,(R Z2567 u58 58),Z3899⟩,⟨(R u7 Z707 7),Z1440,Z2817,(R Z3979 u127 127)⟩,⟨Z873,Z1729,Z3388,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1818,Z3491⟩,⟨⟨Z334,(R Z4159 u60 60),Z334,Z334⟩,Z1078,(R u44 Z2225 44),Z3757⟩,⟨Z525,(R (R Z1311 u28 28) u58 58),Z2651,Z3930⟩,⟨Z761,(R Z1524 u62 62),(R u57 Z3013 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4101 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R u37 Z1909 37),Z3528⟩,⟨Z386,(R u7 Z1148 7),Z2382,Z3823⟩,⟨Z593,Z1367,Z2683,Z3948⟩,⟨Z791,Z1571,(R u128 Z3308 128),Z4027⟩⟩,⟨⟨⟨Z163,Z4121,Z163,Z163⟩,Z964,Z2023,Z3593⟩,⟨Z457,Z1191,(R u128 Z2481 128),Z3868⟩,⟨Z652,Z1428,(R Z2722 u61 61),Z3965⟩,⟨(R u1 Z823 1),(R u128 Z1650 128),Z3335,Z4044⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4140,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1017,(R u44 Z2132 44),Z3661⟩,⟨Z483,Z1222,(R (R (R Z2592 u113 113) u118 118) u122 122),(R Z3907 u93 93)⟩,⟨(R u7 Z722 7),Z1446,Z2859,Z3984⟩,⟨Z878,Z1749,Z3401,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,Z1854,Z3503⟩,⟨⟨(R u7 Z342 7),(R (R Z4166 u60 60) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1102,(R u44 Z2232 44),Z3776⟩,⟨Z535,Z1328,Z2659,(R Z3934 u60 60)⟩,⟨Z770,Z1556,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,(R u101 Z1932 101),Z3564⟩,⟨(R u65 Z415 65),(R u71 Z1167 71),Z2392,Z3827⟩,⟨(R Z597 u108 108),(R (R Z1389 u89 89) u123 123),Z2687,Z3952⟩,⟨Z798,(R (R Z1601 u93 93) u127 127),Z3318,(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z183,Z4125,Z183,Z183⟩,Z971,Z2030,Z3614⟩,⟨Z467,Z1196,(R u57 Z2497 57),Z3882⟩,⟨Z657,Z1432,Z2765,Z3969⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1672 1) 37),Z3353,(R Z4049 u127 127)⟩⟩,⟨⟨⟨Z293,(R Z4144 u60 60),Z293,Z293⟩,Z1021,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3670⟩,⟨Z487,Z1233,Z2616,Z3914⟩,⟨(R u71 Z733 71),(R Z1472 u61 61),(R Z2880 u64 64),Z3988⟩,⟨Z882,Z1754,Z3427,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4071,(R u65 Z19 65),(R u65 Z19 65)⟩,Z892,Z1765,Z3446⟩,⟨⟨(R u71 Z321 71),(R Z4150 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u44 Z2177 44),Z3713⟩,⟨Z499,(R u57 Z1248 57),(R (R Z2642 u113 113) u123 123),Z3922⟩,⟨(R u71 Z745 71),Z1505,(R u57 Z2922 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,Z913,(R Z1869 u108 108),Z3512⟩,⟨(R u71 Z363 71),(R (R Z1127 u94 94) u118 118),(R u37 Z2291 37),Z3786⟩,⟨Z546,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2675,Z3941⟩,⟨Z777,Z1562,(R (R Z3235 u61 61) u64 64),Z4017⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,Z945,(R u37 (R u7 Z1973 7) 37),Z3572⟩,⟨Z441,(R u71 Z1175 71),(R (R Z2432 u109 109) u127 127),Z3833⟩,⟨Z609,Z1421,Z2693,(R Z3957 u60 60)⟩,⟨Z807,(R Z1627 u28 28),Z3325,Z4037⟩⟩,⟨⟨⟨Z188,Z4132,Z188,Z188⟩,(R Z995 u28 28),Z2061,Z3619⟩,⟨Z476,Z1202,(R Z2562 u58 58),Z3896⟩,⟨(R (R Z702 u94 94) u110 110),Z1437,Z2810,Z3975⟩,⟨Z866,Z1712,Z3384,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4075,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1813,Z3467⟩,⟨⟨(R u71 Z331 71),(R Z4155 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1050,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3754⟩,⟨Z515,(R u57 Z1254 57),Z2647,Z3926⟩,⟨(R u71 Z751 71),Z1512,(R u57 Z3010 57),(R Z3998 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4096,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z1905,Z3522⟩,⟨(R u71 Z368 71),(R u7 Z1137 7),Z2340,Z3801⟩,⟨Z574,(R Z1364 u28 28),Z2680,Z3945⟩,⟨Z787,Z1566,(R u128 (R u126 Z3304 126) 128),Z4024⟩⟩,⟨⟨⟨Z158,Z4117,Z158,Z158⟩,Z952,(R u101 (R u71 Z1999 71) 101),Z3579⟩,⟨Z452,Z1186,Z2444,Z3854⟩,⟨(R Z621 u5 5),Z1425,(R u37 Z2710 37),Z3962⟩,⟨Z811,(R (R Z1631 u28 28) u64 64),Z3330,Z4041⟩⟩,⟨⟨⟨Z262,Z4136,Z262,Z262⟩,Z1006,(R u57 Z2080 57),Z3644⟩,⟨Z480,Z1215,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3900⟩,⟨(R u7 Z714 7),Z1441,Z2824,Z3981⟩,⟨Z875,Z1731,Z3390,(R Z4058 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,Z904,Z1831,Z3498⟩,⟨⟨(R u7 Z335 7),(R Z4161 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1080,(R u44 Z2227 44),Z3763⟩,⟨Z526,(R (R Z1312 u28 28) u58 58),Z2653,Z3931⟩,⟨Z764,Z1553,(R u57 Z3014 57),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4102 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,(R u37 Z1911 37),Z3530⟩,⟨Z387,(R u71 Z1158 71),Z2383,Z3824⟩,⟨(R Z594 u108 108),Z1375,Z2684,Z3949⟩,⟨Z795,Z1572,(R u128 Z3310 128),Z4028⟩⟩,⟨⟨⟨Z179,Z4122,Z179,Z179⟩,Z966,Z2025,Z3596⟩,⟨Z458,Z1193,(R (R Z2483 u108 108) u110 110),Z3875⟩,⟨Z653,Z1429,Z2754,Z3966⟩,⟨(R u1 Z827 1),(R u128 Z1651 128),Z3337,Z4045⟩⟩,⟨⟨⟨Z285,Z4141,Z285,Z285⟩,Z1018,Z2135,Z3663⟩,⟨Z484,Z1225,(R (R Z2593 u118 118) u122 122),(R Z3908 u93 93)⟩,⟨(R u7 Z723 7),Z1461,Z2863,Z3985⟩,⟨Z879,Z1750,Z3408,(R (R Z4062 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4087,(R u1 Z42 1),(R u1 Z42 1)⟩,Z908,(R Z1865 u108 108),Z3505⟩,⟨(R u7 Z344 7),Z1114,(R u44 Z2234 44),Z3778⟩,⟨Z538,(R (R Z1335 u89 89) u94 94),Z2660,(R Z3937 u127 127)⟩,⟨Z772,Z1557,Z3229,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4106,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z938,(R u101 Z1938 101),Z3566⟩,⟨(R u65 Z418 65),(R u71 Z1169 71),Z2394,Z3828⟩,⟨(R Z598 u108 108),(R (R Z1390 u89 89) u123 123),Z2688,Z3953⟩,⟨Z799,(R (R Z1602 u93 93) u127 127),Z3319,(R Z4033 u127 127)⟩⟩,⟨⟨⟨Z184,(R Z4126 u60 60),Z184,Z184⟩,(R Z991 u28 28),Z2031,Z3615⟩,⟨Z469,Z1197,(R u57 Z2499 57),Z3883⟩,⟨Z675,Z1433,Z2766,Z3971⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),Z3359,(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4146 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1022,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3677⟩,⟨Z488,(R u57 Z1239 57),Z2618,Z3915⟩,⟨(R u71 Z736 71),(R Z1473 u61 61),(R Z2881 u64 64),Z3989⟩,⟨Z883,Z1755,Z3428,Z4067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
