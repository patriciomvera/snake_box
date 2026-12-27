import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25502392412) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (lf 104465886920854) (lf 123709622509721)) (node (node (lf 6198790635083801870468) (lf 3162395) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119098552453) (lf 105565330604086) (lf 95119098552453) (lf 95119098552453)) (lf 106115691372703) (lf 123710025195735)) (node (node (lf 29138736029701) (lf 3227973) (lf 29138736029701) (lf 29138736029701)) (node (lf 32438613270563) (lf 2031823) (lf 32438613270563) (lf 32438613270563)) (lf 99135164195684672269221896) (lf 132506789404901)) (node (node (lf 7969714099905612644488) (lf 3408241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 132507192058031))) (node (node (node (lf 4630585349) (lf 141304224686273) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 109961632350236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1414164371814629418) (lf 9150593986187708924056)) (node (node (lf 918820095555379332) (lf 3326247) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 56628540203047) (lf 16644522042) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 123710025212113)) (node (node (lf 7822230220957885309074) (lf 3342673) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1417261) (lf 15302656096) (lf 1417261) (lf 1417261)) (lf 876635) (lf 136905372803273)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (lf 132503030849709) (lf 6107619411) (lf 13577312604388730732592))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677861009) (lf 11274936360) (lf 106113677861009) (lf 106113677861009)) (lf 139100906021037) (lf 68725718605853)) (node (node (lf 2214731785) (lf 3375413) (lf 2214731785) (lf 2214731785)) (node (lf 8486322024707362447494) (lf 14362894422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 6913024035)) (node (node (lf 100615582834835) (lf 3211615) (lf 100615582834835) (lf 100615582834835)) (lf 8707709976289488486564) (lf 5167947789) (lf 130857723322538)) (node (node (lf 103914654638235) (lf 11274616839) (lf 103914654638235) (lf 103914654638235)) (lf 3691421747) (lf 103367511432038939215151174) (lf 9445818463007429755056))) (node (node (node (lf 40133852274697) (lf 3162383) (lf 40133852274697) (lf 40133852274697)) (node (lf 93469629776035) (lf 16644407340) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211743) (lf 139103322218709)) (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (node (lf 89464347826477860678582280) (lf 15302459464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 98530627489893313900199942) (lf 131407277777063)) (node (node (lf 31338296188949) (lf 3342691) (lf 31338296188949) (lf 31338296188949)) (lf 11879702699) (lf 778319) (lf 139104127590573)) (node (node (lf 4228112411) (lf 1867911) (lf 4228112411) (lf 4228112411)) (lf 103915996881045) (lf 53332287348821) (lf 1745077)))) (node (node (node (node (lf 1204357) (lf 7986864191) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (lf 31339772813337) (lf 123709622493337)) (node (node (lf 24740152582149) (lf 3293467) (lf 24740152582149) (lf 24740152582149)) (node (lf 125905424130181) (lf 12214460470) (lf 125905424130181) (lf 125905424130181)) (lf 864796144030826654) (lf 1008928926708908190)) (node (node (lf 46732801187861) (lf 3375433) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994520702001000833058) (lf 123159530176596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128107132035271) (lf 136905372803303)) (node (node (lf 972865490711117960) (lf 3506545) (lf 972865490711117960) (lf 972865490711117960)) (lf 62125695672361) (lf 123709085556881) (lf 1076488969238724782))) (node (node (node (lf 4630683653) (lf 141303956119745) (lf 4630683653) (lf 4630683653)) (node (lf 88521357631641) (lf 15302098972) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844155546) (lf 6376087579)) (node (node (lf 385055) (lf 3457321) (lf 385055) (lf 385055)) (node (lf 96218610196643) (lf 117660629778496) (lf 96218610196643) (lf 96218610196643)) (lf 869299194305052832) (lf 141302345474265)) (node (node (lf 1237015) (lf 3473749) (lf 1237015) (lf 1237015)) (node (lf 11068532859376786292772) (lf 138553498501216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1794253) (lf 9150666052579048063176)) (node (node (lf 120407194820755) (lf 3506557) (lf 120407194820755) (lf 120407194820755)) (lf 106114751766697) (lf 51133264076821) (lf 132507192107185))) (node (node (node (lf 581639) (lf 3457285) (lf 581639) (lf 581639)) (node (lf 8265006124671624773776) (lf 15302197288) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557073053) (lf 68725987057741)) (node (node (lf 5436219409) (lf 3506485) (lf 5436219409) (lf 5436219409)) (node (lf 31338833174565) (lf 1867971) (lf 31338833174565) (lf 31338833174565)) (lf 11953868503918561476612) (lf 1892455)) (node (node (lf 118209782161559) (lf 3342687) (lf 118209782161559) (lf 118209782161559)) (lf 8707709976289488437388) (lf 100344827939109294114897932) (lf 68727060930637)) (node (node (lf 103914654638229) (lf 12214255623) (lf 103914654638229) (lf 103914654638229)) (lf 3959873587) (lf 103367511432038389123694614) (lf 811059))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078338083) (lf 12080144436) (lf 29140078338083) (lf 29140078338083)) (lf 34638576148527) (lf 9298167940976811344076)) (node (node (lf 10134659219) (lf 3211583) (lf 10134659219) (lf 10134659219)) (node (lf 128104447402149) (lf 14227767375) (lf 128104447402149) (lf 128104447402149)) (lf 7896134315035445444742) (lf 130857454854310)) (node (node (lf 84628054252196339615170568) (lf 3457383) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11745452199) (lf 1827023) (lf 9298226494919463764140)) (node (node (lf 6375858207) (lf 2031623) (lf 6375858207) (lf 6375858207)) (lf 34638307581975) (lf 53332287348761) (lf 974903)))) (node (node (node (node (lf 1335431) (lf 210014640652350) (lf 1335431) (lf 1335431)) (node (lf 53328528777241) (lf 16644243480) (lf 53328528777241) (lf 53328528777241)) (lf 35737953542185) (lf 136904298930377)) (node (node (lf 42333143932933) (lf 3178785) (lf 42333143932933) (lf 42333143932933)) (node (lf 1368103) (lf 15302311990) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 53332690051105)) (node (node (lf 99516071190675) (lf 3539273) (lf 99516071190675) (lf 99516071190675)) (node (lf 102815948431523) (lf 16644735060) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443769540) (lf 136904835915945)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 35737416572945) (lf 132505178546321) (lf 62129856946225))) (node (node (node (lf 11074084997) (lf 1157563659344150720) (lf 11074084997) (lf 11074084997)) (node (lf 123705863954585) (lf 138548935098396) (lf 123705863954585) (lf 123705863954585)) (lf 103366643761306) (lf 14967070875)) (node (node (lf 1302663) (lf 3244331) (lf 1302663) (lf 1302663)) (node (lf 127005338443943) (lf 131954281152576) (lf 127005338443943) (lf 127005338443943)) (lf 1153027620231053472) (lf 141302345375905)) (node (node (lf 47830836387863) (lf 3408215) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318390292621) (lf 16913301628) (lf 97318390292621) (lf 97318390292621)) (lf 1925339) (lf 7449976939)) (node (node (lf 981886983952629915) (lf 3408255) (lf 981886983952629915) (lf 981886983952629915)) (lf 132504104607917) (lf 12544182333624451366932) (lf 141303419363505))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 6644080675) (lf 138549740404776) (lf 6644080675) (lf 6644080675)) (lf 139100905906333) (lf 68725718556701)) (node (node (lf 14026940553) (lf 3424567) (lf 14026940553) (lf 14026940553)) (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (lf 125907571875973) (lf 61029808365639)) (node (node (lf 118209782210711) (lf 3490145) (lf 118209782210711) (lf 118209782210711)) (lf 4228259887) (lf 14832738501) (lf 132507057873125)) (node (node (lf 8117414157133615939732) (lf 1695879) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1482805) (lf 122609976533143) (lf 2040037))) (node (node (node (lf 110510650499205) (lf 3227927) (lf 110510650499205) (lf 110510650499205)) (node (lf 29140078338053) (lf 116560312827956) (lf 29140078338053) (lf 29140078338053)) (lf 4228341791) (lf 1826911)) (node (node (lf 1220629) (lf 3375425) (lf 1220629) (lf 1220629)) (node (lf 792726454291169416) (lf 15033172047) (lf 792726454291169416) (lf 792726454291169416)) (lf 44535120453701) (lf 130857387475110)) (node (node (lf 84122774184073) (lf 3211625) (lf 84122774184073) (lf 84122774184073)) (lf 16040452263) (lf 62127843418185) (lf 7584211047)) (node (node (lf 14966595743) (lf 85772107743256) (lf 14966595743) (lf 14966595743)) (lf 93696104703966975552176150) (lf 48933972287513) (lf 17249018089)))) (node (node (node (node (lf 873787397950718084) (lf 141304224751857) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342700049) (lf 98966515908636) (lf 35736342700049) (lf 35736342700049)) (lf 11511056563710617616424) (lf 9150593986187843240136)) (node (node (lf 95117487743109) (lf 3359011) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628003282983) (lf 138550679928886) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047604256) (lf 12986944728738600517712)) (node (node (lf 117108525703317) (lf 3293515) (lf 117108525703317) (lf 117108525703317)) (node (lf 129205167055019) (lf 126458199326806) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 10404369013426501148690) (lf 3449251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 91880723694654925561987088) (lf 8855446076609906966672) (lf 13577312605488510992464))) (node (node (node (lf 13221601413) (lf 3227907) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 105564391079976) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 68725987057755)) (node (node (lf 1187857) (lf 3522861) (lf 1187857) (lf 1187857)) (node (lf 127005875298467) (lf 1695939) (lf 127005875298467) (lf 127005875298467)) (lf 680003) (lf 9445746397716005126304)) (node (node (lf 84022336846697872777953286) (lf 3539287) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 130304812884133) (lf 16644964464) (lf 130304812884133) (lf 130304812884133)) (lf 7315529805) (lf 7181459499)) (node (node (lf 10478164982626875818004) (lf 3539327) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 132503030800529) (lf 990910679573102740) (lf 9445818464107210014896))) (node (node (node (lf 22541666164741) (lf 3227913) (lf 22541666164741) (lf 22541666164741)) (node (lf 87650737709102135901454371) (lf 117659287601196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244527) (lf 123709890977949)) (node (node (lf 7674638256168252833928) (lf 3227961) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 89462576903014139050622984) (lf 16913031292) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7822338331541218279556) (lf 108203214782563847118798886)) (node (node (lf 1253401) (lf 3195235) (lf 1253401) (lf 1253401)) (lf 4228243495) (lf 14832738445) (lf 132507057823949)) (node (node (lf 2214846487) (lf 14362402902) (lf 2214846487) (lf 2214846487)) (lf 1387139475112869908) (lf 118761685827734) (lf 2072789))) (node (node (node (lf 92919001391241) (lf 3408153) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405495) (lf 6510338079)) (node (node (lf 46731190509587) (lf 3506497) (lf 46731190509587) (lf 46731190509587)) (node (lf 1044931881915957384) (lf 15435874383) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 57729796874309) (lf 57731273269289)) (node (node (lf 119307280507017) (lf 3211631) (lf 119307280507017) (lf 119307280507017)) (lf 26941189365801) (lf 53331750363153) (lf 7449927727)) (node (node (lf 12819095703) (lf 100065759117336) (lf 12819095703) (lf 12819095703)) (lf 104465886920854) (lf 136903762043093) (lf 140754200363224))))) (node (node (node (node (node (lf 286725) (lf 208915598770268) (lf 286725) (lf 286725)) (node (lf 18144022470681) (lf 10201194520) (lf 18144022470681) (lf 18144022470681)) (lf 104465886920854) (lf 136903762043081)) (node (node (lf 7379382255801213173892) (lf 3195163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692598437) (lf 12214362166) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 123710025195679)) (node (node (lf 46730922074117) (lf 3211591) (lf 46730922074117) (lf 46730922074117)) (node (lf 58827831877675) (lf 16912449615) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527523827993837576) (lf 136904835916005)) (node (node (lf 972865490711134356) (lf 3441009) (lf 972865490711134356) (lf 972865490711134356)) (lf 62126769446959) (lf 101553901350691461298487312) (lf 1080995317913796814))) (node (node (node (lf 1409392645) (lf 141304224555201) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 116558702215196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1414164371814629402) (lf 1794139)) (node (node (lf 918828891648401540) (lf 3375401) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 88858040197222780681601030) (lf 13087801408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197744817) (lf 141302345490653)) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 59926672416811) (lf 126458870415456) (lf 59926672416811) (lf 59926672416811)) (lf 12175328519692063703106) (lf 136905372803241)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 106114751783081) (lf 5839151123) (lf 132507192107241))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 123705863905425) (lf 116559507521576) (lf 123705863905425) (lf 123705863905425)) (lf 139100906021021) (lf 53332555767885)) (node (node (lf 5435957257) (lf 3391797) (lf 5435957257) (lf 5435957257)) (node (lf 8486322024707295297670) (lf 15033172035) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734412161093) (lf 13060772241828601151522)) (node (node (lf 118207768879251) (lf 3244383) (lf 118207768879251) (lf 118207768879251)) (lf 8707655931444491223180) (lf 7315628109) (lf 1941613)) (node (node (lf 121506840682651) (lf 11275395112) (lf 121506840682651) (lf 121506840682651)) (lf 3959857203) (lf 103367511432038939215151126) (lf 974931))) (node (node (node (lf 40134926016521) (lf 3211535) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (lf 4362592311) (lf 123709890863261)) (node (node (lf 1812127763) (lf 3440955) (lf 1812127763) (lf 1812127763)) (node (lf 89464347826477860678565896) (lf 131954818023496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217785703672605851654) (lf 128108608413863)) (node (node (lf 84626873552489231146975240) (lf 3359079) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11879702695) (lf 909391) (lf 130307497500845)) (node (node (lf 6375596059) (lf 15435874311) (lf 6375596059) (lf 6375596059)) (lf 103366241058964) (lf 48934106603593) (lf 1135043460841767092)))) (node (node (node (node (lf 1335429) (lf 7986733119) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 15302066200) (lf 53330676293663) (lf 53330676293663)) (lf 35737953558569) (lf 136903762026697)) (node (node (lf 24740957921293) (lf 3326235) (lf 24740957921293) (lf 24740957921293)) (node (lf 125905692565637) (lf 116560447045686) (lf 125905692565637) (lf 125905692565637)) (lf 860289795624386718) (lf 1004422578034032798)) (node (node (lf 46732801122309) (lf 3408201) (lf 46732801122309) (lf 46732801122309)) (node (lf 10994736874783114616866) (lf 15302557780) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 119310502125705) (lf 132506789404873)) (node (node (lf 1269787) (lf 3539313) (lf 1269787) (lf 1269787)) (lf 35737416605713) (lf 132505178579089) (lf 1974385))) (node (node (node (lf 4630814725) (lf 141303419248833) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910173) (lf 126454307012636) (lf 106113677910173) (lf 106113677910173)) (lf 104466222637226) (lf 12765570287955625000986)) (node (node (lf 9961593105864873607174) (lf 3506473) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 100616656707747) (lf 123158187999296) (lf 100616656707747) (lf 100616656707747)) (lf 1153027620231151792) (lf 141302345474257)) (node (node (lf 30238247673875) (lf 3490133) (lf 30238247673875) (lf 30238247673875)) (node (lf 11068532857727317475340) (lf 15436906598) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1925325) (lf 8855486620552901755048)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 97318390276241) (lf 51132995510293) (lf 141303419363561))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 53332555702301)) (node (node (lf 9731940489) (lf 3522869) (lf 9731940489) (lf 9731940489)) (node (lf 22542605918217) (lf 15435874371) (lf 22542605918217) (lf 22542605918217)) (lf 125907840344261) (lf 61029942616163)) (node (node (lf 100615985488019) (lf 3375457) (lf 100615985488019) (lf 100615985488019)) (lf 1433647) (lf 14027432133) (lf 68727060930605)) (node (node (lf 121508719730837) (lf 12214919222) (lf 121508719730837) (lf 121508719730837)) (lf 3691405347) (lf 122610110881991) (lf 679987))) (node (node (node (lf 79791760605864921497911300) (lf 3326223) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140078370853) (lf 13087703092) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3244351) (lf 10403094675) (lf 10403094675)) (node (lf 97318121824393) (lf 14228774996) (lf 97318121824393) (lf 97318121824393)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 84628054252200188107210760) (lf 3506535) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12819226795) (lf 1958095) (lf 1957999)) (node (node (lf 10805829787) (lf 2031751) (lf 10805829787) (lf 10805829787)) (lf 93694038668630720082395158) (lf 48934106505241) (lf 7986798679)))) (node (node (node (node (lf 1335443) (lf 210014640521278) (lf 1335443) (lf 1335443)) (node (lf 35736342732817) (lf 138548666662936) (lf 35736342732817) (lf 35736342732817)) (lf 35737953542169) (lf 123709622395033)) (node (node (lf 9887797112474236461060) (lf 3211553) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 30239321546787) (lf 126456051843126) (lf 30239321546787) (lf 30239321546787)) (lf 35738356162593) (lf 53332690018385)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (lf 62126769446953) (lf 132506252353681) (lf 62129856716849))) (node (node (node (lf 13221568645) (lf 1157563658807279808) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454623) (lf 94569274638376) (lf 123708011454623) (lf 123708011454623)) (lf 104466155389082) (lf 122060556427418)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 127005875314855) (lf 16644571200) (lf 127005875314855) (lf 127005875314855)) (lf 1153027620096835744) (lf 9445746397716005191888)) (node (node (lf 47832447000599) (lf 3424599) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915460059301) (lf 131956831289446) (lf 103915460059301) (lf 103915460059301)) (lf 1053962173398220994) (lf 7315742819)) (node (node (lf 981886983952621714) (lf 3441023) (lf 981886983952621714) (lf 981886983952621714)) (lf 132503030833297) (lf 12544200348022960848916) (lf 132507057660081))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 2886000675) (lf 98967589650476) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 68725718491165)) (node (node (lf 11879587985) (lf 3473719) (lf 11879587985) (lf 11879587985)) (node (lf 57727112241161) (lf 2031683) (lf 57727112241161) (lf 57727112241161)) (lf 117111747289221) (lf 61029808365607)) (node (node (lf 6715326495144419672198) (lf 3514795) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7449485359) (lf 15906480325) (lf 132507057873069)) (node (node (lf 8117414157133615939724) (lf 14227767303) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 31339638579221) (lf 122060287959238) (lf 2040021))) (node (node (node (lf 92919001325701) (lf 3277079) (lf 92919001325701) (lf 92919001325701)) (node (lf 10773096719422698307588) (lf 117659824472116) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4228309039) (lf 53332690034775)) (node (node (lf 29138736029715) (lf 3408193) (lf 29138736029715) (lf 29138736029715)) (node (lf 1044931881915957412) (lf 15034081376) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 57729259987013) (lf 1908841)) (node (node (lf 119307280507029) (lf 3359083) (lf 119307280507029) (lf 119307280507029)) (lf 16040583343) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 10671579287) (lf 92369177608216) (lf 10671579287) (lf 10671579287)) (lf 93696104730989123407757334) (lf 53332287234073) (lf 17249018073)))) (node (node (node (node (lf 1089541) (lf 141304224751841) (lf 1089541) (lf 1089541)) (node (lf 53328528744465) (lf 100066027552796) (lf 53328528744465) (lf 53328528744465)) (lf 11511056563710617616408) (lf 8265118743802991411352)) (node (node (lf 95118293082253) (lf 3178789) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540153895) (lf 116560715481146) (lf 56628540153895) (lf 56628540153895)) (lf 11806208975238511067168) (lf 12986944728738600517664)) (node (node (lf 99516071190661) (lf 3342667) (lf 99516071190661) (lf 99516071190661)) (node (lf 129205167022243) (lf 131955757547606) (lf 129205167022243) (lf 129205167022243)) (lf 8560262142083443753096) (lf 136904835899593)) (node (node (lf 87421711769747) (lf 3187075) (lf 87421711769747) (lf 87421711769747)) (lf 91882494582086001678942224) (lf 5839167571) (lf 13577312605488510992432))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893777) (lf 11274838056) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472891) (lf 53332555816989)) (node (node (lf 1140957193) (lf 3457327) (lf 1140957193) (lf 1140957193)) (node (lf 127005875364007) (lf 14227767363) (lf 127005875364007) (lf 127005875364007)) (lf 811075) (lf 9445746397715736690848)) (node (node (lf 84023517438318590189256710) (lf 3359067) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 130303739076749) (lf 138554572243056) (lf 130303739076749) (lf 130303739076749)) (lf 5436448781) (lf 13355938164705535475754)) (node (node (lf 10478164980977407000588) (lf 10200743943) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 132504104607889) (lf 1761367) (lf 8892402629997261095088))) (node (node (node (lf 40133852209157) (lf 3326217) (lf 40133852209157) (lf 40133852209157)) (node (lf 11208532131) (lf 123156845821996) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 121510733455517)) (node (node (lf 1204243) (lf 3277113) (lf 1204243) (lf 1204243)) (node (lf 89464347826477860678582308) (lf 116561655005256) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412670172895966150788) (lf 108203214755541699262988326)) (node (node (lf 18143619768341) (lf 3228003) (lf 18143619768341) (lf 18143619768341)) (lf 7449468967) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 4228128799) (lf 15033171975) (lf 4228128799) (lf 4228128799)) (lf 11363446580124630417428) (lf 999917878962077846) (lf 2072757))) (node (node (node (lf 110511187435657) (lf 3424537) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517413499043) (lf 131953475846196) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 6376087639)) (node (node (lf 46732801122323) (lf 3522881) (lf 46732801122323) (lf 46732801122323)) (node (lf 1044931881915941000) (lf 16107044943) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 57729259970569) (lf 62129453998121)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 35737416622125) (lf 62127843385361) (lf 110620845065368920025317422)) (node (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (lf 12752183462) (lf 119311441764505) (lf 2072701))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 208915598770268) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342749213) (lf 116558433779736) (lf 35736342749213) (lf 35736342749213)) (lf 35737953558581) (lf 119311441666201)) (node (node (lf 7379454313395251101828) (lf 3244315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517145063557) (lf 13087719478) (lf 99517145063557) (lf 99517145063557)) (lf 105015911309471) (lf 123710025162911)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 32438747488291) (lf 16913129596) (lf 32438747488291) (lf 32438747488291)) (lf 99135754527527676485877768) (lf 128108608659657)) (node (node (lf 972861642219094152) (lf 3457393) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737416605737) (lf 123709085556937) (lf 1080995317913600174))) (node (node (node (lf 4630618117) (lf 141303956250849) (lf 4630618117) (lf 4630618117)) (node (lf 87046201075363972919820304) (lf 117658213859356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1414162721943142426) (lf 6376104027)) (node (node (lf 918828892453707908) (lf 3408169) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 88859811084653856798556166) (lf 109964048269376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197744801) (lf 141302345490641)) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 59926672416805) (lf 131956428636256) (lf 59926672416805) (lf 59926672416805)) (lf 1695949) (lf 132506789159081)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 132503030849705) (lf 1744981) (lf 141303419363565))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 123708011454617) (lf 117659019165736) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 68725987057749)) (node (node (lf 3288604689) (lf 3424565) (lf 3288604689) (lf 3288604689)) (node (lf 1384489) (lf 15033983072) (lf 1384489) (lf 1384489)) (lf 46734143692805) (lf 15369543845)) (node (node (lf 100615985504407) (lf 3277151) (lf 100615985504407) (lf 100615985504407)) (lf 8707709976289488486540) (lf 6241755149) (lf 68727060930667)) (node (node (lf 103914386186389) (lf 12080021511) (lf 103914386186389) (lf 103914386186389)) (lf 3557187619) (lf 103367511405016791359471638) (lf 974899))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741763391523) (lf 100067638165556) (lf 24741763391523) (lf 24741763391523)) (lf 4362592303) (lf 121510330736797)) (node (node (lf 5570224147) (lf 3473723) (lf 5570224147) (lf 5570224147)) (node (lf 97318121824421) (lf 16644636744) (lf 97318121824421) (lf 97318121824421)) (lf 98531217821735768159698950) (lf 131407143297191)) (node (node (lf 84628054144109948558278664) (lf 3408231) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819243183) (lf 1712335) (lf 9298240007368016167116)) (node (node (lf 4228112407) (lf 15436144742) (lf 4228112407) (lf 4228112407)) (lf 1499191) (lf 48934106603545) (lf 974951)))) (node (node (node (node (lf 1597573) (lf 7449862207) (lf 1597573) (lf 1597573)) (node (lf 18143888220177) (lf 126454038577176) (lf 18143888220177) (lf 18143888220177)) (lf 35737953558553) (lf 119311307448473)) (node (node (lf 42334217707533) (lf 3490077) (lf 42334217707533) (lf 42334217707533)) (node (lf 8412526037914533249156) (lf 117659958689846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1581121) (lf 1843297)) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 10994736881380318601250) (lf 126458065109076) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 128106595147913) (lf 132506789404841)) (node (node (lf 32437673631771) (lf 3359091) (lf 32437673631771) (lf 32437673631771)) (lf 62126769446957) (lf 132506252353737) (lf 62129856946281))) (node (node (node (lf 78582687194285503361908741) (lf 1157563659344281824) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123705863954589) (lf 131951865233436) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637210) (lf 14967087323)) (node (node (lf 1302673) (lf 3522857) (lf 1302673) (lf 1302673)) (node (lf 127004935774371) (lf 15302393920) (lf 127004935774371) (lf 127004935774371)) (lf 1153027620231151776) (lf 123709890896033)) (node (node (lf 47830433718291) (lf 3539285) (lf 47830433718291) (lf 47830433718291)) (node (lf 11068532859376786243596) (lf 16107995248) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1794243) (lf 9150634525732254580904)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (lf 132503030833321) (lf 12544200349672429731908) (lf 132507192074449))) (node (node (node (lf 1237127) (lf 3490053) (lf 1237127) (lf 1237127)) (node (lf 2617548835) (lf 131952670539816) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 68725987057693)) (node (node (lf 10805715081) (lf 3359031) (lf 10805715081) (lf 10805715081)) (node (lf 57727112241189) (lf 15436636262) (lf 57727112241189) (lf 57727112241189)) (lf 112713432342661) (lf 57731273482311)) (node (node (lf 118208171532435) (lf 3408225) (lf 118208171532435) (lf 118208171532435)) (lf 3288719403) (lf 14832771277) (lf 68726792233005)) (node (node (lf 6936696433977169445004) (lf 12886007872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 3691405331) (lf 122610110881943) (lf 1666396739890462770))) (node (node (node (lf 84122371432581) (lf 3178773) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741763391493) (lf 109963242962996) (lf 24741763391493) (lf 24741763391493)) (lf 4228341815) (lf 9298154428528259072156)) (node (node (lf 10403111059) (lf 3309887) (lf 10403111059) (lf 10403111059)) (node (lf 128104984289447) (lf 14362001487) (lf 128104984289447) (lf 128104984289447)) (lf 8486466157489704943750) (lf 127558852591782)) (node (node (lf 84628054252200188107194376) (lf 3539303) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16040452267) (lf 1712209) (lf 62129856929895)) (node (node (lf 10805829783) (lf 16912449543) (lf 10805829783) (lf 10805829783)) (lf 93696104730989123407855654) (lf 53332287332425) (lf 7986798647)))) (node (node (node (node (lf 1597587) (lf 210014103650366) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 92369446043676) (lf 53328528777233) (lf 53328528777233)) (lf 31339638497305) (lf 136904298930329)) (node (node (lf 9887797121270329483268) (lf 3277089) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 56627600613411) (lf 131953610063926) (lf 56627600613411) (lf 56627600613411)) (lf 1441187619047669808) (lf 53332690018337)) (node (node (lf 86321931657349) (lf 3244363) (lf 86321931657349) (lf 86321931657349)) (node (lf 129205167038635) (lf 123159664394326) (lf 129205167038635) (lf 129205167038635)) (lf 8560226109437932765320) (lf 136905372803301)) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 62125695639569) (lf 8855446076609906966728) (lf 62129722695729))) (node (node (node (lf 10000375941) (lf 3162371) (lf 10000375941) (lf 10000375941)) (node (lf 88521223381137) (lf 98967321215016) (lf 88521223381137) (lf 88521223381137)) (lf 106115557187765) (lf 1810525)) (node (node (lf 1695903) (lf 3326251) (lf 1695903) (lf 1695903)) (node (lf 100617059360931) (lf 138551351017536) (lf 100617059360931) (lf 100617059360931)) (lf 565315) (lf 8302034753247350751392)) (node (node (lf 47832446984211) (lf 3473751) (lf 47832446984211) (lf 47832446984211)) (node (lf 130303739125925) (lf 16644882534) (lf 130303739125925) (lf 130303739125925)) (lf 5436448837) (lf 7315742763)) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (lf 106114751733905) (lf 12544200349672429617172) (lf 132506789224625))) (node (node (node (lf 22541129293829) (lf 3178761) (lf 22541129293829) (lf 22541129293829)) (node (lf 6644097059) (lf 100067101294636) (lf 6644097059) (lf 6644097059)) (lf 9298023808193998979228) (lf 105180088500219139439820828)) (node (node (lf 14027071633) (lf 3506487) (lf 14027071633) (lf 14027071633)) (node (lf 26940786647049) (lf 2031811) (lf 26940786647049) (lf 26940786647049)) (lf 125907840311429) (lf 56631493189671)) (node (node (lf 7895918115861830975622) (lf 3539297) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3154468903) (lf 13758931085) (lf 130307900350637)) (node (node (lf 8117414157133615890572) (lf 14228185172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 29140480991253) (lf 999917878962077846) (lf 2039989))) (node (node (node (lf 110511187370117) (lf 3326231) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (lf 4228309023) (lf 6510338139)) (node (node (lf 46730922074131) (lf 3440961) (lf 46730922074131) (lf 46730922074131)) (node (lf 8560081976655523119240) (lf 1867855) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 40136939708425) (lf 62129454243913)) (node (node (lf 88520954929289) (lf 3457387) (lf 88520954929289) (lf 88520954929289)) (lf 8781505959783715651750) (lf 62127843418129) (lf 7584210991)) (node (node (lf 12819095707) (lf 94568200896536) (lf 12819095707) (lf 12819095707)) (lf 93696104730988573316399126) (lf 123709622509781) (lf 16712016089)))) (node (node (node (node (lf 1409359877) (lf 141304224751809) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 105563585773596) (lf 53330676293657) (lf 53330676293657)) (lf 11511025036863824265240) (lf 9150593986187843240088)) (node (node (lf 95118293049477) (lf 3211559) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239724199971) (lf 15302344762) (lf 30239724199971) (lf 30239724199971)) (lf 1441187618644951072) (lf 12986944728738332016672)) (node (node (lf 117108257235077) (lf 3457357) (lf 117108257235077) (lf 117108257235077)) (node (lf 1053937981860438178) (lf 16644751446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 745549) (lf 136904835899561)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 97318524526761) (lf 6107603027) (lf 13577312605488510795824))) (node (node (node (lf 13221666949) (lf 3260675) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938193) (lf 13087604776) (lf 123705863938193) (lf 123705863938193)) (lf 103916399665309) (lf 68725718605909)) (node (node (lf 2214731789) (lf 3178801) (lf 2214731789) (lf 2214731789)) (node (lf 6715398561535624495238) (lf 14228676692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1614019) (lf 9445746396616225063072)) (node (node (lf 84023517546408279781031942) (lf 3277149) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 130304812884109) (lf 16913465468) (lf 130304812884109) (lf 130304812884109)) (lf 6241755205) (lf 16040960235)) (node (node (lf 10478164982626875768844) (lf 10201653272) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 8855301943827497320592) (lf 52232775721031) (lf 9445818464107209818288))) (node (node (node (lf 40134925950981) (lf 3178765) (lf 40134925950981) (lf 40134925950981)) (node (lf 11476967587) (lf 15302230060) (lf 11476967587) (lf 11476967587)) (lf 4362592315) (lf 139103053766813)) (node (node (lf 1543675923) (lf 3309881) (lf 1543675923) (lf 1543675923)) (node (lf 89464347790445215167578120) (lf 117661166649416) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 108203214782563847118569510)) (node (node (lf 31337759301653) (lf 3260771) (lf 31337759301653) (lf 31337759301653)) (lf 7449600047) (lf 663631) (lf 132507057627309)) (node (node (lf 6375612447) (lf 15033491552) (lf 6375612447) (lf 6375612447)) (lf 1387137825643986964) (lf 122060220711062) (lf 1876181))) (node (node (node (lf 110512261177481) (lf 3490073) (lf 110512261177481) (lf 110512261177481)) (node (lf 125905692565667) (lf 16644472884) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 6376054815)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 1400875) (lf 16107823216) (lf 1400875) (lf 1400875)) (lf 57730333745161) (lf 1621357445551800392)) (node (node (lf 119307280490633) (lf 3342703) (lf 119307280490633) (lf 119307280490633)) (lf 62125695688749) (lf 62128917192721) (lf 132507192090855)) (node (node (lf 14966841503) (lf 10201096216) (lf 14966841503) (lf 14966841503)) (lf 12752183446) (lf 123709622509769) (lf 208915598770268))))) (node (node (node (node (node (lf 1106053) (lf 208915598770268) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 117657945423896) (lf 35736342749209) (lf 35736342749209)) (lf 31339772813353) (lf 136903762043033)) (node (node (lf 1155085) (lf 3277083) (lf 1155085) (lf 1155085)) (node (lf 125906229469349) (lf 109963377180726) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299262110) (lf 122610245099679)) (node (node (lf 29139004465157) (lf 3342663) (lf 29139004465157) (lf 29139004465157)) (node (lf 58827831894059) (lf 117661971955796) (lf 58827831894059) (lf 58827831894059)) (lf 99135754527527676485861384) (lf 128108608659625)) (node (node (lf 972865490711134344) (lf 3482023) (lf 972865490711134344) (lf 972865490711134344)) (lf 26941055115281) (lf 132506252353741) (lf 1080995317645164718))) (node (node (node (lf 2483200005) (lf 141303956250817) (lf 2483200005) (lf 2483200005)) (node (lf 87046201075363972919787536) (lf 123155772080156) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 105015911211163) (lf 6376087635)) (node (node (lf 253969) (lf 3424553) (lf 253969) (lf 253969)) (node (lf 88859811120685952352403462) (lf 116561118134336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 141300197728433) (lf 123709890961617)) (node (node (lf 7822230220957885309060) (lf 3424597) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11068262641749675245580) (lf 16644833376) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1679555) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (lf 132504104607919) (lf 51132995624981) (lf 132507192107217))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 123708011454609) (lf 123156577386536) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138589) (lf 53332555767837)) (node (node (lf 5436088337) (lf 3473717) (lf 5436088337) (lf 5436088337)) (node (lf 26940786663461) (lf 1867843) (lf 26940786663461) (lf 26940786663461)) (lf 11953832472922519257092) (lf 1062977070777794724)) (node (node (lf 118208171548823) (lf 3318163) (lf 118208171548823) (lf 118208171548823)) (lf 8707709974640019669132) (lf 7315496973) (lf 68726792478765)) (node (node (lf 121508719730843) (lf 12080701492) (lf 121508719730843) (lf 121508719730843)) (lf 3557187603) (lf 103367511432038939215052822) (lf 811091))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29139809902627) (lf 105565196386356) (lf 29139809902627) (lf 29139809902627)) (lf 4362592287) (lf 139103053652125)) (node (node (lf 3422773267) (lf 3522875) (lf 3422773267) (lf 3422773267)) (node (lf 92919941079177) (lf 138551887888456) (lf 92919941079177) (lf 92919941079177)) (lf 127008023060679) (lf 130857454854342)) (node (node (lf 84628054252200188107210772) (lf 3424615) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16040468655) (lf 1695943) (lf 9298240007368015970476)) (node (node (lf 6375596055) (lf 16107233392) (lf 6375596055) (lf 6375596055)) (lf 34638441930791) (lf 53332287348809) (lf 974935)))) (node (node (node (node (lf 1204359) (lf 210014640652382) (lf 1204359) (lf 1204359)) (node (lf 35736342732825) (lf 131951596797976) (lf 35736342732825) (lf 35736342732825)) (lf 31339772715033) (lf 136903762026649)) (node (node (lf 24740957888517) (lf 3522845) (lf 24740957888517) (lf 24740957888517)) (node (lf 8412526040113556504708) (lf 123157516910646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356228145) (lf 53332690051161)) (node (node (lf 86321931657363) (lf 3490121) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816082665643) (lf 131955623329876) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013001) (lf 136904835915977)) (node (node (lf 32437539397651) (lf 3391859) (lf 32437539397651) (lf 32437539397651)) (lf 62125695672337) (lf 123709085524113) (lf 62129856946257))) (node (node (node (lf 10000343173) (lf 1157563659344281792) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910169) (lf 16644276252) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844155546) (lf 14832853147)) (node (node (lf 1433745) (lf 3195179) (lf 1433745) (lf 1433745)) (node (lf 100617059377319) (lf 126456722931776) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595480224) (lf 123709622460577)) (node (node (lf 30238650343447) (lf 3359063) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318390292645) (lf 2031844) (lf 97318390292645) (lf 97318390292645)) (lf 1925315) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 106114751766673) (lf 12544200349672429731860) (lf 141303419363537))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 2885984291) (lf 16644374568) (lf 2885984291) (lf 2885984291)) (lf 103915996946589) (lf 68725718556749)) (node (node (lf 11879456905) (lf 3408183) (lf 11879456905) (lf 11879456905)) (node (lf 57727649128487) (lf 16107044931) (lf 57727649128487) (lf 57727649128487)) (lf 125908377215173) (lf 61029942616103)) (node (node (lf 118209782145171) (lf 3440993) (lf 118209782145171) (lf 118209782145171)) (lf 3288719399) (lf 15906513101) (lf 13429734148749316948012)) (node (node (lf 8117288054694580748428) (lf 13422878792) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 3959840803) (lf 119311441649815) (lf 2072825))) (node (node (node (lf 92918464454789) (lf 3211543) (lf 92918464454789) (lf 92918464454789)) (node (lf 29139809902597) (lf 13893009460) (lf 29139809902597) (lf 29139809902597)) (lf 4228341807) (lf 9298167940976408625308)) (node (node (lf 84672462880915) (lf 3350935) (lf 84672462880915) (lf 84672462880915)) (node (lf 128104447402121) (lf 14362992726) (lf 128104447402121) (lf 128104447402121)) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 88520954929301) (lf 3178857) (lf 88520954929301) (lf 88520954929301)) (lf 12819226791) (lf 53331750395977) (lf 7584211051)) (node (node (lf 12819112095) (lf 16912539772) (lf 12819112095) (lf 12819112095)) (lf 93696104730989123407855638) (lf 53332287332377) (lf 7986667575)))) (node (node (node (node (lf 1597603) (lf 1720439936224313406) (lf 1597603) (lf 1597603)) (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (lf 35737953443865) (lf 136903761928345)) (node (node (lf 86321394720901) (lf 3326241) (lf 86321394720901) (lf 86321394720901)) (node (lf 30239724216359) (lf 16644489270) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047669792) (lf 53332555735073)) (node (node (lf 99516339658901) (lf 3260747) (lf 99516339658901) (lf 99516339658901)) (node (lf 102816082649251) (lf 15302574166) (lf 102816082649251) (lf 102816082649251)) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 62126769446929) (lf 8855378520966094717072) (lf 62129722499121))) (node (node (node (lf 11074117765) (lf 3195139) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893785) (lf 100066832859176) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3457325) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127005338427555) (lf 13423370312) (lf 127005338427555) (lf 127005338427555)) (lf 581699) (lf 9445746397716005191840)) (node (node (lf 47832447049751) (lf 3490135) (lf 47832447049751) (lf 47832447049751)) (node (lf 130303739125901) (lf 138553901154406) (lf 130303739125901) (lf 130303739125901)) (lf 6241787981) (lf 7449960491)) (node (node (lf 10477894764999764770828) (lf 3506559) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 132504104607913) (lf 14564368533) (lf 9445818464107210014928))) (node (node (node (lf 40133315338245) (lf 3211529) (lf 40133315338245) (lf 40133315338245)) (node (lf 6644129827) (lf 116559775957036) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 123709890978005)) (node (node (lf 14027202705) (lf 3522871) (lf 14027202705) (lf 14027202705)) (node (lf 57728186064937) (lf 16912449603) (lf 57728186064937) (lf 57728186064937)) (lf 125908377182341) (lf 108203214782563847118798918)) (node (node (lf 7896026205551422750854) (lf 3162467) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7449468971) (lf 15906611405) (lf 139104396091621)) (node (node (lf 2214846491) (lf 14362001415) (lf 2214846491) (lf 2214846491)) (lf 1387139475112869924) (lf 122060287959190) (lf 2072805))) (node (node (node (lf 110512261111941) (lf 3375385) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517145063587) (lf 15302295604) (lf 99517145063587) (lf 99517145063587)) (lf 96111964126363120197550110) (lf 6510338135)) (node (node (lf 29139004465171) (lf 3473729) (lf 29139004465171) (lf 29139004465171)) (node (lf 1044928033423917192) (lf 1867983) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 48933703852103) (lf 62129454243881)) (node (node (lf 119307817394327) (lf 3309933) (lf 119307817394327) (lf 119307817394327)) (lf 1450033) (lf 62128917192777) (lf 7449960551)) (node (node (lf 14966579355) (lf 98966247473176) (lf 14966579355) (lf 14966579355)) (lf 105015642742935) (lf 119311441764553) (lf 141303956185305)))) (node (node (node (node (lf 2483101701) (lf 141304224686305) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 13087506460) (lf 53330676293649) (lf 53330676293649)) (lf 1531963) (lf 9150562459341049888920)) (node (node (lf 112711552966797) (lf 3309863) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628540137507) (lf 126456320278586) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421873) (lf 12986944727638820388896)) (node (node (lf 117108525670533) (lf 3178833) (lf 117108525670533) (lf 117108525670533)) (node (lf 1053944579064422562) (lf 138552827412566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 876611) (lf 128108474212521)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (lf 106114751783085) (lf 5704933395) (lf 13577312605488242360368))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 109962437656616) (lf 123708011454621) (lf 123708011454621)) (lf 103916399599773) (lf 51133398294557)) (node (node (lf 3288473613) (lf 3309873) (lf 3288473613) (lf 3288473613)) (node (lf 8486285992611741450374) (lf 14362001475) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630403) (lf 7181492323)) (node (node (lf 87421443301523) (lf 3162463) (lf 87421443301523) (lf 87421443301523)) (lf 6936768500368374268044) (lf 7315497029) (lf 16040943787)) (node (node (lf 88521223397517) (lf 10470088732) (lf 88521223397517) (lf 88521223397517)) (lf 8855301943827497287824) (lf 52232641470487) (lf 9445818464106941382832))) (node (node (node (lf 22541666230281) (lf 3195149) (lf 22541666230281) (lf 22541666230281)) (node (lf 11476983971) (lf 126455380754476) (lf 11476983971) (lf 11476983971)) (lf 35738356211759) (lf 123709890928845)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 89464347826474012186542088) (lf 123158724870216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687899719) (lf 108203214782563297027211302)) (node (node (lf 31338296188951) (lf 3309923) (lf 31338296188951) (lf 31338296188951)) (lf 91277957943850287122169894) (lf 647239) (lf 139104127590605)) (node (node (lf 2080595991) (lf 1867783) (lf 2080595991) (lf 2080595991)) (lf 1387139475112755220) (lf 1777753) (lf 1876149))) (node (node (node (lf 110512261243017) (lf 3522841) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 105784551419033653416149022)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 32438747504683) (lf 2031695) (lf 32438747504683) (lf 32438747504683)) (lf 99135754527527676485877828) (lf 1621357445551800360)) (node (node (lf 720660063086346376) (lf 3375473) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737416622121) (lf 101553310987325458780586000) (lf 132507192090799)) (node (node (lf 8191210140627843104918) (lf 13087473688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12282282134) (lf 136904298930391) (lf 25502392428))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc441304d0785621e043744d058772340e03e82f89a030f0c1ee46738b4219cc2e04cfd813633f267fcc45189a33f611a81d49203265c4804cfb955a1f445594859932e216267cc6170e4e01fc28d49338d36211e423893282f70334017817b010533de2ff85d699eb0f645c685ae99e71934400491b9236148a678c8c302c533be5af849699db17bc0828ce699d70b64674c2910805339e0b68ce591860f62671c3c107e133862bc850497eb0ffc1fe836f17e9337e2eb850b0bb9312666a8c491001337622b840299b7185c3938cd980fe145a66bc6bf0d822d4a66ac6450b5d334e39086110ff13346097812b16b1333e1e083da924b249428189a31215333614883fe9997104c1ef4cc98f9616ba663c6710bb9331649788a297df31dc454cbef1151330e4028cc1989216ba65fc7ff197b2ecc3d04cbb85562eea65cc1330fde0fba214c19d08512fe61d7839f016d2d2e5a580aa90ff084434f487d97f221f243dc99910f52146428887e90c7218c0554cb7918605b265ac457096132ce47a88d1190d212e42588a89963050c0774caf85660fea5adcb5b05c5229e4cc88a6995b115c1fe4b5b96b6229a655c5770d3d32a60a783fe922b24542914b9197222492653c1490bb132963488166836703b40d94ca388ae0fea650c5f100ca05b264fc14907f9327608285b099370edc3e0417582ea0bc264cc7250f8124f615583fa84db09b41714917927a20fe291883f122d325e04f8348992b0a5c23483ec99270da412f831e836707cc0d94c9192a621f2647cb5b10f532361e18b80971308c45c44c8b82920ffa644c4e70e0a1bb2643c7ed05360fb2642c46d0fd2308e61187fe99071c1c1794c8196ce125263fc045008e0fc263ec7e70cee31ee3228813184220025e2c7c5178931e614d86f905bd31de08283de925f26bc4974c7588f210b2639c241076a12c2436c71d05120bda086c005021a20d44cd886c98e3051c2eb4c6f828a02da636c201092d31ae2318494971f2e3c46f49ad935a26bc4604c69874a02da633c3bb074e02da632c1491811318e1e183d698c3267441b4c5f89da1c4c2744c5d87860f7462dcb730ffd31664cc89a498af1cf43c2837306da10aa62ac1f70c621a22629c59b0b85030e28180c309fd314608285f107b21f2c2d84c4f8f8a204a626c09b1889312e1b8836705f131264d289279332249a124c1ed0491311e3f4846d07dd311644680b718870674242842c911b0c3c4464c4186de0be261fc59d0c7a16ca61ec7710f3130ee27385dc987306840774c379226148a446c4830855213e427888c986b06740ff4c3391960f72618c27505e130be1888430982b12141fe484590ea148c422891a97fb11ec5fe41ef8cee204a0f5c1eb085a10c40f78c14985b0e7405b485390a626b44094c2b855e30a624183f8984f1c9c60b4c25864e0cb439a830c9847204c610cbad133d307e17c825b05f53076322869e983711e41fe4c19855e02da60bc6170ff130561b580b6982709e417b4c11893a303e5ec83de981b0eb417d4c0b85660bda604c4e70bb11ac63fc87cf106509263588248980f1d2c5f5c32d17d61ffa602c2ab07fd300e3e78ab4980300645ffc4bd097e145a5fec47d016d2fce1578bf297f70aac1fc4bf992a626a25fbc36517eb07bc05b4bf388fe0fe25f8c3a3055e0be25f7c84b118d2fb62b285670a31223e428888e97d7269c45bc987116d2fa61d180b697cf0bec17c825b051d2f9628c85170a96136a423c847129d2f8e2cd85b097c319444024bdf89ce1bb25eec86f110726744414bb5976a24925edc3a904fe0bc25eccb4d11e52f5e3068113030922be4ce88ae957b2af400c4bd58b1a14625e9c6170c262c9a5e8c6170c1a2c425e7caad048a2c825e6c3b70f712f2e5338a7f103a29f25e4c6170c0a2c725e3c3b70f7d2f165d784949787203c5e0cbad12952efe2368812977b02ac2918863133a244a5ddc3fb07fe07e40aa4bb996ce12724a8c95312a12ede34d89a193422ed64d1894c97672d944c04bb1975a25fa5d7c811172b2e544d649679332259a46bc85111ad2eb64d789ac9757259c4cc89b292c7258c36c4ba98e0e1ba25d3c1f301da054a5d2c20f09392e8e338880e974326cc468c99911a12e7e15986ec973b170c5cdc9b3173326644994b9783ea18ca5cac9af11e1232e42888ca972705a4461c8c31723268c43c498d8f9a20044c68b8f935e267a5c6c92b11912e2e32888009713090c05b4b87931a1f32035c0ab00d621844cd8854970b1fb436c87c907e12e0e04d8348920f241c435c0ab108a21aa5c0c26b07ad2dfe04d80d8940301e45004b7d84be0b0a5bdc233048e02da5bcc3b900f20be25bbc60715b92dd61e1880507b22dce5a789a49257213c4954b7187860f625b7c349068a097418f4b6d843a2da25b5cb67092d2da624b880116cf23cc5b2c9a313412d8e2c986b896c326bc4b14b5f91e223364d788cc96bb1c641dc82fb01a21f025adc99911e92d6600280ab106e2674431483b800a20e641d883896af0f041ec48fb90a223ea5aac9a312492d4e00285231072265c48a4b518a6219b25a7c84711892d364d188c2969721844cd88bc969310fc2138344968f08f411680b6968b1c3415982f896871f5453d452f8a5e00625a0c40514f92cfe202840d13ed) (ReplayFast.packedGroup 6 0x27662c780d893ab03ac21649d1878226741ec89cf969a233a4e6c437084e128c1a249cb80f6164406c49c3822632c24dfc3c5078e20ea4dec999085926be0ce8485085d268e21b839f075e10a65fe8429016d26761e083ee93370f041f64999835a14b24cbc75b0ea6005c4ae428d868a0cfc3a9875b002e003414641eb887e3112058c0b103d526563f78d488033279c00c499193ba26424c7c9ef131d261e4de8986930b27ac4c2497b939625ea4bac9cd12e925ce4e389729327275455e496993b225a24b0c9e512c1257e4df895e92bb27844ae49539386254a4a3c9cf128d23be2b38c5e897f014425f47a586e61e92344c04f0d1113b62b384ec89d3159c27444eb8ace13aa299c9d111dd13962af84e489c7157c27144e18abe1382272c4b709c9138e25b84e289c312dc2704017802e14ca006c00d0a65005600a853280332b4400c4991958a00624c7cad90031261e4ff8018930b2b5400c497b950a00624bacaa3003125ce535801892d32b0400c4961959a00624afca1f00312576564801892a728f400c4947956e0062477cab9003114b62968018897f12fc00c45278a4e006225ec4bd0031210e4778842916b23bc45a48a191de228244bc8ef112d222e477888a90eb23bc43a485b91de216a291c9470a4502ae4a380aa800b251c0024889928e2222432c97b10c920f64bd883c9177265c45d48d9932e2362438c99710e124164cb890490c32674430493f933a30da41bc99d106d217e4ce885e90d3266c434484d93362132440c99b110123f64cd893e915b23f445648b991fa22e249dc999127524364cc890c923b268c48e48e193462382420c953108124de4a98936921f254c4874919930e24622a4c9870a910d7e4c3835e805b261c016495b930e26124acc98712d11cee4d7873a8c5726bc3154259935e09623e6c9930f99255e4ca87cc927726443e6491d931e1f3239dc9730e7524664ba873a8d87257c36148bb92b61b0a44cc9610d8521a64ab86c290cb2574361486192b21b0a315c93b0c55152648e85488a472464291435f91760d7a12cc89904b102ae43480aa909b2184055484990ca02aa016c84900592106426802c800b2104002483d907a0012421c84300091e9639e87a50f09349e2f38d6499ff10fc67f4cd79a3e349a668c04519a1244e2b1891298af12ec66b4c4d887e31325ffc56b18ad07ae05a81ea97cb2ffc5f2406b808601aa6a4c5e51b3d34163928d049a0f1c1c6a44c5f897e317a124c0d50491311e1e48c46854f011c15342a3808e0a8a09cc04502710a9602382a48d8712ec36145818aba1602263c4b5098d1dee2b1877a8cff158433f44c9896a1322034c04300d1019e021806689cb012427244e38092138a270c04909c115fe2ae857e8b0715742c1413d808a04f209dc0450275334e3868d0696fb209466944d9897a1362042c04b0109020602580808107012c04145978aca165a2ccc5650b3116562b2859482ab01340aa4157809a055a0a9c04d02a51a261b48b7c8583013c16042bf809e0afa15ec04f05790b0e02782c28ad315a434447838ad61e0a3c2c56b0f091e1e2b587868d1715a434544ed897e13b2274c4bf09d11e262b5878889d712fc2754d0d86da34320bdc04b02f531562b48c54974f01345d34da189ce1b9a6cfc59b0266170a6cec4e719b1366e439886790ce02aa630c00518c221ba62cc65118b136661e383c504de20ea41bc8370009365e03782f09b2b079c409431386260d026c9c9a50ffd239e47e88e697ef108c46088df935e237a44dc0d317ed20d60a783fc84e7001413988351336226a5c3c9af170d0e861d983a1016d364600286c3108623bc4b04d8f862210aa09fc13f01dd2dfe03d8b7e9b1b13042d64d8b862609826c4c10b1073065c00288391109244e291877b122626744bc4d878c26163435a4d8586e602da2acc0791a4206242ac80350149360e33885d29b0305441fe4b7b87f60abc5bd4d7f99920f626bec5570ab20d126bdc80116e60f7a660ccc1100135e60a485d49aef02dc6bac04d009e0fe26b9c1b3030535c621f8d6f862a10aa6b6c54d0aae1ef26b5c75b0d8d35a60d7842c9acf19f433d8bbc9abf357c0554d658d3213c42e04d638ed61bc26b0c0ab0442357e430899b112135763ad8d489ab702bc056848a98b3042462c4d5985361dc436e45db89ce176a6abc0530301219e4bd88669aab155c3344d3d8782321a5bfc59116fd349e6938d3c89b712f426d4d539a4e136c28d4963935e258a6a8c1b50cd9353e1ed8d4d91520b6a6a5c1430bad352614186c69a8f166c2d74d1b9a36108a6a2c0f10305350e2a885570d8d1bbe2b585670ddd30661fe83fb028a30626a0cd2d07f534fe15783fa9a7b1efc3e085570e7a14ca69dc03b024934e622b876b102134de31685d29a6b01fc0c34d338252170a698c5510a9a14425d1c76b174534be08a81889a5b120423f80b69a5709ac5244d2987822e02693c4bd097e1442692c3b517d1348e0a481869a4301e406c4b518a562d4268fc56b0aca1efa68ec4390959346e0c581cc9a33166c2e24d178e962cb23d0c5310cd119be2bb87a08cd719bc294866a9a2b1f143e18cf498b30f64462c8c518b22002689c1291a2319c42eb4d0f8f960f4c2d84d0d8e7e0c72685c27506220cfa684c275055a)) (q (ReplayFast.packedGroup 6 0x12ca785c6471e13166c2d785c11e0f2d544984f05820a2742781cb87118132ce1c98463196631aa780c93712d5370620b83931b813bfe13e828b0a5d2d6e5ad849c9007200c5d9879c9dfb10cc2158439035d3bee49d89a496bf2d7c4cd446188c23be610584969def0fc41f6883d03ca21cc09d4ef18bde3bc277ac187030a3bce11a81249de30f04082840919aa3bbe5c683d89ddb08040c44eeb871a1d2c24c8ee996ce1ffa270c7c30b36167c36d883712061382566c1011822127400f8acc9dcb0da47724ee7834210b2772c25f063931a61dc8c6896f72dec2584ee38782118c1f7485f969a2d546284095837206f40f0809510be218a483c90709c13b862c6851a9dbf0a6c64386dd11a725644694c6f9a5a0fec1fe82bb18dd3b7618d826087970f2c1e6883697732ee44034edb8ffe2ecc3cd4ed9970209ac463884b18f13b5e3f38677101d3b563ff8ed397661e626ffc7e7125e2eb42e08dff101d3b462f685b51c3e130c5de4eb5918a3ad2767c3b1088a12ca766c6ed0dce3b2e1b882bc97232e440b44ec9904a163430886bc9d8f108c0718ec58842108c39a81971116246a753c82b1d4d3b0e2ce863d1d833aa44004ebf8e960e2465f4bb197621e7a5e1cbc30d31056e2f286450ffa267c4d289a9125e249c4a8815a9d57053c6044be38bca2f8a492c5ef0c8a3aac3fe44b78be212dc25c84b514d2249464e4ba587262e9275ccb8b13423ae275ec5e51a8d3aee2f7857d0436307275cc5f10aee084460e4df389ce1b9c3768df306e214c43c2415b8c8a166c3f3867719aa170c0ad869a9d6f34b42564eb5882a391a759c0f10b613ac62f78cd496db19145b64eaf879211b46438ead97423762235c46b08d22122722c1911c893aae4d289270b693aa64d289270b593a9e2c685fd0d792e0e1d78b829d4b167c2d84e9b9d263a6a4f3c45713cd116e0ec81e70d35075e22d81d7092d3a8e2b686bc83af075c2114ea183b205a274fc7770dad32561e48c949cef0f240978e769d3b24fc7328e3717793a6e74c8bbd040e119c24b4e9986fe119424a4e9785721ba20b5c13d02d525de23688108e9f1d3c29189769d2b220c0cb4e9387223a4610c849c9d1f0824097816a922f1dbc4084655922e1952746c1df08453a2e32787490ff93a262ae85610d313a1e25c84b50b59394672884c69d0b38047258bbc9d072bd456389df17793a06030816c9c5712cc71584ac84db3a0441d805904d93a06132829305b5323e1f68c8f07dd39fe10c88489cfb02740204e7b85c6093417042a7854e0b8273cc09f0ab539de23583ee9ceb19c44094e73843a125a738c45d07261252737c56d0d6939b61c382e29cd70b7c666c129199939a602f820d02d9399e09483fc9ccb11d423988629cc726fc48a4e61878a0f1c1378e5e99d3115c6744e5f907637ea72ec05f1cb708640b64e59842a1a7a72bc6370d353956022804302d5394e2ae85610d39394602c802b05c514f62d7853d0b61393e0158e4d906e2272724ce490cfd392e25c84b50b6111661bf8459092939262ce86250b5d391e0828b709c8b167431b86750c55390e2cd859f18c204f2720c1db03ba204a71fcd5f044938f62b18561101d38ee25c84bb170d387633c8e1c9c7311bc71bc775102138d60de85b5010e13040204e33936a256436b4e31927626ca717c1051c0d38b622e8dd89c5712046334df19be21e7a714cdd908ae12a2713c7e5166938963388e238ee21f944074e2181d6048a70fc59d0c6e16ba70ec4711025386e3f38b1c9c33062c33886329c2f02cc05683be9c2b2ec43cd4e1397b20f5a708c45d1b51383e25984ad09022fe2706c5cf07fd382e22b8dd89c1331dc4618ca09c0f2dc45a688f31c0b117424b4e0384d62972700c045008605a26f9cdf30bb137fe26e876b0dcd37f61358c109bf7119423388489bf311740f74df7825205a26fac92f10ed37ce0a885690ba537c64a889889bdf17bc07f86470b5d37b61b782be9bd71b9c3768de986e21e126f3c10b16a537964078de3973617026f0c45d1bbf12546eecb951bb1376e2bc856f1b8907be3f381ee9bb31f943b888109baf372c6eacdcf16793296099859b0bde2304464892f192224ac6524dd3921a260a652c995194a16ba6e8c76b0dd1373e3e88b30806f00dc0ea4dcd8e1e1ba26e5c7cf1b8d37260fa81fd0c6535960068d649b8f1f5c5974dc58cea19e45de4dc380be086c0b64dc180ca1bec171425986021b0412c4dbf80b20b7a6dec59f0b5d36ee273870f0dcd36e63f482970eea0fb46dbcba1102136d601b89849b6723cc5a68b809b6304141ec4ba7974e175a2b9c573177936be39b8dad800a22cc1854dab81c62f760cb8bdd027536a61c284949b4f2eb44084da588da1fa41e4840f188e323c1f64da3897e1762647c297191d367e4a2867e9acb005c00a89849037207440d8aaa9a930bfc5ac4c8f8526334262fc7cf0faa29fa622c4c50b69235646a89370b8930de453898295b3157c48384e495ab1f3c5734ad186021082566cc8f02d92b263f483ec958b290451d8b58958307cc0768156957b10fc04d833e95730e0c3a28bbc956f10fc5c14aa390d62522542c3ab073a35da535c31104ea0aac1304a3d88f210dc2548bf9143f05141fe49ff875212a24f3c3b1105612ba4f2cd6f0029) (ReplayFast.packedGroup 6 0x52c2f785e507fa2aac55481fd19ed02d605a85df1ef634b46c083fd029625a42f089909fe702d455389931a5a3fc60a583fc9fd3177c4fc8a811ef62a3c2f787d315153f9e7f38fe91fd93fbe59f8a649fdb1f4c7f5c7d514e13fa61bb8fdd0e4e0bcc17d8fe71fd217943ea89f69fd301dc02787d514e629bc59f89f714ca17bc15582af12e602dc0a78a750d0a337a7f3c4131fcb1f445054fe38e4e3f8603f82fa9fbf12e425a85b29fbb1c9c7edc07d05f53f6610f84930842093c1a68b589faf07cc0aa41018202016c0b64307922a0c1c4244fd585720ffa7e9c085030d3f460c1802f030d3f3e37184ea9b4f1f943b887ff1db6267c2478da68b932eb449787e70cf618ac2e4881303c204e24f9cfcf1472104c4f94fcf882210544fd4fcd9f9628e42028a369f9710442038a809bd700cc26d456b89ce30246d085d30dda37ac026856b06e21a14352852b016e1464288807109b53f2651f841115493f1e4d288009f8b163c28d4fc38be23d527dec6511d793ae61e18fc299e328944f88a231e82286250bc71105661bbc3e987d5173e1ba41ff83fb00a20dcc0fc80b71796098c50b8141029201e427482f90c2e226c69d818897970bcc06782f6942f1c4415987d50fa22e7c1fd86e906e61bbc02883ff03f202dc28587f908ae1f4c3e78a171e5a11e45e583ab1a120bcc17c803100fa12fc0a784e8979704a422a8bcb0f0a20943d882f900a633c44f88a271446286450e8a3108262db2678ca771f823ae450582111f7a33c42f78aa69d732824555820f19e12f2e298873f086203b40d7450b80a20ffc2e7850b17760bdc17c800900260eac1474a17883e0acc1fd87110dd20dcc3778b9f00a20ffc0fc80b70fa21f543e987cf0f4a3cec2468829104e1284251878505f21cfc03e80cb068a285c5908bcb07863f125e5ca71179627dc5368eb914f53f167e083dd169e26946798b30942f27c45118a19145a285c51881050e9631727e1cfc107ba23245a7892b134a33cc5898b1f0c8e351a7e0c10901fa28127dfc64d176d3ef610880fd02ca21e443d8b6511ea08447dd8cf315693eee20984969f730acc38886e89f6f0a2413c84bf0dd9142e28584e8976b2ed434c4fb58726104424a4eb789be1f9c2f386771d6e1f1c6f24bf787862fdc1eb4fb380ca17cc0b64fb186d60dbc13040eb81d618ca7bbcf7707e13ebe31d86750d353eb614882f09f5715dc34c4fa9876a0e8c69680b71f4f05142004fa582822f5a7d1c1490bf617627d0c64110013e7e0a281869f3b0acc17c8189030a07b46344f9b81ee0f627ccc0f7106d3e3611d8f8c9f2f1df46d04f95876e0bca7c9c77d0dd13e467968aa09f1f0eb464b4f8d845602da765cc891d9636827c5c75b0506341c1a480390fba155426c4f89990e0a6c3e486d89f0f2d944024f85875a1ee27c1c7470ffd3e06414823f09653dfe32285ef1ea92e4e2f28133078204145c98db09efb0f043f481331972274446788d101fa2d944d987ff1002204c40886250a861cc432a4ab9872e1d2455c4f7b90521fe27bcc29705262d627bbc2cb02d1054e0fd81529eeb13142d848d38fda04cc2f584df1eea17143e587c707e2234c36d4f758fda24e449a88d712b20fc43e486da991f103c6474ec98c2220942c685110a3200cc04080cd019e3b2435d862d19ad2f064098bc10d35385670a88109ee718f45de4dd39ba6141a7b8c3cb07e13dbe6ec87711c293db616389ab100132ce14d84630fd2102c1e0899b19660b1c46789ab13722d343ff88011022204c5c085430eee18943a742c78782102c47d88cb11ae0b1c24a4db78fd21bb437382910ed636dc4cd4f6b975a3b5a610cc211bb13da63228bb29ebb19cc7ae88009ecf1c8c41387f89ecb20043ff85430c722452163c3ed058e0f5a5d9c7fd176630f27b1c391043e12727b0c8250e2a1fe279bc7711e6d3d7e078805303113d765b28930908f211c34c4cbd871232f2678c41319e2332a7adc41301fa083c65b8cca9eb3218c4248837137e03cc1ec4f23847608ac6968f22997b32f44034f578e222e7a7aac105100226ac4d288cb124e35fa7a9c2910dbd3d4607881889e9f168433d87e70ee2137c6f24f4d88ca3d2e2338bbc8ee71bdc3b9879e9e931d143ff4f4795721ffa7a2c3df1b320f627a1c59b189319146244f418b36041466a4bb7976e20024d0c9a110013cfe017803b05ed3cf6019803f05ed3cee1b984869e730a4436e4f0f8aee19143fe89a5134e26a4493895b12a21e6475d869f0eea1dbc0b082091da13706787894c97df2fbc6e04f3380c615ec7998dd30f3d3cde6ec8bab0db93cd606e81389e671bd426f85049e63254469385ac9e5f1ff44d08698908f211c2e04f2d8fa22a72795c63510013ca63ff846316d53c9e3b88eda8a1b143412081869e4b0ae42014f2397f212aa790c5770d393c7e3c988109e3b23444d981ee973b0fec1ff845702522e7440a485d89da180c2754093909a21740494f1b831203a40ab4bb188ca1dd41c18bb110292ed65da85ac9e33166c2e04f178f8e1b5a2b9c57d0ae538260828e089e2b1f043db83670f113c4e73988f1175a07ba647c7cb0f86323a788c5770df61e7a787cb550b5d3ade36b8967024f26cc76b4121824200240934be99e1a3adc696822b17d212aa786c23b076a))) (q (q (ReplayFast.packedGroup 6 0x1d2c1088851124a200c0b284c10ada014c28a4deb96262c1c51186771bd503b623c80ed07f93f5e41387cf14fe2cec802881b1fb903b663a80ed1fad406e39387cf0ff2180c2ef87d10fa6400c7f287d520332c2c598901794ee04147a18b169fe704143228ff2a02b337c80a4f3b85661ba41fd83ff03f23cea801cfe50faa400c8084af388f210e41fe83fb055e2bcc1da80b703e631d2801c7270c223dec8054ba389ce36845d185d29e1b1f94232877910213c1e03b8e3185120bea2a7c54f0b31149610b86470a49154e2f086450cee26944a789b30ffa1a643c78ed682bb1f9c0ae435181fe1944660415f9bf20f24718415d8cee166c0ae816102be3c1c66a415d8bd219140ae40b58faa02d20aec69b129625344978b5518a6057475e41558aa6136a05acf0d02aa3f9405a8ffb08260d44575c7d115590d467fd83772006206c20987d310522bac1a89007820a3fd21a8d0110fa6098c1a88d01169e269440086451feb1f44585435184c6401c1bb90110fa60f943938cdf1e5a0fec17382af06a223b45798bed0bbe180c7fa48ed8fa228a21a8c7710fca08443268801133e26ac5d688cb111e376440783dd03720d440f48675078e066423b888911d940463e88b2095e710e47c684a895d70ddc414872719be2bac8088af3202e2c8a575c7d30e4e337c57590171619404613181050c8a3ae4796847907f60acc807c7d1165531f63e58ff29037104c80787d318fa1c9c66f881d10522c1440d9011166e405e159901585f201f46a05011820a098c093900788ae11e479683c31bb230cc4dc41278ee21f941fd83fd04b6049c55ac98f05122cc2093c1290bde053c58f867718a62e6409348199032209c40e8b3a90332ac440c8ab4a0073fec2098ff98fa23fe27ffc82510522ac27fccaad104e2cb27f9c8c507b93c1e7838c529e832aa44138b1a9e1b3f94678c7d51ff90dd625483751f19159639385170a2201f42b24c7d954e20745894a8f88da376240dc81b165107b61b5831c82ab1c9c1bb8cdf1fca02d413187f90bbe182c3088603167e07b40aa8cf11e5a1f548018a8f18fa2a2c2048a70951f29d42048a8e98fb191463e8a65020a3ae64628d0098fb11b463e4cf19d7210e46788f0d09562bac5fe4eb98faa159a678c4391e1a12ac22b8bfd15de40445794cdf8096013c17c4155967e1c9c3fc86030c22182c2ef8fe5016a0ddc3e887d519be3cb40aa8fff19f6123c2098cf09a6724bc6294cf194e2404453a485d8566217266fcb3f0e4e1fe430587d50fa218447f280b504c62c2c3e88a77020a34045908645118907b659f87270ff2180c308860b0bbe3f9405a826306ee337c3e887d5142e07b458a8b0914ea289c2cd8413020a194455585af02aa24b479688cb1a0107b63ea87f90c06182c131837703da33c479681551ffe166c7f68413154d33c63fc860b0faa180c2ef8cf10ff6166c5398eb9144933c63fd8fed1d72288a0f6c26319e22c2a0aac7d508f20fec1fe84b10956096c0f68155086e00241474cf18faa1fe42ef8f4119e228645158a25124624b420981050fd624bc4658a1d1a023cb423c86771a660ff266fccdf14361c9c3fc8611151e2cfc3058a8b1fca180c546859b1e8337bc49389a51b8319144004cdf8e4e1fe430186110c163f9420487d514e229cc53a8a190b3637bc491892f0cee265259fc7cf1b9d2bf63f48e6510c61e4e33c88128a4b370434d450f967e27e20adc67702b63b5c3c987911e5d056e4d889b716ca25443fe87970d3102d67f280b50e4e0ddc17d807705e63f743e98ff90f9e1f5429287f90c22180c2878cdf200a2bf453d8fed14e629d43e0874302b52bf62048afd1a3e401c8018a8f1e822a2a57ecafd200e2a5266fc56705663fa45a1cab1082629ea292c7d10faa1f4c03b804f0e4e1fcc80a8525201e159c15582af1fe602dc0a583fd03fa07d466f80ef1ffe03c45a18413201a2ac47a18b7d15552d0e3ea8b431fda2df47a18a749e83056c3a187bb1e821dac7b5cf6b12454056027882715fa29ec2048a9505560abc5408018a0272aac4138b24a0231f9c33b864503de2f044d8816116aa3af2806caa7104e2c3a7fccff92019403e3e78c5f08262ad2806c7d520171f44804ca7708262ab27ffccfb082629ca7fcc0b50e4e0ddc17d807705e63f747ff87d51ff13ffe3e787d520093fe63e9872706ee0bcc7ee8fff0ff2184430187d114ee3fd47fc9007809e0abc69680b7096207b41fe4ff595e62bac7fa8aeea00b013c5828a7f08122a6415582af1502263a7ffc72706ee0bec1798fdd1ffe0aac7fe5003951a102453950019522102453b4fff90521e2c3e98077009e1c9c7ff8973097e264c4c884bd0a4e3fd42cc89690c0614427ffcff11ffb3fe47fdc7d114ed3fe62048ff78fa22a427facf4102b6248c3c88f6a9fe3013c1578a811fdf1f4457b4a819a5a3fc22b3cfef0ace2a027f7c4131fdd3fce4b9841312e93fc67f880b69fd31f043df83711fcf1cf43c44deb8c9a08445db40b586ee1c9c17982fb1fba3f9c05a4cf7879211b41fa40b58e4e02d47f485df0fa21f542b38f7b14161f542048fed0bde29d22b3ca67081227ea2b2cf7b104e166205ac5df00ee013c39382ab0fa21f4c05a82af016e149629285650ace37ac28840b58fa63fcc05a897513f6) (ReplayFast.packedGroup 6 0x32a458089eb130a0a246a083b51b2d082658089eb0566086c383820919523f7437489851f6e1e1479e873d0d8d1bbe23c83fa8c371f6459e45cf8502365a200cb0113d60acc38983fb1a5a01f41da82f88733013c53e421b85661c4c5ef4209927a09e45e58d2c83671c1c3764165882a29f2027cebb1d121f448048d1f009e05942e583ff07f629bc3e887cf0fa63834277868d0f16056423f8b2b0e22285c37786ed1f1a02dc1da8a5909d2285c388847f08f232a430d87850b9e14ac29887f90cd206cc250812303a105967fd8ebb1c1a347c20087d120161f4c58584130412041437a8ff10ee21f9436485770be613bc1f289e115ee2bd46f784eb0f8e167c10d8b3117d228a410886470d3e16d45e1894b12aa19c45b088510bba1b5c09484f502c9086e2f981051c96387c02386f50ee21f9420985770c8a32ec78787450e9216d45e18359127e246c262867911d2210c23b824d1d71082602386f50ee215dc2f98929124e256c4a78c3d0f3e0d3c4f08af715ea258c10482110436213451488bd17d20e643a58b3092c72bdc4f08c1d0d3e2cc43238ff8880338340278ffb1a3e3fcc3e88bed0dea104c2f989e108022c5c56389df15ea2ab43e987cf19522c2c5988cbb1e1e115c3a5893d14ba25741d48a5888032fb437a84130aee17cc2778b1715ee2ab44b183b5074634b405b81510801258e36484eb162e2ab43e98af70ee21f9458581051bde1f1c36c896b12ce25444d9880f102219c422b85d30fee12c41008c1d12c63ff26f7caf71d6237bc7fecb311ff32fa45144ff38ee21f940278d1f12462eb46518810809f1f4402749638c8e37bc34f87c712c6252a027c04f17671f3c598415d8f9e2cda027c7d120121f4468f82b31c1a13bc02784eb05560abc2bb85f30fa62c2c3228b2b0fca1dc437a8bc3176619c43a58a5d1fe6057458b4ff395ee21742e9895d0fea24947eb4fdd97e20abc1d18fdd00620bca7f8cbed162d268632689a10d3d2eee5378bba9fd301442744fdd815e020c5f84fd79a5a360405b4f41855e120c1fd4ebb882a3fea706ce0d1d763fea6f9c6031be53aee20a8e898fa2292271cc7cf14a12fa640e844d17d138360ac80b51bd71f445704d77876a01bc17d4d1f9ffa33c653e8409152d32ee6ec89b116ca370263ecc7d14ca103c51a4c7d8812105451b4c55949229dc2038a9097db1bd43b88eb696f70ab437449fb802632ea42ec14f0bb9186e15986e88af315e410f869e8b9b15e434e450f8faa143a2e5c3ff03f20fea2c5c1fd0bb9159e7ab82b300a23834274450f8ace143c4fd43398fa21f5419c900914150ce605a87d50fa20ce48008fe486731c8c1db8cdf104e347c3fc83390bfe2dec2748d2d1eae172c2c98fe907fd0ce63e98723076e337c4138d1f0ff2186c19c858b0b9e172c0a88f5709620fec7f482af01aa02da2e5c3b719be347c23f8d2d07ee0be437680d10f823f9c3df458b87fe21742ee43398fa21f3c39183b719be209c68f87f90b9a172c5f983fd07fe3d5c2408d2d1fd215a4068858b01aa14c417d84b30f121ee419c8768960b17143e6c9370f992bbe2cd865101fe330a53fcb65100129be026804f07fd0ef61798bcb0779297e552841314d92966179803105f124961d5806f120f0a0417d48d981d20ff22f4c7cf165102d67f280b519e105762f4815c8b331f547fd456580ee134428a40b58faa3f9405a900a8a670acc1ff441998fa330205ad01b20063f943ea87270f9e209c05a80ed0bde106466f88d90b320574483856504ea14cc15789248a6740541ff8aef029e14ca492c28304ea03b42f787d30d1a1c9c17390170c062fb4600814f15020ff42eb80ad094a128462a856901de18b4090809b03a515963938cdf05e63f741558ff112d212fc29384bd0ac9241e3e7882711b2241c2ccc8270e4e1f3c7eb859905e5241e39387cf104e236466f85ef0c8a057440089a5124e241c082881b0b6a098c26082f31fba0aac7f88969097e149c2b2c6030ac9241e3938a6f202a1f44155828f12e63f747f848d98e4e01dc78382fb04c6166453b881b87863fca2ccca7f10362cea20cc8270f9e12341d483b50746128c20c83a3076a17bc39387cf0d1a23640ae83fb07fa013c15582eb0b32053c5778a808b3312fc29384bd0b32145246cd00507f510662f787d3000e106458280b71b021f4480c44198e4e3fe42f78645100226a44a88e89133e2eb45b0815d00ee0f9427782c51d7624943f287711c3a38e420c83c3020a3fcc66082630f8e0bdc14886df0092241a20cc9c508322364424492580ee006c4928a7914e60acc5ef49258c8a20044d489511d7617bc74489a5124e3a1c4cf8bad078604147f98cc104c61f0c2cf82f71c3a38e415989e314be2124134883a824f1d2c3ff40ed8fa63fd205ac7d320063f9405a85ef1fe902d6796847907f6406c41387270fa6400c7f287d5016a180c3e88d81024e03b45854127855e0ed41758bed1aed03b6076847907f60abc0278a7715ee2bcc05b8a291fba0d4413187cb1fe503b623c83fb055e0acc02787cf160a2cec59b80b7024e0ed47ee40b588f20ff409483fb0566013c80d87270f9e12343e990031fca1f5405a84ed01da129c21c84371bd624945988f071fad2496322815d100229cc7a08b1914b228944d581050ee2)) (q (ReplayFast.packedGroup 6 0x33c06b8311087e10ac8108011001630bc19d8fb100264014814852b09b6146c30b8bbaa05723345d68ee31a27344c4095025a04a10fc19d8311185e3ec4598502986ce1e12812c43f06220cec6178fb12049409e74380fb106d40963e78b2ea04704145084c61821603ec6308f34867710fc19d8d8e985b004468583ab1859408621f8d8f067610fc61783111f622cce3e98b2e95f73dbc1c98aac959f2bec53d8acf166632cc54a501f8a36144c38784ec9f6309f47d883469bbb37747da501d975a376280dc4951f0e23ca55ec311087e10ac21881f50676004461783a1157a0a3280cca4707262c9280bc78b200629227d8c755202d12261e08cb886770c440088c2f087e027c04d801717fa10c40fa81eb09123ec41b9833b0e812af61888011087e09d455e84311f6207d405b4ab195562ac45528bed155d0a361a2875d0519405e3b18016a02b29dc57a8ac715222cac6598aaca00b0d94802501394922cac37b8b2ca0170c4421f80111f620cfc802c9a30911400e59686fb15c110a612d825f056e2af421450018c0e185c7f44ce180c633827ffc46d15911e8629587a09ffb041c4df4c2f887e06946174ff9820a16ba07ac0f51b793fce1ca83811b891e3e33a880f0f1e1a627f8c73f0f093f7e23d842e9f9f191475a4fb7937e3d927cec271137d3e5e32285b49f1f1f545324f8b90260d744074f899fee2a5a7a1cf4315313de630e8d009eef0c3c19f4f47834a10b27a1c7cf152d3cf64338f3390e604f2791c46315213c86328859b0bc633021b5c5cb07f609841b584869e2f09bc133883a9abf357c1114ee38fd23b8a6e8c2911ba13c3e30a89549d3b01e40bf44e18fd23a7225cc4b909c13b7e1ca8ede9d97101c7654f0588123c12783c3ad1f15390e25c8e429ce310447384efd8826391a0f6c00f03d9349e3228801133e2eb476b85e1125e166c3f386770b82269449385ad1352254469381ef06ba314c0f28563008a1a6c34c80c7109224142718535109a247c3b885809da30e5c7a34e9d9c7a3a722b5c5fd0ad53a6e7ef8ed08b93105c74d45a18b4217225cec7e717393b862078f7689c31f1c270426d881e09b276fc6fb1e653b663868f9c9d970f0476c415f8fce057a6edc5611bb52fbe2098bee9d93112479145738aba15ca75dc0471ef1323e25c8c8e9d271fb47c44e5d8fda3b7a566c4131599359e2b08d669bcb1f9c6f24dc58ac23712037c7eb00dd392e2f08f429c1310547044e43808a390a717c4131c5d265e3ae8996885310e42144ac593822b125faca6f17e931963028c649c3f1c1c7db49fb802227ea3b9c3810ee52e4e2048b929c1b1d747c74def8e0a3b2a6cbc7211d91359620b8e929a83105c72e4259879e0962189c7550625173e1d585ce8acb1c7c2b24d1f8e3e3c1a67bc7e919ed143e0ac850e970711245c14ad980922b62058c0ad016133be7ff901282cb05945274ce58e163e5a65dcb011ac923be02888ee89db014427644eb80a213aa189c27d062530f63998d9093b3026c4ec4c338c263b825efc25f057d2e96187842a95ef18b43454af391520f5a550c96d115a0b6a540c7230ff126f618a843093430074086496b80fe062428c82490309258e677899a92ab1c8c41287f8917b018c02e8b588c3b2dcc403455b815a01e40ab81868a9f17ac672816689d33fc45704335882e2e92199c54b0b2d070e04c8009007e00c4199832f066a10b406c855b038606ba0f9c43303e63bf2200c47b0862097418e41ed835a004c0048531137a07b421843998dea137c0374161818e03143ce406f925e2d8478b85c4809f347c0278165149e0e642098ab313d62c04597806f154211e40b0893d07fa2bcc7a0814f145e2614108828912522b942f985770fae268459e41619a3e013c1cc806f1542104c5598165149e2cbc4f5868d0f162c7427487e70cee100459a84ed0ee205844d8880e899f1f5c59e41618e3e2c7423c8b550a9e133c13c8289130a22f41da807d0a2a035425484b1087620b2037c04f0732347c0b28a4f165e27ac2098ab30d1a1e2c0ac806f02c22c74274871f08022cd42768e2313622d542a784cf12aa01f428b87dd0c3925561448279130a104c45e8ab2899f130426789551621153e38f89eb02b223a42a789fb117a26124aac10517c522f64f58b011a5a0fec1578a808a9f1c7c26885650a9e1b1a274cb1d13d62b942748bed0bef2cd4104c2b303650586037804f0732347c0b28a4f165e104c559878b02b2082459a88bd0fca1dc47118291055e0aac4dc89b1136e26d446588e716aa25444ac85f712522b942f986f51e421b640b087c70fba1f5c5888eb1167924a658089eb0e3e3f5c474c3b51fb517de1e18263051226140a783fd08ae108c0c580ef01e20f72037c3990786013c68f8165149e2cbc4f5841315661e2c0ac86710cee2c741048b35117a0aac0378263051226140a7885d07fa175c27584570bee376458889b9020a30ca037c04f02ca293c68f839908262acc5978677163a05643c58209117a0abc58089eb1fae013c59787dd009e05945278d1f0d1a0e642098ab3165e19dc58e81590f16082445e82ab0ce20ed403782fb0e3e27ac7e786210ba501be4f5807d00de13ac42e8984917b2cd41e188bd127a09e422b82611bb20bf44dc88e708411d863b08348917b) (ReplayFast.packedGroup 6 0x5ac20a815905aa39547398fb3a0662cba739c7d10fa60fca72ac21d0f8a339a729c4cf165d384e3e889de96d72edc400880b16d5221e443819682d7087420a816b0d3b1f14709849c8b032cd458e8ae519122cba0b5c16b082a08743e283d711922d3c4a888f51ce6202c29bc69b0a6e1a720b5c39107260dfc10e84150fce1fa43e283d711922d3c648895111ea39547298e7308ce202c6fd884d0d3a21c448f85811f660194079816aa06f1f6458850338fae1f7459e8f7f1621159e2b387f8a0631bd426f85eb026601ba48cc76f123139661cb849c8afb15f472c502f846e27fa7b4c5770dea3da2816c1331e09385e1c68e16a037020c178500b89be17027ffc85f13613ff61268b589fdf1d243298806880310042164fcb9ffa0f7a7d8cf17137e03ec1ec4f959d5a2fba7b7cf1712293ba63b886f70712385e3a58eda857b097c15e4d9988222f146d984948c4b25fc4c08bad16ca203c31288009b1f04a42e34d3d9b3231da694c26b07bd342e14080350691342613f83e2985f0f247ff4c2d88f212b2580cfef16012fbe2038d3c95f703741f84ac987162ef255ec4050782118c56449f38e320a1c7ca49d99dd231aa4d7c4071a51265e1e6812b07e113a659584e916410ef613c871d07791e0e1e0840507ad0efe2e58f41016d0dd630885ff1fd10cee3ea8a3485831f547e5427b8a12004621f801106220cec1df82c1135e0dd4817827a885307940b343f396160414505437587421d741a2427b887e0cec18882c1135e30b41df852b185e3ec4809878306ea0fcc13d833f068e1f541bb874316723dbc59a43f394922ab44cb8b2c86eb11e41ba42c1877e14ac21f8011185e0c4419d8fb10582268c6858345067e35f43ae826304f61e0c1ba845717fa08ec0ea80f1152229dc62a8b2d16560f041ed901d11810dd6188843f067600444d1833f04b60dd2160c3bf087e0044617831106763ec416083f30852226c4ec8275185a0d1c0ce903093b310fc19d8c2f06223ec41608a488f0f2f645ab44299a1629221f9c2c1087e30bc188833b1f6210bc0ce8c2d14910b06162843f06220cec1f9827b067e09841b182c087e7409421f8c2f06220cec7d89014877f10fc0088c2f06220cec00b8d8f086206741df83450e820e841b28787077e0c4421f8431033a0d9c81943bf887e0cec1888c2f086206746168fb114920cec188843f00220efc13d833f13460c44617843f06760fcc4f943bf887e0cec1888c2f002e10c40ce8c2d0ea60fcc1df843f185e0c4419d8fb1202610a455643bf93b20fcc3a1843f185e363c22b831106763ec455e8a67077e2bec5574abd93b230bc21f833b062210c40ce8c2d1b1e115c7d8842908f2315453b8a9116563ab469e49d9985e005c3a989d887e730bc00b875307e6276621f833b062240e21f9cc2f087e0cec1888431033a30b47d88a49185e005c3a98743087e0cec1888431033a30b46c784571f62142480983f2932f2cac6ee8a7687e7123457d8b2a87d70fcc3e283ea8a130efc1b384291a1210fc0058c2f06220cec7d8801314ee09ec19f8347132e385c8058d8e877f0d9c2148d09204a10fc617831106763ec47e6850904c60d1c55687431e460efa284c9d90a1210a468483671f9a10fc617831106763ec455e8b2d15220f041eb8b4f11ea3c8c7da4abd885210fc6178311067627ce7d88aac93b30f4455e4509887e30bc188833b1f62342452443bf867e0ddc774849486cf10a4684843f00220c444d782b90a120e845f789d9149e373438783670dda0efc273902c93b327645f7843f062226bc0088509074240840058c2f06763ec415c84291a1240945858aad08222cbc6e6870f13e60d9c81486ed16420efc29584e70c22033c06b84db203d2ffe2d5880093b310fc1888c2f06763ec44ec4bef887e0c4415c826104f630bc19d8fb114ee10fc18889af002214241d082b904c24084617833b1f62098c2148d0914922cb45858aad15c22fbc5058c8b07f63fa458b84570de21f9c3b58baf975e3ed24f9cf7f1a4e282c6458b168a130c4421f9021185e0cec7d885090402406c5ff8fe90572322c4f94bff86220cec21f8345185e0ae4130827b1a120a345ff86f093e72c2c68483110572098413189f31492282c7048ae0a03710fc61783110572098413d8d0906760a341a290250ff640847d890370fc5142621f8c2f06220cec7d8850913e70c444ecc2b904c209ec53b45099a1210fc0088c2f06220cec7d883450a1235f400b873d0572098413d828d204240943fd903b03d61bc44ec8d8f08ae18d43a1842913e629245968311087e10a48128c2f06763ec45568393203527664ec8c8b1fd1276603d89d88a1310fc008800b185e0c4415c826104f6342419d828d068a26bc810801303aa048c8208483016e2ffc74b86f107fe05240b88fe90a120362820c2b907f510a6188833b087e30bc7d88429165d3e062038a9688530c4421f801113463e0421450399f622cb2214d03900220c4421f833b13460cfc13d8c2f204a1fec684828d068a10a4259882d09521e943f886e8a07f1914585503d9362204281dcd7d0cd140e621f80111f1a11ec6c748c39186059a81bc70f17fe1ba281ac7e714e540ce188833b087e0d1400890051b1d3f2e7e58a6708162992818c55703a540be22b8d8ea05b)))) (q (q (q (ReplayFast.packedGroup 6 0x4092624cb01204130665808fa897d32c045f44bfd96023f5a5fccb011d912fd65808ed897672c047c64b919602383a5c4cb0118dd2d1e5808c6896872c04715400d9602003200acb010029279658089e495c72c045fc4a8596022a124d1cb011345005e5808016947b2c0451e4a5f960234b244dcb011135225e5808c1887432c041d047e396022fd23d0cb0119fd17e65808c668ba32c0462645b996022e220f5cb0103d5134e5808bfc816f2c0405b416b96022d1a0aec76302b9047e08f84d30b71057614584d50d8d002658087e50fd21f9c0b58009149e2cd458e8a97056632a453785cb0ba200240b58a4f0f8a104c0ae85f91b623eca2fcc7e5166a1fa454b87e7163a0acc65483fb08ae0f445a788f5092a0ddc739850b0fc517465598d25165e142e70f8c8282bb371c004c7e91fee00242ef87e70fca142c58c85f90bfe2c34591810502ba1f0c624450b801205ac3f3850b0bfe0dd47ab8a448a172c04004815907a2225c38882b30fa22e7c3748a6f07f6172c2858d8480131fa47fb87e5201e2c043e9816b0fce05641e880090f42297c5c88f570e220acc50b8f7b12aa014427387cf1e762c3c59d8ae316860ffc1df85f10ba208f452c8f550c6a1ad25c8c16b1d11297e58087a107a205643f3816b00121f4c3e787d1112e3d5c7dc871105661fe453783fb07fe172c1b98129016e2f2c1318a5f161e2cec5928833020a19143778eb91f21297e13182b309ce1c447dc81590f8a0ce43d882f900a62c2c08283db119232440b485ef0be22b7a44bc16b0fa61f3c3e18a43148e294408285ef18911e8658083d102b21f9c0b580090fa61e2c3d0856b0f9e1f445248f571f721c441598a171ef629bc1fd83ff1e760dcc2e883bf168e2f2c1318a590d6a18d452f9009112e279c58948978f8a041444b87c30be23fe252fc3d114be279c5734a5981a2035c17c47a196021e2c1e881590fce05ac00487d30f9e1f445c88fb90e220acc50b8df30ff229bc35883fb1952172c6928fdd0942129469682f914b21e1406581230f4207525c8c16b149100265808a451eae1c4415987d113f601447f48bbb1b9a0fec2e5800906e602dc5e5807d051e0eac17c47038e221c0c52448fd8e221c3c51f416b91fa2cbc3e9816a93cf1f14462c8c507ad23f63ee816a8b9312941fe416b8fca1724807816b16161f442e4416b8b921f442e482c50fce05645c8816b162e365c590416b9602279c3c59003020a05ac2e484150fd21f145488b2115c220a403285f10f9e23f45378b311c063164514823f0892383a5c8c16b13ce1e2c2e487e70fd21a3458b8a911be62b845d98065082a19147e78b909be71c3c6f9416b8b9205ac57549e78b9205ac57585c90fca279c8074e6b8e421fe24f3c5c90f9e279c6d1c7d116592e465c88f910252306a4f3c5c9082a1f9c0ac88270e121f443fc85df162e17fc5988b0b07e62c843228d1491fb10543e283db1192231c648884b1cd605a244bcb8d07b517265888e53165e23f40b58ab30f8604143e284151b6223244958eb1164e3164517823f169e269440086350ffe1d0c3f48a970fce2c743f28b350b922b942c08ea71d561c1415c8b39130a1d2c2688a6105161b1a2e4cb010fca2cd447e87c5082a36c45a789a5100218f431a87ff0a861d0c62c8a2f0f860414464892b1d622c9c463884b121e32443f48a970fce2c740b58ab313d22b4c57f80650be232840b48c9d03b204a426085c90d8e098c2ec85d7112e014434286811c7e08941a58893016e24fc3978747197629842c48e7891fb05ac55987c3020a1f1420a8db1119224ac7588b2718b228bc11f8b4f134a200431e87ff0a861d0c463884b121e32444608bad0fd22a5c3f38b1d0fca2cd45698aff0bbe17f464e8ae5098201946508b2f02d2076409485c90d8e098c44b82251126224449f88fd1e921d1c398867f1672298440a844913cd225e58080b9018a0b6414884030dda014469645c9966a2b4c57f86f30e022ce47a4891b127e225c481822509ca031c282416b882a1f9c3f487e50f861f140b58dd71b462bfc56989e9164e2cd458e8e83162204146d89043118223245a78b39175a324449588f5134a3a646b287ff10021d0c2a1863d0b921d1c3988b2f14c21c0482285df0bfa327457284c100ca32843638169040e0a2c13e8849130a21c406d813ca08b2cbc3f48a970fce2c74822828b04fa26140a783fd08ae344440a50458fca2cd459787010fd22a5c3f38b1d0f861b1c2608a6f193a17c457285811d56134415c84bc9d0739cc6d1c7d302d640443f39047160217fc3e8904500ca375c20a81590f8a2bd44ef8ac707e62c2c1ec85f1208623245a78f5519ce2cb464888f50c6a193c31e82010432081c41281691d323a0c35b86bd02521cbc3408587002e003400a8da2a08b1f9480787e7208a411e3e88b16a08b05ac80882c502b2365c6f550439bae10543e28db1169e23d44d288011e923a2c8214d979b2e15ae38785ff0ff21c3c3e987d10ad5410e31e85c89b2f139c6cb503b807a144a81cc4d1097940ce6748fb49cab17c45724af38f8a2bcc1714b918f8604142f88b911ff105ae0b585ef1caa3ece5888e738fba2cba72ac16b0bde03b216ac7d3161505ae10e841502b21f140b582d5093a23cc5a68e7307b10b5620a8fb282d7) (ReplayFast.packedGroup 6 0x2b9452782b9130a044c0878b11145e2e2c328899f1356269446f88cb124e108468085b3049e09bc2618306894b0554004850d14221fa454b87e7163a3a8c7c8814913d61f0c3e28b27094a177c2fd8b1111622cf432288011982267c078810911be28bc11b817f17120ff406584570942346a458c7d70a1a2cba404cc9f163912962868b2702aa002450887e9152e1f9c58e81490f8617642738ae507fa12940c18fd101e20ffc15c89850226043c5888a2f0bda191c6608e528b93090411780b68a1b055400485c9116237cc70188090c0e05243fc8a6f07fa329c52f850d09d522c600487d11d063e1474187d10ff23acc2b588b08b9305540048eb11be6380c40486070292176402884eb07fa172452f807b030d3ac600487d11ef63ac47c2c60714153dee0aa8e830fa2002440e8b31141622c467f881d104e20a43d881491d46322c5c483fd0b92175c79682bb015a128c2508183030e15a407880cb0a5214c43b28b6f16023b2662e8d1714b93ace0048a0a9d47052460d4e7d8e1a3e12715c7590ea232ea707c1430309350e08a8e7c8a970a2413c898480671b1c01984d91a86152c35a4dbb8ec61d5465d4d2d8c0e1fe24c3c015130d34560c18189028e01e405b445f88be0e0c24a410d81be0432682c00d002a005c4ae4cdd846a32fe0bf8c31822a304e0878984860f1f142118421031e06440c6883b060d2ec65a38b448b9f173c1d58c3113092dfe1d9823516fd2e7e15c86ec96d70aac6094af38512025c0204a09941217842f68adc94132c1c2f38ada940b01b40c449e784163f621b3c07b016d05560aa83670fd22a5a458c7e915211ebe38886070ff2139c03f8dbb0f5e1462404c7e50fd22a4a1b3c7e91fed0556004836702aa28443f287e7166a1ec458e469d80e63f440c2889b00760bc20aac1551c1e185434e81490f6229bc3f9cc8b194e0abc27585b91a691ec61598c8a8d3b18543e88f0f1c061c441598a171eae1f4c11c80511fd2199c1fd85cb00fe0dcc05b8c0b03121e1452c803b09f714ac26d8cf882ab002427d869d0c0e05243e885d900a21a943e986b119160ff42eb82af056607f42758569016e2d1c29885911fc61e2467c803f02aa1eea352c7110e4e13aa34ec00909f637cc388869d0c061fcc2b3469d801237cc38887d3140a3ee41598a090ff21ac43e783390f62284c17986451c5513ee70187111d92121c8008b9e890f0acc3888f570d62334c0288fe90b96341405b436786ce2cbc1b38ab3149e2bcc6e38b3d001228443f38b1d0c0205243f28b35082227ac3e2869d0e0213ec131826b14c21d6c3ee8ca70bae2c443428c59074228bc35287810dca02dc2018ab7090d1a963dc86a50f7513ee3f28b350fce2c740048a11029218046048ae50e02293c20889eb0f8a0f5c46088c9118e2d3c5d6892b109626943ff87430fba329c2eb8b110ce21a1462c8a2f047220243748291057602dc27d859306ee1eea27dc2db09f60b62404c76b0dca337440a44fd892a33a416c44fb8f86014c27e84fb1d66060234ec3671566293c5798dc7167a002450887e7163a18040a487e5166a10444f589e915a60f943e28b39105e0e4c34e826b04de099c53087dd18ca175c5888ae50ce2316437d8a2f047220241ec80f101f6060478b883700a622c444e89e70c6a20044d588fb115a3a6415349e78f8a104411c880907b203c41c987a10d7a3e442b6845d1ce232fc5d888f10e8a0c2c46f842090130e4c4638b4f12b623d44d28fb51002202431a8ea30f3d1a761c9800914221f9c58e860102921f9459a841113d6279c5b5869d0c6a1bec1008ae50d6e1af43428d2c96d70e4c20887c507ae231c5a7884b11ea40cc16d4af386ce1f9c58e8ab3149e10440048a1113d22b4c57f8b2715e62cf468a85df0bf62c443228b6a9a2b2cbc0048a110fce2c740a487e5166a10444f48ad315fe302457287dd162219142f68b6b93ce200468a8b6b135603ec105821f11f63c5c74c88489e97200477ac6451d4f1f745884af39b8e0d9e7538e0f0c2a0d9c3fc87d10c2a1f943f38b2b208e15ae64586e3194d0d9e57587e506ce403a1b5c4eb194d0d9e3e88367082229221b3c7d114923a9c3e78e0f0c2a1f4441287e7208e15ac801814916621f4c3e28b2d15ea277c5638b0b18b22bcc5148263160208e40c18fd1021e257415c836706d53b6641287090ff12bce1c987c513ce0f5c34e8af30c7a193c5a780c111ea26947da8e991e923d2a764c7e7140d3ac63f38b169d4f00241e88ea71be6380c30381490bb2014427587d319160ff42eb836f03fa0afc05b8013001601ec77a4ea78f9e383c3e98e830c0e05243e885d900a2139c64583fd0bae0aec0fe8569090e18b45568a4908222cc459087c51d4e2c045858ae118b219142f68a291a2a03c43d04ea7a07e279a741c7e7208d38ae13189e69c1f00247f24e038fca1f9c58c4df38fca28326cbc0fb1e2d20d641a898491df081c7ac46678de223bc374465d8cba199c65d4d85963a1fac59a465b8cb632ea696cc890b1e0aec05b4d258776164466b411f8cca047a67fc04d00a217625fccbf9172131be0948ce8960334ac7018a3282a7054c2e943bf96020efa13dcb0104f5004658080108a132c04284436796020d9a634cb011a490a36580828c98cf2c048024c4d9602)) (q (ReplayFast.packedGroup 6 0x2f7a835ccc7102541a63e88ac6888319dc2ef8011111a0afc1fd83ff08ae04a4220506799fa02da832c495092e0e446af4a9b887e2a6a831c8730271418611481cca0bf03046af44598786381422c81d71abe11740628494a0bb417c82e436786d210aa025c04b06cd417e201825f08554176201842b06d20afa82dc677200941661c2849ca0af3f6452850558c8e04246a35053822a25ca10ac2150b99414606e8f1684270e446fd4205840a084c4244fcb9e2e3f2a827c26b17023e0c1ef904d878a0f1c6f34ef988ce3be2825cd9716e1412633b8f18809301140248d1913ad3f2e7e583d6953709ec7bd84d503aa02744c946e595d22aec4e98a9b078611747028c6316e2108c24a826f0dc93a0e6318b71092a09bc74150458ad21772821c9e7092940fe105869aa06b1f8430c411b8222046c4c241b3836640ce3ea90258fbe2cba5cec7e11621183633b844183de2e6c62941c38cee37e44db893718a62c2a0d9c1c3056611045ce85fb0c1a3fa40d98b2e9cbf0acc38686ec973b0acc645844116222c9c2208b1d0b3619dc15985df173a300e3b58666888340047ab41c38bbe110472f860f0386300c53a8a6714e629c450c8677042e191c810c69b129624bc5d68c53201304a41fe8fdd88ae07ba601c1c30c1e300c808860f0bbe3f7482386771a4e288c802c2171f7d3f762ef860f1faf1f3c7c6cb1f16263a345184f85962e28a4746c6771d19070e30785df0386300c7c28f8d14e9300e5548aab154e349c6014f85a0223e147eb4fd9948a349c5214fd79c7210447dc8f2d0f9e35527dcc443087e2c7c6998a628387070c8084fb79f16244c4074e71882239c45ec8c628387183c0e18f8d94e629c46938c5e8387070c5754f318b3626c44db8b55126e3cc20e1c60f0386291452187cf1a4e29420e1c60f0822070c79687cf1f0a355622e83c3163e2b5c4f68b03162637e44dc88fb1196239c702849516e2318c07d810b13cd30560bb8d8c8387183c30b85df1f1a3edc7dc87cf0cee29bc2ef8ae71626298c13d8b4909aa263c0e188f1125e314c0948c291b1a05fc60a806d016d070e13d8b4909aa263c04e801b1626166c58189ed0cee29bc20885df1d32070c22b846707fa0fec094814502ee0a4415d8c5303aa02dc49c8931125e18d405c88ad16aa252c34d88630b5e16b481386990926099c27c82da838709ec5a48411092a3ed424b8377167608040e14b49821e04544c741c384f613544c7809d03aa07340ce81a50cd23554146854d06922d240e181ea9f731f3c699c67708222b5c4f68b03162634cc47888f3125e2eb45a68c53170204a46568c4e9a670e1433b8411092a127422b821f07fa389c0948d329f6f1f3c58f4fa9821e04544b44f8d8c1e3e168238d271fe93dee087811513253cae0f7849713620804763cb651e560752759cf831f6d25f6135838508223a6424a849d08ce087c435884912fa26fc1eb88c1169e2eb44d2880f0ffe3e0c3a5877a9d6329f45888e8d8b361f1272fc441164e38447294e2784d60e1420888c111e22e041ef849501c303841e2810b1cbd384658e8dfd9a4e3eca26ac1411871114602e89be8883177c0a486070bf6181453e8b271566293c5888ae50822110426a8451145e191c59787a1099d114608781151faa2612220c41108a228bc10b81090c8e381c7c887a1167a11045308df3870a37f23d0c10918b21f2c66044518f422cf4228844314c23e44664c26b1c211e8620889e915a62bfc3228801135626a447d89511d3215e43c9826b04de2984746843f1f2113563038a7d1566293c2088b270c0a2b942fd8b1113d22b4c57f85df1c4e2cf43228801135626944d488fb124e254474c85790f26098c135826f14c23a347c8850909aa28ba284cc590212332226ac6070bf62cbc4f581490a1217443d08df3046a07340d081a5130a19a403684d500811e4e32288011356232c4cf8bad07ae0f7c07083c5021620dc41d88631bf61e4a746c645100226ac46588fb133e237c1e1845d1c0a318c5b884951d0703ec4f34e278c0e371a708c41118c62f647084df39852310c05b4c29857630a26c6c2350fc50a1613b82851309202e7468ec6843b08742f7864516da202c5db4515806200fc28a4b7f801240d24c3c05302fd22c628180c300cd1f1608485248dcb037c4f3400d801a005c4c346e38c6a3632286c11500da08d40c0430796fe07aa0aac2b307f1002628680091c4d033e21c8f90801314344588b3d001228444f581550f861f143f487e7152e2c740a48ea31be63e4406785df0bf618045888b270c8a2004660899f01e2237c0bf83fd08ae297c211806d03160ffc15c80ef1309033e28688b1167a05540048a110fd22a5c3f38b1d1d463e440a48df3060e27ac4f48ad315fe1f0c3e283fd030e3f440c1845714be033c068807900f603c45278ae507fe0ae44c280db0226043c5888ca70bae28bc37286e30ce219443df8b391716267c4d589a511be2eb446589270846205468085b303221dbc78b84c3122937ce4f5824114be0ff268dc3bb0f810c1e28683071c4d30661598c1905f115468208984894b154433443078012143450889eb13d22b4c57f81550f861f143f487e7152e2c740a48ea31f221294300824510460ff40c181871fa22cf422b8a5f01e202e403d807907fe) (ReplayFast.packedGroup 6 0x274c55d8a23042a3cb2077c5df0c0e185c3078643051a0ff422b800f144a085c077817f0a771f8c44d80b90a7503be1fe83ff055e003c03c80b703ea03ba146ca7314da29c450c8677051914ee30786070bbe14ec17d8c2b8e3a18da4afcbed161d14ee30786170c0e177c131853b0cee253c5118fbf1fad253e6938fd68a77177c83889d7157e2b745128a470212191c29d85b50b5e130c3e583dd135a295a29dc923125a249c5d6888f129e06f434f853b14ad190e1ff82af001e19740cdc0b7033603ba2c5c011006e301430786070bbe162c4af80730c85305653c8b0d16323a34515495f92e625a44c98e8d12bd190e008817f0b1600dc602860f0c0e177c53783fd08ae226c32189691326257c5e0c677148d190e32187f505f5190e30786070bbe0a2431bca771f0a2c2a2c5c011006e301430786070366177c54d8f2d08ba2f0453c89e315962be45868b1912c20f0c2cd860d0cee37e400d858b137226c4321863711ce247421184210e72095c0718b52978300dc0088a9b1e5a301430786170c0e177c594807312d2264c4a38df909be26dc49b9048965330540bf4af192d2251c54fcbed003113a62748b2c9537197461583fd090a29bc05b4037806e2c9a4e5c497092a03141bd8d5e84170454105494b8eee1b62114c65d045119ce41b889d054517365d685cc8417043c4c84037956600dc1058149163a1f6c3f08b3d1a4e2c42105c037002206cc1058bd11792192e3ed863b9a4e2cf2105c4eb206a177c2fd820b162228bc10b86470fb6177459e8671176d082e08b820a806f00dc55945cd925e2d842e087c7102633a436d4229845202da01bc1b30bbe00dc57f8ad313d22cd45888bd10bf62b9483884df0cee18ec09485c7126224bc5cc8b65129626cc8398b3d0ffe2004409880f1e1a150c31c84670b9914de26f86770b8e2e644d985368c772c442fd90710cee06cc59a8bd115ca137c4f58ad315fe00442ef9037167a4014517863b137226c44db88e716ca24dc3ff88010b8e19cc2e085430f96192c7c8845d1015192e08c865d18560ff424280b68c7719dc6568812842b085c33b84df08ba37e41e18bc1137226dc4da864b0c7623ec473893712a2256424c84230b8e170410a818d01c61f1c09c886f10e624fc4338777069e1b7a29bc2170cee137c2e3892f12963ebc10a85371026119c2328bbd0eee3b5a2e6c777177a087c2e646658eee211232ec079046a05fa01bc1b3006e2cf43228d2710022c745e4899f029213ac5d6906b0633115c64f40378b4a00440d985df0cca01fc54d8129009a05040a2817302ee2cd45e486771d62314c5178b99136637e47c88443139602dc157848308560c5c1b08319130a0bc432e8036939719dc4e58e231671272e03f8725168e272c60f8db505f52a6e008866500fe16942ef8bc90cee3ac451783ff182a0aac65f46658366004433285a50c32052427585df07fa115c5178cc7148d295e4088f0d0eee3712523c647042e2f02332c5a50c3205243328933821e04541ff82ab130919962d2861909d6082a2c5ca9f12c201cc22e817f04022f02105c14914de0ff41ff8c1506de05fc03c858b016d004600887d504150a3626f82170c8e24cc824420ba04a004667d81b30bbe05641058a75164e2c8c5788ac313b6291c30386170c1e104458a8adf1612166c26f86f914ae2ca43d080111f2211741e18cc90cca1e2c14687ff1002150c31e874f14b71afc3bb891d20790a36208899f1356237c47d84588023177c52384110f42289c146801114b51e8632887a08023177c008843f182a1104094814102e634644c88931013a3b1a52bc7cf164d1b967818c628ccb2c9480c8de08417082c2d1cffb14f9082e0d98dcb041511463ad83a1069111061ff8ded07f90a36208838504d633346d4845707fa0fec09482910cca3462105c44104161044527860f1485082e2208bd10bbe0f940ac828d0c0e183c8388a43161a2c4c57489d315762b6c33b84df0df2401475b8a230eee1de42288a57041618d42d18f911bf226e447d88cb11ce1b922d1cc151535082e33b8801176e3d744d4820b043e25445de856f0d310a365e885df15fe2b4c4f48b35149e2c4459e8ae50bf61be458e8eb70cee137c3bb9005145e0a347c88df9137226c44db88cb16ca24dc6318b711eca41442e344518cee0e141358c4f08ce11442e085c70f96168c09c83d710e22d3c4d28f6488a309ac49c8931119622b45b28b8105c611447b2428d8232135459a85fb163a2fb459c84df0cee293c37c85df182a0a34530838504d6313c22b83fd07f604a414885c70ccb331416d428d93d6004421f8985013a07340ea819d034a19941d0828d062a32ea220c5a5088210445278a510c0e3f62220c5a520f2181c82b90790c2e181c2ef9077088216947c88d271aa934ce6938b368883177c303861720ee16946938d331f1a298c7dc8440a0ef275c5768abf15ba2c7c58c864520ee200283cc5df15fe2b4c4f48b35149e2cf46938645179220045729077933e26ac4d289a9175a23ec49389511e1a3be42bc879310c62124133826f1e2e409c2cf8cd4999b23c447a892f114e346466682daa0eb28bc3078a229aff2d345aa8d7ea0e71f6430c5071963a183c5834c4f870a125447888f3175a2d346278b80a0df10ac1fd906d86d2))) (q (q (ReplayFast.packedGroup 6 0x1162086c3c30dc90146028901102190466208811880a304343ea8050883f24bc6c785cc80a30144575810c80a304343e98050841728ac5168bed1441014608687d116160144086820b06c90146007810d00a21f441058149194e3f54273844307fa175c22b86711492107c53889d315762ba45898f7b023e288a20fcc7b15ce2d242f68a4714610146007810d041601443e88b0b06cb1f441b243bd96160d9659882d79a4e2c5a146cd27166101460a48443194e01442758c8b07fa175c1b781fd00960afc05b81870026002c779420b8f9e04365938ab305ae003c59a810d0fc20a3458e86771622082c51782170c8e1784810428d8292110c7ea811a8417045c32584f0821b0b5c52789e915a62bfc53e8643021a28bc30d811f882233cc4d5811991f6232c29d410d8b4a29f420889e915a6003c0ac81b502323e4422e83c3206e2cf408f8b1d03de26e446588e707ae2dc4211826704de043208fc1490bae19c440989b116ca200477a8b2e823304640da85a508222cd40078159083e13543ec8b3d04162c7433b828d14c2312421f8985013a047c22b81ef172a3caa08fc11909aa31244c2811f087e12e46b7865b19f90a362088b3513d22b4c57f8c4f08ce11942c5801b130a0d9447888f311ea2eb45a688a7101e0a343b586f31d2d0d9613583850822416410f8863115e0ef44d587ff1f061d2c1b243bd8006232c45c83bd07bd162e135841112fa23cc5a68b651d660f5a105c11909aa10440a4858b14c2082c59789ab1e95190e5278a7d08220b5c59a89e915a62bfc5888dc7167a349c3228801163a26ac4d289a911f6232c49389511d323be46328ae50bda15e43c988631092099c13789bf204e0f620cdc4110335162e4f5827b185210fc2c589848c7310441358c0f1b51066e22e819a8bd302e40f5420b915a23ec105458b813a143405b819d20c10b5e16b8b268a770814109cfcb078e3e6a102ce99040a125c109849c85af0b5c55945378282261216bce7305ad12e64f581ea85af003c16b8dc716223e4459e845d0c8a349c4008b1d133e0524220cbad1a22204a16bc53b01e2003c6e38b11167a14dc32289eb149e27a456986c9029217641ff83fd088213ac14882b508ae121412584ef016e012c05c8187040208d45178cf3133e26ac4d28b61175a23ec44789271026125c24c81bd14ae0b5c0488541097216ca29dc00f1b8e110c29bcb110a2b2cf427ccd27163913c658e8443829206140c180cd0fc50ef60118c2486cb3be474c88010ffe192431c874f177a087c82c428d870a09ac5c082e307be0f141e380431341082e1c2826b20b213f41008d568367191440089ab11f609ac82c821f0f25066e1e188fb1196239c741849681df1a5424b409790de0a5441b40378cea395a008c14500fe2d1c17c82fb07ee14542c88896801f00dc3ea8011006e003c0d98b23155603bc6028607162a183c584861715be29d404b80f10416066c5134097806e183c0078b09002206cc5918aab01de181c58a861715be025c513810903373c842f440ef8c0e2c5430b8adf09be183c58489dd13b62b0c2ef8129028205140bc8d19126a2e644ac895b136603bc0cd8377168e2c9437a87710dae1e7c35f857b0ae23c346b38e228337307c17d899105122c82077c71d1641025e00789dd0022197404b83ff055e066a04bc011180a003c4c880731651003e01b87d5006e183c30b8607002206cc2ef800f02e6301404b8a67155e2aa45528aa70cee085426f80ef1439025e30786070bbe025c53c8b0d1632166c33b87c5145604540878960812f183c30b86070bbe025c33b8215051a253c51190051fad085633b80f11ef60454087894709be3c243e786451691025e078860f0c2e181c2ef907114e6275c55f8add1f5228947eb8647042e40144008cc1133e26944d487c716c22eb449389511e1a16d434f8ddb09f213c474f400f806e185c30380110366003c0268141028a05e404b8aa915621c8c5a38c1f05f625d41448aac812f003c01b860f0c0e00440d985df012e3054094860f0c2e181c2ef828d042a253c56d8ae913a62aec29b8a22842b05e40a28141009a185c30385df20e22b7451282170c8e0d9410a893d12d20ef417d8377168e2c6c37a85770ee237c465543658c0e183c2ef8c2a812f00dc30786070366025c5868b190f9e34ca04bc00f02f205140a0804d006e183c30b801103660d9404b8adb17da2c3c3918b47183e0bec4c982891615025e33b817902ee05140a0804d0252185c30385df18a624c45cc8b55136637e47c88f41016e14ec49e858b1a4e2b542cd8bed0c86006459d84e90886025c57986e303a9190e5a382fb0f9e2ad22c5c71d0e4613a229dc5df025219dc6298b9913663f721b2c179028a050402686170c0e177c3fa8215127a25a400d8add13ae2bb41628159112e02e404b83bd05f601041bb8b4706ca130458d8dfb0dea15dc3b888590f3e019c6e943bd85122c5a1b2c377168e2c6c37a85770ee21e7c80e897e842b01341fb82f906ca2d1c05b83ab162e0ef44368968801f00dc0078aea81df0424785400f806e183c30380110366177c2c583fd08ae190c0078b0d16322f04515400f8c860ff422b83ff001e183c30b86070bbe0a34077821502fe080429d4215855e0f940ac8079016e253c2428adb15d2) (ReplayFast.packedGroup 6 0x3ec10f89e711c6238446889b11dc60a7455e4935849a0a92488c377071a0bec3928b38920b0a141f08e0e8d4b2d043528a2e814f029c530489b87da226c1f748f98782118c46688df175a3b8c2118e1d1026038c3148bdc90db23044788b5708c203ec43648bf8cf240fa22dce052086318a053c9e915a62bfc1e084630dca029c478846110d9029e1e086e513d22bfc23188cd175a3b8c55e845b11e623e46bf89510216029a22dc49508c20e2c1bd8d9b0275029e14889e915a62bfc22d80a7053a0a7c2bc85808dcb03ec372429d814e04ec14e8d9a8937087c24d80c90d3d226e2b088bf0b5e226c32548bf8ac2037409d889b90e6219c1ad8810902b03ec75240a7907a20dc439813b0152029c57e46a5842e1a922b0c5630ac22052436c405118223c45ab8783092a042c134838b06f62d6242cc95b0f3d1f6606d89848f0f05dc114839d1eed014602890110fb1102e20584630f0d1f660288b268bcf19dc2f38faa8f8b23345d68d1313391dee34884e9933e20020d7c42b035e10c2028c0510fa613a2348c46320551a3e4668bad1a260fba324c2170c9113a673980508677134436340d3919e267409485d680a3014457580d286333c744ce4051801e014452180d302b213a4528833b0c8a28dc2318fcd1002267c4d589a5119a2eb447d88cb124e3b8c55e88131022125c77c878306b6087c34a824d0631192e2cd859f02750c664e08a41109221c408f8ac50276042c6a3411f81f636f2020c075008101460698051042e047c231840b0f9e0c645898649892e23cc26dcb6519e50c662058463042e191c34e8b6918bd047e028811f01a506be0fa81ae823f003c5448a8313921f3c54c811f1f1d07be3ea8a1880a3014423180d3063213a426d87c5102607bc4088fed160e19d43388b1315d22aec4e9840b08c632cc1638b0d122226ac3ff88010e621a3c32486911eca24fc24b8963120a25e4478829709ca192c3bd8dc515b61e3467047c588c626e41638fea89b713a402884db01a51e4e3ea8a7289b7136c2cc47878ee21bdc6ec8ead17563a4a26dcdcf08c6136a38ec7d514ed15a623182c71372204a2afcd3316310b062af856315da41245cd8814836715a44eb419b834226f400a405181a6003c5458a1b05820c640288671001e19dc5468d4b0cf21f3c7c78a990c8a2a2454189c9100226ac47d819b1d323cb40d98a5504f625ec00d8f630c8a20044d588fb1d32232c4248fb10f25014600782c1001e1c742f085ed151a2a1c3e78f8f153219145448a83139220044cf89ab175a066c7c58f2d036614ec52a827b12f6014454845738ae61e7a38ec00f0f0e1f3c38e8f8e8f0f1f3c63d8a988e3b2a64322846508ce2a2454189c910022edc4d2821f124e37ec431879304ce09bc78b89bf204e1b962cf8cf48dc70a6c61746b1819202ac78f88bf07351a965888a7d0d3b04243c384968a2f2f9401f85168c972eb446684e70bb604a41f582911ac62042028c07500a114ee087853a8c6f2a6482d8a8c8c1b177c50d90751462289451084630469171e0848b5686cb011402383ea86330d943078b2706ca183c55983650c1e003c52787e10c1e2a5c53e83190bf6183c58e436586ca4044593836581a6185c30385df001e0d9451c8a371486291451f8463046a38e21b2c0d3001e0d9457544e98f9e034a1b2c60709d21f3c3ea904706ca0c6453845699e3a31fa274c60715162a343e78d271531034e5278ab3001e034c81284e88a77050c61c44e995662c440078a7d152e371c59e84db8c8a3db2252cdb31b51121e37c8ae48883031c6af431988c60b1c4dc81ee846b19dc3228f3103dd085613d8984838702740ea81cd008218bc25240d388c62a5a04bcc570272025c36d405189a20a2c6a1400f801e1f5418c40118e322cba007c3190fa22ab400780510632034c3e88011164105563918c0c81a729bc0aa848680230c643e9800f06320144069807f09d6329c00887d1141218da069c01100a20c6400781c30fa61f4406984ed042a28220e1c3190fa6070a10acc270e4e336c4b5803d17c9070e0288319001e1f44008863701a71f440a48ca7030e1a9427587e30bae02b406980d50ad20bec67c8529007e136a008c31900a2003c29d801100e601e403f87d31412003c028853b063229bc10a8129028a02dc7a08f2d0fa2070c58b4215980a08543f18182842b043c7d4821512c1004600780510a7613b418c80110fa629bc3e88a090e4e192c358401186321f4c00780510a7613b418c8a6f0fa2110411a872700221ac211ac00f00a20c64537853b0882051409487d10b8e02dc11a8189162e13a45868d27167d13a610a82ab0c8613a22e3cf411e5a117458b86771bf218344db8b0d126e171a321c7230c85171e62985c6888313c42768185180a04547d48961097a336c10a4319964e371c028800f167a0c6458e8dfd16790c660a4853b063228bc6798441133d19765eb811d097d196e15987071c3e302a0aac2b30292329c6548155180a1a7425f464b8c9600460088be48c9736340c3453b8886043c29d4643968e0be230dc9eb165e1c7c28b8b6b2071171e2e384df15b5173608e89848b1701fc38f8b6b0a32145c2688c010282061c06a87e28a7705242218ca7180a045425f44f18282043c0c244d598c623045a788df11ea)) (q (ReplayFast.packedGroup 6 0x1d243a2831911e635947ac8bbd169e18f47e34319969a29fc1ec863d1cc50a76082841318ee30445a78219134a20047458f491ee509ce1398229053a003c7f242c18e22159a14ec4131efe373a139c7cf045109266d88f9d18ed08d65a5839a84532c446e3800f164e28442098f7f1679087e1598ba8842f0f1c372421590862522105c9bf07ad07be33a88128387009c4ce80dd0385075e07d8eef102907260318eba8387101424a8497133603141a78ffc801f003c0e0d011164d06ce23188cd175a2af44088291180503be20283c118b206cc46088f1133e1e0c5ab80ef1002009c07d863d0c9e09cc62b824d12ae235c55e41b38782118c4668bad170e2af4369881082bf23044cf8b570b522002077c463092e272c0ec8e4117423b8a064ce2d1bc226e41cb838311f6232c473849707b2075c0848d5e801f003c3e98e73001d029e1058a2480a32a545468bed150d003e0078ff51621003e053800f15d500fe6e88810801f0144053803f1b96003c0648c27106603bc62f86451a4e20044cf88cd175a3e3c23188130ce21e4c30b872700fe1f546a589c70f5e175c0948147168e190c7f18c1f05221a244b982c319ee00ec140836f1e5a06240af845481df029c0648dcb001e05640e081c31a4e2a3407781b28387372c01f80a701920704028807f0c2e003c54c8b1f08c6101407783191f1a04a40c281c9030d070630b8dcf0c8a20044cf8229080a1a420afc1c10865032605385991b9600fc053822908c6056410f80c91412057c0d98f8d1e5a10fc16040c98452101423186071b9e191440087c5133d029e01f8dcb00a2003c4188ab3014e03242ef85e10bda2a5c59e8b1d14fa2b94231864500fe2004482899f13562eb447d88130d2a12641bb82fb02ab1c7c59740c9967a349c0e180c9152e2c743228801133e2eb4231881100fe26a44a888bf1c7a26ac47d82c502aa085c32484990d3e2d041a989e9120a2444358415588c601fc3228801135623ec693815906ca05545a0890514c228bc48881171dda12620e1cb3d1a4e2f24064c159058a029c59e8645100226a44a888bf133e2eb471e89ab11f62a5c231881101920c840aa821709321a7c1a989e90d61055669383651682113c51740c98c8a20044cf8bad08c620443b58813134a249c74389a912a226ac47d8a7d02aa085c24c869f13d22b94530837701920e342b6856f1672295c3df870d166905563228801133e2eb423188130cea26a44a888bf1c7a269449388df13d22b945308a2f0af210f47c883c90842108c17f83030935029e0ac83d10c762c7405385df0bda2a5c59e8ae508c61914352821f0d3a116c21f8a60814f0f4454b8463014e1a9410f843f08b500fe0e18aeb00a2070c6e5800f042a08a423183e30bc217b40778c5f0f2619140aa81b5042e33cc4cf89ab175a23ec40984990ce20ddc6a5803f053a01fc3938fe3183e337c1408c00807f1f4414e8c2700fe1c9c3ea8fe317ce00ec01f85d70312092467c415580a21e4c0f783cb0a2a271c5368c2700fe1c9c4198155050209d411a8c0087971e4c3e88c5f08c61184400899f135623345d688fb0ac2204c40886710cf21a5477584990faa29ec1bb8353071627145348a6d0e46218c03f82f917ce175c148801b02520f2c1fa40ef88c610146e786451002267c4d58bad11f603bc40943e387c616640e14515822e342224dce9b15fa037c74a44618faa294a1b2c645100226a44a888bf134a249c7438463133e2eb44088561135623ec466836518d6126c1a9889b10c61f2c1e58cd5005216b21f1cdcb0386003c02882150452056420283e30c8a1dec0d9421f842e087a1f1cdcb1b9e070a11ac10f1c1d08a60078ff6842b177c3038215042e18dc231821f18be349c3c942158c2e181c2ef81590c1a0854231822903661e4c11a829d8faa29b20d9c64508c60f042028d2703661b945768abf1002267c4d589a9119a2eb447d88cb12a23b8c55e849b08c22d5c085829c8453118c30b86070bbe05644f78b1f15ce317c202815f06320b047968129189a2d2428a83e302fe05541148b3b073a2fb417d87110abd0f8e5a4807307c51456626828107c730e44c742c194c62c7c33b8b0313da2b5c231840510a621b210aca991a4e2a320e1cdcb00a2003c55982c1152e234454b846302b214542f085ed167a28bc58e8ae50c8a01fc34e8a6107c60f04202845b118a200410a8263038626aa34ec07f08c620044cf89ab175a23ec40986710d2a125c24c8b411222352c14245158a2a2a5c23181590b762cf451786450d3a0f8c1e0840508b6200446282151356098c03981c3822a070c47d8c6c8d3b0564053869c85830b0454b8ab311a3118c10b821f0f0f409453e42c195662a5c160869c87c729f413f83e3022e28ba34eca2f14fa045c1f18287165d0b062ef815907a21a7405385150b76116c10a800700e6045404e82810f0e0b02053cb3d1a4e029a160c3d10d3a05642dd80a70582116a34ec4630d490b06160821488b7101459e864510023e4447c899e814f101459e8645014d085629d821485830a040e1415f88c610141e081b302bd087e202869c82bf087c33b859b063237e4160815f026a26e425d88fb1196239c5b8810b08b5087e2318405078206cc5768abf11f223044788b7118c6381423084950216) (q (ReplayFast.packedGroup 6 0x166c2ef8a7d15fe2b4c04a83e5004a237c4978bad04be3464408867b0cfa1ddc365869d170e12641e388010272019e3278844803b088c59a8b2f012a2b4c4f48aff2066177c2bc86b10c022c740368b390e32137c2cd82c50d1a1a7c5c587ff100228bc3a1864f0c7a08e40b986e50d8e130406d8909124613fc06185030b62160c00e851500cd036e04a86b107ca00944978bad083e3464408867d02521ddc602817f127e01cc437898501b604e2372c02f04f226140a0817f05ce0ffa34fd0330af21ac43008b1d09be166c2ef89e915a60254012899f134a237c4978bad083e24344938d191e1a204433d867d0eee1a7406185ad0c9e359a34ec12914fa2bfc4f48ad307ca1314261893f122a21bc4df8f3502723c840718a2f084605cc54d8f9080db137c2cd80250af21a340364499933e26945c389271a1d05ce0b98932844713bc27586b10af21f443e7849904462cc224cc615194d088e80785790d6202543e88f0f004a1a344ef8ac715ea2c5c596859b0bc6137c036c7710dea369c7a7806d203a37943a4889311e225fc4cf867d17163b4424c879f018e088a31dc10f20a5025681980950fa229242088a768bef1f4459a45898c2616e40c18189028a012a042c08502fd15063e885f68a6f19447548b8a89231804653448f8e4a2f5222ac7d5165d107637c8a4e86cf18046bc425f8b36178c805406d8dea37646d389b10e921d145b2893f008318f4400402588c600947a180252066115c020806d07f505be3cf86710c6a39ba036c457167e025464f8b1d1aea15e414882ab05660abc27685b900da2cf459a8ae506ce05bc12f82e7007614dc0c3425f965e35d41fe88970252097a1b3c2b3166a35d415785b905560a4434e898500e605fc0948897165e0a2412fc25f1672207c3ab8b5c84bf1dc437a86a482df05cc1fe406d8b720254309807f1f3e06240c380b701d2163c81d89848083284c3e78a10804b118c0128f88805f02541448b2e804b40cc358802508ba115c04a8c9f163a166c0368d750922119c23284630af200bc1fd82ab05660abc2dc869d130a006c039817f031204a42ef8613112e010405c8ad313d22bfc59a8ae51bf6137c4df8d19160a24c435f8b650ffe20042a18f728083115c20e402f9f2200bc1fd80f1012a0aac6188d75012a0abc2dc8c9f163a166c51786511e4220046608ae51356177c03f888f030e3e7c0de8141085602dc02080871dca0eac2c78d20804b11747c884571aea1fec2bc848d0c2a00941fe83fb0282096c12f803b00621a7c0c4823902de115414587931491097e3e8895c805f35d464f8b1d07f6166c0788095055e16e40178141021e28bc3288f2119822b942ef8d34805f025415785b90556166c0788985022a00bc12f80b71f3e177c6608651145d097e07880950ff616942468455024a0eac04c8d210b1e28bc7908ae4812b293c036c41114f9009622b8d7508ba15e4796861507fa0fec094814902820514012809500da05be1b385b8812b1174796845707fa05140a0814907f635d4247809502de18ec1fe814104be254a0b7c17102de03c430a87fb022a00d401e842b06d202dc2a08f0f0fa2010477283ab069234842c487648a830da42468a35148a28545ef8f2111fa3f147e4409587fa05041628411012a25cc12fd04120dd02561fe817101e205140a0814907f618546ba8115006a00f4215877b1dca01062988d68804b1174796845707fa05140a0814907f615e430a8d750922119424686e504be1a7c3c98a33146a27045208a45087e166c50a86510212200479089ab134a3f244478927037a16cc04384c1004a150404a80b9016e0ad402089528f2710447fd425f88ae117479683fb07fa05140a081490af218546ba87fb091e12442d2848d01e205c412f8455024a00d401e877b0f261f445428fe3162e2b847908a288f27285451a8a450ca23c844008fc91356407c447858f037202dc0c5830f08651dee2088a7314323c845368b7d203e29ec2c780b706c60c3c15d834314f21d0c37b8f268dcb115c1fe81450282052409483fb0af218546ba87fb091a0c8422a823904be01b634f818900da3a22369c74b1e4d01b614885790c2a1044539806d12e60ae415a8a7900961b4c536406d8522185403a806d14da02dc15d8a790da71be4352877114ee3d8453d425f88ba3cb422b83fd02820fec08a81c504be18ee49e87d10c75097e369841104be254a369c97304bf097c21946b19fca2842352c5e309be346478086dc850b0a14527441d95fe107234fcd75112e01e41218188883b35d44f48a4f083a225c46d80b910cd1a760a083fc86a70d4c11a46958432218a01fc8cd175a00fc6174039807213622bcc48d0b4a15e2324c0451e7918ee22b8f2311b225721f1c10307c515e62bc82290b3118de14584508c1b1d6c3e0457984521e1a2b7caa30cfd158603182e2845308a467d455f86b21b6228ac85b124109ce7c18ac8845309cc7fa8228893709ac3a7446196ca3e0c18c445b91e223cc5d68b6514fe20443ff863d0c9e1ddc3a7444f8ca22da21d9c1eb07662ada21ec41311822d3c5d688f5134a20447dd8e991aca1ffc400820710c6150c398863d127d0f8e02c816c8797167c5c34273845209cc808439b853a099c13783650ffe26ac47d88cb1aca3d621b2c1050826) (ReplayFast.packedGroup 6 0xff41fd82bb1fca1f440a280b701722b1c08c85751abe193c3a48bb88aeb046434e88f316ca20047a4863d1e99147603282e0870734f46d843099d1618f41c18207061100063b8845d08ca119c00083971bf621ac4a4816315720c243ff864f133e3d545d685e50cfe388a184cab9072e218c457838d1da224fc4cf89ab0d7e1cec4658309078a36c20b1c1050c7a18946bd400188ce11943b880010a3a193c3a48f5514fe200c2f289b10aea15bc711400188ce119414e81050afe086424e88f311ea2d942c48a7f10f63d240008acd003e18f441f85e51e66058a2bfc46708ca0a743b88dfb10d624843128f4d0e8a3d2476d89a70dea256c2bf879c8c4b041431e88011356269446589271b6230fc01589be88bf03bc6ec89b91362232c5b2845b96ae169c40043e39d16118c635845f092e20047a48397040e3dca02cc059087a18e46d88c77078a09bc22d8fbb1d3235944774059892215e4346846508ce102c327863d00b20e442498dfb1e9a21ac48087770d7e2524372810507be382446088c9175a3244495880f0cfe17945f183e3098d0166248840b0c7a193c23384650c4a18ac10c8dfb1e9a21ac35f894900b21b9613782671e2e26fc7ac859f1e05016608284910af21a341ef88c11192231c5a788cb175a324442588f5101e19fc2cd85e512ae26fc02c84fd9bee13f2315c491081618f42338465020a15e4346849d182223c447988f504de099c5d68b4d10f63d644078db11a8226fc2f289430cfd1896205864f0eee2034073440b900229fc4d588f3032b232c6b28db11cc231da073c46708ca11740828119063208647a688630c7a16744418801133e26ac31588cb032a039c6d84319893a3044479826f06310e6e1c9846508ce0e6a1b2c5af066b1f1c36c41c38cb2198c0cd416f866a05bc5288b3b166e102c54c416f866a12440b78a37138228ec5208a4d1496118c6ec89b911f6232c46b87d5146a1e0c4ce849716ae07640e1416f866a1f545678491072605bc54989e315f22b2c53c846307820b1c7da8baf13b226ac479876f0e9220045a6863d0f060f646cb891482df0e4c20586f70ee227245448a8314ca2ebc76d846508ce0d942058a8913922a0c08c8a1b0ee21bdc1c9857913f2185411c862511e223cc47b8bad16ca256c711816f100118961c98edb0e921d1408c84910af21a3424e869d018e03043cf898b13021894456891505c609bc78b80fb0b111b2e74c849703ba419219ac3351d111ac62f88f550c9e041442f84c50b111a7e43e8166866b0cd4807458996ca3d2418c4335866a368a227c20f089d0cd62c48491072637847968dcf0faa1f4419a4365853a09bc1338364866b1bdc3b88e17066a29dc5148a5d1bba10fc22b906e866b0cd45b38b8a8b131f442c440c987861174064469d87263a647da849d08ce357a333c66303a9186e39886711bc916265248b311656404c3ea8b2d092215e41c987711bc23cb4505861514ee277c5638af51bba115c76d83fd07f61d2c094814902820a4452e8b170d4a2b8408c8a2904f6257411c853780ea34ba08cc11913562e2a28ac3931bbd13ee3928b4709f60abc17944fb8e4a2d1c7ed80b6817f02fc11a4499927a20d2248c01d0922104c53e87df165e124600e87d508263fea1e9c6011fd2397a1dfc2b313d60ffc2e581711761036e2488b1c803b007406d902516822a5a1b1c4ed091d088e392807f0c260bdc17d8363168e16e410dc147030d036e00e87d50fa229dc2028a90812b01e40c4401d812a1ac42bc85a5091a00741598a6f007a036c57286130e2601fc10d83ff18160be40a081451c3e2d1c1118c4b0f0a162405b852b1e7e163c6a942238566199a06dc5a5091a15e401e82b309de0ffc0a48fe904122cba01eca6f0566185478787d10f623d5c50b87111fd208e403f8dcd03123cec17c90291e7e0efc06b84fa803b025435885790b4a007401e8ae500fe15e4309806d02920504276861a80db27ac1ff8187055e16e201ec7d114de00942768ae1005f1f4430a872700fe336c28b8be51fc60bdc01e83630b11009630a81490fe500761118e5304462b4c4f48aff166a40cc53e85790d62025427784eb003a329c58e85e300da2ce4597871909be166c01280db07a6248c4cf8b8b0ffe200451787430c9e18f411c802f0d8e130468785b1102a03c40858c57030604a4582402f847200ba1e9c4df0bc6166c4f58a7d0af224bc5d68d19102204a436583ff180a2e1c15783d30b723c847e8818302e7304c51740db84462cd42bc86b109de13ac00e8ca7163a137c2f1859b02e614dc517823901b6242449185031ebe16c206dc59b0d6224bc06d8d190c9e04a46a28cc082e7088c56989e915fe2cd481985790d62025427784eb003a329c58e85e300da2ce4597871909be130426180db133e2e2c3ff8a2f0e8608e4363802f805e09e460986e481b72bfc56989eb012a1ac41f280250af224bc5d6841f1a32204433d867d02521ddc1ff8c05127e0abc43785b902723f443ec401d84462cd4597809515a627a457f903314fa177c2bc86b10c022c740368b390e32137c2cd83e5004a007406d8923133e2e2c3ff8801145e1d0c327863d047205cc37286c7098216c468788150216296c62b893f12762c1443789b31b2a3cd206dd0330af21ac43008b1d09be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c3a58e17133e26ac4d386f5175a23ec4ad8ae51c4612743ce86130ce208042b686ba82d709ec4f58f4708563b9c1878315130a05ac65d809d0ccd0e0e1c68c81024d0c660068b3d03d6003459c800d0736293c00684910af21a347da8baf0726145447888f311ea23ec2b1876f0eea2eb45a68b65114e204c3ff8b8b10023a2c3c6863d15a627a448d893f0a46245418c88a112820e0c72080430cfe39ec153859b0d860f044ab439b801a293c006849109722b4c4f48aff073512e61c9846708ca118c22e800d092215e43468ad313d22bfc7c88a97023228bc18c8d5f017a02e425c8a6104d6301a27fc09f1862075218cc393093a23cc5b28f4910023a2c18c863d021603ec48a8f170ae9010e021905e89fb202c1f744f183aa02744c241eb83d6003422fc7df14f907ae597800d8fa200320d9c4631bb226b45ab4025902213047ff400d8f9e00342488579004a3c3c50587d514ee04140f58b2b0366117a0f5c579001a00947878a0b0faa29dc082849103d6117e5488f2316ae40b44608b170bfe1f120f5cb310faa29dc2bc800d004a3c3c5058af5158e277c39188250f1612445378b7d12aa2b842ef85ff0f423d5458b89fb145218d4327863d0b36137c22f80590ffe0dfc52e874f03d6296c1e18f2c86ff3e0c49f8915049223045a78bad11ea3c341bf849688bf15e4006802512aa17fc58b859b166212443ea8a771e1e282c2ef8f550c9e18d43d08a2913f62df4570882514de041457a8ac713be1c8c22b845d07fa3cb409481eb0b8a2974498837588c2131442f430988c6186c5ab41eb9e8210fc2e881eb02d6310c5b1892503a6266434541b38e4620945be8566804b2cb43ea800d092215e43468b3113be2b1c57a8a77004a04141848b2b0e22117c54886e516ae0dd40d988c088bf1c4453782b307f6172c374845706e602dc3b58811179626e413188cb19950c2601e8463000100f6184802f9bb226b472340258faa29dc00684910af216942468a0b0c2a00945958711007a2a4437281b309ba23044788909133e057c5ab878318d61ffc40085ab04c60ddc3ca87971fc613fc570402594162bd456389df001a0b1424885790d1a0324796802515223c8c22f40258ee21b2430a85a514de00947a08b1709da16e40178ae10dea178c70b87a114ba28a413d81eb00f213c40c4811512b906ce34881b2896f065c440889087c72d5c5a788f5134a0f8a184c7711bb226e44d888fb16ca29fc24a8309092d0dfe1038694847b0f046d8416f937e3d643128e58801b1f3c0068dce80b3267c4d5892f175a23ec12f8f0d10223eec3bb82191acd0036744857902de2df42cc816f001a37ac02c87090af22094248857f20d208f43fc87d106ea1dea11ec4910be23d5431a87a1020a15e4412837f0bfe1f444ef8a2919fe12dc31c843d14ba3bf479681eb0b2608f435e44b793be01942f8810508ca12dc24987cb0b3e09bc13386cb19cd0dfe3e884910be23d5431e864f0af2277c58b859b096e10f46d88383122a13f43ff873110222f144dc837f11f618947dd44fd933e26ac5d688fb1026359474c867d109112de2f887a11452277c7aa863508ae11740ca8f2d125a26ac64e87ff09821d0c2498b01087e35c47a38d050b0e39e2249c0650be2041463b8e091192231c5a784931922212c47a84fc80b337ac1e8848d00b21f4480a405987a212dc3c587d115ea016225bc06515961be425b4059820a124459589df00b100363e8800d15c1186e3e288c0801b05bc3e8861b00191dee54886e588c636da30dc7090af220943728a0a801b16643e883d1091a40542bc87d1141618542758ca702de16643e88579104a00343728af5158e186a006c00d140d1b9630a87f88c3705bc2cc87d10af220943c584910d1a1fd450586e5208e166c2f187a11656277c51484df0b1208e43ff88010c6a193c31e86b70e76186c3a746e58fa21664248845708ba3cb48378b170bc61e8459589df14521b9421f8a5c8ecb0f041638956801b280c4dd89fd023227c43c584910af21a3450686f909be282c00685890ffe2004327863d0e761d3c3bb86bf1c66204239dc639094a3e0c826400d8e2a283450189fd137615e4412845708ba3cb437289f5087e1d6c6b78f471e2a161c00646e58df212441c2826b0dca24e449788ad0ac2389a372c45709be1be42f1859b04be1714406812908060a4455086dc8d9720ec312469f841e03fc34f8b8a8d3b07746af462b8faa27dc30a8ed88c4b081c73f42a79cf60a9a0b7cdcf02de368a0cac8fb032917a63c18bd90d9516264cf89ab175a23ec365881282df05bc744425384a60a920b7c57f02de12442cc8589175e3ed43b788f3169a2d9453f8db118ee3a2c31e83c70fa22b1c4ef8f6e8b131f4456389df073505be0b7857f8fa22bd20b7c16f1d110e5e4cf89ab175a23ec4088813092a125c3ba81dd072e357a0b7c16f0afe3f920e1c1a1038607422bfc3930922125447888f3175a2d345b288111026049c5c58e8b10023d243ba863d0fa2277c5148ac714ba246c48a871d0b123cb42bf8a9116ae365c3c1457f8af21854537857e8b13412c738457f8bd22b1c4ef849110d6359c7208b17063203c4221416f9c26118c0b78ff68aeb2d345b283d71e92398a0b7c16f0b3215e4248846708ca115c1c9868d14de) (ReplayFast.packedGroup 6 0x13547c8803d167207740338b350e0228bc11c8b9f0dce30c43b58781064e0efe2c483e31002298431a843f038613c2193c06703d6072453e8b11001200742ef87a1091a2844007868d15fe27a452784d51f2200f459c81dd166a1c0451782390c022c742cd89eb15a60c3622b846708ca0c347618ec10c9e0c9c460899f0972413c530432788ca119c22b81c9142207ac53e8b11001200743d08a2f186200f459c81dd0e02123400782390b361a344f58aff13d22b4c5c38dff0ce2025c05b80b91bf6357c4df801b021626140e18636861b166c00484c5077e2e1c6ff89bf0ce2212405c80b7012f051461a406783922c440f58a7d00121234508800f0c022c742cd801d0bbe1e8401e868d15fe27a456984df012e0b1407780670f921afc36083d7118a23044638b4f0c7a193c4978bad116e23d44d2893f0a46346412f8f0d0b961ffc43788b30cfa359c22e874f1e6a0c341c58c11017a0c9a033c1c91422025c0f58a7d00121234007868d15fe2b4c5888601163a166c4f482c501de2a5c26f801d0bbe1e840868f910ac2075c761864b125e2eb431d8d1904be3c3440885cb0cfa1ddc479813900ce29fa325c5df03922c440f58a7d1d86002400e81d7091a28440078601163a166c57f89e915a62304491899f07be0f5c2d6829d02160f143278a61107618fe7c189148c77115c26f892f16c2346412f8129101a3d4c1fc456189be166c00484c5077e24bc5c38d1904be0f141e3867d07a720f48314097839207ac53e8009091a28440078601163a2c4400e89e915a6293c20e80970f921afc1eb88c51182231c327892f175a212c12f8f0d1ace0e442b0409783d6072453e8b11001200742ef87a1091a2844007868d15fe27a452784d51f222b4c659841d145e08e43008b1d012e3b0c07085890ffe20042a18635069f1cec530843f04f613c461881c281c3137c004834f118224241ef83d70186038204bc4df0b36002426184c5077e24bc5b08b871a32097c1e3867b0cfa025a1dfc8c1133e2ffc1ef434f89be24bc5b0825f101a1b5a18ccb350e1a27ac1df83d305662fd41ff8073029205047f48b9f130906de1e08463001200743ff89d91e52267c4d280c5119a2eb410f83191c820d3c0db41dd965e07263e981dc823b01740e44019823a0062315c11d140907760ee87d1001b00240068b0a83bb07ac0ee8a708a4b150c76241eb87a207747f68b9c83bb1e1c0f587e90fca1f0c01e87d513ee29ec5328b7f14f20524303862b1faa329c53a84e70886175c53680f103ba19c42f6852514310dae390836a836f219c0558873113e192c15282551275022e23380c901fe083c12488851bf6022c0db81bd0c7e066201ec03d0f9e371c01e463794fa293c2088a60807b1e2c01e80090c4b40cc2d145d184f613c661884f08b97125c24a80c50d39034e3f480d284e70dec1394575881215d2284c6510a11171608590268ad31fa42b44411882237ca2dcc5e120a90e4e38983928aeb0e347be4459882211622b5c0090f89101620286e48acf1f9479b45638f8641aa2aec411189d0b1e00482c68a2b1f9452d410d8012043227fc4731b7111062ae844087a7184c1e944fd8fd61a92252c4110949120e303856a87c70e146cc43998fd60e621cdc00913a1070e21f81c283af0f1c0eb4007800e18da1cbc41120b10e4e3028d9c871b1fbc816438380123c1212fc7eb04bd066e21f819a86d3104c7bf4319880a3b8a15ec2411d390a8e004899c843f00244cd41dd822e18ea0d9c4451a1105be277901682d70da415e40c981f60f1c1ec404d809a054405b403d801a2cf4000c00d167207ac006849115a627a457f80c9020a00041f18a968003003424889e915fe00040f58ad3019200f459a81050706298418c82b302d61ffc3a18b2f1a0e2ea4260876b102226c45aa86b1071905ae248800d13d22bfc569803d133e26ac5d688fb1026204424b81dd0eea05ba064c49100020e0c0068a6115fe27a456981eb06320b142bc868d1422032454b83c118b228bc1cb87ff1d1620043a18b2f0c6a18f414181b3166a05ac7c8821f102226e446b88e709f9087e3b58791175212541488b5e82d708e44f5843f04f630c40b581d103ea109c63383408367003457f89e915a612442bc868d01de169c0d940c9801a284424880010706298457f89e913d607ac18c85790d1a087c5978283053a3e440648b3505661c1c2e58c8317960e7405b429d900218d45c58a2f13d629ac21f84b91862120c2429066843f267c5d68dd910222cbc59a876b043d0006233846508c6117422b81eb06320034246882f092215e434689eb15a627a457f8f91152e0a8c5088001166a0acc14e8a6102de1ffc5c58743165e28bc5d48283087e35c481485d1069105be0828aff13d22b4c4d589a511f6232c4938db118ee05bc0158c51071b2f8c2c0416f878a05ba14ec46708ca0e34093829d135609c413488fb11963a447ac42a388ba3e440068463152e27a456989eb08ca115c16284910af2327c6578b1d09da2cd4597839314c229ac1cd84b905461bd457286130b1512e65c58801145e18d411c843f1ae23d1c27f8cba85471dc44cf89ab134a2d845d688cb124e0a8c711439b81e20424517843f02d50a8e2cd83d907be1f241e283c70dae1b642de82a31c9e16c21c9c771071a)) (q (ReplayFast.packedGroup 6 0x1d404b86350c7a193c6c3867101a604e47c1815f860e298209cc7ff08ca00f4004891512363d343a788b50722413c46088c7170e22dc1e289bf01123092069c009133e26ac5d68b871196203c1e283c707be1ddc6f3409788ca07ac0e48a7d00121234508800f16222b4c57f89e9023228bc11c801d0d1a13547c88801118a26ac1e283c711f6232c45c83df01e2042c00289bf116637ec1c8849d017a3094530827b03862612019c1eb039229f40ee8b11007a2ce4004801d091a2844007868d15fe27a45698ae50066098c06987c704a2025c23180db149e03bc38c8b35036e1d0c39986c710d236dc260885512de13747f486ff0c0215ac184890902be042c45840db801200743e48c59007a09ac2c487ff1002150c399863d0e9d025e0f581c914fa2c44004801d01a61f2462c803304a22b940ee803d16721234508800f0d1a2bfc4f48ad3152e019c527871906321b2435f84eb012e036c1318009003a00f42f182550ffe20043a185430c7a1b1c3a78915098209c40eb883a812f034c0e48a1103d629f4004848d001e2c4401e8b39152e00cc0338a4f06321afc00e87c918b228bc12887c704c62b944f58aff13d22b4c22b809714c2327c1388b1d09be04e431e864f1e9a02e444b41398bc6200410b8ec1133e20ec41e84c310e6168448a40d383d6072453e8b11001200742468a11001e04e454b846307820a7430082c7123a26c473a80d2858f0f04004868f1182267c22d429d83ba0724588803d16722b4c0f58a7d13d22bfc004848d1422003c346803302722a5c0e28a4f0e322c747f4859b01de101459a41c5801200741e08c5908c600f416385891372255c3ff8801102216742a18731093504e601981c9162200f459c81eb14fa00242468a11001e019c52783190d9213ac06d8139039228440f58a7d001212340078b11007a2ce40198067149e0c64572801d0d1a2bfc4f48ad30b36178c3d081c50c7a193c12a87ff05b629843a7829d0a2a0c361e18f9085b700241388f83064a245424a89bf123a23ca12ac99f135624bc5d688fb04be3c342e541c5801226341ea8cc08273072450881eb14fa0024246800f162200f459c803300ce293c18c8ae5003a2bfc4f48ad308ae11747c88c9f163a178c31d88c1133e03243ff8801053a150c31e8a611f0609c41348b5280cf098c0f581c914fa0774588803d1672002400e848d1422003c34689eb15fe27a4569811904d628bc530875b012e16243ff88010a8618f43a78731102226e447d88e708b2019a04bc1c9162200f459c81dd0eb627ac22e806787663e42019c1c915ca07ac53e81dd162200f459c8009003a1234508800f0d1a2bfc4f48ad300ce043454b80970f9231641eb88c5145e23045a7863d0c9e08e44978bad11ea26943ff87430e661d3c0218a4f0e320c643648f0d09d6329c58e85e309be097c68c86710b9604a422b818707f20b9c01940438f920f5c5a789a50ffe1ccc29188b311ea231c45b884b09aa129474c8385072e119c7a68043017a0b6412a8c24821b002400e846307821e0c62c88c1169e23345d688f501c3087c409881106b6172a04bc09700ce072457281eb14fa2c4401e8b39001200742468a11001e2bfc4f48ad3152e0c6436484eb194e2c742cd85e309be158408681d71d863b047c8864f01c224bc5d6863b04be3464408867d0cca04e2070c1eb039229f40048b11003a1234508800f15fe27a456988c1133e0f7c1eb829d021626fc31f8a60812f07ac0e48a7d00122c4400e848d1422003c3468aff13d22b4c5278119012e2a5c23185e90ad1025e0e480e1166a2c440f58ad315fe27a453e8a4f0232002400e848d1422003c34684d51f2228bc03389eb038a052429d8c29012e115c2428589016e1ffc400850d0a8618f44c2873b04f6298204bc149185214ec11c89eb1e4a261428680b70d0a025a0e2c0e103922c4401e8b3903ba2cd438081eb14fa00242468a11001e2b4c57f89e9149e04645178239003a1a3426a8f9115ca2c747f48b9f0dce30c43b58781077e072458885e30b3600f459c81dd0e0207ac53e8009091a28440078ad315fe27a45278119145e08e400e868d09aa3e444f5830c81c307ac0e48a7d00121234508800f16222b4c57f89e9149e04645178239003a1a3426a8f9100ce2b94364841d196613ac54b80e1163a05241b3853b0ce207142c4855d1002298431a843f0ba107160e48b1103d62b4c57f89e914fa293c08c8009003a1234508800f0d1a13547c88a2f0472115c233846520ba100c21f829120da29842198385038a0b6c0c088a51156014c5a68b65121e2d6c1ef8801088216ac2d4850681c307ac0e48a7d15fe2b4c6598009091a28440078b1113d204645178239003a1a3426a8f910b36178c2b08ec301c23b042c486350c9e0d3a033c1c915ca07ac53e81dd162200f459c8009091a284400786011fd2019c59a8701064e0c642028a96864f019c0e481eb14fa00242468a11001e180458e8b11003a00f457f89e915a6293c19387c907ae231446088c7169e18f43278bad109623d44d28e990ffe1ccc291874f1f6e1b0c1c283971ace095406082d8864f07245278b1103d629f4004848d1422003c3008b1d0b360c9c54b84630ec90c9e0f581c914fa2c44004801d0bbe1e842468a11001e1a3457f89e9149e) (ReplayFast.packedGroup 6 0x31da045c00d003a105c0868a4e8087003401e8b3908ba3e443ef8a7d0086293c0458a2f017e298414183ad0eb6025c21f8c96817f00740828413001a2bfc4f48ad3017e08641c5849d182223cc1388a7f0c9e118205fc01d08261194233800d15fe27a45698dfb10d6058c12481dd18b5022e00e810508261194233845d007a003457f89e915a6083c5c58651135623ec465888f093a06f404580be808700740068001007a2ce422b845d1f22118c54b87df14fa104c38b89eb15fe27a45698119081628bc31a864f00862c741fe814f036e298404b827b02ba149a0dbc00d15a62bfc4f4801d0826102c327863d020a104410c8204827308d446f834d0841025e006845708ba04e47c8405980121f4c114400180021f5c59787cf0001009665b83de8003007400689e915fe2b9459e81c5004a2a5c231809700b229840eb800114f901660e2800d15ca009454b80590b763a9c3f48463003a103459e8aff13d22b4c2f887df14fa0f047aa8db10c7a2d3c47a815f96da125c24a820704320dec433886b128a077433f8c2281c31d643634097838a00340128a97149e3a9c3f48463003a103459e8aff13d22b4c3ef8a7d078210f46d84059801a00940e28b1d003a2cf457f8ad3152e118c2068f1301c2117a012c00d167a07145728aff13d2007404b815f03ae29f40128a6100033a9c141841300120b1401e80010e3235ac260885f11e626c47dd84951022081c10c8352804b00340e28ae5167a025c0af80250b76075c53e8ea7003a104c0048aff13d22b4c2f881c31eaa18f432781eb11e626c47dd84951026081c10c837b0add00960e2800d15ca025c0af8b1d1c363fa41048b351d4e00742f58b3d15fe27a4569803d021a00043ef871914fa3d5431e864f00b21ffc1bf8a610e9e0a0c39880251ad5057e04b81c5001a2cf45728ea708ae11747c881b715fe27a4569801d007a17c459c8223145e1f7c53e815f0be23d54327863d020a07ac43c820500c2396a102c46508ce08146fd4223803a399c34f415f94c20a0c21f815e840b2ef41248b731f0507ae0828374812f07143ee800d167a025c7c8845d003a293c0e28aff13d22b4c58887df14fa002421e8efc812f07143ee809683bb1d343a3891a812f025c00e800d149e105c0e28b3d13d62bfc4f48ad3162200f42278b39145e1f7c53e8009020a10f431c8ccb14c2065613180e78eb60eca04bc0970fba071204bc01d001a071459e8b11012e2c9c1b4845e812f0034588803d16722b9400e85f1167a115c5278065082e07144f58aff13d22b4c0eb8a7d1eaa025c31a864f145e010c58e8d810926098c1358a61087e04e404f84508087007420b8aff15a627a40ca892d020a00f459c845717c613040738a61008604e2073c417032a26ac0828465070a10447c182191ace039a0ebc7df0389072631e859d198107160068b2e838700740868b6c836f0074209810d173a29f2086c03d16720b1400e8413092229f43f28e1b166a14cc159870d021a053c1d2828505e5057e7068139887e35c47a38cba821b0b1429982b30e1a053c0268285179503ce426891f0b0500363e8800c81c3118c2ba40db81c20f0c00488f11c76036a077c6bf0dad0386209820f01fa381a06dc3c308ba104c00488f111e6237c5d68b4d16ca108c4098b710ffe20040f1862901e6149201fc7e9007d034e246850e812f104c10780fd1eb6339c0b6826f10f626fc47a8204801b1f4c006406d975a23346898c46801b003438e40678012186a021c5870eba39e2019c1130b9900760e48e730392077426781dd03922c4401e8b3903d629f4004801d091a2844007868d13d62bfc4f48ad300661c5c021826300da019c5278097152e0f0462c80d3169a2d945ab80c90ffe20042d3810b123a03bc1288c3c81a7002447988cf1362038204bc61300fe123c605822309d9019e0368043039207ac5888a7d00121234508800f0d1a2bfc4f48ad300ce036c0e28a9680db010c01981c9162200f459c81eb14fa00242468a11001e115c2318a970272019c5274043839228440f58a7d001212340078b11007a2ce40ee8033036e1c5c309868d15fe27a40868a970086293c03f8b6b130a05040364043808607240f58a7d13d22bfc004848d1422003c3468b11021a2a5c019803d167200744f58ad3023213542c48a2f1f22200431e864f0e76057a021c1c903d629f44f48aff00121234508800f0d1a2c440868a97007a2ce40ee8033036e0074569845708ba3e4409c8a4f01a6046404b87c9145e18f432783d700862d3c53089a503ad04e6309807f193e32bc1b140d388ba3e44232846708ae07240f58a7d13d22bfc004848d1422003c3468b11021a2a5c01e8b3903ba00cc0db861313d62b4c5278119012e28bc31a82391b0e034c0a4853b0d0a100c4c2827b056a012c05b8181017203c46af863681a707ac0e48a7d00121234508800f162200f459c803315a62bfc4f48119145e08e40ee81b7012e18d46c386710c9e18f422e8f9108ae1c5c00e8b1d01a6166c59a81c302723e0c53081d784f612e20e1c59b133e26ac6ff88cb0b520f7a0dbc71700ea134461940d383922c4458e859b03d629f4004848d1422003c5698aff13d204645178239003a1a3426a8f91021a2a5c01e8b39006616340ee87170c2627ac36484ed0a32))) (q (q (ReplayFast.packedGroup 6 0xa966178c47054a04ac7264185830a0e5c7d1439185660e441ff80531bed18ee269842c8c73169c255847f0b9118de2ba84b08c37128c7d385da8c27051405b460d856202da09dc46f0ef204ea2fdc81919aa33ba18bc359055208bc2d04043862e010a1c0c3b51a4106be009831104f606ba058c4d3016e02c425442db87020b6a1b4c38106d105de1c0817686b30e041ac45f987022fe218cc38106310d3e1c0834e801f0e0400742a987020aa227dc38109f5162e1c0858a8bef0e0432145c9870217222f4c3811a2913ae1c084ea8bb70e0463445d187022fa22e6c38117f9172e1c08bb28b870e045c845a987023bfa233c38108cd169e1c08b428b430e0457144bd870212f2296c3810a5916261c08c008a5f0e0429745838702268a293c3810a4d15e61c08a3c8aeb0e0452f456f8702225a1d0c381074115a61c085f889a70e0426940b7870202da2b0c40716ad157633c8e410d35155665381490c0241120a9c1530bb1154633888168a9f194408483750c3a0f721bac7cb19850c6e364837482bb1b240ae4295852a0c6a01fc03f063514ee5bd831a814f1b2405345338cb60c6a292c6c91b0914765d4831a8a2b32bc18d450d9cfa0c6a285c6c91c0513c62a8831a8907120c18d44ed973e0c6a1c9c393063513ae60c831a89cf14cc18d44d58e060c6a267c6c920d912e62ed831a894b142c18d42c185820c6a24ec6c92025126e61d831a892f2e8c18d44959e0e0c6a249cda1063512466f7831a891f339418d44899f260c6a242cecd0635119e5c4831a88cb3aac18d44639d2e0c6a230ccd306351176683831a88b7320c18d445999120c6a228cc0906350ade15b831a85770aec18d42b185620c6a156c2ad06350ae615c831a889f139c18d44418f020c6a21ec6e1063510ae3be831a85670acc18d44298d921caa212c70d0635104e383831a88231c4418d440d8e260c6a205c6c90e591016387831a88071c1418d43ef8e160c6a1f6c6c90d110afe36482be85871b2416143e38de20c6a1efc6eb06350f6e374831a87ab1bb418d43cf8dce0c6a1dfc6c909d90ece3648788874b1b2439443978d9213aa1c8cb4506350e2e380831a870b1c2418d438193d61f444f0437f8ea21eda1bdc3b70e321f02086c63d021903be0778d6686eb0dcc3c4436b8ca235fa1b4c07f02920d6c5f985c8804f009c1eb4367818214121b1c677125e2eb480485c286c308dc03f8605031105de2e4817717e50d6e3028d2286b312cc25683af09a50d4e3a58cbc863310e41a7823b1766134c18c434f895a12cc1dd84d282bb164405787250f7e3f9c0ae434d80e638c219dc26311890cbe1e18424864f183c3fc403180620362192c12f0406059a18dc5f716550c661d384aa8613191c43f4307865e0d8418e42db896612b42408c688597108c5c787fe80b30164559429580fe1c4c17b418580fe17ec0a48fa3180a19740c240e19f06022c020891481571c7c19d406b8606246200fc133020a0f040048923125a233449788cb10a212241f88d1907b605a40b380e106b23b8400f80c100d602ac26f889f05290b1e00483c3170d0ad60a185d8855312cc255824109a504ee09d88170f8e378a14fc423084206340c78d48853b3f447e9424f8e42305a126c4211f2104ee719881681bf0fc41f681e50275009e10780270842108c4088737049e037c6d640dd841e009c2368c47185e108440880dd049a36ba14ac2cb12690a165d68e2284e70a6436e406380c60e54170426588da01b2081c1031889095637c851c84a3137c37c829b078200241eb88c1118e23345b0884b190e0fc436d8c7908ea11cc09a86c11179092630387f90e120daa11cc39507022ef211ac26b0782101c14d8d4d07ad08a623d8ba4844711c421181e3102503be3b680ee843b115c4294219863610aa107c46f08420d5c408420998b60f7a103c5290a621da2102cb61119a1dc437b829b170907ae1e08c5883b71c6430641d783ce0a8a007c2430b92003a0e2c7590f81070e099854e836f230c5ab419581fa2d5a0b1c80116e62dc20afc0ff1f7905762c88c98829f06f42a38804827322a416c4119878633d2086c59d0b5d039e132829504b101262f285bb009237d470040e183b610a206dc105047a179409988c281a723044978994817f36ec530408b8c9e022a04bc40d01a62a5a045c74d100d019e1e78ad080870aa413040398aaa00e201ec03d021609c41ef403d907626fc13483d6803b132c070400d87da0fbc150829f19a1000600087d7038900060e287dd001a2cf400e8b1100022c9c2bc87e9043a022c54b4001801a2cf40e2800116220074021803d152e10340eb8a7d020a0e345ab8b1d0bfa019a01ec043001a00f457f89e915a6007404580971f221f7c53e8009020a02fc71780db16e20f0c1038219092a230421e8138812f0034021801d0116113c517803d167227ac3ef8a7d012e293c05f8a610506039a05fc01d001a2bfc4f48ad3017e23cc5a68b6514fe09247c1863d0c9e245205fc01d001a2b4c4f48aff017e00247dd849502be081c10c837b02c6212205fc1050bca07247aa864f017e23cc5a68b5508c231dc0158be2817f3eec24a820704320dec13988491356232c1244097803a0414004800d0116113c517803d167227ac57f89e915a618e421e8a61032a) (ReplayFast.packedGroup 6 0x139c1cb885f10c6115c2ba84a300f20bc417d82ab07ee1fdc66e82bd145e03c4019885b0c8e18644338b3d10aa3304434c9b10ac5219e41087d70749218e42f8c9f07fa05140bc85db05f61fdc30c85db05f61fdc739485f89ce185430086e10c122b9458e8b391622137c37a877110be218c1488e6709f9218e30d83f902f20bc242fc4e708ae15d4251856700f23eb242dc033162121563288a7e89cf139c03c846689d729dc5988ec91539139e275841109ce2cba118c2f102ea01e431b40e1848608c405b403d96ca00f407048538486163c0e04851919a2fba367c2ad0c21044e14886f30ed61b3c1ed401982260062426c68b0d711b2637086c890931bb435c4845870e1d6241fc1ab085d1a6e34c87830d3520f61db84a8906b0e8c2e44833855a14b234cc6990d351b465d6892f0cee1f1c2e086d11dad1a66063869890631b8412284b0905f1b2c16d87f30466176c2554791876e1e4437084aa8f231b843f9416782ce1e440b4482d8e62367a415c2f905f60ac413185c91ea20f72414c6e1179920961238233016e1104158851c90471b6c3cb41a78c76069c05b481f875e02641a44819882a3dfa3f1c00919c517362ba8d3f0b991abe37086ae883f1b84767400f86b6052400787e2822304440a0841e807b032401e406f8ee22d84037901d18de1b7202ac05505c514ce23683c91b5a1082273c4e7028214ca405c48102960fe2403c2330d0a07021dcc3b902b9200e05c800c8feb1c9c2c187f88fe715d412382da8fb3063c0c887868f973fa41e747c5889e34da359c5fd0d650e861d087bc8f8708cc12380b68f6f164c0e0455182520fa42a885d68f631efc3e0873d07651abe2c986af0c6d17e622485f88de31c94378407d80fa0bd23d7c64d11891e5e21b83590956091c26946ff8b0617fc7f44017802e11665e9814908b2113c2ea82bb0dfd1a2605686888e0f05241228187091f01ec2ba8c9e802f0fbc5e9858d091e113c28884590922146426582b7002e012c69b82310e0d1bb6370824704661bb21bfc42b06fd1e5606582f08f27240438944698ed60f3a06dc00907860f6446088cd1cee329465c80db172611a43c8c0c10eb116be2cd85e30b5d1e262078eae80a30f0c004810907ba23044648b61175a24ac2dc85af16361f1c3b886d90dce37641488ca300a115fe0008ab283cf079c40b426d8afe09b214fc57f053d0ffe2bf83fe84a315fc128401f8afe007a070c57f01c108e62bf823883bb15fc0ee47878afe2d4a079c57f01e500362bf800c823b15fc08e46498afe19223c1c57f1ac11e062bf8eba8efb15fc64740938afe024a3bdc57f10151d962bf8ec48ebb15fc74d446b8afe11aa3acc57f1c7d1d562bf8e648e9f15fc5de473b8afe1d3a32ac57f0ca91cce2bf8e848a4715fc29147318afe20fa396c57f127d1cae2bf891a8e5315fc43547218afe219a38ec57f10c51c4e2bf89148e2315fc424470f8afe3692386c57f18ad1c2e8118b1084b7096c15f45418a820acc6548fe88e13091c2ba44f187fa050427843d3808a077c1e946398c72169a289c58f0a251c1e34186b48e0b0ed44748a0105f51c0e0a385da8e03163c12381c08a23113c2fe85108dff181434280b70096163c28c40d58d6e035435946f18b1a1f020f8c6b30d7a07c412386ed816e15a422087be8dd72f4c12286bc84a3101c128400d8fda0032036c7e900d9007e204801e82771fac09d41b7881206da339c0470ce5199e3f286668dd31fac80540638df6018a06dc40901b50ad630282b4870309041c046e78fd225da372c7e9177d08f6204823c849f209c127400f815e003a35dc7191ab9016641080588d1b1a3441646198d1a1862310c68d0c4119a634686688b2b1a342ca466b8d1a19aa0e0c6bb03811ad635a81c08d731ae40e046b78d6e0702359c6b303811af635e81c08487090c0e04247848e0702116c22d038108c611881c0846708cc0e046818d02070232cc6590381195e32b81c0848b09140e045f58bea0702300c601038117f62fe81c08d571aac0e046ad8d5a0702353c6a703811abe35781c08b27164c0e0458f8b1e07022c6c58d03811a8635081c08d0b1a140e046838d060702351c6a30381161e2c381c08cbf197c0e046638cc607022c2c58503811b8641581c08d531aa40e046098c120702330c6610381185630a81c08db720a40e045ff8bfe070211fc23f03811b2e41181c080b3207c02c46c9876e12ba308c44f07a9054e202860302a5160e30881c08aff15fc57f40598002016201fc46d007d0c5e21b8316890b16a42c1834084173d1478b810b04150eae21b83590456172c2d0847b0955054e22784850026054a1cec3ab073a02da0bac5c9055e05d45f946b18752111425546a585060d02114c437045103761e180091002058c462899f119a237c5d680dc85c30c543aa834684db09b4170805f10910a5615682948d3f0f245c340958482025234ec24108cd107e15e857507f903be26f86f50e961ffc3b88f27133e3b541be838f16c2107c2b880ee8d2b04243288cf48d230a441ea468f8ff240041ea4689828a0a72333c6f70e960e243b88e148ccb1d2c1c48f268cbb103c371465b8f16000467746398c72192e1178568856b113c15a464389ba1b5a14fc067053d18fe03c818687ff05b40b4820d19a1)) (q (ReplayFast.packedGroup 6 0x293c6e385db029612041fe414b967a0edc59c8771075229843a585db06ee052c0a883bf030a0aac4c28b2f0aca15b43ce898116ca049a0c2c15102962eea0bcc1750282293c2bf85db090205e440583f902a22eea0bcc3b7075229841da85db06ee0a4417282ed16721bd424084ef1b022c740bc8bed0ee21b2c1198b2f030a0ccc2cb875f0d8d06166c08b1d07fa04a40fd84fd0d721984588417996721bd43698b3c82eb15fc527817902ea2b920bcc2b3081a14540bbc4810aea176c6814175949e13bc59782b30a2a104c2a085750a962f2a0a0ca4f003215fa08dc0790486061a088c073120d03be2c986bc814f28946938a3080a312047d34019814e00640288dea80330064273807f06d21c9c3e987d10c2e0efc28b40a7803205740288ae506d22c7403f801904c604447d2814114fa2c445f985c9012a05fc078810f145e16e449688cb1a02217a028c01904c6139c277839700a206140a48ea317e6029c6028f910b92061c0bf85df0c0e1804078803b15a627a4588811b1862261424c8a7d145e173442e8457090200241e186470172155433883dd0c46230446488df175a24ac21188170b6a06343bb877909861d3a028c01900a20504077815d8a962cba077c05101de05e40bb8145028213bc00c84e70c2a05740ba828904f22bc20bac051028a03bc0bb817902ba139c30a8117162d05762ed88270bee05561fb84b0822f2fb459640ef90ce03bc120856e81df01440a285db028213bc00c84e7031200ec08b8575016e12a40ae8bf107c203bc0ba893d02aa0b9a08bc019031200ec02881450bb6050427784e701de045c4c28175183d045e11880ef0032062401d80f100a205142ed814104c6139c3e8828505d21bbc13b81170ba2055413a84ea84ef01440a285db003200ec0a084ef05ce09fc13b8527051d0b9e00c803b00a205043e98124851f16540528d20850b307c3ea87d302aa0492077c1891ece006401d8051028203ba118c18900a205142ed814102ba11e41fb82f904621e4437087230b26173c35e81cb0ab108c600c803b01e201440a084ef04c6139c0ba86db0fa61f443ea81250f9e17e42754175930a09e41d2415d8032062401d8141050a1b6c077c98504f22cba028cbf30b92029c0c3801917e6172427385df00a22b4c4f48b1d0a4a05740ba83f905ca20c42588b2f16721b2c1418b3d01de29820bac051163a05743048b110b3600645f985c9014e05fc4f48ad30bbe03c413184570aea11e405c8f91165e0a1c141827914fa298466e83c3145e0f7446088c911be24ac7ba829e82bb01445f985c9014e05fc27785b70c3101462ef80a70c1e014430a40a780320b9c03c857507f1014600c8bf30b92306c7c88c0504c605fc078803b00a2209c3e887d51fea1f3c14785f9051a28945398b1f0c8e3ae2028c4e700a2257c583405198363e4460284e709de006401d8155014e191c28580f100a2137c33b8f0882ab3ea40878a9e80a3191c00c803b09de098c27389691636044437a805114e5006600c863f046205d40ae818700320d8c175817f01e2177c0aa82ab0522139c2e686070c02327c3f2885b1672337422b8dd90ee21bd451789b1136a191c5aa895906c90d8e5e48b7715c90bae0ae83b705f600ce38c8723165d00660ba823102ba061c00c82db006618541fe849f05f60bac0088b3885d705740ba8231030e00cc30a86091622057400c817505b6139c0aa823102fe061c2ef8033012a18541fe849f05f61bcc23c857508ae1fac07882ab0522166c56989e915ca046c66e8f910ee2137c53e8a2f0dba0f0c4b689651196239c5aa891d07ba108c2d8853d0d821afc01587d882bb05540ba801900f20bac31b409580fe2f4c0c3403389ce00640ba82db012a00cc613815d09620edc59c415d8aea127c0ae8b38806702542dd8231003205d416d803306c6162c2ba849f00f2061c17d86190e462cb22c5c23107f90d8e11881750fa218644338186806700cc0aa423182aa0abc00c836282ab00640ba82db0462176c24f8fa6806700643e98175055e0aac019815500e605fc1b1c14507ee31cc05b4155812a05d400c8b39130a05041db82bd0c6d025600c84e7012a1f446138bed15c102560ba801902aa12c404a857482ab05d42ed814500320b6c24f83f905d605fc7cf8bfb0b76139c019877102aa18620bac83502e90a1643584b082ab01fc0bb8bd10962176c0a28bfb02fe046c6188a7d145e3dac2dc409589ce2fb4572815902aa1c1200cc6d10c360aac15780950b92184c31f84e7077e03c400c86db0d96216c6188b3d145e3c84572858b165d0066368861b05560abc04a85c90c2618fc273867700321f6c410881d14fa216c6188b39145e16e414289228033375427386d10c360aac15780950b92184c31f87eb10da0064693885a803303c42468827003240342f0859b0bf60d8c491486d8da2186c15785c90c2618fc273878b17da1a343e88ae100fe3f8c435cf9f0bb518fe8238b1c8c27052431f85cc812b172404a86130305186e30d82f110cf01e42b7c5750add1fde3708b388da31fdc03f86d10c360bc2368c7f717a22f24273861706d214945e9807f02ee177c15586d1028205144c285db10c7347c59746d18556166c273817f023630c453e8a2f0b72248c36882c710bf306c7c847f78bbe) (ReplayFast.packedGroup 6 0x2c440f38a2f03d6117a0f3c437047e19640d281d3013618ea0c5cdd703360a6c0008ab3059e0b341688293052e0a4402383cb0dc2062c7c881e7005e0ec43cb41e79f22000455986f303ce1f7c53e83c107ae231c5a788b7134a0cb440280870c6a1f741ed8b1108822f843e18a2f034a10e40e941e78f16188c3f48ad303ba1d1c3a688b50e26244c39688bb0fbe29f41e083d71182231c5d688b7184a1f7458882151086022401187550e9e079c1cd418b859a0b440c589ab11960ff20c5c46d07920f2c3c58dd70336188c14d87e915a60b4c16782cd05a21bcc1498297008e0ffc46688df188e0b1c3ef8a7d18c6108421188c701c6077c0c588050e6a1cec18585330a7e151c459802d1112041c0cb418b975a000455986e1005e1d6c1d887b90ed6205c338818b0c6a18ca163c8cd188e237c23683c90f16188c3f48ad30fbe10842118a7d0606077c63188c7116e0b1c3a6832d0a8a2012163cbad0e26244c39888bb102e251416385bf0cfd0ffe16682d111820ff6631845e8797375c16682d10fbe1f741e543fb8c8a23120cdc7dd03350fe61e083e083370b44166819b1bae1f7c1e5cb110c8a29f41e088c483370b4c16782cd05a20a6c14982970522011c3ee8b1107961bec2c08ae50b360fe43ef8a7d1bae0f0465d872f00022acc56983e103d600bc5178dbb089203d47c883150336121207ac3c10fd20374631864f0c7a03d446043f98b0a132c3eb8b3d08be0f040f58a2f0cc60f840178dbb1cf10f863a58c5b07ad0f2e588800115661fa43798b390dc238ac2448cbb0b0e1f041d8802f079613bc2c086fd2066375c2cd897114fa0f041eb88c1118e2e1c45b88610e8e1ce419443cb8dc2161c3e085690dda2c445698ae520660f5453e8fe907820f5c40386851192177c30086b9192224ac508870b0c6a198c08183ff145d03d629180f484fb09f401743b9986e3c421d2c283005d0e3e60f82c286d3149c296866886cf031c1b3436581c20702159c14907fa003c03d8574818315dc396874f1206139406185050042030460e82b286bb0f24236842086a335ac017433388da1b8c5d0881686131fa423a87550f023dc2177c3b1005d0bb621b802e85d726cc4d287e908da204c3fe86710c6a1ada174c0ad045e07ec14e426d8ee21bdc14d87ed0e960e24333879b08e611d44bf898b119a22b44cb826c85cf209c73542e58b1a0fbc28841798db605e2159c4b50f261322157c675101d0aae1ae855e84cb17d41324035806a048a14fc3d102ca2842147ccf1142107861e1852106060cbc21081e110710a160088a9684ef11cc71b4275879211b42118e190dc909065e98245031108c61e68afa842b0f341e54179847e12ca0bac6e1095a05d42554177848a2f4c38384ad096612042ba80d710a62bdc35e4175846615a20a5c6e10de1050629f85390a0d04867f78fa104263d2438940f58d862e1a067c40d0d9d00de33a80371f161a642ae8782819b1bdc6ac40a985361f8a047c76d1db501ae6c18bc2805f29843e88a5c80234094527814102ea052c2bf802f1f6629f41578291142204146e58b3d00222ce404787c3015201ac2f885e515ca2c740668f91019e1124530874b18ba2cbc1318928819f114c59782831251033623c8863093101ae08289e915a607240668a2f08922984067874b0ee204140c2812708de11c462e899f134a269c1388269175a249c4ad8e2301ea193c03587130e9e1e1c480838f102a131c37a879a80d71afc03540f59d7a03d410a8e48819b1dc408280090ca221541a8841912ca1f1c2cd8b2f04c61b6458e86f512522b92054c4a90fe6115c23c8f91078606141188a60811f2ce459e8a7d00b3013c7bf40119b962cf45088a7d020a016437085ef0c8a004422b848107ee11e47c8881b1a4e330453f8263163a26c427d83970ac500466e58b3d00b21b843228a110bde29f408285a5055e349c20c8b1d04c612640088b2f1aee24a402683970c42176202ccdcb167a284453e81050b4a0abc02c85ef0c8a023c25882010b96349c4008a7f083228bc0908b1d135626944a682630932223c49383091c6a15b417787b0811f191422b83f70aea0ee41cb8d27198229fc4348b1c80b31f0c258857502f22cba017c57f149e0fec597802f15ca1c7c0bb402f949e052c2bf814102ea40cc7398b1114fa1c2c1fd85751422090422b84791f220164597808f14c202e4054802e811f0a0c3ca8274805f2ce453e83c313d22b4c01783dd105e2304464844d11be28bc14f808f098a016c42040a9949e05d40a5857f206629f47398b1102820fec508824100b22ce437a85f108ae11e47c88b2f0ee20f0c2ba80b900120f944f48ad304c60bc406680cb01a209d4530827104d200bc41786cb089a28bc14f88e311c2249c4d888170ce21ae405486350f8e3fe2054c96712761b642cd859d0b3e20ec3398943015219fa017c04f005d09d6225876080b315d402c8b2e848329f423c8f910aea115c59e8241165e1c640bc82f304c6206a120cb3d167206146ec8a6113622cbc5b2885505061ffc51787431705016602c87190eae29643e0423188f23e4422b84a10dc22ce470589b91362239c5b284210ffe0bf43a186a5165d05e63708178830b308409341798e32164c0a8c7bf0f821cf418d414b8afe05e457281750282)))) (q (q (q (ReplayFast.packedGroup 6 0x31f216bc59905ce0004575882702821fe42ff86ff014e2cfc12489df162e28a418c823f1f22036c54882d70672105452442d7820a17c45b888c9118e324442582d7076e0e440a8c6af02a10b5e56389df0be22924695806505be0b5c34840db820a102406d42e7820a0004575882702821fe42ff80a70be22cfc3e889df162e057c577892d003e1d0c4658a91061a0edc2268a488283029c2f88b3f00021bcc38a8723070a29244ef8ac700ca05042cc82d7820a1054695802518ee23244638c911256212c0b4810d05be142c0ec82990e521d640ee854e8283029c39187151492019456386f30be22cfc3c5800115d6209c3ea82ef05d205e47fd85971452041420a8f910ca21a546bf8db119ce2dd42ce890b118208040a0873b11be12c439a84570841091e2698247069d029e59f800115d637ac173860b1fea0b5c2ef84cf0ff6209c1248599064e0e3c79680a70f420ce420a8fd8814f0c64053438f820a19141248eb502c60ce47ec432780022bac173860b1fea0b5c2678b3f0492349c503417980022bac177844902f10c3635787c085d3000457588270faa0bbc2ca830d1ff50b5e00084eb15d509263e882490e460004575882715020c9c7fa8d2d0c2a093e16b8b3e8493093c2d4824905d21f3c1c78f91166203b4036c64508da0f946938801162e267c30387d518aa01b21c7c7cf07960ba412483170fa63fd41c783fb8b620aa41dd84d2871f0f9421a8ffb078234ac5988c5507f50c6e51483191e590ba61e5861504920f9412287f9070a0ba441884b30fa60e3c2c98d5b03821af418c843b0c5a2d44336831b1ad90e3e30a87f905d220c422b80ed048a12cc1c2824907ca0a7409487d51ff6292462a8bef0736233c0848b4d145226bc2244249871e196c30a824f07962a043fc82e9106216e41c786150cb6093c1e5824515021fe417488310b6e164c0e086bd0c5a092434545b98aea2a422dbc0ad03f20a72174c2450ad21ed417481c0871f0f2c07687cf051a209c1c745b1895a192c15445a9904e0f2a1c7cb1704930924548424f849e0f2a17cc38f05f1133e30182e6863f002c18f834284b7133c12d8342865f0f0c00488df170e1ce4197415182a212c22d0c3390021001600288dc89d7160c173402f89d600ba141c283005d0b36166802e8337066c0174111822200ba1d0c3a1005d165e411802e8b2b1e5c017458b903e00ba170c2e1005d0c5e18b802e835f06bc017439d873a00ba286c6b1005d117622e802e892b1434017435986b200ba190c495005d08a6114802e840f0c8410345799b1600ba0edc1db005d15ce35d802e8adf26f40174007800e00ba13dc27b005d06ce0d9802e8acb342c0174313862600ba200c321080107b619081ec8ac70c84772455f8b8600ba2acc5a9005d15564f2802e8aa327fc017454b8b4200ba2a3c9cd005d15166be802e8a8315e4017453f8642343229ccd6f005d14ce446802e8a4f2f6c017409b813600ba04cc099005d0cde19b802e86630cc4017439f873e00ba052c32101490c5618a802e8a4b0c843b3433d867a00ba290c3210ed1027604e802e86230c4401743a9875200ba051c32101450c76190831c8a2f2dbc0174347868e00ba1a1c343005d0d161a2802e813f027c01745158ec600ba1a0c341005d0d261a4802e88a70c8422945118ea600ba140c281005d0a2e145802e875b0eb4017427f84fe00ba1d7c3af005d1126224802e887f10fc0174445888a00ba285c05f1cd9141e1da84d289fb115c40184d289f7180435b44eb889240ba273c9a519e5132607e8409073512d626984a8893303ec6c444858c2a070435b854d0b2d11c611b810f0c0e050c0c1445f965a1f4459c444d882a34a2187c30f005d075e0f481d6867f0cfc01741579582055c056863a84630f04118826707ad03a60c380e9031110de122841f883e00ba118c3c107ae2d5c137823087ff163438b87c082432d94090423184623bda1fec7cd0b810fe62ba84aa87df16341f786ec87631d6c01743658b1a0d92141c71f05063f82113c721112a089a169cae505662c72168c47d107d0b3e3a282390ae50b361d88437095d079e2c68bd30dda054e07a862d0381011e0238599059e079c0239007008e1f441ff82cf03ce056402382d3059a0b4414d829707ca0b1466788c91922243c4958ac716160ff42f78b1702da05a47478dc302a604ac56c878107f22b821ffc2cf03ce011c16682d10fa2112c1ff8cce889705641f943ff919232444608bad058a0f9414d8047059e1f4400481e702b20b4c16886f305222c2c1fe8b1702a617fc57083db0be21dac2a8816887fb04cc2f2816887f3040c26286970a010b3e3e98046858f000455641e7808e1f4c163829b008e1bcc14883f903ce1f448018b0b07aa0f6c30884dd0ed60b3c58b41e78de61b6c0f343f980022bac02342c7808e0b1c1e5c00115d50eae4d68816859f166c33b85e11bc90b1e148829b008e1bcc41381e78d1e3f92023c047165d066e22b846d095610dc7c8418b8b3604cc65c85e511a903d62c686ea808f0b34168829b05260a44023819b1bae062c59c86fb0b0203d43ef83f914f903d659c802f03ce3e443ef8ad314fa318c3ee8b4f162226942cd8f4901e9079e3fd80011566079c34682c7075628ba163c7df14fa0f043d741e78fba) (ReplayFast.packedGroup 6 0x7560ea8282877b1fbc1e4893a874711041b783de873b15d424f83938b261f020bfc0cb02fd0e4661789cf0b8d09867f8826084131d2c1044003898e000c36143758b1e146a1b0c8cd0cb90d4e2fe8681038105d637085a70e1205d21a5c5911a350cfe3e98e7286171f842d142cf84d60f820b5c16b0e8102060538b2e802f16341f786e1089e17f400b85190d7a02043e28d24856f1a1405b40738842108c185819100e505be0b78c62855f029c370857e85471a0427d428d88821ee2140c6810d6509de07f80fd14e1093e3418b9682ab029c14f841502a9088618083030f0d038607086010bd1015e02b8840840b18043428c7082e30914259416f9182237c1ae4161814e371a0aac5a119e100f65a6803c828304142f2859b06ea33d208bc3a3095103b61ce8281067d035e053857e81a315a441840c991c626942108423100a0bfc0c8818d028103063d5838e80e7148c459400f81da003c30386150fa2093a007c00f079500be460899f0191003e01780ed001e375c035c06d0db6305c20287710fca1c6c3fa8a490de609143ea8ffb00d62a440bb8707162e166c332831708923e4414183c3171604243288c59133e26ac6608b61175a232c7118d010b7a0b2436e400f8b3203b4017806d0b4a0f4400487d10f9e2cc41468b1700e60a0c0848cf3133e26ac5d688cb018219c46a5800f00fe01d452481250ac2110c548400f9a960a0c3e78b31001200bc07680d7045e003c08483d115220f040f583dd18aa098c06840d785060f442d2835b0312061c5488d3b028e07ac62a80d18bb63f8a039c06d0fa21f3c59886450012169405382370a6e03440788dc1133e26ac4d289a716c22eb4465892712b60304039835b030e2a440a380d70ee2376437384571f2210e425485db0ac2292206bc405089e2f92039c6790ce22b1c4ef807f02e22924039869309721dc424e82af059d034623882370a6e25743e78b3107a2060c0c48361025205240a3804b1492315454880d1040a13a2068c405089e0adc1ea40c19c46203c202844f08d101ce0c3818300fe03c466a87c708a217643b8849d0c8501b60538da2805f029c6d183cb00da375c01780ed014e091436d87d50fa21fe4570841109aa01cc2338689090602bc7f48b170b36178c060868b0a6218b43c286bd07c6034406b8155030d030635b81c10c6a03447a88cc080e73fec00486db0ff21bcc56389df048a029c5488c5503d60a0c03980c10ce21adc0e084850c6a15b406b8353089212ca060c6e510263e4422b8d1c80e726e44d888cb064d01b66eb802f01da000405383970ee21f445568bcf0db61fe4214806d00022ab405386db0ff210a400c8bcf15c22c5c2cd85e309be3794338848500f203a42ad406d8ba619c43428e230bb626c42598b650ffe20043a58651070901ae2038f9503d63abc22b82831a3a3e42017c3cb01da375c32280a702b201b43ea87d11ff61fc45968ae113be2b1c00485770bda045c035802f0ffa3cbc4cf89ab134a269c4d486710cf219dc46688cb121a249c4ad8951162e047c60e85d71a96174c094814909ba2a440398a4902de3154110880d054501ce0a48a910782051c56389df0bb620ac029817100e614042f4895d098a0d2c125853b10761dac0b08710805f1f4457085ed014e2cb43ea8ffb00122b1c4ef86450e961d243a2839100322a44400899f13522eb44a880c10aba1e3c3c684e1102215f422b802f050503063a2899f01822eb413b4391814e2cb43a28ae10bda002456389df0c8a0564524816f100208843ba80c18e92267c4d289a9175a24344a885e70aba1e3c06042218aee19141108ed30ff908862f685770c8a00043a487450faa168c0048bc30cf219dc33a8ff30e5a1e7c48188931302260c4c484e516ca24344a88ce119e6088460e42cf8f321dcc3a482ce822f080411b8c1d0506136c4a6406d8fa21fe437980ed1bae191405387fb0b4a2cb457085ed0aee1f547fd800900d6104426a8353062e3e441de806d09062a42035cb2d15c215dc1cb81170ee201ac58b438f8d7a2bdc0e0438588920a0a118c99f135623344658230869f13441c9427b84f60a0a067c605019d0ce61e183e0864f2d9406442b587121d2c15a4121969a048211fc23f05050ad637d866e850723b451742478dc2091c0ba420b87520a0a067c40d00fe033c15a8588819303240208e8b1e92082c389431b848a150207ac6e101e90c6617e8340861b0ea42cb42e98d3a1502173c4790599034e069823c85bf1af435c86810c3d0b5e2fe8806849310ac41441c58b0e07120ecc26b118905e60cb88830e39054608286510b6a2e3411e41418e520772053c0a704923f92053cb3f0282029c2f9800115d6209c3e887d50fa63fec7fa864502a23ad420a8f2d0f420c645144151967e050405385f300022bac41382490fa61f447fa8a490faa191419c8ffb020a1e840b1831a828303b43e881510faa3fec0bc82e900022bac177882702821fe42ff80a70be22cfc58b8a290b362bbc34a8743061a0b7a0a8c00115d6209c0a087f90bfe1bfc05385f109de0b5c3e889df162e166408282e714520c6411f8f9101b62a440ec8a49076e054416041d98786019437c841504d6323467383d51192231c1488c9110960b640b4838706f207643ac42d78fa20b5a16fc2490672)) (q (ReplayFast.packedGroup 6 0xfcc20480db047a0e0c0b18b1711822d3c095812f0c7a193c2ff88df0eca0baa1b8c001155a08fc1ac436d8e7a124a19bc1a5090a074c2698337085d007e082801e869f08a40d2848504fd007e00f8ebc867b003c505430b8abe1c240e340cb848a15d423c80cb039a075422486a91ae50a1e35c80050f7909fe31d819d016d09962af822b0476152c1fc420784ca2c5a0e3c4ab095a0e7c3e141c1958207320dec411033a10b204cc2450dc20702018c0990aae1534018834883630a2c28a858a8353027408a81d4819f0d3c067417b80f2134a060c2ad1db900a612286e1000a006431c814919161a2414e80c1193e0dbc2b4859300520e743de852b07660e2a060c2450dc2001405386890ad20344014839d1ada102c21e8c8b018105961ce84b080a3014406840a5800a1ee435587ba812f06d405284d30b260e02002c0a7165e029c0b08b3d000a1d0c31a83b1060e195c2248b1102ca025c2d14165821218740a0cb571a520a1207cc161014e2cf437080050e8618d43c5858d012e168c04083070e2e1f74316862f02a62c4438581bd16ea05047c88b1d0bfa0d4c38088070f86134c2b487bf06da10ca06bc0a70f1639540de4097814e4092002c097000a155c06b80a70e7a1e8c3d4816102ca0bcc1b887a7076615fc3768207083d035e04b87a70f521cf43d180f9000a155c0b080a7051e035c0b88831197611240bd838100f20cf417d8521051202920bdc0a702c2134c0da83b1165d025e07c8005014e025c06b81b103520e5c05380f9012e0a3c0b08557038e1d0c31a8b3d19762b942d1865708922c440848be1134a249c2d78b1d0c0234da06bca9716822aca04bc1610aae071c04b80d7040e10da0b2c2870a4209fa04bc1c7035203e4002855702c2029c04b86e1076e05943e186ad0f7e1c640bd852106de14320b2c1b1076e1b840b084b1083e148438c828713e605941b7800b0585071e3a8808083631c942c686e1178d025e04b8a108353020400284250aae058405383b10ea206a4143857f0dc20edc41284b309621efc2c984d3036a112465d41a9800a06c4157842505e60ac43df80d70d421ab42c986a70b1a12c40d480b68367175c7f441b1800a0edc06b41658f7e0bec2c98082827f0b1400840f9800a0b14053801080531b8431c824502c215d42408593038218b434584430396354430482450dc215d424084790b2618ac0d881c10d160eb46538c8b13860e5c15c84be800b029c2bf80a7149e04fc00284070c490016122848d055e029c4f48ad302c22cf40ac87430c6a2a5c0b284570aea11e42c98f91036607042ef86090c022c4458e859b100a330c4cf89a511be249c2d68b2f00520ec418380670892042407c8005083506ce05381b282cb0abc31c824502c2029c2ab883101a21ecc0a28165036718b40bac307165d05960e081ff0c12071c3178d50827f058405381b3061605945278417081e2acc54b8175027e1112185c0a7142106ce053855702c206cc6a88a11014e059452780a7082e103c5598a97088e05d20d9c0a7053e0c2a0bdc72513e614840d9817b0a4d0c76053878b163a17940de42078fbe14820d4c1f90bae1f2a09fc7df040d005600a81a9027d0a361d3828c85a3158c29f83da816714c4059831d05a112761db849b846e12ca24cc4251935121604d81d2890719c4094849a88e3074c198842e88d326ac465843488b3137c2f58502811f26947a487711c4637640f48239011d0ee6150875880c715dc2f6864505363da43b884ff0e921d145e18dc51fe60ee403142558be201947508ca0811f1bdc12a808f0f3e0a642bd874e88a72f8c33f4451834215ba03ac075022a06220b3c47502cd08b62c284cd0a3503662c780d8830b11b40c240d58d6e035411680b6836b06d42294125836a0492141c1b50cd502960da80a4814306d405041b1836a06c20e6c1cd0505074e0e98282839f073c14141d183a20a0a116c22d05051136331828288931964141422b84560a0a04dc09b0505027604e8282822b045414141cb83960a0a11dc23b050508de11b8282887310e41414447888e0a0a087c10f0505027e04f8282834b069414141c7838e0a0a0cfc19f050506760ce8282837f06fc14141a383460a0a0d0c1a1050508c6203823083c3147c0f0426d881e09b2037c7e700dd059e700816684cb1fa413240c18f5a030206dc00101b511060848498811f1d140474045808a31821cec4a1073910fe3708848887712ec6c843338fca0cca0f3c6e103cd062e3f7818a803f179400f44358812065207fc64701fd0d965e98364819b1f9406643d3880611621e8c0e307a50dae084836a8153101c054414b876e052a1d6cbd30e0d0dfe1c5837e86b30bb41ac41038be2040a0edc3ad03b5007638b801c82ab0f440aa4307814e38aa055c2890155094e1aa8252812f025c21a425d84ba0c1a21ac50f156508c6004823086af0d5c6d74327969a0c9a0a7c653029d0fbe1f78800837b28440538a0e837706ec05e81b8804f2eb446f83c30012009c5b840ff81fe08440de4153855e2f4c2c6824502a5086e2dd84ef00fe0d8c7f085db045e086a214c3ed0685104621f828283bf077c6d5440d9df61ffa1f7c7ff0a8619521f0c00f165d05c61db86e102e105e6107817908450f7e2d18a9719e22d5a1e5cf470505) (ReplayFast.packedGroup 6 0x17b401b89a712b6237c46682370782050c59c868d0e9615dc24d84ad06ee176c22b866f0f3a11f40898f9107ea077c2114143963a08dc1e0800908220edc41e834d08ae20443b5840f0a760a4408a898507ea050c0ef82bd0846134c7c842a9870a082c16d83210d1900f659e85a308220cfc5888645152e2b4c4f481eb068600f47bf8801119e28444cf8237007e3e4421c82a886872a5c2d18b3d067e2c440f5864515a627a406e83851f2208ec3a180bf07621ff40d2868d133e0b6c508801f068618841ca856a87e7176c1c042a988220fcc34682a90a0e12b21f9c83d08ae134c10f829116f1013e19f8411074a0ea420b833705e600e4295804e85a30684297422f867e0e941d48427082d08761db8380835b104429881470bb60e0400981ad03da0b443198cf3086619c410e899e83ff14c420083da828f372411781470d0e06ac0ff438188220d3441983f2866f082c19f84110752105c1a684d884770e141d283a90692026c175422b834a0cdc11d822b09a60e021a1c40306850d461a8842780720d220e3c0ad038d0f167f483c4838f1b840e344258d1a33cc13240338066117a15bc1a7068105ce46b817283e31b841c581f10d6e164c15b441f887206940e941ed887207b20d8c1bf06b1003e0d8800e819f033c007401d803a003a00bc017001d0dee1bd800e838b0714007428b8516003a1d2c3a5001d082e105800e860f0c1c007441b8ab2003a05fc0bf001d105e22e800e87ff0ffc007427d84fa003a209c825001d0f4e1e9800e86ff0dfc00742e185c2003a1a6c34d001d1046209800e881f147400744038806003a205c491001d101622d800e87170e2c00743218642003a055c0ab001d076e0ed800e87f315cc0074007800e003a1f9c4a5001d0c4e189800e86a30d44007427984f2003a144c289001d0fc6362800e87d71c5c00743e389a2003a1f0c4d7001d0f6e363800e87630ec400743cd8996003a1e4c71f001d0f1e3e8800e878b1e141f1439588ae10b2187c05d0a050c361868b1c81db0e14269847d01d906fe1c2822b0476152c26980b7061e06fc1a242a78136134a02fc89d0e3a017c1ca82a686b7123c1ad41c1848a293c1c28551002209ec23d84d3022a038404d81c105790bae1c2822904fd090e1c282eb0a9502760ea81d1013a06840d281af130903b604d84850486109c076439f89a60b321cec6db0fed091e1238b3886130fc41f583cd06110e3e288842b092906560ca8384870302dc187842e86c7349c1b14371963a3a8c7c8436d9dba1e121a1c49306da37a4308433d81ea03e40a540ef81de0a7219cc22106b90c365d688cd0dca120c62340b58dc218e405a847903690b4e69382d2861701ec23342c1895e10b40ce8568837f06fc21741a7870a0ebc2a5839f033a069c16081cc84cb0e1413242db870a0ea424d42d5879211ac0064173825205ca163cc4105f105ce14883f4822b04540b942c1813a261215ac3490682026c04e83ed203501267c88b1d0b462a5c0248b108487121471081d4803f27a458e85a3152e007c58842078752029a06ac60101c2072c06a41c78b260e3a082c23f087212ba053c23f070a12ba036c2ef0965012600481050092036a035c07f17a63c6c04a406984861eda027cc93068500060008cfa80470dbc05b400f88aa003c0118b2f00da013c19e40239b962cc422a8a7700d2003e00781c7165e000415a8aac801f292459782c7038e003c6e58b3108aa29dc01180a70db6160c59687d30ff22c2c202865100d63ba4505830b1d6a0bb454e41c7965e008c22a8a77001e071c0008aad0032282c07e8ae11b962cc403686db0fa60b0458583971e422c5c42a85ff0ba626c471241c788aa29dc5248ae107c2282c20a8b2f0046372c598845514ee1f4c0408b0a801f2cbc0e38a910046115453b80a7001e0dc42348a0a838f0b1c0e38207165e0ad636d87f4840f071c5488ae1058e0ea4011845514ee372c5988b2f0db60c340cd8a9d001e282c2048435010213244608b0b0266081a0e3cb2f08aa31545488dcb166229dc01181eb05a902d631c80d1036a051460d40818ca23f0a011c4550102008c15a80b500022ab400c8b2f1416013c03640b5856a008c0408dcb1662071c0008aad003208fc59780b5014e01b436d8ae10582345c1b886f5133e3c9c5d68377196a376215aca490046115453b8b2f082a0cf2011c02308aa29dc6e58b3100d32cbc1f08a0b1efe0b52011c0230102115453b81c7165e00040538aad06e208fc00c86db1356282c3e982db11962c2c21c8e471539008e59782c70702071c22a8a771a5629246e58b3101022b1c4ef80a7165a345c1b882cf0712082419c8beb1356269c1e283c7153a008c456895b0dde20dc15a829110ae0b643e9844b017601a21c0c1c708aa29dc69582c7165e08fc04081c708aa29dc6e58b31014e1b6c5968339153a10e461640819666115453b83e11416071c548840907822c2c6d88b4f134a02041b8cdcb1662345c3ff4369882210b20e3cb2f0fa6071c5974031813607540e681a5034219a42a2803106220da20e3c0a7165a372c59881c71616115453b83e100b2282a175c19d08e1071e59781c70db60b1a0e3cb2f06e20b1c54e87d3070a071c5858385047e157c5488dcb1662115453b83c3158e277c22b83e11416))) (q (q (ReplayFast.packedGroup 6 0x91c11e82ed087223044648b4f0ca22334648892b134a007c5f080170e8e1d3457280d70e5a040c34a8e690eaa1df200ac5a3167a15fc54b833f16222b4c4f4802b082200540558075010e3e4401f804f17162dcc06a404f88da0b141e087e9009e1d2c0938c850596267c4d5862903c6233446f8bad11960d74033891708820f74138883901c6085467b88991142094a043cae50f16104454b85a307820cfc58887e90afe27a401580ad048a033c3a587ff1356269446588b9124e035421c80d3022e18d42268cbb0e5e03040708b1d0b36178c2d7840d023e042c21d824b04d2095c1958329010e0ddc0e6834d05a10306087811502ba030206acae5152e0f0419f8b110056042479083dd163a098c10284110bb60bec20280790c19034e015857f048a104421c811701a6043c08a815d055a0db429d40d3848a10e408b80e10285033e17680bf045d01d60558b3d002a104454b85a307820cfc588857f13d200ac0698f9108da00fc1058075019e1d2c0938109163a3174165899f134a166c1de827104d2063c46f843b0e720d72069c411167a00ac19f80ad048a01d45e980cf00fe090404a806b01d207ec0ae812502ae3f8411684a71aa21ada056ca970b460f0419f8b1114220a3c62c80ad0e9602c63ff8b73047902b605f823a81572cf400a8411152e168c1e0857f01562b9405880ad1f2211b401f80d30e96321470c82ca81a715fc7c88ae50a520cfc5888a9700560e941d48337009e10143a181091e420ac46428381163a038433880ea807f2a5c2d1833f16222844147823d007e2302058c5a3152e0cfc588802b089218b408481eb1e420a3c58e86011a96175c3818380815b2b9429885290f1610442d1833f16222cf454b802b015a1d2c29287ff1356232c11e8a11048a02c40848f21163a180434081471a960fca058c33f0872107c0d2803903fd02b620885a3152e0cfc588802b074a0ea4176822f045607ac14782fb048a045c03c80b081572cf454b85a3078215fc19f8b1113d200ac055820b14220a3c62c8449015a3e4472380db061a2302055c5310a5200543c585a3067e2c4459e857f152e00ac3a585250ffe02ac4d588cb047a2844122807517a601fc1418240815b2a5c2d183c1067e2c4410582ed051e3164115823a802b10442d1857f00562ce41ce83b70826071406981df0356053400a828f096612c404b834d01aa11247f483a3091602b4341819f01461adc0e7811502fa307a0d5c41100560e7459c83b7038a32ec1838248802b168c015857f1672034c0ef8411073a0cfc5888a97029a3e4423680150c6a1124002862d0212025c24c839b14221a9c09485d7003d05c6127848a802b15fc0a68f910a62168c0158b3901a6077c208839d076e071420982c508c205c404b8831043a122c087801482e32a5c2368ae5067e2c4456989e90056284406b82df047a0e341c1856d1182232458e8129119a237c48786810bba0d7403384dd05fe0a94262805b0a01053619f8b11152e168c0158b3901a6077c2088171142208f4464892b01ae1c2c1ce8461035618d4002862d003e16d424c84c10b261a9c1ed80b70bae05340ae41ab9672118401584110b46034c0ef817108260e7419f82df0b2606aa0b8c097087205c20d5c3b709a602dc08286830355034e59c83b700560e742088a97067e2c442c683ff067a00141838a11087e0a0433880d316390a0e074812484eb0ec41a840178806005a0d5c6331b9206ac0da86c883bf0ea41d28411067e1b840e283b107f20e3c190846100721364176831e812f1b841db81c502e220c41a6809683b3114420d41bb898a0c3a0d6c38b0dc20bbc1d884af1a721ee200bc40b0016005a0bac3af09a6090a0adc6e10b1a0bbc1d887c0809f08fc208804f07520e941c282db0aa21e9420282b1079e122c1028fe881ab118424581fd01a9045e23d8116828710e40e8819d1582176c15e84b480eb08fc2088bd300fe03a403a858904f20a52089c5fd092d00f621c8449045500ae6e5857f206600ac5278a970b46101c1e0833f16222cf4322811303b22a5c59e802b149e101c19f8b1103d60f043228ad313d203741c28f91007a2b940a18b3902b605d458e415b8aee1bec2f680090c8a166c33b855302b624ec5da8f2f108e229c49384c50e8a13d408f8e7b087505d60ba827d051604544c281a1196105d611b833f035a0e1404e8175017e19a404f834706920c440d341ad84f604520bac385034a0da415381cc82870cfc1c583b105de0cec1a8403d95a6293c54b840713d20cfc588864501ba3e440f5803d09f1044e54b85a3167a00ac5278407067e015e5888f7f142100f613d840a805740cc54b85a307820024208833f16222cf43228ad313d200f4678828f00ae0a0c6798109133e26ac4d289a91c96237c5d688cb111e249c4a88b1d07ba033c1318ae50bda047c2ae81c91f2e130401584c307b6044c1348339107620dc3c38f91110a06b40cc817503762ce43aa891682270fe405f868d04ea0c5c7c84057967a0f04004848d067e2c443228ad313d20aa46938801163a267c4d289a9019e237c5d6892712a22b942f6811f006e157408984391f2211b40bc8067084620e422084c504e2022402b4113967a0cfc5888645055220044cf8bad091a00244f489a912a2349c58e80cf15ca) (ReplayFast.packedGroup 6 0x12c08a82b904fa15e464583c48097091406581d50d520622023c01504ca0e141228011058a13c425481a90a961aa43444027802a00440018ae51422019419f8b110be2168c162829f0e1612340078b3d07ca009c22b84790aea3e4405c83c31c8e339c46088c911be32444958421084609540b4810d01c60104328869502be040c32483051c85010625b8224804f0054008800315ca284419f8b110be2168c162829f167a1e8459e833f1622000c5728a110be2168c00a8011058a0a7c385800f00122b4c4f483e5070a08fc00b8f910786391c46088c9118e2d3c46f8bad192224ac42589a504aa043475a81ad041e1ffc3278b390e8a1bec396805e802f08fc1c280170a7202fc65d844d013e074c12180270139003e2bf8b3d0b46003c00a82e91f220f0c0018ae5067e2c442f68645001227a4400899f134a237c5d68927041e387408f804108ae15d440881ef084202e439b817902121d72020c00f002a2cf4018c33f1622349c404400f8b4615fc00a8b3d009e3e4423c82ed0a7200440018ae5058a0a7c19f8b110bda1e8400b80bf197606fc17684790a6631d40de827f0342152c018800f0245000e2bf8003167a010400a830b17a609140c3814501d20f4c2018467015e011c1f883e3097a0ae423181c704c1011e5e9804b06ea02da020c5a30afe13bc004833f16220b4c00a4003967a011c2d1801500220b1414f8a1109de0cfc588800304d631dc464892b0082057c58e8581089e17f423285d905760ae44c2804d07c601c428940418b46284419f8b11002a0044162829f04d631dc464892b11821c2c10480470b4615fc11f892f067e1c2c50884ef00122c44569801516720e742c6801d1f22010458e831d1d7a043431a86b90ce23c6462984e3026204b44818883032e166c29e832f0e5901062c6837f06a60b941e68cba803b11e421c82c08007011c2d1801500220b1414f857f1422100c0ad8b390006100c004801500220cfc5888ad313d204843d089b10bca044c58e4003808e100c2bf815b1672005400e8f910b46005400882c5053e0cfc3858b71169e2694464892b11822eb41e180471422100c277800916222b4c3ff87450e92044c02087130a462c74480859b17c6000c5c34047808e168a027ca11002a004419f8fcf162100761c2801704f631d405f81a1003a2612023ca11007f0054008833f10322c4201dc24507161b841d882ef02ca18e2016c3bb08cd00ae00c81490c0201d4057829c804f0d2401d81a1024500761f1828b07b5005e23c8439079500566e59033167a0cfc5888a9715a627a42d183c1002a293c2038069002e3e44236801d059e00bc62c80dd119a237c013863d010d0076527801d152e11b420383c1067e2c442bf8ad313d200ac59c838b007e194408485c707222dd446088c7169e0a5c149804711be212c1ae84230e6a063c0c8804f02b601cc6d68ae50986024402e826f0059013e13580c90e9a0c8c02a8220807f2ce4183838b0afe00ac01f804f089a02ac65d404f8afe00ac1ce8b3907160c1c1468a4f152e1fa403a8fe9079e1dac2158cbb0b0e071421f82ef0ce20eac4d7403f80560e7459c858d01ea0dfc2268cba803b2a5c236840707821fa419f8b1115a628443858e4707060e3446088c9025e04ac46688df1922243c4958c95185e108c14880470b0217c4650810d003a139456c89031cd23a5200ec5f103760d9c387401780d2168c54b8a4f080e0f042bf833f162200ac00b82cf18b20bb405f823f003a007c2268cbb062a06bc08a81a703b20d0200fc2ed013a05d408a831104fa0d0200ec02b0afe168c54b8a4f080e0cfc58883c1002e316411f8069059e02fc1768a1106b2007431a844d0d521a8c00f8cbb062a2e9c218401d86b20bb40ba84a909a6026c2a38484802f01a452785a3067e2c442bf8a9700562ce41ce838b060e0a343e18017003a2b9401f89af119224ac0568cbb0b0e07142b4804f0ca204242d78b1d0c02201a056c38b015710ac0b5848880eb1f0c30081f0807f0bbc1c9839e803b0e2c183828d005616341ff834b06ca0dfc2b484d303ee32ec00e825d0865005e59c85a3152e293c20383c10afe0cfc588802b1422091c01f84390c82167400f8695002e035a034c5a3152e293c20383c1067e2c4456989e90c4601a47c8846d00ea0b3c0178c5901ba233446f8027010f193c6238b4f0ef6364a03aca971f2211b45278407067e2c442bf802b16720e741c5807503ce2b9404386510212171c1c8839b11920a44094892b0b5e0f5458e86010d0206ca043c02b0afe091454b8f9108da188c203833f16221fa422482a3163a166c04389af04d623040b78bf7119a1a7c1808303188e219409b8135110d021e224838b05de0ec41c284af051a05c203aca9708da293c203857f067e2c44569802b14221c2c723838d070623044648b1d025204bc09588cd1922243c00b86810bba30bc57280d709ba04740238ca103761414063870e80d3168c54b8a4f080e0f042bf833f162200ac03482cf18b20bb411f8449069d01a631185a3152e293c203833f162215fc0158b39073a0e2c01f81e715ca013c32881090b8e23245a7892b134a16bc5f08b1d0e861804340828d00d2081405b404f88720fea01fcb390b4615fc0158a97149e101c1e0833f16222b4c4f48a110e16)) (q (ReplayFast.packedGroup 6 0xec41798039085100be007845f076e0e9422f803304e900ae3a58ed4803f000c1db800f070a0ec41fc83a506920f841a0809b07da020c17a400f9b960f1c59e90330006007c0158bd3001e1f942d1833f16221944084802f0ee220044cf89ab134a2d845d688cb124e388c01d8035077e2c742cd85b3198213042de8047149e1bdc36b86dd0f920b241ee40478792336201ac2450b760eb47c0803480770424328814102c607ac7c8831b152d00be001801f16720e7401d802f077d00ee00f8bd3001e03d42c683eb1a6202643168d50805740cc015402f87d616342fe88070ad21f0407c8281060d00ae001833f003e003c277848d0fca011c01589e915a628442d18b1104ee20044cf89ab16c22eb44658dd91c46008421a81e90dee10540178c5904261f2447582ab08ed00ae19f801f001e284459c85a3073a2c4413b803b0b1a05540a088c9169e24ac4d2815f17c22c743a185fd100e00aa023c33f001e1944588402b8ad20ffa010ca1100220f7a00fc3c7167a384459e9033001e007c2d180090056293c01082b3152d00860018ad313d216ec0ac80208057003c00f833f1622168c08482c50792086c142826307820f745a784e680430a6c1188cf2803f2cf4819833f003e168c14f8056803f04fc001800f0c9a13bc147833f0b463f044f48ad314222a5c58882111de20f7c1e085ef02a235fc676859f0b3a23245a781b7119e008442789a5025e03fc0a781b9098e02ec47f890111020b540cc400f878e003a00dc9d50035003e819802b001e2cf42d1800317a608fc00f80491dd22ce41ce80f502a616341f5809919ae0ddc2b4880703f60efc28c8053008e000c1358a971f020a6c09c89ae8093000c5e9823f149e0a140088035079201fc19e80950b7603a459c8ac100d605740c281f905ee3e441f68439085d007e11f820b070a00ec5278b39003a099400f85750946026c03d80d8803f12a450f854a803b000c1c2823f152e3e0400e8f951f22115c00f844d089232ec05f855504320c5420d8115056d007e1c2801f045602fa023c1770396060a007d033001d009e1368002803b3abc0014015951e000a007c00300562cf45088015004e003c00a85a31422009c1358415001208fc19f82af0b1a2c443858c771182232446388cd1256212c024801d1f220f0c0268635000a3af402383fe809b000c49789e90d7a1ae42ef85fd0ce2043458e8f1918a6166c0968b870a7a1c3436686d51b7d0126001858d055e168c5088a9717de02a422b81330962011e58e82d70ad1009e2d18285004e2ce43a5833f01622c42013c5a3050a10240088a4f047e0cfc157858d029603e418386b90d02009c02440158b46284456989e909de0cfc01d8b110e162ce400a8043002e3e44017c003082a2dc45a789a5119224ac1e186f700123ad401783270c7a193c46f8bad114a088c7118f4904721c4c396890112823944229401788f2005a021c5a314222a5c001829b07821bdc20a8385047e3e543c484571f2212a41bb854b02ea353c0ce844d0892098c2178cbb06620b8200ac00300762ce452782850022102400a87711f221b9c01fc9ad16e100ee1f5815a805740cc0158237167a168c7d9803b06b613e201dcfb315a627a454b802d007500d6527807f07922c745e48034807708dc7d98a4f00fe0f242778d2706c62c7401ac0e902ba086a016c0030c8a0a6c0ac8d2704622002015d0331f662cf450885a300562064008402b8b4628441478f7e804f07b40138279051214b2013c003034a07b429883c90872009c059852d0bb601dc17a82c30ac63f7a013c1a50a620f2421c804304fe0ed403e85630861006e0d28439083e00d40e8401584f6000c1d283a9079208a417582c300f9003e7748b3880070f1c8198dcb0afe009c59e85a3001e0054008826b00062b9419f8b110076006c0848651016a2ce43a58f791e420dc200dc5a3167a000c007802700760054008826b15ca002419f8b1113d2006c22b84790aea3e4405c83c300562ce43a586fb07121ffc75f8e1518ba2fac4cf85710eea042c46f8bad0446024a015c0150aea09141c582af0776164c3e08005060e00ac21f8fe90c6213b41ea811507ee05fc0e7401b804e168c59e8003001e00ec1228015002209ac5728009067e2c4456989e909e2006c0238b1d005a2ce41c486fb0e96178c3ff8beb1d7e3b6c4cf85710af61dd43b7892f175a024c6b3881303ca314a016c02d106100ee2468015002209ac57282c5067e2c4456989e907ca2844385829f0be201947048c771182232446388df192224ac42588b704aa05a40868129009600c401f82d908ae11e401d8f910e9a0f0c3bd404b98ee232449586510a9e057c10b81dd10ea04f201fc015002227a40188cea80770ca41968355017a1d62018c3791089009e2bf80150022168c59e800315ca003c19f8b110c8a17b4135800913d200fc5088801004e10644cf89a908ae11e42ba810901f6237c5d6895103de3e4405c855d078605e2013c0310029003e2bf800f00062b9459e85a300120cfc00a801116222b4c4f4802705d23e441e1803b0212194402584570aea02e4400899f1356237c5d688cb041e088c2118d010e22063c78b404b802a091419f8b1109e2011c7908b1c808f05243008fd08077005401d838504ca011c2ba847f0136) (q (ReplayFast.packedGroup 6 0x137c33f400580062a5c122800f15ca372c59e80050ee21bd400b8127030a1d2c4cf8f911db62eb421c83771c51005e0018dcb167a001454b8245070a007452783a9074a15440e084571f2237644dc89b111ce2d941ae80350ffd0016001833f048a003c1ce8b39002e006c5278033093a0edc418834d038a0b1c26c80790146001408a81cb02fa09e435b82f303fa008a002c003076e20c41638079038a00b4122802102ba00940e78005089202941bd8cbb0efe1a9c24581f9030500960fa81a3016e0c1c1b9882880430f6c1798005060e0dbc0e7819f0915006e0018a97001e121c11a89af06ee23044668bef08ae04147c086e31f21005e0018b39073a2a5c1e08245009a0ec41778385009e293c22b8f8117de233c5a688e107ae098c1a4834101360bf41cf824c801b394c00185a3142200340088415001e2b9456989e9000e006c00f833f16221c2c04085f1002e3e445b88163064e07245a7864f114a26044d8808e803f3ba4001401b800628440078ae5001a004403285a3082a121c1f28ad313d2001c59c801b01fa0cfc58880d706d621e412a8169003e09ac0a0804b119224ac086401f8006019420a80fd06d621e40b68201007205a412a89650ca2085c1ce83e500120b9c00f8f910c9204643bc82990669007e00185eb09be03f41ce8065082a00241d882ef05ce3e441e18b7119ce23044648203041a2d8448784590a0a15b429a87bd01e61dac139401b80062ce4508800f15ca004403285a3082a121c4f48007091a0cfc588870b01ae006c135802518ee23244638c911096095401882e280372ce4003839d07620bbc1c2804f002e11fc24085750b26026c1d083450e7e145a006ce53051e2a5c508800f15ca168c56989e9000e003452780210036007c01380428037000c00385a3001e2b9454b8a11001a293c010806507820a3c1ce801b04663b2c1ec854b1182066c4284021867e1c2a00dc0031422003c572800d149e01941478a970b46001c1ce8b391d9601b41ac81951f220d84460400d80360a3c54b8a11001e2b942d18ad3000e003400f833f0e1600fc02b8f91036200f405f401f80061dc421a805520622302006c0030b462a5c1e0828f1422003c5728ad308be007c21a80fd118223245a788cd192224ac4d2833f1622035c0a88be1021a0c9401c84c1098a130c1fc800d0e8e11cc399401f858a117c1db801b0b462a5c1e0828f142200240078ae515a627a4003848d003e0cfc588870b01ae08f446088c9118e233446f892b116e04340178f9108da311c0108e770846019c0958197008220e44458089018a09c40ee832c805f000c11e88c91922230446683c1091a041422b84d309fa0e0c10f80b9020204bc1dc401b851e2a5c508800f15ca168c5698007073a006c100823f01fa00bc02a401b8006003c5728007073a1bd43b885a3152e0f041478a11091a006c58e84df11a604cc2f582a107323d3c43b88c1133e10d402c8b110e16059c0c5405995a616947a483ee8037000c003839d051e2a5c50885a315a6003c2dd8055067e1c2c01f8f910872015c1d483a5003603b415a8449017d015e09389ab11960f7a00dc0030872001c00783970036113422486a30d5232ec2aa85d5062a07ca01fc03f0029006e1c283a5075209ec04e801b017e15941a48985013e155202ac003086a23045a788cd175a269471181d70091013e17780a680531b84122800f0c02052401480ee809b000c17783b10dc200cc0ed801f00320e9408881c50b260bcc050842880933e847a48fef1059011e27b86dc8077000c3b8874b00561ffc2b6899f0d6a2eb47124039841a3a0201bc1610066025a01ac7430631007e37081db0b2600cc16d8207070a15d400f40218006168c14283c100220a3c5088ad313d200840db8ce7118204ac030805b119a0b54006883b07d209a412c402f8782070a00fc01f005d001e6e580031f661f9400789e915a62cf42d18ae50c8a17b4003878b0ee21bd42bb8f690d1a00ac5e187490e8a19e433a8035006e109400889a70472216201bc003001e2b9456989e90fca2a5c1e08037149e3e04031403780060ea416d819b184233ca01acb3d1f66001c2d180591421001e0018fb3001e2b942f68b3d0c8a168c56989e90fca123459c80071002349c4cf89ab134a269c4d48b1d11be2eb4465892712a2157408f803902b200d475180111f2209ac1e180e7041e3404084810b0b8a00dc0f0869b10861c743c38ddb03ba130c0468548806b000c32288011356232c0078ae50bda2ce401c89a5124e047c4d48951133e2eb45b088df15a627a43f28a97135e293c01983b7006a042420c81c919823e5c131827104d21f1c26182f30f0e0a443bb86df09e61b6201ac003078205643f2855d091a00dc0168f9108da019c2118441107209c41ee402d800608dc21c8117095205ec17c400780062ce47d9800f15ca17b459e86450b462b4c4f487e5076200ec4008d27133e269458e8b61124e047c01680191d46001c008841d1f2204242848e45083233047cb82c904de099c3e384c312961e1a016cad313d2169401a8a97005a293a01dcb391f66003c57285ed167a19142d18039942205547aa400780063a8c1778019046e0e14254857508fe120404d851704b6001c1898ca90a5d00d6001800f08be00cc1db83a507f2) (ReplayFast.packedGroup 5 0x240cc1e38007001a001400880090006372c00f8b3c8007372c18d8b3d1f220cfc001800f0ee200442438ae515a627a4588800b163a137c2cd85e31bca3b7c0378f4f0cfa267c7a48e8b0e9e11bc14c85668017000c00783970c02329a004c003001a001400c8007048a168c007839d1672058431c8009002a06d423c883100a203441d383bb057e05143448013001618240928084802b000c00c802902c209141d882ef106211fc24085750b26071c1d08609076614ac2988d5110990026001800f15ca006459c8029163a137c0b08b3d073a18e4008848707ca05640048ad313d20cfc1328439162209ac7c885e30786005468088c11192237c4978b6101ce243c12f8d1903760f442118457101a3ce4028401580060f0c2f1859b04ca09ac26f863907ca09140ac800901e2042c07d801511462424491899f0036115c23f8575093e02e42c980170dd204ec1fe893912621b0447388371086108c38e81930e1a07743278f86802f000c2f1859b09be19c433e867b002e1ae41438635076616b4402872f09861d943a7822111ca0de414c835e80370914418805101a20ddc1488145130e0b7200bc0030ef21ddc400808b0b56030c3a740158006178c26f8009125e039c12f8d190cfa0112002c007091a003c572800d048a2a5c2d18005002e005472980030b461bd43b88159001227a4093874b0056267c4d28edb0af615c45b08bad124e0df46ec880f08ea089c390894500362c440f581091e4239241f380468037000c4f48127133e2eb46ec875508ea00243b8880f1356223c4d283c115a6182401d86350cbe195c65d872f09c2189c314893b03721b040838f98802b000c3b88005152e0564004800f15ca2b4c4f48dcb167a00547c0829b02423e544b289b108ea033440784df0462012200acdcb167a0f04004800f15ca293c19f8b110ca204247908801163a267c3008bad003600547c8401b80060e941d4824505da154422b84d31bb201e408d89b902e60bc200bc003000e168c0068005152e0f0412281590012003c5728ad313d2123459c8161167a005c01b8a4f083a3e0414d8235135e09ac765838706f223044648b4f04a2014c02e88cd109e269458e830917de1804094847503021c44113872901e221c40a780df01c603940dc8b870c821afc39540178006001459c839d152e0f04122800f15ca2b4c4f4804d07620bbc527841d1f02005c7c882cd073e0bb422b847b08fa164c5f783a1119e0ecc5a6831507ae098c1a0401780060f04371846d119e2d344708b570426318c1ae8423020e03dc4a1826706ae06340c883331cba)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h30 h50 h60 h61 h63 h64 h92 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z3948,Z758,Z758⟩,(R (R Z1392 u92 92) u123 123),Z2256⟩,⟨⟨Z188,Z3441,Z188,Z188⟩,⟨Z902,Z4035,Z902,Z902⟩,Z1585,Z2409⟩,⟨⟨Z454,Z3635,Z454,Z454⟩,⟨Z1028,(R Z4127 u60 60),Z1028,Z1028⟩,Z1840,Z2674⟩,⟨⟨Z594,Z3827,Z594,Z594⟩,Z1189,Z2034,Z2839⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3305,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z779,Z3968,Z779,Z779⟩,(R (R Z1469 u30 30) u61 61),Z2275⟩,⟨⟨(R Z295 u69 69),Z3506,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z935,(R Z4062 u60 60),Z935,Z935⟩,Z1636,Z2463⟩,⟨⟨Z489,Z3696,Z489,Z489⟩,⟨Z1076,(R Z4147 u50 50),Z1076,Z1076⟩,(R u37 Z1885 37),Z2690⟩,⟨⟨Z631,Z3874,Z631,Z631⟩,Z1212,(R u57 Z2076 57),(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z87,Z3325,Z87,Z87⟩,⟨Z801,Z3988,Z801,Z801⟩,Z1535,Z2339⟩,⟨⟨(R u7 Z339 7),Z3563,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z968,Z4088,Z968,Z968⟩,Z1712,(R u57 Z2503 57)⟩,⟨⟨Z522,Z3752,Z522,Z522⟩,Z1124,(R u37 Z1912 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z681,Z3899,Z681,Z681⟩,(R u57 Z1239 57),Z2191,Z2911⟩⟩,⟨⟨⟨Z159,Z3382,Z159,Z159⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4014 u60 60),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1559,Z2367⟩,⟨⟨(R u1 Z395 1),Z3591,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z995,(R Z4108 u50 50),Z995,Z995⟩,Z1787,Z2627⟩,⟨⟨Z558,Z3774,Z558,Z558⟩,(R u71 Z1158 71),(R u37 (R u7 Z1973 7) 37),Z2797⟩,⟨⟨(R u7 Z719 7),(R Z3928 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1331,Z2224,(R u122 (R u121 Z2982 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3229 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z765,Z3953,Z765,Z765⟩,Z1397,Z2262⟩,⟨⟨Z259,Z3447,Z259,Z259⟩,⟨Z906,Z4039,Z906,Z906⟩,(R Z1604 u127 127),(R Z2432 u127 127)⟩,⟨⟨Z459,Z3652,Z459,Z459⟩,⟨(R Z1044 u5 5),Z4133,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1850,Z2678⟩,⟨⟨(R Z598 u92 92),Z3831,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1195,Z2052,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3309,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z785,(R Z3974 u50 50),Z785,Z785⟩,(R Z1494 u89 89),(R u37 Z2291 37)⟩,⟨⟨(R u7 Z314 7),Z3512,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z944,Z4071,Z944,Z944⟩,(R Z1653 u92 92),Z2473⟩,⟨⟨Z493,Z3712,Z493,Z493⟩,⟨(R Z1098 u30 30),Z4151,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u101 Z1891 101),Z2694⟩,⟨⟨Z638,Z3878,Z638,Z638⟩,Z1219,Z2130,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3334,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z808,(R Z3993 u50 50),Z808,Z808⟩,Z1540,Z2343⟩,⟨⟨(R u7 Z344 7),Z3569,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z972,(R Z4092 u50 50),Z972,Z972⟩,(R Z1737 u50 50),Z2594⟩,⟨⟨Z529,Z3757,Z529,Z529⟩,Z1128,Z1931,Z2767⟩,⟨⟨Z690,Z3905,Z690,Z690⟩,(R u57 Z1248 57),Z2196,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,⟨Z869,Z4020,Z869,Z869⟩,Z1564,Z2376⟩,⟨⟨(R u65 Z415 65),Z3608,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1000,Z4114,Z1000,Z1000⟩,Z1813,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z570,Z3789,Z570,Z570⟩,(R u71 Z1167 71),(R u101 (R u71 Z1999 71) 101),Z2804⟩,⟨⟨(R u7 Z725 7),(R Z3933 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1358,Z2230,(R u63 (R u57 Z3012 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z771,(R Z3957 u60 60),Z771,Z771⟩,Z1405,Z2266⟩,⟨⟨Z265,Z3469,Z265,Z265⟩,⟨Z917,(R Z4044 u50 50),Z917,Z917⟩,Z1612,Z2439⟩,⟨⟨Z469,Z3660,Z469,Z469⟩,⟨Z1054,(R Z4137 u60 60),Z1054,Z1054⟩,Z1865,Z2682⟩,⟨⟨Z609,Z3837,Z609,Z609⟩,Z1199,Z2056,Z2863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3313 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z791,Z3978,Z791,Z791⟩,(R (R Z1498 u89 89) u125 125),(R u101 Z2317 101)⟩,⟨⟨(R u71 Z327 71),Z3521,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z950,Z4075,Z950,Z950⟩,(R Z1657 u92 92),Z2481⟩,⟨⟨Z500,Z3718,Z500,Z500⟩,⟨Z1105,(R Z4156 u50 50),Z1105,Z1105⟩,(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨⟨(R Z649 u69 69),Z3882,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1223,(R Z2141 u58 58),Z2894⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z821 1),Z3997,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1546,Z2348⟩,⟨⟨(R u71 Z367 71),Z3575,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z979,Z4096,Z979,Z979⟩,Z1754,Z2606⟩,⟨⟨Z538,Z3762,Z538,Z538⟩,(R u7 Z1137 7),(R u101 Z1936 101),Z2780⟩,⟨⟨Z701,Z3920,Z701,Z701⟩,Z1288,Z2214,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨Z180,Z3425,Z180,Z180⟩,⟨Z881,Z4025,Z881,Z881⟩,(R u63 Z1569 63),Z2382⟩,⟨⟨Z440,Z3614,Z440,Z440⟩,⟨(R Z1017 u92 92),Z4118,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1819,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z574,Z3794,Z574,Z574⟩,(R u71 Z1174 71),Z2023,(R u63 Z2811 63)⟩,⟨⟨(R u71 Z740 71),Z3939,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1365,Z2238,(R u122 Z3089 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3301,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z775,Z3962,Z775,Z775⟩,(R Z1416 u60 60),Z2270⟩,⟨⟨Z285,Z3477,Z285,Z285⟩,⟨Z924,Z4048,Z924,Z924⟩,(R (R Z1630 u30 30) u64 64),(R Z2456 u64 64)⟩,⟨⟨Z479,Z3668,Z479,Z479⟩,⟨Z1064,Z4142,Z1064,Z1064⟩,Z1869,Z2686⟩,⟨⟨(R Z625 u5 5),Z3861,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1203,Z2061,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z797,Z3984,Z797,Z797⟩,Z1529,Z2332⟩,⟨⟨Z334,Z3534,Z334,Z334⟩,⟨Z958,Z4084,Z958,Z958⟩,(R u37 (R u1 Z1677 1) 37),Z2485⟩,⟨⟨Z514,Z3724,Z514,Z514⟩,⟨Z1120,(R Z4162 u60 60),Z1120,Z1120⟩,(R u37 Z1908 37),(R u37 Z2719 37)⟩,⟨⟨(R Z675 u30 30),Z3886,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1227,(R Z2165 u105 105),Z2907⟩⟩,⟨⟨⟨Z155,Z3353,Z155,Z155⟩,⟨Z833,Z4009,Z833,Z833⟩,Z1555,Z2359⟩,⟨⟨Z386,Z3583,Z386,Z386⟩,⟨Z991,Z4100,Z991,Z991⟩,Z1760,Z2616⟩,⟨⟨Z546,Z3767,Z546,Z546⟩,(R u7 Z1146 7),(R u101 Z1940 101),Z2791⟩,⟨⟨(R u7 Z710 7),Z3924,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1311 u30 30) u58 58),(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨Z184,Z3433,Z184,Z184⟩,⟨Z894,Z4029,Z894,Z894⟩,Z1580,(R u63 Z2392 63)⟩,⟨⟨Z447,Z3618,Z447,Z447⟩,⟨(R Z1021 u92 92),Z4122,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1830,Z2657⟩,⟨⟨Z581,Z3820,Z581,Z581⟩,Z1183,Z2029,(R u63 Z2824 63)⟩,⟨⟨(R u71 Z748 71),Z3943,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1388 u89 89) u92 92),Z2252,(R (R Z3103 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3182 u30 30) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z759,Z3949,Z759,Z759⟩,(R (R Z1393 u89 89) u123 123),Z2257⟩,⟨⟨Z189,Z3443,Z189,Z189⟩,⟨Z903,Z4036,Z903,Z903⟩,Z1590,Z2412⟩,⟨⟨Z455,Z3644,Z455,Z455⟩,⟨Z1032,Z4128,Z1032,Z1032⟩,Z1842,Z2675⟩,⟨⟨(R Z595 u92 92),Z3828,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1191,Z2035,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3306,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z780,Z3971,Z780,Z780⟩,(R (R Z1470 u30 30) u61 61),Z2276⟩,⟨⟨(R Z296 u69 69),Z3508,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z938,Z4066,Z938,Z938⟩,Z1641,Z2464⟩,⟨⟨Z490,Z3707,Z490,Z490⟩,⟨Z1080,Z4148,Z1080,Z1080⟩,(R u37 (R Z1888 u5 5) 37),Z2691⟩,⟨⟨Z632,Z3875,Z632,Z632⟩,Z1213,(R u57 Z2080 57),Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z802,Z3990,Z802,Z802⟩,Z1536,Z2340⟩,⟨⟨(R u7 Z341 7),Z3564,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z969,Z4089,Z969,Z969⟩,Z1723,(R Z2511 u50 50)⟩,⟨⟨Z523,Z3753,Z523,Z523⟩,Z1125,(R u37 Z1913 37),Z2753⟩,⟨⟨Z682,Z3900,Z682,Z682⟩,(R u57 Z1242 57),Z2193,(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z160,Z3384,Z160,Z160⟩,⟨Z864,Z4015,Z864,Z864⟩,(R u63 Z1560 63),Z2370⟩,⟨⟨(R u1 Z398 1),Z3593,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z996,Z4110,Z996,Z996⟩,Z1788,Z2630⟩,⟨⟨Z567,Z3784,Z567,Z567⟩,(R u71 Z1161 71),(R u37 (R u7 Z1974 7) 37),Z2798⟩,⟨⟨(R u7 Z720 7),Z3929,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1335 u89 89) u92 92),Z2225,(R u122 Z2998 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3230 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z768,(R Z3954 u50 50),Z768,Z768⟩,Z1399,Z2263⟩,⟨⟨Z261,Z3449,Z261,Z261⟩,⟨Z909,Z4041,Z909,Z909⟩,(R Z1605 u127 127),(R Z2434 u127 127)⟩,⟨⟨Z460,Z3653,Z460,Z460⟩,⟨(R Z1046 u5 5),(R Z4134 u50 50),(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1853,Z2679⟩,⟨⟨Z599,Z3832,Z599,Z599⟩,Z1196,Z2053,Z2859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3310,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z787,Z3975,Z787,Z787⟩,(R (R Z1495 u89 89) u125 125),(R Z2299 u61 61)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3514,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z945,Z4072,Z945,Z945⟩,(R Z1654 u92 92),Z2475⟩,⟨⟨Z496,Z3713,Z496,Z496⟩,⟨(R Z1101 u30 30),(R Z4153 u50 50),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u101 Z1892 101),Z2696⟩,⟨⟨Z641,Z3879,Z641,Z641⟩,Z1220,Z2135,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,Z3994,Z811,Z811⟩,Z1541,Z2344⟩,⟨⟨(R u71 Z361 71),Z3570,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z973,Z4093,Z973,Z973⟩,Z1750,Z2595⟩,⟨⟨Z531,Z3758,Z531,Z531⟩,Z1129,(R u101 Z1932 101),Z2768⟩,⟨⟨Z697,Z3906,Z697,Z697⟩,(R u57 Z1250 57),Z2201,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z164,Z3390,Z164,Z164⟩,⟨Z875,Z4021,Z875,Z875⟩,Z1565,Z2378⟩,⟨⟨(R u65 Z418 65),Z3609,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1002,Z4115,Z1002,Z1002⟩,Z1814,(R Z2643 u113 113)⟩,⟨⟨Z571,Z3791,Z571,Z571⟩,(R u71 Z1169 71),(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨(R u71 Z733 71),(R Z3934 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1362,Z2232,(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z772,Z3958,Z772,Z772⟩,Z1406,Z2267⟩,⟨⟨(R Z269 u5 5),Z3470,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z919,Z4045,Z919,Z919⟩,Z1614,Z2440⟩,⟨⟨Z470,Z3663,Z470,Z470⟩,⟨Z1056,Z4138,Z1056,Z1056⟩,Z1866,Z2683⟩,⟨⟨Z615,Z3840,Z615,Z615⟩,Z1200,Z2057,Z2869⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3314 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z794,Z3980,Z794,Z794⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z330 71),Z3524,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z952,(R Z4076 u60 60),Z952,Z952⟩,(R Z1658 u92 92),Z2482⟩,⟨⟨Z503,Z3719,Z503,Z503⟩,⟨Z1107,Z4158,Z1107,Z1107⟩,(R u101 (R Z1904 u69 69) 101),(R u37 Z2706 37)⟩,⟨⟨(R Z651 u69 69),Z3883,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1224,(R Z2142 u58 58),Z2901⟩⟩,⟨⟨⟨Z141,Z3341,Z141,Z141⟩,⟨(R u1 Z823 1),Z3999,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1551,Z2349⟩,⟨⟨(R u71 Z368 71),Z3577,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z980,(R Z4097 u60 60),Z980,Z980⟩,Z1756,Z2607⟩,⟨⟨Z540,Z3763,Z540,Z540⟩,(R u7 Z1139 7),(R u101 Z1937 101),Z2783⟩,⟨⟨Z702,Z3921,Z702,Z702⟩,Z1291,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨Z181,Z3427,Z181,Z181⟩,⟨(R Z887 u50 50),Z4026,(R Z887 u50 50),(R Z887 u50 50)⟩,(R u63 Z1571 63),Z2383⟩,⟨⟨Z443,Z3615,Z443,Z443⟩,⟨(R Z1018 u92 92),Z4119,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1821,Z2647⟩,⟨⟨Z576,Z3801,Z576,Z576⟩,(R u71 Z1175 71),Z2025,Z2813⟩,⟨⟨(R u71 Z742 71),Z3940,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1366,Z2241,(R u122 Z3090 122)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3302,Z35,Z35⟩,⟨Z776,Z3963,Z776,Z776⟩,(R Z1417 u60 60),Z2271⟩,⟨⟨Z287,Z3488,Z287,Z287⟩,⟨Z926,Z4056,Z926,Z926⟩,(R Z1631 u64 64),(R Z2458 u64 64)⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,⟨Z1067,Z4143,Z1067,Z1067⟩,Z1870,Z2687⟩,⟨⟨Z626,Z3866,Z626,Z626⟩,Z1205,(R u57 Z2067 57),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z798,Z3985,Z798,Z798⟩,Z1530,Z2333⟩,⟨⟨(R u7 Z335 7),Z3540,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z961,Z4085,Z961,Z961⟩,(R u37 (R u1 Z1678 1) 37),Z2486⟩,⟨⟨Z515,Z3733,Z515,Z515⟩,⟨Z1121,Z4163,Z1121,Z1121⟩,(R u37 Z1909 37),(R Z2722 u61 61)⟩,⟨⟨(R Z677 u30 30),Z3895,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1228,Z2170,Z2908⟩⟩,⟨⟨⟨Z156,Z3359,Z156,Z156⟩,⟨(R u65 Z840 65),Z4010,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1556,Z2362⟩,⟨⟨Z387,Z3585,Z387,Z387⟩,⟨Z992,Z4105,Z992,Z992⟩,Z1763,Z2618⟩,⟨⟨Z547,Z3769,Z547,Z547⟩,(R u7 Z1148 7),Z1957,Z2792⟩,⟨⟨(R u7 Z713 7),Z3925,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1312 u58 58),(R Z2221 u123 123),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z185,Z3434,Z185,Z185⟩,⟨Z895,Z4030,Z895,Z895⟩,Z1581,(R u63 Z2394 63)⟩,⟨⟨Z450,Z3619,Z450,Z450⟩,⟨(R Z1022 u92 92),Z4124,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z1834,Z2666⟩,⟨⟨Z583,Z3823,Z583,Z583⟩,Z1184,Z2030,Z2829⟩,⟨⟨(R u71 Z749 71),Z3945,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2253,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3183 u30 30) u58 58) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z761,Z3951,Z761,Z761⟩,Z1395,Z2258⟩,⟨⟨Z190,Z3445,Z190,Z190⟩,⟨Z904,Z4037,Z904,Z904⟩,Z1591,Z2415⟩,⟨⟨Z456,Z3645,Z456,Z456⟩,⟨Z1034,Z4129,Z1034,Z1034⟩,Z1843,Z2676⟩,⟨⟨(R Z596 u92 92),Z3829,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1193,Z2048,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3307,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z782,Z3972,Z782,Z782⟩,(R (R Z1472 u30 30) u61 61),(R u37 Z2278 37)⟩,⟨⟨(R Z298 u69 69),Z3509,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z940,Z4067,Z940,Z940⟩,Z1642,Z2469⟩,⟨⟨Z491,Z3708,Z491,Z491⟩,⟨Z1089,Z4149,Z1089,Z1089⟩,(R u101 Z1889 101),Z2692⟩,⟨⟨Z635,Z3876,Z635,Z635⟩,Z1215,Z2117,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z803,Z3991,Z803,Z803⟩,Z1537,Z2341⟩,⟨⟨(R u7 Z342 7),Z3566,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z970,Z4090,Z970,Z970⟩,Z1727,(R u122 Z2587 122)⟩,⟨⟨Z525,Z3754,Z525,Z525⟩,Z1126,(R u37 Z1914 37),Z2755⟩,⟨⟨Z684,Z3903,Z684,Z684⟩,(R u57 Z1244 57),Z2194,(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨Z865,Z4017,Z865,Z865⟩,(R u63 Z1562 63),Z2373⟩,⟨⟨(R u1 Z402 1),Z3594,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z997,(R Z4111 u60 60),Z997,Z997⟩,Z1791,Z2639⟩,⟨⟨Z568,Z3786,Z568,Z568⟩,(R u71 Z1163 71),(R u101 (R u71 Z1988 71) 101),Z2800⟩,⟨⟨(R u7 Z722 7),Z3930,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1341,Z2227,(R u63 (R u57 Z3010 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3231 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z769,Z3955,Z769,Z769⟩,Z1400,Z2264⟩,⟨⟨Z263,Z3456,Z263,Z263⟩,⟨Z914,Z4042,Z914,Z914⟩,Z1606,Z2435⟩,⟨⟨Z462,Z3654,Z462,Z462⟩,⟨(R Z1049 u5 5),Z4135,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1854,Z2680⟩,⟨⟨Z602,Z3833,Z602,Z602⟩,Z1197,Z2054,Z2860⟩⟩,⟨⟨⟨Z61,(R Z3311 u127 127),Z61,Z61⟩,⟨Z788,Z3976,Z788,Z788⟩,(R (R Z1496 u89 89) u125 125),(R u101 Z2304 101)⟩,⟨⟨(R u71 Z320 71),Z3515,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z947,(R Z4073 u50 50),Z947,Z947⟩,(R Z1655 u92 92),Z2476⟩,⟨⟨Z497,Z3715,Z497,Z497⟩,⟨(R Z1102 u30 30),(R Z4154 u50 50),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u101 Z1898 101),Z2697⟩,⟨⟨Z644,Z3880,Z644,Z644⟩,Z1221,(R Z2138 u58 58),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3336,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),Z3995,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1542,Z2345⟩,⟨⟨(R u71 Z365 71),Z3572,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z974,Z4094,Z974,Z974⟩,Z1751,Z2597⟩,⟨⟨Z532,Z3759,Z532,Z532⟩,(R u7 Z1132 7),(R u101 Z1933 101),Z2773⟩,⟨⟨Z699,Z3910,Z699,Z699⟩,(R u57 Z1251 57),Z2203,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨⟨Z178,Z3412,Z178,Z178⟩,⟨Z876,Z4022,Z876,Z876⟩,(R u63 Z1566 63),Z2380⟩,⟨⟨(R u65 Z424 65),Z3611,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1003,Z4116,Z1003,Z1003⟩,Z1817,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z572,Z3792,Z572,Z572⟩,(R u71 Z1171 71),Z2011,Z2807⟩,⟨⟨(R u71 Z736 71),Z3935,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1363,Z2234,(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z773,Z3960,Z773,Z773⟩,Z1408,Z2268⟩,⟨⟨(R Z270 u5 5),Z3472,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z921,Z4046,Z921,Z921⟩,(R (R Z1628 u30 30) u64 64),Z2442⟩,⟨⟨Z477,Z3665,Z477,Z477⟩,⟨Z1058,Z4140,Z1058,Z1058⟩,Z1867,Z2684⟩,⟨⟨(R Z620 u5 5),Z3841,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1201,Z2058,Z2872⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z795,Z3981,Z795,Z795⟩,Z1527,Z2329⟩,⟨⟨(R u71 Z331 71),Z3525,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z954,Z4077,Z954,Z954⟩,(R u37 (R u1 Z1666 1) 37),Z2483⟩,⟨⟨Z509,Z3721,Z509,Z509⟩,⟨Z1109,(R Z4159 u60 60),Z1109,Z1109⟩,(R u37 Z1906 37),(R u37 Z2710 37)⟩,⟨⟨Z652,Z3884,Z652,Z652⟩,Z1225,(R Z2143 u58 58),Z2904⟩⟩,⟨⟨⟨Z153,Z3351,Z153,Z153⟩,⟨(R u1 Z827 1),Z4000,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1552,Z2351⟩,⟨⟨(R u71 Z369 71),Z3578,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z982,(R Z4098 u60 60),Z982,Z982⟩,Z1757,Z2610⟩,⟨⟨Z541,Z3764,Z541,Z541⟩,(R u7 Z1141 7),(R u101 Z1938 101),Z2786⟩,⟨⟨Z704,Z3922,Z704,Z704⟩,Z1296,(R Z2218 u105 105),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨Z182,Z3430,Z182,Z182⟩,⟨Z891,Z4027,Z891,Z891⟩,(R u63 Z1572 63),(R u63 Z2385 63)⟩,⟨⟨Z444,Z3616,Z444,Z444⟩,⟨Z1019,(R Z4120 u50 50),Z1019,Z1019⟩,Z1822,Z2653⟩,⟨⟨Z577,Z3806,Z577,Z577⟩,Z1177,Z2027,(R u63 Z2815 63)⟩,⟨⟨(R u71 Z745 71),Z3941,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1367,Z2250,(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3303,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z3965,Z777,Z777⟩,(R Z1418 u60 60),Z2272⟩,⟨⟨Z290,Z3500,Z290,Z290⟩,⟨Z928,(R Z4059 u50 50),Z928,Z928⟩,(R (R Z1632 u30 30) u64 64),(R Z2460 u64 64)⟩,⟨⟨Z481,Z3675,Z481,Z481⟩,⟨(R Z1072 u69 69),(R Z4144 u60 60),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u37 Z1875 37),Z2688⟩,⟨⟨Z628,Z3868,Z628,Z628⟩,Z1209,(R u57 Z2070 57),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z799,Z3986,Z799,Z799⟩,Z1532,Z2335⟩,⟨⟨(R u7 Z336 7),Z3545,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z964,Z4086,Z964,Z964⟩,(R u101 (R u65 Z1692 65) 101),Z2487⟩,⟨⟨Z519,Z3746,Z519,Z519⟩,⟨Z1122,(R Z4165 u60 60),Z1122,Z1122⟩,(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨⟨(R Z678 u30 30),Z3896,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1232,Z2175,Z2909⟩⟩,⟨⟨⟨Z157,Z3372,Z157,Z157⟩,⟨(R u65 Z843 65),(R Z4011 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u63 Z1557 63),Z2365⟩,⟨⟨(R u1 Z389 1),Z3586,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z993,Z4106,Z993,Z993⟩,Z1765,Z2619⟩,⟨⟨Z549,Z3771,Z549,Z549⟩,(R u7 Z1149 7),(R u37 (R u7 Z1962 7) 37),Z2795⟩,⟨⟨(R u7 Z714 7),Z3926,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨Z186,Z3437,Z186,Z186⟩,⟨Z897,(R Z4031 u60 60),Z897,Z897⟩,Z1582,(R u63 Z2401 63)⟩,⟨⟨Z452,Z3620,Z452,Z452⟩,⟨Z1023,Z4125,Z1023,Z1023⟩,Z1838,(R (R Z2668 u50 50) u60 60)⟩,⟨⟨Z587,Z3825,Z587,Z587⟩,Z1186,Z2031,Z2833⟩,⟨⟨(R u71 Z751 71),Z3946,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2254,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z764,Z3952,Z764,Z764⟩,Z1396,Z2259⟩,⟨⟨Z247,Z3446,Z247,Z247⟩,⟨Z905,Z4038,Z905,Z905⟩,(R Z1603 u127 127),Z2421⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨Z1038,Z4132,Z1038,Z1038⟩,Z1844,Z2677⟩,⟨⟨(R Z597 u92 92),Z3830,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1194,Z2051,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3308,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z783,Z3973,Z783,Z783⟩,Z1487,(R u37 Z2287 37)⟩,⟨⟨(R u7 Z304 7),Z3510,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z943,Z4070,Z943,Z943⟩,Z1647,Z2472⟩,⟨⟨Z492,Z3710,Z492,Z492⟩,⟨(R Z1097 u30 30),(R Z4150 u60 60),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u101 Z1890 101),Z2693⟩,⟨⟨Z637,Z3877,Z637,Z637⟩,Z1217,Z2124,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3333,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z804,Z3992,Z804,Z804⟩,Z1538,Z2342⟩,⟨⟨(R u7 Z343 7),Z3568,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z971,(R Z4091 u50 50),Z971,Z971⟩,(R Z1735 u50 50),(R Z2590 u113 113)⟩,⟨⟨Z526,Z3756,Z526,Z526⟩,Z1127,(R u37 Z1915 37),Z2762⟩,⟨⟨Z688,Z3904,Z688,Z688⟩,(R u57 Z1245 57),Z2195,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,⟨Z866,Z4019,Z866,Z866⟩,(R u63 Z1563 63),Z2375⟩,⟨⟨(R u1 Z404 1),Z3596,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z999,Z4112,Z999,Z999⟩,Z1799,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z569,Z3787,Z569,Z569⟩,(R u71 Z1165 71),(R u101 (R u71 Z1997 71) 101),Z2803⟩,⟨⟨(R u7 Z723 7),Z3932,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1346,Z2228,(R u63 (R u57 Z3011 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z770,Z3956,Z770,Z770⟩,Z1402,Z2265⟩,⟨⟨Z264,Z3458,Z264,Z264⟩,⟨Z915,Z4043,Z915,Z915⟩,Z1611,Z2436⟩,⟨⟨Z467,Z3658,Z467,Z467⟩,⟨Z1051,Z4136,Z1051,Z1051⟩,Z1862,Z2681⟩,⟨⟨Z605,Z3835,Z605,Z605⟩,Z1198,Z2055,Z2862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3312 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,(R Z3977 u60 60),Z790,Z790⟩,(R Z1497 u125 125),(R u101 Z2311 101)⟩,⟨⟨(R u71 Z321 71),Z3519,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z948,Z4074,Z948,Z948⟩,Z1656,Z2479⟩,⟨⟨Z499,Z3716,Z499,Z499⟩,⟨Z1103,(R (R Z4155 u50 50) u60 60),Z1103,Z1103⟩,(R u101 Z1899 101),Z2700⟩,⟨⟨(R Z647 u69 69),Z3881,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1222,(R Z2140 u58 58),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),(R Z3996 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1543,Z2346⟩,⟨⟨(R u71 Z366 71),Z3574,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z977,Z4095,Z977,Z977⟩,Z1752,Z2601⟩,⟨⟨Z535,Z3760,Z535,Z535⟩,(R u7 Z1135 7),(R u101 Z1934 101),(R Z2776 u50 50)⟩,⟨⟨Z700,Z3916,Z700,Z700⟩,(R u57 Z1253 57),Z2205,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z179,Z3424,Z179,Z179⟩,⟨Z878,Z4024,Z878,Z878⟩,(R u63 Z1568 63),Z2381⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3613,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1006,Z4117,Z1006,Z1006⟩,Z1818,(R Z2645 u123 123)⟩,⟨⟨Z573,Z3793,Z573,Z573⟩,(R u71 Z1172 71),Z2022,(R u63 Z2808 63)⟩,⟨⟨(R u71 Z739 71),Z3936,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1364,Z2236,(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 (R Z3237 u61 61) 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z774,Z3961,Z774,Z774⟩,Z1411,Z2269⟩,⟨⟨Z284,Z3475,Z284,Z284⟩,⟨Z922,(R Z4047 u60 60),Z922,Z922⟩,(R (R Z1629 u30 30) u64 64),Z2450⟩,⟨⟨Z478,Z3666,Z478,Z478⟩,⟨Z1060,(R Z4141 u50 50),Z1060,Z1060⟩,Z1868,Z2685⟩,⟨⟨(R Z621 u5 5),Z3854,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1202,Z2060,Z2875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z796,Z3982,Z796,Z796⟩,Z1528,Z2330⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3531,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z956,Z4080,Z956,Z956⟩,(R u37 (R u1 Z1672 1) 37),Z2484⟩,⟨⟨Z512,Z3722,Z512,Z512⟩,⟨Z1112,Z4160,Z1112,Z1112⟩,(R u37 Z1907 37),(R u37 Z2716 37)⟩,⟨⟨(R Z673 u30 30),Z3885,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1226,(R u122 Z2159 122),Z2906⟩⟩,⟨⟨⟨Z154,Z3352,Z154,Z154⟩,⟨(R u1 Z830 1),Z4008,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1553,Z2356⟩,⟨⟨(R u71 Z370 71),Z3579,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z988,Z4099,Z988,Z988⟩,Z1758,Z2615⟩,⟨⟨Z545,Z3765,Z545,Z545⟩,(R u7 Z1145 7),(R u101 Z1939 101),Z2790⟩,⟨⟨(R u7 Z707 7),Z3923,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1310 u30 30) u58 58),(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z183,Z3432,Z183,Z183⟩,⟨Z892,(R Z4028 u50 50),Z892,Z892⟩,Z1574,(R u63 Z2388 63)⟩,⟨⟨Z446,Z3617,Z446,Z446⟩,⟨(R Z1020 u92 92),(R Z4121 u50 50),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1823,Z2654⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,Z1182,Z2028,(R u63 Z2817 63)⟩,⟨⟨(R u71 Z746 71),Z3942,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1384,Z2251,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,Z3967,Z778,Z778⟩,Z1447,Z2273⟩,⟨⟨Z293,Z3505,Z293,Z293⟩,⟨Z932,Z4060,Z932,Z932⟩,Z1634,(R Z2461 u64 64)⟩,⟨⟨Z484,Z3689,Z484,Z484⟩,⟨(R Z1075 u69 69),Z4145,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 Z1883 37),Z2689⟩,⟨⟨Z629,Z3873,Z629,Z629⟩,Z1210,(R u57 Z2074 57),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3324,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z800,Z3987,Z800,Z800⟩,Z1534,Z2336⟩,⟨⟨(R u7 Z337 7),Z3550,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z966,Z4087,Z966,Z966⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57)⟩,⟨⟨Z520,Z3750,Z520,Z520⟩,Z1123,(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨Z680,Z3898,Z680,Z680⟩,Z1233,Z2183,Z2910⟩⟩,⟨⟨⟨Z158,Z3373,Z158,Z158⟩,⟨(R u65 Z849 65),Z4012,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1558,Z2366⟩,⟨⟨(R u1 Z392 1),Z3589,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z994,Z4107,Z994,Z994⟩,Z1773,Z2620⟩,⟨⟨Z552,Z3773,Z552,Z552⟩,Z1151,(R u37 (R u7 Z1971 7) 37),Z2796⟩,⟨⟨(R u7 Z716 7),(R Z3927 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1314 u30 30) u58 58),Z2223,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z187,Z3439,Z187,Z187⟩,⟨Z901,Z4032,Z901,Z901⟩,Z1584,Z2404⟩,⟨⟨Z453,Z3632,Z453,Z453⟩,⟨Z1025,(R Z4126 u60 60),Z1025,Z1025⟩,Z1839,(R (R Z2669 u50 50) u60 60)⟩,⟨⟨(R Z593 u92 92),Z3826,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1187,Z2033,Z2836⟩,⟨⟨Z754,Z3947,Z754,Z754⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2255,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
