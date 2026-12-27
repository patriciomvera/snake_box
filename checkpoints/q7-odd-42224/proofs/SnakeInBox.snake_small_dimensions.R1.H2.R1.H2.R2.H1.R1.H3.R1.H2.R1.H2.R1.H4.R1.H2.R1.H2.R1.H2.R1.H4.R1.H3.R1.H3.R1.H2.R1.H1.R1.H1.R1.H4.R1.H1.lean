import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2484916 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 34638307581975) (lf 12913288357932669026334) (lf 3260687)) (node (lf 47832447049751) (lf 69823216705591) (lf 131407143297191) (lf 126454038577176)) (node (lf 53328528777241) (lf 14027432133) (lf 1007715) (lf 136354877866086)) (node (lf 11342766217) (lf 136904298930391) (lf 2056315) (lf 11342766217))) (node (node (lf 92369178460297) (lf 9076653868811560468630) (lf 123710025212121) (lf 3277119)) (node (lf 48380659310600) (lf 7084410014100092207262) (lf 136904835915945) (lf 1376296)) (node (lf 106113677861009) (lf 6107586579) (lf 2056403) (lf 106113677861009)) (node (lf 11611234445) (lf 6376104027) (lf 16846119099) (lf 11611234445))) (node (node (lf 2214731785) (lf 549473243359494170) (lf 15772459235) (lf 3342667)) (node (lf 10404369013426501148690) (lf 14295867589) (lf 16040943843) (lf 1523770)) (node (lf 11544101026) (lf 1761367) (lf 8121147447) (lf 11544101026)) (node (lf 12819226791) (lf 68725718605853) (lf 1148555360443547838) (lf 12819226791))) (node (node (lf 10403111059) (lf 16979959965) (lf 130307766132933) (lf 3211631)) (node (lf 6375596055) (lf 1044953874766020804) (lf 139104127393965) (lf 139652204838996)) (node (lf 127005338443943) (lf 9076798001593970114710) (lf 16577781943) (lf 127005338443943)) (node (lf 106114751733905) (lf 139103322218709) (lf 3195139) (lf 106114751733905)))) (node (node (node (lf 4630585349) (lf 105015777091751) (lf 140202833862871) (lf 3293463)) (node (lf 118207768879251) (lf 106115691405495) (lf 9076870068535266164902) (lf 139648178307096)) (node (lf 53330676293657) (lf 15906480325) (lf 679987) (lf 2064508)) (node (lf 32438747504683) (lf 136903762043033) (lf 8389615675) (lf 32438747504683))) (node (node (lf 42334217674757) (lf 101717107875993) (lf 1013431976714764496) (lf 3227973)) (node (lf 119307817394327) (lf 35738289045536) (lf 15638241449) (lf 123156845821996)) (node (lf 7084274890716363292816) (lf 14698602707) (lf 1728691) (lf 7084274890716363292816)) (node (lf 3288719399) (lf 4501428942933745877018) (lf 68727664902236) (lf 3288719399))) (node (node (lf 11879456905) (lf 12819325083) (lf 15772442787) (lf 3277149)) (node (lf 51129505521691) (lf 125358554316997) (lf 1941613) (lf 123158187999296)) (node (lf 30239321546787) (lf 52232641470487) (lf 7986798679) (lf 30239321546787)) (node (lf 26941189365801) (lf 68725718556749) (lf 8523849825) (lf 26941189365801))) (node (node (lf 14295474329) (lf 1564735) (lf 57731273482311) (lf 3162487)) (node (lf 12819112095) (lf 1044953874766020744) (lf 1135037413527748780) (lf 1753174)) (node (lf 819750800968704162) (lf 48934106603545) (lf 8121147481) (lf 819750800968704162)) (node (lf 417827) (lf 139103322218653) (lf 3318163) (lf 417827)))) (node (node (node (lf 22541666164741) (lf 105015642841239) (lf 140202699579551) (lf 3326235)) (node (lf 118209782210711) (lf 140200686117047) (lf 57731273498665) (lf 126454307012636)) (node (lf 106113677910169) (lf 15101206733) (lf 2007267) (lf 139654889193596)) (node (lf 10994736874783114616866) (lf 16711885013) (lf 17114833147) (lf 10994736874783114616866))) (node (node (lf 112161730035853) (lf 136902151184553) (lf 1013430876934635680) (lf 3227975)) (node (lf 32437673631771) (lf 12953526433) (lf 7315742763) (lf 116560447045686)) (node (lf 1368227) (lf 1744981) (lf 16712114389) (lf 1368227)) (node (lf 4228243499) (lf 14967070875) (lf 1139548161054703836) (lf 4228243499))) (node (node (lf 14027202705) (lf 12953542813) (lf 59930162520133) (lf 3293535)) (node (lf 14832345243) (lf 15503909063) (lf 68726792429613) (lf 138551351017536)) (node (lf 56628540153895) (lf 4353854988144777674774) (lf 17114800375) (lf 56628540153895)) (node (lf 26941055115281) (lf 105181121531399715726917660) (lf 8523620417) (lf 26941055115281))) (node (node (lf 1237015) (lf 69823350956091) (lf 4353927054535982596134) (lf 3277185)) (node (lf 14966579351) (lf 1925325) (lf 140203773485287) (lf 126458870415456)) (node (lf 57727649128487) (lf 66526963769429) (lf 136905641107641) (lf 57727649128487)) (node (lf 3959840803) (lf 8265136760400524181660) (lf 3227913) (lf 3959840803)))) (node (node (node (lf 92919001391241) (lf 9076653869361651925158) (lf 53332690051105) (lf 3309863)) (node (lf 1253401) (lf 140200551866543) (lf 136904835916005) (lf 105564391079976)) (node (lf 106113677893785) (lf 1728595) (lf 2023651) (lf 106113677893785)) (node (lf 1417261) (lf 15101272217) (lf 17114816747) (lf 1417261))) (node (node (lf 1433759) (lf 1116994424628641944) (lf 7181492323) (lf 3195211)) (node (lf 50031738724379) (lf 46734412128261) (lf 4501501009324950700074) (lf 1490998)) (node (lf 12013854883) (lf 50583239802948) (lf 2023543) (lf 12013854883)) (node (lf 12819243183) (lf 53332555817045) (lf 140204578693311) (lf 12819243183))) (node (node (lf 1237139) (lf 16980074653) (lf 57181383442500) (lf 3178861)) (node (lf 2214846487) (lf 14564253833) (lf 139104127639725) (lf 125358553464916)) (node (lf 10847144907794660253730) (lf 8191327264458147414166) (lf 17114783975) (lf 10847144907794660253730)) (node (lf 106114751783081) (lf 139103053766869) (lf 8120967233) (lf 106114751783081))) (node (node (lf 30238650343447) (lf 69823350956079) (lf 131407277777063) (lf 105563317338136)) (node (lf 35736342749209) (lf 6241755205) (lf 139654017663150) (lf 139653010145376)) (node (lf 57177826205734) (lf 123709622509781) (lf 1121531563521802424) (lf 57177826205734)) (node (lf 12550824099) (lf 1826911) (lf 3326221) (lf 12550824099))))) (node (node (node (node (lf 1335443) (lf 531458844581576742) (lf 12913288357382577635358) (lf 3293455)) (node (lf 10256777031044749778962) (lf 69823216672815) (lf 9076870068535266394310) (lf 1245208)) (node (lf 53330676293661) (lf 14832771277) (lf 1007699) (lf 138553901154406)) (node (lf 15637749927) (lf 123709622509721) (lf 8523849851) (lf 15637749927))) (node (node (lf 1155085) (lf 106115288719529) (lf 123710025212113) (lf 3350935)) (node (lf 10805780631) (lf 1581121) (lf 15638257833) (lf 136350717116456)) (node (lf 123705863905425) (lf 14430150867) (lf 2056371) (lf 123705863905425)) (node (lf 1941677) (lf 6241869851) (lf 2072701) (lf 1941677))) (node (node (lf 3288473609) (lf 549471593488007194) (lf 15369789603) (lf 3178833)) (node (lf 837756402579759250) (lf 15369609413) (lf 16846282987) (lf 138550948364346)) (node (lf 15302230178) (lf 48934106587207) (lf 8523800679) (lf 15302230178)) (node (lf 16040452263) (lf 53332555767885) (lf 1148555359906676926) (lf 16040452263))) (node (node (lf 14161240211) (lf 105565599924380) (lf 15906676933) (lf 3244399)) (node (lf 6375858207) (lf 972891882010476680) (lf 1135037413930598572) (lf 123159664394326)) (node (lf 127005875314855) (lf 1777753) (lf 16577650871) (lf 127005875314855)) (node (lf 797232803100295312) (lf 123709890928797) (lf 3227907) (lf 797232803100295312)))) (node (node (node (lf 4630618117) (lf 105015777091735) (lf 140202833862815) (lf 3326231)) (node (lf 100615985504407) (lf 140200686117051) (lf 9076870067985174806694) (lf 100066027552796)) (node (lf 87046201075363972919820304) (lf 15906611405) (lf 549504032302579762) (lf 2080894)) (node (lf 32438613270563) (lf 15101272277) (lf 8523833403) (lf 32438613270563))) (node (node (lf 42334217805837) (lf 136901614297257) (lf 1013431976714764448) (lf 3342661)) (node (lf 101715094462601) (lf 12953575609) (lf 16712016041) (lf 1409068)) (node (lf 1335331) (lf 14430134419) (lf 9224480056518695862450) (lf 1335331)) (node (lf 4228259887) (lf 14967087323) (lf 16980599021) (lf 4228259887))) (node (node (lf 14026940553) (lf 12550758555) (lf 1876069) (lf 3211615)) (node (lf 50579682598938) (lf 1630279) (lf 68726792478821) (lf 126456722931776)) (node (lf 56627600613411) (lf 4353854988144777773126) (lf 7986798647) (lf 56627600613411)) (node (lf 35737416622125) (lf 51132995575837) (lf 8523849793) (lf 35737416622125))) (node (node (lf 10470228114) (lf 35738356244535) (lf 61029942616103) (lf 3252619)) (node (lf 10671579287) (lf 1044953874766004360) (lf 1957999) (lf 136353804124246)) (node (lf 1035923583082487970) (lf 66526963769431) (lf 8121032793) (lf 1035923583082487970)) (node (lf 417811) (lf 139103053717709) (lf 3326211) (lf 417811)))) (node (node (node (lf 22541666230281) (lf 105015642742935) (lf 1008928926708973726) (lf 3178785)) (node (lf 819742003801809042) (lf 140200686117039) (lf 66527500754985) (lf 1277980)) (node (lf 123705863954585) (lf 123709085556881) (lf 2007251) (lf 123705863954585)) (node (lf 102816082649251) (lf 14564368537) (lf 16980599019) (lf 102816082649251))) (node (node (lf 148437157003280) (lf 136902151184537) (lf 6913040483) (lf 3293511)) (node (lf 50029859676187) (lf 869299194036617376) (lf 7449960547) (lf 117659958689846)) (node (lf 1400995) (lf 48933972369477) (lf 16980549861) (lf 1400995)) (node (lf 4228243495) (lf 14698569883) (lf 2089087) (lf 4228243495))) (node (node (lf 7674638256168252833928) (lf 16980123835) (lf 59930430971973) (lf 3318163)) (node (lf 1319069) (lf 15436792007) (lf 59930162339885) (lf 139650862661696)) (node (lf 30239724199971) (lf 122610110881943) (lf 16712130791) (lf 30239724199971)) (node (lf 35737416572945) (lf 123709890978005) (lf 8389599329) (lf 35737416572945))) (node (node (lf 17044108140563) (lf 35738356211759) (lf 4353900032388126785574) (lf 3342721)) (node (lf 14966841503) (lf 1925339) (lf 140203773485231) (lf 1835104)) (node (lf 57727112241161) (lf 53332287332377) (lf 136904835801273) (lf 57727112241161)) (node (lf 12550856883) (lf 9298167940976811344028) (lf 3326217) (lf 12550856883)))) (node (node (node (lf 10268844169) (lf 9076653869361651925142) (lf 6510321753) (lf 3195179)) (node (lf 48380659310614) (lf 140200551866527) (lf 15638257893) (lf 116559507521576)) (node (lf 123705863938201) (lf 5839167571) (lf 2023635) (lf 123705863938201)) (node (lf 59926403964941) (lf 136904298930329) (lf 17114816731) (lf 59926403964941))) (node (node (lf 11678236816) (lf 1116998273120665752) (lf 6913024035) (lf 3244363)) (node (lf 32437673615379) (lf 55531042021381) (lf 16040960235) (lf 136351656640566)) (node (lf 15235080355) (lf 50583441154116) (lf 8523817079) (lf 15235080355)) (node (lf 16040468655) (lf 53332555816989) (lf 140203773386943) (lf 16040468655))) (node (node (lf 1269907) (lf 12953428125) (lf 59380406698052) (lf 3244397)) (node (lf 4228128799) (lf 15637995657) (lf 139104127590605) (lf 126458065109076)) (node (lf 100616656707747) (lf 9076798002144061571222) (lf 17114783959) (lf 100616656707747)) (node (lf 106114751766697) (lf 121510733455517) (lf 1729451534465105984) (lf 106114751766697))) (node (node (lf 47830836387863) (lf 69823350956063) (lf 128108608413863) (lf 116558433779736)) (node (lf 53328528793625) (lf 7315497029) (lf 974947) (lf 126459138850916)) (node (lf 57177356419080) (lf 14564384981) (lf 9187586568371679461560) (lf 57177356419080)) (node (lf 12550824083) (lf 53332690034775) (lf 3162383) (lf 12550824083))))) (node (node (node (node (lf 1327250) (lf 531458844581576726) (lf 123710025195735) (lf 3326223)) (node (lf 10256777044239291965458) (lf 96114251527134608856825886) (lf 9076870068535266394278) (lf 136349643374616)) (node (lf 35736342700049) (lf 15906513101) (lf 811091) (lf 139653412798566)) (node (lf 101716168335497) (lf 16711885015) (lf 8389615723) (lf 101716168335497))) (node (node (lf 24740957921293) (lf 106115288719513) (lf 123710025179345) (lf 3178821)) (node (lf 10268893321) (lf 4362592305) (lf 16712016101) (lf 138549740404776)) (node (lf 123708011454617) (lf 14698586323) (lf 1859795) (lf 123708011454617)) (node (lf 15906218125) (lf 6376087579) (lf 8389615725) (lf 15906218125))) (node (node (lf 5435957257) (lf 12819325107) (lf 15772475619) (lf 3211601)) (node (lf 981871590655615122) (lf 15369674949) (lf 16040943787) (lf 116561118134336)) (node (lf 15302230184) (lf 48934106587159) (lf 8523800663) (lf 15302230184)) (node (lf 16040583343) (lf 68725987057749) (lf 1148553160883421374) (lf 16040583343))) (node (node (lf 10537345171) (lf 138550948757660) (lf 9003074085041039229124) (lf 3285391)) (node (lf 3468267126628559306774) (lf 1044949476048404616) (lf 1067481769849749676) (lf 125358687682646)) (node (lf 127005875298467) (lf 53332287348821) (lf 2039929) (lf 127005875298467)) (node (lf 450611) (lf 139103322218701) (lf 3252619) (lf 450611)))) (node (node (node (lf 37384200716293) (lf 101717107859607) (lf 140202699612375) (lf 3195163)) (node (lf 118209782161559) (lf 106115691372719) (lf 1908841) (lf 117658213859356)) (node (lf 87046201075363972919787536) (lf 1712209) (lf 2023669) (lf 138555109113976)) (node (lf 58827831877675) (lf 136904298930389) (lf 8255266875) (lf 58827831877675))) (node (node (lf 9887797112474236461060) (lf 136901614297241) (lf 1013431976714698912) (lf 3162439)) (node (lf 12416458905) (lf 12953575601) (lf 1117020816129425576) (lf 102266795671606)) (node (lf 2886000675) (lf 14698569875) (lf 16980582645) (lf 2886000675)) (node (lf 7449485359) (lf 14832853203) (lf 16980599005) (lf 7449485359))) (node (node (lf 11879587985) (lf 9224227823600260169882) (lf 59930430972003) (lf 3244383)) (node (lf 50579682598924) (lf 21878194247) (lf 59930565189677) (lf 1572928)) (node (lf 30239724216359) (lf 4353854988144777773078) (lf 7986667575) (lf 30239724216359)) (node (lf 35737416622121) (lf 68725718556701) (lf 8523817057) (lf 35737416622121))) (node (node (lf 14228357266) (lf 35738356244527) (lf 57731273252903) (lf 3187075)) (node (lf 14966579355) (lf 181426532859980) (lf 1648378493627318318) (lf 138552827412566)) (node (lf 1384489) (lf 53332287348761) (lf 66528373178456) (lf 1384489)) (node (lf 3959873587) (lf 139103053717661) (lf 3350935) (lf 3959873587)))) (node (node (node (lf 1188963496839159812) (lf 135802505322663) (lf 1144037465621479582) (lf 3277089)) (node (lf 963857191877664914) (lf 140200686117023) (lf 66527500738601) (lf 94569274638376)) (node (lf 123708011454623) (lf 15101206673) (lf 2007219) (lf 123708011454623)) (node (lf 129205167022243) (lf 136903762026649) (lf 16980599003) (lf 129205167022243))) (node (node (lf 1302673) (lf 136901614182553) (lf 7181475939) (lf 3342663)) (node (lf 32437539397651) (lf 1613893) (lf 8255299691) (lf 123157516910646)) (node (lf 1466531) (lf 50583441154130) (lf 16980549845) (lf 1466531)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 8523735103) (lf 7449600047))) (node (node (lf 1812127763) (lf 12550774941) (lf 486445941139456068) (lf 3228003)) (node (lf 14832378013) (lf 15638077639) (lf 13429788191944845393964) (lf 117661971955796)) (node (lf 56628540137507) (lf 119311441649815) (lf 16712130775) (lf 56628540137507)) (node (lf 11215908654132681342992) (lf 139103322218715) (lf 8389599297) (lf 11215908654132681342992))) (node (node (lf 30238247673875) (lf 35738356211743) (lf 4353927054535982366758) (lf 92369177608216)) (node (lf 1318945) (lf 15705260236) (lf 140203773452463) (lf 136354475212896)) (node (lf 57727649128457) (lf 66526426865689) (lf 1121531563521933528) (lf 57727649128457)) (node (lf 12282388643) (lf 9298154428528259072156) (lf 3178765) (lf 12282388643)))) (node (node (node (lf 11342585993) (lf 9076626847213796245654) (lf 6510288929) (lf 3309867)) (node (lf 48380189523976) (lf 140200551833775) (lf 128108608659625) (lf 117659019165736)) (node (lf 123705863938193) (lf 6107603027) (lf 2023603) (lf 123705863938193)) (node (lf 59376849494058) (lf 16711884953) (lf 17114816699) (lf 59376849494058))) (node (node (lf 1187857) (lf 1531963) (lf 13060772241828668530722) (lf 3260747)) (node (lf 50031738740763) (lf 1459212463857246212) (lf 15906726115) (lf 138550679928886)) (node (lf 15369314467) (lf 14832804037) (lf 8121147495) (lf 15369314467)) (node (lf 11745452199) (lf 68725718605909) (lf 1148555360443678942) (lf 11745452199))) (node (node (lf 1466515) (lf 16980123821) (lf 59380608049220) (lf 3309933)) (node (lf 2080595991) (lf 15638077637) (lf 139104127590573) (lf 1736788)) (node (lf 127004935774371) (lf 9076770979996205891734) (lf 17114783927) (lf 127004935774371)) (node (lf 97318390276241) (lf 139103053766813) (lf 3162371) (lf 97318390276241))) (node (node (lf 47832447000599) (lf 34638576148527) (lf 131407143526599) (lf 117657945423896)) (node (lf 18143888220177) (lf 5167947789) (lf 974931) (lf 1867876)) (node (lf 57177826205704) (lf 136903762043093) (lf 1121531562716496056) (lf 57177826205704)) (node (lf 837769598262853778) (lf 52232909938719) (lf 3211535) (lf 837769598262853778))))) (node (node (node (node (lf 872488965) (lf 531454995955236886) (lf 140202833862875) (lf 3277079)) (node (lf 100615582834835) (lf 96114251522628260181950494) (lf 9076843046387410583718) (lf 138548666662936)) (node (lf 53328528744465) (lf 14832738501) (lf 811059) (lf 2031736)) (node (lf 8560118009301034123400) (lf 14564384921) (lf 8389615707) (lf 8560118009301034123400))) (node (node (lf 24740957888517) (lf 136902151184567) (lf 123709890896033) (lf 3195205)) (node (lf 14563877015) (lf 4362592289) (lf 136904835899561) (lf 117659287601196)) (node (lf 123708011454609) (lf 14295916691) (lf 1859763) (lf 123708011454609)) (node (lf 1433647) (lf 6107586587) (lf 8389501021) (lf 1433647))) (node (node (lf 10805715081) (lf 12819325099) (lf 15504007331) (lf 3260753)) (node (lf 1286173) (lf 125908377247941) (lf 9224444023324234498218) (lf 117660629778496)) (node (lf 1368103) (lf 48934106488855) (lf 8523800631) (lf 1368103)) (node (lf 1450033) (lf 53332555767837) (lf 8523849849) (lf 1450033))) (node (node (lf 14295441555) (lf 138551351410844) (lf 1892455) (lf 3309935)) (node (lf 10805829787) (lf 1044953874094915720) (lf 1135037413930401964) (lf 126458199326806)) (node (lf 127005875364007) (lf 66526426882133) (lf 8121147497) (lf 127005875364007)) (node (lf 483379) (lf 123709890863261) (lf 3285391) (lf 483379)))) (node (node (node (lf 1122313) (lf 105015642841255) (lf 140202699612319) (lf 3277083)) (node (lf 118209782145171) (lf 106115691372703) (lf 66527500755045) (lf 123155772080156)) (node (lf 123705863954589) (lf 184723389906960) (lf 2056437) (lf 139654620758136)) (node (lf 58827831861283) (lf 123709622493337) (lf 8255135803) (lf 58827831861283))) (node (node (lf 9887797121271134814221) (lf 106115288604825) (lf 1013431976446263456) (lf 3211591)) (node (lf 7969822190145161576584) (lf 12953575585) (lf 1925227) (lf 105565330604086)) (node (lf 441380254091886627) (lf 981902380739747986) (lf 16712114405) (lf 441380254091886627)) (node (lf 3154468903) (lf 14967070931) (lf 16980484317) (lf 3154468903))) (node (node (lf 14027071633) (lf 12953542829) (lf 57731139264581) (lf 3277151)) (node (lf 1286299) (lf 21878325319) (lf 68726792429645) (lf 136352327729216)) (node (lf 56628003282983) (lf 4353827965996922093590) (lf 113039213253971785714155574) (lf 56628003282983)) (node (lf 35737416605737) (lf 68725718491165) (lf 8523817025) (lf 35737416605737))) (node (node (lf 14228357272) (lf 35738356244511) (lf 4353927054535982596166) (lf 3219847)) (node (lf 12819095703) (lf 1794253) (lf 1648386740300103726) (lf 139652339056726)) (node (lf 26940786663433) (lf 66526426882073) (lf 136905641238713) (lf 26940786663433)) (node (lf 3691405331) (lf 139103053652125) (lf 3178761) (lf 3691405331)))) (node (node (node (lf 1188972292932182020) (lf 7010591510958326464662) (lf 1843297) (lf 3326241)) (node (lf 963870386419851410) (lf 140200551866551) (lf 1621361843598311524) (lf 100066832859176)) (node (lf 88521223381137) (lf 123159329734800) (lf 2056439) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 16711950553) (lf 16980598971) (lf 1053937981860438178))) (node (node (lf 1433745) (lf 864792845495894168) (lf 6778806307) (lf 3162443)) (node (lf 50029725442067) (lf 55531042086981) (lf 7181459499) (lf 126456051843126)) (node (lf 11476983971) (lf 48384216547396) (lf 16443547861) (lf 11476983971)) (node (lf 11879702695) (lf 1810525) (lf 4686022498755334094910) (lf 11879702695))) (node (node (lf 369322658980085779) (lf 16980074669) (lf 59380608049250) (lf 3178857)) (node (lf 1810589) (lf 15638143175) (lf 139104127639781) (lf 123159530176596)) (node (lf 56628540203047) (lf 9076798002144061571270) (lf 16712130743) (lf 56628540203047)) (node (lf 106114751783085) (lf 123709890977949) (lf 8389402689) (lf 106114751783085))) (node (node (lf 47830433718291) (lf 69823350956087) (lf 131407277777095) (lf 100065759117336)) (node (lf 18144022470681) (lf 1679437) (lf 131407344877742) (lf 138553498501216)) (node (lf 26391030841352) (lf 66526963769369) (lf 1121531563521933496) (lf 26391030841352)) (node (lf 12282388627) (lf 9298167940976408625308) (lf 3195149) (lf 12282388627)))) (node (node (node (lf 11342651529) (lf 9076653869361651826838) (lf 3579091739248066953248) (lf 3309873)) (node (lf 396334361072549896) (lf 140200551833759) (lf 16712016103) (lf 123156577386536)) (node (lf 123708011454621) (lf 5704933395) (lf 2056419) (lf 123708011454621)) (node (lf 59376849494028) (lf 1794139) (lf 16846250171) (lf 59376849494028))) (node (node (lf 1140957193) (lf 549473243359494186) (lf 15504023779) (lf 3293515)) (node (lf 10404368998033204142098) (lf 1459221259950268420) (lf 15906726059) (lf 139650191573046)) (node (lf 15369347235) (lf 9003002018649834406084) (lf 8121147479) (lf 15369347235)) (node (lf 16040452267) (lf 51133398294557) (lf 1148555360443678910) (lf 16040452267))) (node (node (lf 1728659) (lf 16980123805) (lf 15906676963) (lf 3162479)) (node (lf 4228112407) (lf 14027366537) (lf 130307497500845) (lf 138552693194836)) (node (lf 100617059377319) (lf 9076798002144061472918) (lf 16577781975) (lf 100617059377319)) (node (lf 106114751766673) (lf 123709890928845) (lf 3187075) (lf 106114751766673))) (node (node (lf 47832446984211) (lf 34638576148511) (lf 131407143526567) (lf 123155503644696)) (node (lf 35736342732825) (lf 7315496973) (lf 974899) (lf 1884262)) (node (lf 11879653543) (lf 15101272279) (lf 1121530463204868280) (lf 11879653543)) (node (lf 1499191) (lf 12913153249393756520478) (lf 3244303) (lf 1499191))))))
set_option maxRecDepth 524288 in
private def p2484916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c319463f8cca191a21ec66b087918c633586308c5b19bc3df46278cde189a2fbc66f0bed153e336854e8bf719b42fd46038cda197a2ffc66d0c59153e334854e887b195421e42ed8c7e0bb2019c603006517ee2fd80328bd717fc01940018bd60002330c3690cc121e61ba80a08f93157c3e4477384661dca1fbc55907ed20be2aa882e904b0c944124721891e1c823e1c1ed0f851dd61118774893314bc24c474f8a621d3a3a2c52f0e8920e60df8838909321240574877862a00ea43ac43308e121ce14882b290e3102421548218abe0b442414661863601f41a6463985a22082300c601006506e624a86fc809b01340dc44ed85da13b431c866f0cc121be0e2803a90db0d9c1ba867c90d7158c048821a90d3130c2e0815f10cf148c10c484f811a0d6209cc1390a55184e01985fb0cda184a1afc4f10b7d0d661ac851b06bd18862af82d106bd0a161428621006518063328600907714fc2a086b287e70fcc366442790ca1a721f9c5c70ba60edc2d1870b0de60fcc42c86e906fe213c213883a90cb1504431c4950ad920ee2e986f30b8e1c2c1db840906fe213c092883b0d050fce198836306ce0dd4374868307e6213a3dbc7b70b812186168835690bf02241ad485d908215b21f9c119024a0fca42dc5c70e15216618d833490af09443604855803e02ba429c30706060b82428c31b06ce0cd2146c28f051a00ea427c55b081210bc18183150e36170a403c367100d213626887e890970944345484980b201b23b8c1e10ee1130e2ae85170b82148c261821902c613da423c29d053e00ea2e2c08d015d170e3d585c08a2f171428b85c287eb0bc41fa484586360d3a421c4d10df90fde0b084f509090fce1fb82ef07e5210627e833490770dd419a84fd0ada12341bf883a907f0dfc217483d8f8e1ba241dc42f01ea028419d800f056a0baa41cc4c5032d20de00e81868f9f143428887ce8bbb19b42ee80008c5319ac31445f18cd617c241ac39d0956007c17548338ab2111c295477d84461df220ac35d06be0ca420a46bf8e0a152c35f48318dde153435f482f87020d6a320c64105d920b618d881e90570dcc05047f18a5e1fc2414c1e5040d209e28d833e904b0f641da4823843a086c0e087789043007c1734439887210ec38f481f878a0cd240ec3970af9206e03c80750bc120660a3821c902f0e042bc481580fa1534102481383be075c01d4811871a15e22fec5fd0065203e219846e901b08cc395480b893e15d2404c1630431201e29f856c900b15b427d84589007023c10e463b8c760bb2400c3c706691ffe046835c8833106404d47fd86e6042404d47fb872e1be23fcc233073a15e23fbc08d04351fd61c485788fe70ad419d47f1894a15d23f7c22d073615e23f6c5910e151f363d885930a42143c3e6463d82b608622f3c2ed0bce18f23f5c14d04fa080a3f4c5a90fcf140422b473782261cda3f2c08d04391f8e21f855f05a2126c24347e189221f7e0a881788fbb04840f0822f05650a1e01982870c43180433286208fb70b1c19f47d9880a1f5e19483568fab022c01d47d3864a0cfa3e8c44108c91f3e0b184868f9b1c9c160833e85370a4414d46378a060cd22efc5df0c6e0bb23e5c4a305a51f2616887870a4a121a3e3c31b06991f162c5823e8f87151c14082048f830b1423247bf8c720bb23dec55d04350a6e2c885c085330a6414d803a8f77174c37947b98812156c2e047b78a420d6a3dac29704351e9611a87a48f670c4421847b18b26165417a47af8d2601a436e47ad8bb21bca3d5c293052a00ea3d4c131030d1e9e144821a8f4b0e743d1c4ab0af91e8629687488f3f155c2bd479d8992067a2bfc39d0afb15f4286857e8f3707ec0fc80048f3314c43b947978aba0a7c10d479586120c1c2d847938b2216c23c7c7090e16164426e878e8f2316443c7c5330b611e3621984588f1714bc2bd47898b3a09323c3c2d10abe0d723c2c5530aaa0b4a3bfc3970efd1e0e148855d0b7d1e06219848f08b11dfe296857e8efb057c3bbc777051a1dee28e821e837306e43bcc0e900751dde14682168223044401d477583b2057c0c34773873a15fa3b8c1d900751dbe033876d827a0012304c1870262050a2f4c5e90c111dae17482e706020b223b4c3670ecf0c6c19b47658a5e0e74252857e8ec7156c1ad4761879a16a23afc2d1090d1d761e3837106751836337860c8eb71aac0ed86cc8eb3019c09fc13f00091d5e252857a8c3719bc30d46cf846a08bc367475580ce00123a9c39d070e1baa3a8c4d70e7512662a984990ae903b607680c48e9f15541be85788e9b00cc17685fd0cde18e23a5c219043a03bc04a47498aa215d23a3c5510aed1d162a984990aed1d0e1ca857a893b10fc24e84848e8304d439fc1f700091cf6191835a8e77136c17a473982a211c239bc12300751cd60f2872e8c0b00cc00b85fb0cda17ba283c54b08e2141c10345ed806617b43024733822a049c01d473186c615b2397c54b02a2080a396c22d0e570e54394c5310af11796196852a8bc3000401985e10cde17f22f1c0010bca178a393c3d907d60bd2392c291052e098a391c3d507ca0bd2390c43308ad1c7e00082ed0bc619ac31d471d87c216c21fac2f307e91c6e2cc859b05e91c6608e810f00751c5e162833e8e2b1bf4389c48f0dfd) (ReplayFast.packedGroup 6 0x18124cac059015d264e1cd857c8f1b12443c64991894a008616282e105ce012c010498f84d6197a4c6c07d06da244a4c5c097015d26261e9898787be0bd24c2c5510e1526061c2857c922313dc18a842f085204741fa40eb849a03ac488496f8ac2058c10c84b90e7d1d7e14481f30431115626484548a33128c2b0816305a2146424381e103b2260216bc36105ae0d6a28cc16309461d7c293851902c6128c4b74983895211923e8c2c509521f424c0c52712ff0a34435803a92fb111c002497b8656023c1b04979843a03bc10c49778b3a0a5c2df496d85e225b24bac1f701291e5e2a8803b108e1e5c0788970926714bc499497382be0a7410c463d898214aa25cc1f50c79063e0c784b892e315dc28785c092c701844b1496f8432061c00e828c8287058c0a142d9895615f40b1893105b2061a4b6c2f307e120b61b9882c92d7079c28549678a5a15da2bdc5310af51b5e4b389690dae0db436a496986e60da437149678cf619fc1b2867c92cb1804307874d017e1634120496381d602524b0c4070b3617023a5c2c905c10d561e688e683bb175c3844143843a0d5416c874b030e000c0ee8142900707dc401477b876e0cd210bc77b042d12262af84a305a2122246bc59b0ab6235a196c32d00b60ed24afc48f0ad910de21a8436843f08bc0f081d9051a00ec045821e92b715644ad47d58ac21f524aec5dd0c4a0af24adc4f5052616fa4acc229011602ba4abc45908ae0bec15e4955867e0ad422c471d8a6a1c720d4c1ad035211c24a9c21d0a521d8a4a8c43f129f14cc23248f3887e1f8c47988208f8314dc3e045018a0216a24a6c5410ad9252e2558748902314c4408494786d2251a4a4c5310aaa15ea200c64b080117860a681490bc1251e03e809c928b0b443c388f506ae000c049c0f1012521fe2a9887e9287081c239807105960d724a0c40906ae0d64290832b012603bc2e04509840e14241a7493f846615fa496c55512591d0e29887428f17129c3c5493d8aa21caa49dc0ff014124e62ab872c926f228410f49358a5e155c1158933894e15da498c22b09421f3c48f43538b820d4c10d492f8432231627588c48af712ac1c8857a925b0e14255857a88ab0ad422a492b85b6048405749298aa612142888574882b0d641ae84150a5203cc43545f5870a0b4a016c5fb0bea00b2493c31b06952496191833e92471d0410e41b180f606c4143492183ca09dc397491f8aa612842bb491d873a1fc248dc5530722202a48cc385120921f62aa887c922f01f4103490380fa240a476c8b511da155c11b491583ea0862489c1010135244612682510189045e057811700d9243e084882a921b07040e185be9217102440b851306ad065e0de819692130284483c009066d065e09b8196920b155c1138578920709dc32f47a783e61e9a480c4590a0a0cda43bc42b0862102c43b48ff87a6101c21547d5844a0a3410c821b02ce1f52459c4cd11650ff631d83fd0bd523f603d80770bc123ee27985be91f3155c11388ab0a2a086a47bc4d108ad23d62a98487090623ce0e1816891e315541c0857491df0e0443848ed894a2072475c08f06561e1a3b3c3690ecd23a62a888b491cf0da442c44b38966142a472c0b101ee032a471c373103d238613f827d0bd5237e21a845491bb1ba446dc7e30dfd1fae0f687ea919f07b403c88ce886f18ec21b85e291b3102446c461f8c3617f20eac1ed0e5d03ee30f81d4813f03ec03c809e8f7b0a443de48d986fe10aa46bc3290a552356166847291a7140c2c6858f05f21902468c1b3040d233e13f8204919b13ac26348cb83a205f240cc17b00e22062464c01301fa0282463c4e105e923160a384709187004c08280a091830be445c48bf89ba1bf245ec629057d22ee008817c85f30cd417c83369173179c32483d087530c7405c83bf07420ea245bc3a107fd22762af849b11390e8618e83a10669184e309810a902f155440b48b5872e1fc2459c43508ad22c618e83b9066922be161849b08c922060fa800480af22040cf819d0056009c02b48ad833e0674016818d0bbe17d2039c14700e2088202bc1e7031606240c6863b0c82178c2f6831f016a01cc02b48ab8aae089c2bb48a984c21a4a453c33700160bf4016427b8c620b34237427984f209ec2f548a58866124422b4643861e177c32148a3897613da450c05901291a3e08480ff0d1d227e1b98800913b0b4421f87e31137120c0e18899826205a244bc1bb09ed22562de81c50b81224e1c28891893e15f2447c07d0a9a07b440a8207069e027413f827d02a2004c446c5eb0c620b3a445c54b02a21244445441980fa0c6c1b98418911710cc23944198ca6106419a4889870a1fc2443c49f0909041e009810701410c861908056910b062c21d812e91070c7c03a805691030744012819e90ff127c43ec3850ae921ee2a9880a8a4b14941ab4825846e15e23dfc8150ca609a41fc85c08f1306242f047738992115a38bc03503c519be2a382028cdb156427884828cd713c422284c68cd307cc14b87888ccb14dc38b41e983d207ac2f14661886a142a32fc1e5040919560f282028ca7153433046518a5a1dca311c5951049000631180008c2f188c30b46118c461842305c6230c1517e631185f88be7188c2f942ed8ca60bb2019c6530065191e32986508c67)) (q (ReplayFast.packedGroup 6 0x143c2df84f50e0b1c6443b46d1816e1a2e2968708836306c432dc22713f506c605b85310132105c36b852d03ba1b420cdc6d50a9a1ac205bc539016e15e432d819b036214e405b868b0af11b46368897d0d891a2e1b18391070a153e2a7897d13e115ce25d83f10f25066e29c80b70af20e1429c80b70af206c41c8857306c6153c42083c704be066a2b9c1b10ae614e405b8579070a04ba2b9c5730a7202dc2bc865b836213fa27dc3b709f518ae2eb89f08ae706c42b9862b0a7202dc2bc83630aee123427e83850722153c2eb8335076e196a315c539016e15e440587050a920e1437745738a7202dc2528576836314e405b849f0aed035638285490ddd02de05b822b095621f44fd40b781aa0d8c27e80b70362207c2b941b1836218ac06a4573816e035427e8099036208dc2b9889f10fa27a412f868a816f06c406a8573016e1ac42a6887d0da91bee1e2862b870a0e5c4f944fb89921e4a0d8c6a1044e1b3406a81b1072e26ea0d8c0d5072e1bec06a81b113da1bcc1b188c309fa0be419a83b70212243c44f88b1121213ea2fcc5910b7913ee27d86fd0e121a4c3c984c904c2096422b86ab0d8205d445641b1836203542b9887d140d153e36d85490da913fe1c28397140106c635080d50df606c41b184fd103e11961cb86f28363089c0ff86cd087e15cc27e8363066e0ad42328363099213f417c833708ce112c2b2880b139a073c0cf800b057e18942a788c309fa0be419b8335101606740cf800b057e18ac2fc88a701fe0efc154809b00ae06c206ac09901aa08dc15189eb09fd0356405897101aa127c27f40d58d42202c4b880b713da026424f87730b46089c29c89bb140e102448c82d5085210bc4c48521105e02441058517110a0354094498988121ee44abc5bd110a211a48cc40906ae23961ac852104161ee23b9c80b12e2127c24689ed13fe1bec27e84fb0a72281c37f87090dfa22942c8845909920adc3c983b7066a0dcc37984090f720fa42de8269052e0a7434986c109ee03fc15480cb11ca12bc0e981cd01721d3237dc0b70db9196e27d86fb08ae13243c989f0816f0e444f580b709ff27dc11386cc88c327d44fe412f8d8e152436540b78722202c05b822b13f102de4ff880b12e2123405b82a313da026411b85d713d604ba0cdc68d0a921a42097c6fd140e1bcc1918919140616644c440b7901602dc115839113f102de1c889ed10161c242c88971091a02dc23089ed0b221dca05bc10913fe27ac503880b12e21234384833109f613fc35086fd0dfe246445283b707d60fb41ec84590d260bec06580cd05ea002c25789570c4a18a42ef865b016e13544ae819b029604ba503c6ff0a921ba24f5c80b13d528162048356940710243dc820b105d280637885490dc51bee37285490df527fe29c87f093eb152c4fa49fd8d6e153437349fb8d72153437449f992e212844fbc6b90a961bfa3b9c4fb0de61bf43b9871c88c3126437986ff07c21c742a48461124a1ba24f8c9f10dd927d62a486b293e71b8c2a686b493e31524381409381260d5a4f7c9ef0e2126f64de871093df175c37c49d78646275a4f6c80b0e1527ae24f89708d5f1abc2a686c68d171a2c2a6868c93d31af42a686ec93cf128c16887ce93cb097c03549e38a5a23c24f0c52d0af1277e0258051030d277611589db894215f24ecc4a10ae9274e250879e901714ec405870692330df4191853109f62552405c5430a8e1514405891912361adc365822713a5275e1bd866493a71d3c373491990161b342a186ff0a72150c2a3854513ae246427e86b90e121ba436e820d11c61bca4bec3c51081206629c8819013924664be852d0dce246435b497d8a5a127c43f88ab0d65202e2e5880a841b127c1c088eb12fa23c42be8513041a1e1a4bec2d1093e25f4243480b8e12275c2a185451016174437886e7070214e44e9480b8a8a17444058385072e1b8a405c52d0a72202a4ebc53b0e0d275638686f707021bb24e9c52d0aea274624f86fe939f051c0bc49cd917e1c224abc4fb12ad272e1ba856c8f3f08ac3cf49c98c620b324e3c071042d04de09b81688fef094c36045f18ac61fda00ac0150be217aa337c1ed0cdd25062ad894084ef079413b8814938b08cc2aa87f493870e344b849c18d4206e438349bf81be026a4dec70b0b961b324ddc5d70de526e616489b2910f154c44347e586d21f924dbc557044e1d7a3f2c31b00fa0d3a13cc543086605f4009827b04f117be2ab822d0fc917762ee85ee936b1bfc490c9210d7126ce17582e3093e0b4a4d8c1e5102926be35086fd135b124437f466f850219ba4d5c3910cc9199e0198666932708cc4c949a989a2269e2c485a890bf0cac42f49a58c02181c04242d984560b624d1c2250435268620483830855267e134826b0b821674360499d878e0c6c1b28334897f167c25f824c933714bc4554971930a15d2488c7ed0a6a0f642d84885806e2442274c3811109138e27182f109d10ea62c783a88a33088c28c490b8aa225c2479c49b11e522162aa890a910707c444241ef83de220a3e8c5370fa125ce2ae89728fff158c3ff48af887e22ba4ccc8c70d55200e2b1880292f7158c4bd491b8a62246a49ec2331279231e26c88c6917f22fc35548898aaa2222335c5990cd519b6222866c932f04dc0b54907920e) (ReplayFast.packedGroup 6 0xe2423d420d845614e410682d70736105404684890a2a17bc0af873710a912261cd822b0af111ee0b189d30a2a17ba20ac22b0a720e6c3c580d50942058c4e987430a221454377821912f2071401d84f913be0bc4164883485af02dc341420d845602dc10682d705b70e243d142d7816e19fc2e88688841b03540e0839d13b903ce0798706822f019400240f381e6045c10682d7073615f429c85790a261454385839b0a86151437f86e90bde11ec3ff42d7816e1a2433c85cb0d0d083607980b70a7214b408b881713c20e6c0e0c6890a8a19f208bc0f3016e14e4116868903c21514106867c81e714e437084890a9e03cc39987cb0dcd03ce49c853901aa0e2404685790afa105428a85130bde086c16b82db038205ac0798003022e00ea3e5c5390e6627bc2a285cb0dd91cce1c487330f2f14542bc4733871202342f7857d08f61052373c6d30a8a1b1a370c5390a5a12242bc839d0a9d122605b822d0911153e05b84898d1219e42e8867e8423000c00d811681ab03542a185450dcd078634485430d01066e20685c0816f02dc29c82110a9e12240cd853d0a8227b437088010d6e10240f046e18912153c4f6819b0422026429c86e10a721e5c41d41e18522088c2e0852312e625fc39981e110e51b8620486e10a491e5e0b1829104461b8410b8219081625d2370c1630522088c43385c0891312240cd86d78a7a1bfa292c37f1031122624487fb033512262a782110a72058c24486d7033614fc37085250d8d1b8610881630dc11cfe2ea87088dc314e4108854f0a4a1b82377c48b0f961212370c53f0baa1bb236bc6d7091308440b1854f0a7212240cd86c90a4b10241bf84a305a2149424344fd89e21114245448990161fb440580b70e1e14fc377821102c6153c27e85390912202c05b870f0a7e1bbc2a785390a6a0de4402844711d60012244c6e106ea21041db8337056a279c2d8837f09460b4424482e10fb212ec18882f48e231764366454f83361c4429e86f106ee153c2a086b713da1e5c10882230a720a4425c825f0d22040404d80710e7e086a400c8010a7a14fc37348018dd6152438047118336150435c8539042227b42a7871102c60a4411184b9100600120fec05d03f91c462a789ed0422026429c87111076058c14882230432085c29181f7012a03c42e04711842202dc29c86eb0a9a1aec0b1829104461d0410c47038bae1ad236dc43f10011b4614b81f30441084610882a30a721c4438189ed0da2066c29e854107e61b6c148883b0d6e1ac420483d3103f261c2cc84f10b791b6e151819b07e614e44b086c90f72166441f46d184221c444f686d105220a4c36d87fb8a821ae236dc0b70d761ccc2a688d90dd51b4610887110e0627b40cd853d0da21b2440f86db06ea1fec418481f8e2208444f6819b103e1b22368c53912c21b243dc859905ea10241bc86d0907f261c36e48318d22047c46c481f8812145c27a873311b11fee27e87fa8e071c44108853913da066c29e853f0a82207c35e87030dda0a4420487b90a42084a40fc5910d9210243dc829505261ccc01d8315107d206616889408ad314cc1f28568900b0c8c400c7410a551fee1e683348e231bcc3fd819b0e220dd427e88010d251fee379819b0ba608443dac25f0e111e5e3cb87028e231c4436e47978ba61bc2388c7110de50b1e16382f48e23066c2e9870903361bcc29e86ff06ee084412f86c906460dec3c3807112261a4a37dc53707d615a626d879284231a840cd856904221b3237cc1f30f691b4618884288423066c2ea821084270dfc430421193da153c0cd85410a7e14f436482130e12153c4f684090a7216443dc85bd038a153c1bf89ed0812026405b823b0336150429e86ff0d7206e437e82d10c420a7c4028211056a00ec40c8315001e0b8a109c70906fe10242c887b90dfe1ae446e82130c411b2629f86e880b30164035454f8336153c3d686c88a9f1b342ec819a89ff16740f9852a85b3176434f41b18d8e1764371419b8e0e02de0cd80b70a6214b40d88363070a153c27f41b185b227b40cd80b70a6214b428785390da206c43dc84090f5622142de46d18de61b4405b853109fa238c36e43538a1e14541a9465b8702281216cc19b0d9a281c32d83810d9a1be40cd80b70a6214b4289850f0a72196c0d887b9081220bc2de80ef038a221401d41b1940e066e0cd838505b2276c0d846f9816e14b436bc80b13790b6629c80b70a2214bc298819b036212842b8818585a2121c0c2876a836306c4449819a8363066c05b85130a22026429c85710ade06c41138944836302dc0cd852d0a26143c40580990a7208dc0d88a0304121b320d8c7110da6175c10686f8833702dc298852f0a5a1454288880b013214e40d884a10dae15f41b187fb05b20fdc3cb814303361bec42042d98a7220c40b182d9055a08623fdc6d70362128405b852f0a2a144404c85390ff60fdc4fd81438942050c2be4797894215f429c89e902871e5c0a189308ff706c425086d70afa02dc296880b0e221b4c2eb87fa8daf06c411589fa836306c43b980b70a6214b404c86d70dba1c244be86f28ee7127c40e465b816e14b4104c1dd0de506c632d89ed03621bcc04c8237016e15c42b786d10a6214e436e86e906d221041db83cd0d261dcc104829d125216ec38c842a8ee7))) (q (q (ReplayFast.packedGroup 6 0x29c2b6454989221522104c55d04111abe053898e8d33029c41444ff8aba13fa32fc0a70cbd19560538654811f158c04740f38ab603ca16dc55105b51a5e2a889e08d1b157436846898aba1be20e0c559038113f62ac84fc816f158405b465d8aa2259a0dec44b139904de0de81368a0b141419c463981fe026a2cbc071108900b6281802c800317442e580010b2e12ac4f145978002165c2da86e912061ae22dac7a50d05165e2e8852d04e20002258c39710f509e6255877e84e30e5c31c410581f20412000c6a10ba20a8c344809911da17442e5852d072e21ec2d189af04f21b042c5827103ce1bf43e286ff114a10cc258896b09d2116418e831f056e190417680010cba062c26a42798ba2172c344852d072e21ec4d7859704b21bf437f869301fe229426485b104ae0edc35588e7039e19dc2da82788d13172c29685d1072e21ec34488b50aae26d2344c5cb0a5a17441cb887b0d1a1b0413881e70d061bfc344872f0d711a3637e83b3039e14b434186ff0d121f8435c46898aae1fba342c23f0d0304b40ac45cb8b961c2202dc05b04990e9e2b0880881830e9c18f80c0820b04142fe467f8aaa0e142bc408f8656023c1ad402d918218da003c007005919f60d984708c1b18342fe45d18ba21bca33bc1cf055102fe18e831f017d0f4617c83a307a118e6255879e8c670adc19d45e58bca1c2a315c2bb066d17962f286f28bdf111c2f7461f894a1f022f7c1f9043d17962e886cc8b730304065456783f617922a7c31f066915260a888748a8b054433745399136121a274c2bb08b112a62c4896a8943007c16284a905cd127e22084c688c3155c20ac22d0af10ece12b86aa86bf096434642d987660cba16bc433092223da10fc5970a6a14aa0f0c1bd132d06c630f8190830b18cc30c412f8332050205bc447025d029e05b86d7014d02de0538541016e14e410f8185036220ec33b81e10d2d06c60d8821f0a720b640b1846108120b5c04682290706254a16cc1850d4106c6053854103621ae210ec7dd024304842e041e1870e0b4400f84a30c7219b4174830105ea10343eb41b1843e061405380b70d0606c43648291011a078435041b1814e061429f85390362023416c822902c60874401888085b30b6434c4185843e029c29f80b70a7206141af841505221a0c112849f0dd1105620a8185043e0d7c15180a70a8202dc29c883b0cee1af42048383024a21c41f986b111fe207a24fc08d0f720e0c10444898f721ba21afc0a70a8210541af86b50ba61af21afc0a70a7e105424f80b70912159c0c2821f05220894046821706be051c15981c702f1127e37185d30dd9122633f85d30d0d10560538541016e159c34186c90d72087c0c2859112b60a4411280ab0566071c04689cf042d061636681850e7e029a0c2c41505ae087c29c859108c210240c285bc88c31b2405344158d9a1eb405343f78d6a175c35e435f844a02ac0b38776843f029c29d870a842308a40b1892283c308a40b182168337166c0cd41c18b320d7a053c0a70e0d0486208803a8223006c14640d582c6087c0c340ab82420442053c0ab016e14e405380d505ae08cc0e0839b132604940f08461081213a4106c2d5085d0786119839b0af214bc2878515024a24f4148821110e6268c3c181bb011613dc01d831505e2006c4dc41c181560b5c1ce82d7046602dc05380d50a7215e428a850f13ee0a444d1878304321704046808b0386104c17984f681ab14e410681e101aa10541c4808d0af215f428a851313461ffc495828c814f0b5c11980a707122242053c49f05ae07044fd82330afa0a4405388f8838302dc0e0848907020e2433f868907ee172434341c1816e07041ce8489816e083444843f7816e083429c849f12cd08361198227041902ae0558706830b13c427a87370e462682079c59b081a16f2055c0f3016e02ac0c287a50cee152c3404185815603cc05b84a1030a19e4367854f0d5d061607980ab07ee128429c8385093221fc48d857d0a2206121fbc4a1016e14e41fb823512ce27a42be839b0bae27ca1fbc6770a9a19f2055c0f313ee03cc16b89fb0a720fdc3f180aa87ef0fdc055c2d1093e0e242be85751236144c1ae80ab0ed50fde09888f285b716442df42098a46148410d85b906b5059627a86ee828712e400240f381e61c1a097c165090d03ce079812f0456050c16d8143045602dc33c84ab016e14e44b3857d0d0e0e042444143816e050c3d2854882871e9429c822b094224d448f85110a2a0fdc0a1412f81e604bc10482d704230e04204822d011a205c28987628413281c09782d7045a1dca097c0f3016e14e4104812f0a8a19e411683890f2e08422a2c12f0a7218ac2a282110a2a1a12108c72d011a0e2411685ef04360a74423821102d51a163158539025e1a142a2462b825e02dc29c8683045a0e244f0412f825e280431580b70a9208b429c839d13c1152633e85490d011a1611687f48a9f0e242be4545816e1a1c05b84898bae19fa104c49f016e082433c822d0afd082624482088a87006c01d4489816e14e42968577045a1a0a23dc2bf059e17fc31240f381e61c2c2a386b8882b1afc2a185470d6d083634485470ced03ce05b853901e6083438786850a86151411487010dd6058c0468922841b02dc10686790da6150c2a286cb0d8e) (ReplayFast.packedGroup 6 0x1e8a048c18f0f460cc4151809904e21a4c37f86a111d21bf445285a711ce1ba4106811d108e02443dc420d870223c4204820d05490d7e45e864c854b157440b83810812239432d4221823a211a0c7c7a3031e26ec151809901b6205c1c08733046d063e0ab8985008a0a8c04c813b0e06175c37889b101a21cd413b869e82770e5c3a484250af1036e35c80450dc103462eb86e281830a5c10c40858ef616c2022c1f104d2055c1988099014e03443f683af130a14b416d85c109d60fe4022834106360da41d8813b02121ff404280c1065e1b041368335121202844ce83b707860ee41a587930992036c0c7801311521a520c7c3690bda23f43a6888d11a610ec0c7413b854e04ea060c5c105b603044b180f104ae19a404a8003107104ee022836902ae0ebc4c2826901a20c6c1a0852d066a02841db800f0ece1e4c15a86f305b612ec4b082f5060a0e5c4d940db8546066413180c7000e067c02181cf0c0903062e082db0a5a07cc344868d045604ec12b8221107211fc3bf4085808a0c6c053836902ae0ebc4c2826901a21fb42e083f9069a01f435c4045854e0ebc04286c104de09b406081ff02ae261413480d10fda17041fc852d06be0dcc48787fd008a0edc1e383c30f26132445480db0d4e0cbc003869d039e067a06dc26905b612ec360852d081a1d4427280db133101162a7841f008a269206dc26f04da0a8c0cc8263054a036a1afc1570fda0d7c24486e287df0f94270879286bf055c3f682f78f721bca06dc0c705ee0fbc003879d0f25021637482a30662055c13480d10fda0ebc060835f08f614b44c282590b820b6c206808505ee15cc17a408584d203441d780c109fe0dcc0ab87ed130a09641af81ff0b820fe434983c70a9e036c3fe80a1083e021402286070c7e0c3a27fc157075e09a406887ed05460cc4060835f0de611ee296898504b2170416d80990f722584205878b05ea11ec1f2879506c61e4c3d983050252011c4d9447b8a5a1ee44b082f507ca1e543c980a1060a0e5c00789b2818303043a186c0818303440ab82690fda0d7c06086b886bf03fc2f787b906bd030615180d1075e11ec0ab87ed04d2122406881570fda0ebc4c2827304ea028411e82690b820fe412c86f301821a4a240c79509b62542060c3c7113e08ec20f80c1008a183223dc09906c61a5c3d08425895608da1d7c2a7075e0da40ab80d10fda029c13487370e0e1ae42ae85c107f21eb4050800f124e1d9c2b682cb056a1234172842505cd0ebe37483af0bb21c1a1d7c26902ae03443f687b90f5a1bd2068c0d10e110cbe11584ab0cb908862ae85c1065e08820dfc4c5037e13da197c90d02d604ee001813b0a560ebc19744398d421594246849313821bfc22084f110410cde0a5888285b31bb43dc86f684770f1c06540d181a207c60ab870a81a326ec0f8855d04d20a8c04c80a70baa0a9c06885230b02167436082d906360da4473896b12120be404d83bd00e201dc10d822104760da404d8077086e23a437e423b847610e40b1870085b303440f885a304d20cc415180990f461ba4048c5210a1e1574204838111e2196c3cf8517105e11dc44280910e360b541f38129085d03460f8855d04d2258415380a706621ee42e085bf07f2102c244831b06d20d3403887a3066e069c13686c10d121a34115803b090207840b5847b0cd2000c09d82f105b203b406884ff0e3215c443b448188f21204050800f072e1b3a23dc40b007608ac0f0816b0cd2000c09d82f501da0f9c38c8776866f09a40f884890aba17041fc80a7054e0da418d834d00ee01c43cb840b02ae1f2c2c4896b066a24241de83c9086e249c19b843908f51f2e2ae81ff0d820a1c346803d121a00ea3d1c5d50e0d1e7e204838111e2196c16a84288eef0c4c21885710eee13fa3cbc0e307611dce11587728f171314260877f8cd20b6427f40db81b626fa3bbc05f065d1dce255881c83e317540f8874384d61ae20f8c1f113750ec606f834c83e31b042ce826902ae0a9c0f88985076107c635d81f10e6f0da438ec07d01350ec613486b90f72267c37483f90ca503b61d880ec8daf20e42df44b98aba12e22cfc4c5032d07c63dc86ea832b16743dc418b83e2062c3e240d183f20f5c17a859f032a034412641578b9e00020aac203040a055c0aa881a8003000438345d1872226422e5c33f05830b0417a4277895621f2000c5d1014e00042e582770dae1b7213bc5cb0a5a1c74255827113c609da370c9b10dd109de37086b904ee1ba238ec3970b9614b443d80a7000226bc35086dd0dfa1bfc1f0843312aa1484369871c8e67154c4ec470f8dd226c435c45ef84b21a3a10fc5ef043e07ec00242678546099a37cc0c700d507a605381e90a151b8613c8706894f129c2be46d787c222d428d89aa84f31a0c2d982a30bca1b5c11a82790b951b5e36b86e10dcd06c60e781d303611b9e48d86fe8dc31a0c36b893912421a8236dc7350d711b5e05380010db91b4e26488a48da3037402a89a480df031c03742d980c60b62367c31505d117a630c85e901051a160f6858b0d0a19ba15cc2b906751b2e05384a881ab158406a46b78a6e1ada108c561042115262a5854884f7029c13d46c9814e142a10ec55b04391afe053896a81ab088c06a4007807e001a1a9c50d06a51ade2b086da8d6b)) (q (ReplayFast.packedGroup 6 0x246076824c80ef15742ce86d70cd1011e3508077012216cc3838085130a03bc042826103961ae4023869280ef1a84383808501a207ec1158077041907ee383822b00ee26ea068c0d10d8207ec35c86af027701f437440d182760214383820b071a0d8c0fd83f70d1e1c7406886ec84171c1c0428531129507ee383820b0109016e0fd805a841714c413b41f1818a19a20f4c3b70046033209dc25501231a84383808501221574077c22b0af50246350813b0e0e024434986b901de011e023898d0dd1011e04285b30956011c37941cb86fa12ac3d0416f8616139a09dc26701230244383813b065e1a8209dc6a103ba0244383822b005a01ca048c6b901221c1c1518099010a0964360826b027608dc3a789b10d3904ee13586e101df14b413b40db84d626c2048c1dd0e0e1bcc2d989850546026404285310275021601686dc80ef16cc4c2881080e716cc4c286dd009b204437940478a62270a022c0a710c500b60f88047009a021405380450e7e14cc37e85a3063617641ba8073052e211c01e802d0d8101ce039804d008e021405380450e7e14cc1ba85650a1e14342e083f90dfe249c2b682cb091a1f3c4e04073809a011c053873f0a6605bc37e402d8c561da42b6844f092a1afc469802d0be6005c49d4045808a1ba2023c047009a1a2c38340479376029c022804d0f460214374831b06d202440398467008e0a5c36084a9066a18ac21a83bd079210dc31d80770c620b3c422404786d20c6c29780a70a1e143428a83310b8216fc1fc840b09ea0d3449382ff00e20b2c10d856f0ae20c5417082e90592011c429887680e7024405380450dd20da418d804d0a5e1dcc4d78073053a0a5c36084a9066a10cc1db83cd072e1c14348407386d20c6c053850f0a1a17042df83f909d61bfc219850d0a2a01ca048c04d0a5e1bf2042c04501b501ce1a6807308e1011602287ad008a01341ba873f0a66029c204808504890116077804d008a074c106404581de0134022840901220214287850d0662072c0e9c52d0e0d072e2048417068227544ab82d8812310240e5865f00e202420e5c6bb0a5a1af20b7c37512bd03be4dd85a3009a144c287850d008a0cc420487a30f72196c1c0882f01de16f403881c50076221423b857d0416197c35c40bf8a2614341ad85f506c10246289850d017d0216289850d042501360488085009a1bcc047c99d0dd1013604781ff009a02440f481cb06820dcc07f804505521a840e981cd02de18e20f4c0850de5072e115892c82df1b4411d408f808a1c3c0ab840f0099021602684b1011e0da4374804d011e0d8c0428157130a23a43a4848d054a1024165816f0e1217e427586ff0dfa029c407416f809a102404783630e92021415282d508520edc16588e9091a024405380ff008a055c37f86fd08661fa42d284cb08de116427482a9035a13bc19981e90cc5023e02684b102de0c6c04781cb04e21bfc35086fd066a13ec45242718e1205bc1aa8090839723a4026416f8dd20134042808f11d2024415282cb135e03fc02286ff0d421bf4053893b086611cc0b782a8811f0214138804c810b026415181570772013624480850e0e0dd40e5808f0dd201341db8858809b02142ae870703960a8402683a30f26068c04880c70e490e8e4b081c105e90136042870703960a8404786e90a7e0c6c0ab87ed06ea157404880c7054615a41f283ef0f260c141e88163074601c41a683f90b8210b4251884704160134023818687a327042b643a382c61a3413142ff8aba00ec42384f50b7d0a8604786e902ae1fb415085b1076e2142150c1570fda157415085c10b7a0a7445142a1880e0ec43898806848b1c542b6408f82ae1fb42ae8091018e10243dc85bd053e0a5c04784f1048a0bd41ea8329076a030c0fb897b08fa235a122c1570fda1ee41f78724811f055c3f687b9053a157420485bd06ea1bfc27b853d0ada1c5421c837f011e1db2110c0cd05fe16a2042c045010a1c3a07cc46d0ad90216383837502ae0a8c04c855b0812072c3f687b90bf2071411082a101de02142788723087502160ab87ed0f7210242ad85f9038a0dd427b80f909760212110c7b90812156c2fc81c50442149427b4221897613042d88245076e14ac18c833483971e8c38440f9863202fe1bf835a81231a4c048847b04b208842d183a30d820f44197826112d2079c02280bf02121ff448788b10552010c07c831b00ee01ec17c89650396073434a40f98d4e19dc34e40bf808a1aa434f88c30cee03e405f43d184c2011435586f3021219dc13b86a087471224110c2210d2502fe0f3802d047e09040c486010c1e192405f83d106690886048815704b2105c23d80a70fda168c02284ff0d82079c11086e906360da41d188e684430fa43dc822111dd13fe12c8417014e168c27f86c10e0e1ba40f3837510a20c6c1d1c2f9005a142c11f8241096e0e8c45c402d8b1a163c01644ff87d21fb43dc829d0e32236223dc04508f61c3a1e1c3c30c6511ee23d8157081f0a8c4c28099081d11ee0ab8091008a0a8c349847b09131eb4383447b8fda0fa412c870f0877156c3dc840911b203a42fc81c5054110960f281e70d59103e1c2827710490ee64c2813a87631d4437e43af81d20a82048c0910e1108360ee86f6812302444dd418f881e1702048c0910962) (q (ReplayFast.packedGroup 6 0xf4e1e986f2824b0494379437986f21bca1c1c3830de50dfe1bf86f287330e64379431386261bca18ac3150de5108e21186f28817102c3794407880e1bca204c4090de50f7e1ef86f287cf0f9c37943e587ca1bca188c3110de50f8e1f186f28237046c379411d823a1bca1f4c3e90de5108621086f2871f0e3c37943e187c21bca1cdc39b0de50e061c086f2871b0e34379411f823e1bca1c5c38b0de5181e26b87c088ff14cc23f460389de0b4424345ff814e272a049c9d1070a21f428885130125179627b85c08ad3052c31788d48127155416885690006024a0c7c59b031d172e256875e861f07b418740d58946007c06a43078a5e0e743ab419b8ab6066a181c30706060baa2c0c23313a215fa2afc9850351146e21f852a89cf02e406544e382da011a044c2d1011112fe1bd84fa831f1eac0c7803a88ff136c2af43cb8a6a1c9c2e543a38bca0c9c3b6439783160e5a1cac0ab015d07d622384ad03ea14aa1b0c55d12ed0ae61e582b8830f08bc05382690cbe080c038814705261eac0558019015e061c1b1848d0d690d7629984d70f250c26045821685ff0e742fa425b873a1262125c2c3094a253a11ac4d70882187a115c73503570a043fb41a9846224ca0cbc16d0aca08c411a86cd0d060004023870a832b096c35540ed86620e4436e823112921ba407685570d7201f434184ab07f903b61188728812b01a434140738d42160403986a100ef160421984e9002b05440f280a7040e1cd406f87e102f606ac021801480e7054421980a70d32222c0bc807d00f20b3431a81a902f6004c2f6406385960b443f286e880c31c1c1ca868280b71b04366824f04a60944384869300b6018436e83cd00c60ef403b86e880c71c2427184c90e0e16a431b83630fe1018602d86cd0d82094c1288693049e138c14580610d721674198853700c61c1c49e85bf0d0612ec0b784e7060a0c2411586e9131a1bcc039838d056210c2031c6cd0d82094c384806300ef06543dd40638d9a1b0414580610d72016c129870904a21a4c127859d0b661ba403185d30d0616fc37984bb024a0e3c0b784e7060a10c202dc6cd0d82094c38482510d26156c2a886e90e0e0ef436e86cd0b661b0414580610d72094c12887090d26156c37485510e0e018c34185d30de6146c28e824f09c60e3c332816f097e1b34360828b0976145c360824b0d9a0944145859d00b603b2031c1e5014e02644d8807d06de0d8407e80f705fd018636681f300c6018425f406384a61c24127855d0b3a018433481970ebe1a344db82250e0e170403b85d301e2000c379819501290186128855d0b3a018407685c080c30944349824f04a6138c384855d03e616742648063074601843468689044e16fc48687070bf211fc2e9852b0de614dc0ca86dd10da17fa049c09306b917fe1e686370b51119e2338896837f119c0df416582ca1bfa150c4670541078623381e08bf3119c45140bf88ce02fa240c4810dfd087e10f86fe8beb21ec37f43a7874e1bfa29cc5390dfd17ce2338800893b127437f45ef92de1bfa0e0c1c10dfd13f627e86fe8bcb1adc37f40b7816e1bfa06ac0d50dfd084610886fe8b8b1bbc37f45a78c421bfa2c7c8870dfd160623389ac8ae7119c4d745198a321bfa2b8c95b0dfd15be41086fe8ad323d437f45618faa1bfa2afc8af0dfd156643f86fe8aa719ac37f454f8cda1bfa29fc89d0dfd149641986fe89ff1f2437f44fb8f0e1bfa24cc4990dfd059e0b386fe82c3058437f415d82ba1bfa168c2d10dfd11e623c86fe89eb13d437f44f189e21bfa223c4470dfd058e0b186fe89ef156437f44ef8abe1bfa258c5530dfd128e25186fe895b158437f449b89361bfa0b5c46702d512a623384f68917122c37f4485890a1bfa243c4870dfd120e24186fe8943119c38a447f88fe1bfa222c4450dfd10fe21f86fe85a7119c169448988ce12b223ec7450dfd0616249894c82b30b3c0c2815888f709a432f447782ae1fb2239c36f0e3910ee00f808d081e1df4055429b8aba0a6a075c08701d510e611a8932815302ac054877c886f0e4c250440f870e1712090c55b0f560482121c1e704850ff6119879887ef125412241ef816a07ba1f7c07901ee026a0cac28b03290f6e0b9809c806b00d4024898a87a302c412043bd879a21421dcc9850b810ed600180cf00d50ca619483570fb210342f2432b814e079c2c5850a81130cac044835c87470a4404389a2872f162c12087c5016202d43c443958f4a1b74119872b1272154c37f86b90e6a1a82041c2070406037c04143618dd21c74341434d8b3218f42df434b849e1b02199c50d104d0bf62cc88fa829f1ad4082c36f0dd10396269819f05fa117205dc1cf005a029c2198491114a11640be88b3117605e417d8013029e052c4ae82bd0c4a189c31485ff0c0613bc23782cd0bf6041447e83fd04de02ec072432f8202107a187c5890a150bfe468828483c3143c288814703c2233423842d98c8a0c3c20f42c987220e5c4b642a5800601aa060c55d01810a8633481e10d1909c61c885d10f0a1fc2133c3950d2d09161bb856c84770bbc17984e484570df44924213869a0d2c040888c82cb05840b241d584d60752106c1cf0d41082e19283db0b360ed20fdc1311229072e13f80e181c2197a077c12301561792068c66709dd) (ReplayFast.packedGroup 6 0x30e488862309ca0cb406980e704ae030a09ec5cf0e161cfc3f685d9005a0d9c34186e902260bdc43780f28257191c04a840b0812101c01d86e906ce0dbc36e868300ce0c0403483cb000a231c062852904c60a640c9824c812b0d8c0278409080e1ba417a836f06261a0c091843080cb033c2e7870b0e7e1fb42ec80a705e601940cc88c702ca1ae404a856d06c60c0436e802d06ce1a0c374811d881203a442382f681d3048c18a842e812b15742b2848d094227042a7844509e2058c16885c480cb033c37e85cf0e161cfc3f685d90546029c0328263012a09a439282990d72079432f820301d201c40a3811d0d6a1234250844509ee13c4242411d814e15ac08e86e90ab610242de835909d613c4165880e823b1ae44d883670d061b7409183e1017b0c5421840958dfa029c17b81c10dd21284390856d09920d9c18086dc80cb02f406785cf0e161cfc3f685d9014e096436080e900ca0bdc0e086e9094202542b640e98bb2036e1cc838b010901960f385d90e7e0fa42e7870b0fda03a4374811d085610c41fc840b062a09a40f3816d014e211c01d86b9034e036c101868300d2019436e800506ce249c09586b508da056208ec269023a046c4238683102a1ae2074c55b081210ac02785bd01d213cc01d409586ce0dbc04a86dc817b033c37e86ab0b9e1c2c39f87ed0bb2029c2b286a1138208342b6817d06c6003c09f8269027a0aa406383e904b203d4360842b017a102426486e90f260d9c29a86dc827f1bf42b282f703820b4c2448781056a0b9a09ec2a304c61a84355820d138205e40a382690492091c154844509ee13f4278855301ea12142d782d50861033e2e7870b0e7e1fb42ec8533019e1d442d883b707ca0f841f482f50dba110401686830732082c1b386e90ab6102417b885f0b7a13c409f8005049204f4350424984d21c9436d420b814e11dc246856c819f1cfc2e7870b0baa176415183d50f1e092413183d5080e033c36e802d0d06046c1cc842a819f101c067820a84931cfc2e787ed0bb20f54385840704b21a4c23186dd064a188c12485c105ee157437486b90a0a1a0c07f847288c71cfc29985cf0fda17641ea870b0f26101c01686830cee0a642f285c105ee157437482d30d720d9c3368185091a118c350801f07320b9a33bc02d0d061cfc2e785d907aa1c2c2038399009d19b639f85cf0fda17641ea870b080e00b434185410cda1b042b6836306ce013c374829905ed19b639f85cf0bb20f54385840702ca06641518541047a098c08d8731085517962e787ed0bca1c2a042c0850d050576223815d0c05103e0a3848d09d611ac277840e8b97180c2d384c1828e01c434c416582ca1ba435581e50a82173c2ec85d50e7e1fb4385855b08120bdc2de826909d6071432f865500e2051c2e583b707c20f941ea86dd05ea266401684f109821a0c39783830d420d641ad82cb0a260c643bd83390ad60ad423789830cd710cc37e45cb8e1610243c784ff0ada0d8c0278779085513fe24684a106fe13fa0b2c3410bb2173c2ea873f0fda1c2c2e586dd06ce0c6c016868307321dec01686830a8215b438586ab0cd22664335842b08161c2c3f685650f1e16c421884a113821444286831502ca00ea335c02d0d0615042b6870b0fda1594091811300760cd41db878f0b6212844e085110a1a0592334c70b0fda0f54203878f0856013c250811309ee225401d45cb8d56098429a83e104ae16c4360899901b6101c3118683071e019c2158113018516563b784a08a0b0e4c33243ef824a0aca142c09b0b2a0272100c22302c6172a0d9c20103660fbc04e809b00820a12274c2bb0a0a13a2207c43f090900de207808d006e208a180c53507c216c2174c2e906020b9a333c52f08fa0bfc11b466386c223144db42118422021c3b646318332098a233c4670c621dc232ec11d0075191e1ea83e505e918661f285b08c1b12ac232857c874b07b42c5860d048218641d2864707fd196e05a80b90e3d192614f840b0b810d5e20483568c8b0454093803a81cb0e6c2be40bd8fce079c0be819d033e117407280090312001c01f826f115a02f4120463f86de1b5231ec08d044a0494057874100360a342f84405880a0d5a309c32507a61992307c2bd0c5218ea2d6c4650fe116ae05381e7119e106440a8737128e09f42cac0410c2511de3f9894e858f0e6c2bc424b8b2a164c17a82c70b56147c12542c7858e11dc36642c78e0e164c2ca863d05ea16b43f682c708fe124c36e853b0ada272c2e683630d060c44307463d8c7a1a820a0c003028118f63d885ab0a3e14cc31cc2c3130500e601c8716858f164c2ca82c70c72129438385950a42164c1e585cd0fd918e62ca85930a3e1cec4a74637822a00ea319c315024e10ba318c40b0a2d18be168837f05c118ae1ef84308c4b126c21f87c0809f10ac02784288c430e042bc461f8732183e092843082ab152c0aa460d85021a12109c54d042506c60e681b087970e2c1e5443b844e21ca044c38701110ee62d983b8882f089421d40ef87161f3201bc03701dd0fc620b83f0862f105c18b4413882e104a217c42f0de510b621686f2885710ac379442988521bca218c4310de5048e09186f2824f049c379410f821e1bca089c1130de5045608a86f2880b101437943d787ae1bca1eac3d50de5))))) (q (q (q (ReplayFast.packedGroup 6 0x83a017c6010c2a0432014c00d03720034032800d028e05442468029005e1b7421f854110b613dc24384850ba613d427884f70d9a018c34180d307320d9417a402f80ca216c366843f0f8213dc24284f109ea00bc35584df05ea174c177402f8b4606640b785d307160252014c151087e00bc0068171091a1c2404e86dd00520194366805b099206f4129825f0d82050c349405b86ce092c29982890b6100a60a8847f001a1c2c246843f028e13dc24284f105ea0e7c27a8487059600bc04e86dd06ce0c6c12585330a8205c40a681ff00ca1b3412e8359031e1aac264805b007a084c422819f033a072c03f818d0bc200a43a6409d849610fc0ff87c10ea20c9417785cd0e1613dc107821f072900be006814702a20f92006c70702a2003424c8363089610041818173029a027c08385fb0cae125a006c40107fe0c0c04c870702e605440ff816d082a0ffc1818173029a1b741b988b1014202741e1809f020e040403a874d0bfa178421a85f70576116c00684cd005d105636c894701261b92200c70708ca1c1c1ff86dd02a2029c18184b1091a051c2ba851100c6121a1ffc70702a21b9a1f5c70b0743000436643038e0e123418180010d0624fc366430386061c2a0a1c28102850d2631d84ed0bce10f42db864f06560d241ff41438286067a069c39901a60b0c18883a105d50c0e181870684c3098435543e988ca1262181c3e90546054418181ff02da199a1f4c3030e0e0fa40a8814711b61ba40a8852f09ee051c246843f090e1d1c11986e705961b7405387e50d050fa60a8814711b61b1c29785f507220e7423286c5083219e21acc3590b610e86217840b0a850d962cd840707410c0e38386fd02a213dc246814703fe0fa4288850f0a6214b424384850c061b7416584f109ea1ba44fd831b0fca1a0c2c0839d0d9a0fac1fc892706ca034c203840b05ea150c188830308610fae384839d03ba034c2158299076e1b042c486cb089a16a21f4c48d07d221f437443e982a20fac1f486cc87d713dc3fc86e702b21a0c20c86dc87d31b9c17f808484ab095435543e591ba06e21c2c38505a2274427d84c1090d0f762a5894287b3045c1d3432d865a1aaa1eac399024a150c42443cb845e0fba088c13d075a170201bc08d0a1a145411289a30f7a044401b43b983da0a043e243818aaa0e042ba43af8462129a1aec2f105e60d7412f83f084af102c12b413f827e104a027c40707a6013c42385c0875b102c3b8424f849e1aaa14cc2990b810eae4e485ea874318cc2e14359875a092c129835909ee083c1cac13503f90d6624d82f3087e0d6429f856f0c06058427c435987b20f541ee83578d26023e04786dc867b0974355432d849e097436141b5836a19f2087c10f0cb90c262de85bf052a104a183c37f08120bdc31987aa812b1914215843108160252177c38b0c250a66074829885c712d4259427584ea081215ec2bd001202820fcc44303f214aa16ac4f709050a3e2a084930e710a261db820a84c7092c107411782c6128c08b42578ee204f2124c0a70e620cfa123c3eb0b6108a60a3887502c508561bc892482bb128c0ae420f8a66146a0e0c1510d31069e252899a832701f434c4183846218320c0c531071a15d20b2c531071a24120afc2910772145c29185990952070c10c415b87b21f4a0acc4650be9050e013802503da0e5a09fc2f3095104f609e8637056504f609382b282630acc08f826481e31ef4078829a8247111c002411784460a3c1468771106d039e1ea842c81ab0b2c2cb40ab85f20e84316840081531d042f840a58aba028e1cd84148033028c0528018814702ac11480e70ee204f406a80a9027e1594051811681ab02a409f808701aa0cc4036812502460a3406b80bc815302a4055822901ce1dc409e85650732045e1598291022502ae0558215041e0a24148822902fe060c0ad80d5066204c43048117027a1594036805f04ca092c299852b0226117c22086470b6104c609e825d0257216c38440ab82be02ac09840d581aa04ac36e413182fe08a4159412b8eaa08a409887a90ee2039e147830881ab04f42b286dd00ce039c06a81430225035606a841705a60e4c1718125062a04aa09fc229027d050e11482910aba050a073c22900ce0e4c00282dd02b2039c14884b881cf039c09e4159824a0cf4218413d827a1c1a09fc77d072904f62ab80d50452007c20b84ab0af60c1c1ce82d30ed504ae1468122803308a40c08019051a085a094c01f073202ba091c229056625643b8411b8756104a089c70701cf173438540db86f20c8c2ad835681a7048c089803a819f0c9c00240c38dfa0ec43c84095862a00ea032c5d901b6033c0328095014e1cfc2b68565138212342ec86470b9e1c2c3f682a301860fe42058409080e1ba417a80e70dba14d41808795060a0bac218801f003a034c09440e7814e249c3b4856d05960ad4246831105c1030e2ec873f00ca191c2e7870b0fda0a8c027842b0852030c17a83050f2614342de85c1108e0a640e283ae8187176439f80650c8e10ac02780cf0b9e1c2c3f682a305de030c36e802d0d06046c07384e504c61e4c14c850d0b81039e0678065012a1cfc2ea85d90b9e029c334856c81870bbc3f680c2812b176439f86470b9e1c2c3f682a306c60254095842b08520c4417a813d0dba) (ReplayFast.packedGroup 6 0x17fc1f983bd0d061ba4092838301d9016e05b87070dba038c35c80190d06016c06a81690bfd035605b870701c6006434183750446149c28e80a7139612342508163022e146410b848701aa1ba202dc6b90e821b7435c8153012a1a4c07180190d0602dc3838375044605fc1e381b70e12173419a83570e160c642b1829112e603c40ad805a836f1ae40bf81a9816e06262e9870682ff1b0407180950d26006434180b70e0e0dd40cb870b0256162c12e86ab03ce0ea40bf8269051a08fc120803d031a0624058839705721d320bfc0e300321a0c05b8707032e1c2c29d89cb091a088c0bf813d05661dd407a800f10f105fe0718223074e006434180b70e0e1b0429d89cb06ea1dc443586e906360cac234834f02fe271a0cbc223052225cc12b84c282a702dc38380e3032e14cc38485d302a6216a0cbc0e30a2a02dc38380190d0605a40cb81530e1614ec4e541538a1e143428a82230522054a0cbc0b70e0e038c28a81690dfa088c287850d02261e0c14884eb074e086429e822882d3088c25083d882bb0574374413186f21d8a04ac0b70e0e03043da80b70e0e216c0b480950d06031c05b8707032e04c436e802d0d9a09440ca86c10332097c38485d307e606dc35c85ab035104c605b87070182215c05b870704be1c240cb8169012a1a0c11e81950332174c1f1811d0dd206dc35c807d08f605a412f823d0e1206540cc80b70e0e174c1f1819702621dc420581d9871610aa0dbc2910aba21a41d68130832f02dc38381970e12019436685d3023d065e05b870700ca097c366416981c61ed40cb86c101c6025434181690dba02dc38382230d720a8c06383f30ba616ac08f885b03531ba4204837f0855065e12880e282d3038c12880e304be1b0407182230d72079405b8707014e0a8c04a8683018e1c2446785d310b60f8c08f811d0dd201f41b7881504fa0a1208ec37901db102421540e38d9a036e05b80d780ca1c1a04ac0b70e0e025411780c180ca1b3204ac0b70e0e019436680950ba61ed204ac0c1016e1c1c03286cd00321ae408c80d704a21b04094839900e21f0c385809503b20fba060c0b70e0e019436680190d72079412f82ad0e12061c42d40b7816e1b342b283eb09c616d205bc5b5016e030407686fd01b60474384852d01c5047605b80c1032e0d5437484ab130103b62b280b70006030206dc1970c1903060cb86930c1a1ed412886c1016e0f144d385c90abe210c0ca40b78dba065c06080b70d82065c12987090b92183205bc6dd016e1ae40cb85570af502de36e8197016e03064c2857a816f1b7414080ed0cbd024636680910d7202dc38382330006267437e86e9071215f4255807313a1024636680b701221c1a05bc7070466031c1cd80c10aae006448289e10d4214bc38480b70df903063838233073615f406084a50df9030635c8233073615f44e887a500e502de3838233073615f4198863d13a21ba4219831b016e1c2c2c182d70d921aac0f3834a816f08cc1cd857d13a2155c2bc8515024a0a440af843b0432102c0db83d48123155c4ce86e9006e1fe2001c7070a5e000c36680910e12084c34189c50dd226741cd83af016d024600186cd0e0e024434183550dd215540d480b700071c1c000802d0d06261421c8002816f1a84383852f0d9a02dc38482130d0608cc4e2847d0dd226741cd8579120a261435c854501b502de048868306aa087a048c6cd04661d92001c39d0aca00044c287f10aca00044c282a307d60e7406386fd018227443d08709079a02dc374899d06360ce42bf82ff056a08b428885150a1e1ae4001858f09ea047427886c101220a6208ec9a708a21b2a048c39d0816101c01d854305ea0c4c4d94003828e04dc486865502d209a4135899f0006024436040b785a20224194854f05ea0ba4091800505aa121c05b81c30d72150c20885ca81831a8437e85650002261415183eb073a10cc03988a50d72132411686970e120304374808d0412175c08e40c1845a15cc053899d0636029436585150a1e1b040608361121a078425442138e0e084c4ce821f91121ba2109c7070a5a168c2328889120a0ebc37486b90d420da418d888f01b5038e4ce86e904ee19fc2ac822700e61ae2070c0e301c106e6168853882bb13bc044815d000905ce0e880d080ab015438581e502a21504103872f01be0a0c0b9834102a2124c2a0847502f205ec02183aa81b71fdc384405581b601540f28173070605442a0855b0812081c397807104d21eda0b9c6e9092615040a881850d320d1c23a417186ce0612041c493100d01560c2841b083a0dac1b880db02a2124c2a08475059a18d430586dd03ca02640a8854100d21a4c103808300aa032a06dc4930a821a0c0b8824501b505c60a8849300fa141a06dc1730d06124c2a081b910b6272c2ea86dd0d9a036c169817113ad083e1ef871a81b7036c37440fb806603ea0dec3e113ad06e60b981b909261a0c2a081bd13961b7a0e5c8c9066a0be41df874c837b05cc12586830dba1ba401686cd060e08ac38541b9831e1c220cec3df05e9063e1f089d70dd105ce335828e82e30f7c38d830682b716442e085bf095217e417882f3069a16c41f883230825054e4b981108287045c2f7410d8a6a056a069c38b0cc9027e13e81530ca9018e37286eb084e1aca02dc4f70b22)) (q (ReplayFast.packedGroup 6 0x5c05b870700ca1b3411780250e1201e42ce828b0ba613dc2b8811080f302dc42d870680b702dc38380650d9a016c3848253002d016e02d8683016e1c1c03286cd01361c8437e801700f21c2c2ce828b0129026e02d8683016e1c1c03286cd045e005c03c870b0516026c26885d30eb60fba04dc017016e1c1c03286cd00f21c2c145859d00b61a0c37e80958ba60bdc06a82d3086e1b7203cc0b700eb171c383405b816e1c1c0128709002e17542e9885b0b8e1b342ce828b05ee1ba401f81f3032d00fe05b870706de02543498017047a1ae44d8807d03661a62012c01701b6007e12986cc802f025405b870701c6005c012803f003e1ae411185d30b9a1c243858535052215744b980f102b60e9a00fc0b70e0e029c01f8025002e0254349801f00b60ddc08085d30b9a1c74384870b0dd214d42c883230ab6091429584a108821c9c4eb405b816e1c1c012805b00d7174c384405b803e02dc0128113002e1a0c02d80b70b2a1c1a02dc591002e14d405b8707014e00fc012856d06c60dac3b786e90dfa0c8c2ad84330a56255439384490ea9007e05b8707004a174c089870900b61a0c00f80b70e0e029c012856d06d6057200fc0e30b22005c29a84f7004a12340358323064a0c24278872705ea16c43ca8305003e0e4c175406b802e14d42c8803f0a4a1d5202dc0b70e0e009400b80950d260ddc080871d01361ba40388059864612fa01fc13500ba0012012c0e3004a1ae400c8095007e07dc035403f81c6009435c8017016e1c1c0cb805900b600fc0b480cf01a500fe07180250d72006434180b70e0e1c2c29d80170ada0dbc374803f0a31016e0718019012a0a9202cc0b70e0e038c01286b9032e1c2c00b83e10057171c3844025816e1c1c360809503da005c07180250d0608bc09280590e1600ac3e1405980b2061c1e54059824a0e3c0ed877104ca102c1f0842a804b02dc38386c103da02543498541002e233c012870b00b2016c374881500fa1c74134820701ea03f403a827d0bd901d637480b70e0e15b4071870b002e0a8c36086350ce6176c2c4807507f20d4423682ce80eb145c0ec80b70e0e0edc1e983df0b520bd426484f10fa2128202dc323081204c4038865f013609a407a82f7041e047202cc099002e025405b870706de1ba4191840900b204c2012c0b70e0e1b042a080170b660a0433787c3136201c437483790646009427d803f8dd20c8c1bc8707025615ac0c7853507c203bc37e85b1067e10cc22a4025828e16cc2b6812b037a13fa00bc0e305461b0404a8693016e1c1c0b686dd00b615040f6802500ea01e41ba85ff119e0ea400b803f013e162c140866f0f8626c40a380710dd20e9427f840f0b6d027e38482a30e161fb42ed84f70ae21efc33886e90c0200f4090403f83da09f410181af077208fc2ed85030b1a19c417c85e6802f150446781ef078e1d74080882b019a002401f8605002e027c2ee407980ea1c2405b87070dba1b0402d81ed012a1a4c01280e30d0602c42e6899d0e161fb4374857100f20872058c0e30d0608bc03a8709016e1c1c36e86c100b607b404a8693004a150405886e906ce0c6c3b483a90ada0be4061870b0fda13dc2b880790221030e2c582810cde1f0c1dc832b035e04b4040844f096e0d22058c68300ea1c2405b87070d82016c0f680950d260094071816d0682030c385858b050219bc3e183b9048206bc34080b1016a17a2061c59105ee01e6156818680eb02dc38380950d261b7407182a30b460ef42e983f30dd204ac20480750d0604941c1842a80eb02dc38386dd0d8202543498589079a16a42d1812b077a1ba42e980e306ea17fc19d845301da1bf2012c0b70e0e009438585cd016e1c1c36e80250e161b0404a869300b6030c34183750b8e1c2407982810b161504071865f0bfe01e403a825d0d5619541dc83a9031611ac0c685b7116e193432585e3057218b2061c6c100b6009438582810186038a079c0e300b61b040f680250e160a0440a8683018708bc092865f005701c409440258dba038c01285230056030c38480d5816e1c1c04a8693077a054a061c0e300560094291851d0d82016c0f680b70e0e150436e83070dd20d9c42887bf0ada0edc341848f01860e641b2402b804a148c28e8527016e1c1c02d85410dba038c04a8693078e0dc40d48709133a15b4374848d0942123c23b835d0762103407985c1038a12a2012c6dd016e1c1c06a8371012a1a4c1e385b30d82016c2a080e3066a26742e98319063a1ba42b687090ab61234250848f0eba1fb4299825d056a14ac3558443004a1a0c117801f070e0bac186802b01ea2654002402b819a032c20f802b004e02c41af8402804b1d742a08371078e15b424781ed020221e40668009004a00ac15f81550c52238206ac5b300b602dc38386dd01c61b0404a869302da03543f680f90d060dd408b8153860e1ba208bc31b0e3a26c44a380fd01ee09f448340f98dba16cc06a87ed01c602dc383805b0a820494117830702521ba4038836706361a6407c834e81ab016c0ff86dd01c6025434980b70e0e1c2406a84a101da1ba41aa8683024a08bc00f81290732265408b840b012d045e09286330f560f2c21583f508cd03b6204837f060e147c287871b0c720c44185842881ab1c2407186dd0546025434980b70e0e) (ReplayFast.packedGroup 6 0x5c03940d78a661202065c5a10acd02ee1cc863c81730e6407440b38882181a009c59300250296225811280c304c4030409f814a0182044c4ef0111013e1338060809b005c4e04047927a0182012c23302c5004e26b849e80170004341800104f2261448e4001805a1b7403280010e16002c2c880130602009437d84d705de0bd2012c00b00ca0004385809f032e011a009c02d0dba0194000870b008e05b404c802500ca004c01686dd0016096436083ed00021c2c29a879300ca0004385800b013e03cc03280010e16011c005809f005a1b741d880bb009d004e084806500021c2c023800b013e073c01686dd02da0264151869305520094009823d0c610096138870680270194000870b0016027c02381cf005a1b74134870b0132029c37e87070dce0b6c1c880fd114a12443f084eb036a134c26684711176009422c82870296183c4ae80df016607ac190400b8e12175c38487a300160194000870b008e05b401686dd01320a8c4c2804d046e004c05c869305820f8c4c2838d0a6215d438581b3021e0b7421840b98546026401686dd00ca0004385804702da261400980b90195004e2cd80128197002c01682c10db902e606382a301320194000870b008e05b401686dd130a013411b853105e612bc2cc81b302a600ec01e80b90d820a5c0f98361069a131419381f0817303fc03280010e16011c0f385890172032c06b874d0782139a06bc3cf0441032e13783d08173073413682a88017175c032800101ae261401686dd0a621c2c023816d01320a8c1c6804d12e208dc00586c10b3a0a5c1b0815305ee2284346890d08f205ac1da82a080170194000870b01ae00b436e8531071a25c4246804702da0264138815901fa1bf445286cb08b2133c2658319067e0edc1f1869301fe032c06680b90016183a061c4070e15027e01686dd01321644008c0650022000448884c90d0600043858047117e2294027c6e70e0d004e1c6804d009e08da008c53500220bd404f824680230ecc13086930a6a030c0e280010e160c0408185b1076e1a0c02381d90dd21a0c1b6870702da1a4c257833105921b9c13880fd03ae15cc22c88a501420bec00880130255076638386c1095e168c1be87a1091a1b9c07e81d708b2229417d84d50196196405c85de83af1c1c11a86fc838b030c2ec8300804f032c06680270cb502560638094837b09ac101419b88121c2a0c9c99d0ea504de01481928007097c0018692825f04dc263411387621c2204ec851066a1ba418c84ef05a20dfc2024079876e191c26b820a803f01ac249816d0aca270421f848d0a66092c23f801f0c0e1f0417a8079013a0c9435c81f5025d007e0b68565138203040328113003e0d7436082f503361ae414d840d0379066e0f38029040609a40cd81bd84be0d5a0dbc53707be1f6a0b3c167090906ce2ae829d05f906862a481c100fa16b4372418b847e09040c880b9034100560a8878d031600520d7c3750c7d06ae35888070d6506a61b786b4834f019438483f30db906962968158832f05b404d4061832e005c225809b0e1601842b280010d9a068e048818e806b265401a41a185da18720ccc1070e11065e0cc82330eca1bf2030c6dd032e1c2c04c806112721ae2030c56500021b3403081ab0e11066638585650741065e38581070aca000404c80f50dba1b340308939046620341fe812504d21ae4258848d0566071c3ef4195914a1b9a0c7c1950d25063611980e4831700240bd418784aa1a4a034c0690d25050e11181428147261429680a282ff0f8c349416f844e01320b4c25f0d25058e4c2839b13c1057e1e687e882bb0984349411f823e1a4a0adc58d0cc10556188843082a7157432441458a5a11942bc4141896227442bb41318aa20b1a095c2bd0c1e189c1dd83fb05b104a60f2884b0849048626782b70792140422d40418caa0aa4006814d02fa01042fe411d810209d208bc07d038102b60568430820f17244c285d70ba61b343858117023a1ae40d386cd044e1b7400b80f50dfa04842b9815f07f2041c34180910d260b5c0ca41078866029c1e280f506e6240415b8663020e1b044d383351352132c18e81950c860cbc34941218d9a089c14880a70dba0484341837313a21d1c2be88f912160d4c03883f9107904862c086cc823b172438581170bae1b3436e8985023a04a411981208253005c37e807303fe1a0c41680930dd1048637e801700e627443a3857d0a22144c1ce83850d0620b4374411d8bae1b342e489850a5e04743fc8682823b045c36e882d043d045e1c881170dd217244c285d70d9a2034341853101ea241435c89fb03ca01f42fa8151040d045e2e489850bae1b34406853106fa24144b886b9091a0794088c32306fa14c407a85f501fa05441ee40fd8a62005c2fa82710cd503e60f380a70a1612dc12140f5802e1a82079c199047503c63ac86aa8073066401c40ef83320502076c19902dd038e0cc859e81b7204c35540d583421aaa069c1d70d5500c60cc8030819f069435540c389b21aaa05bc19909c902c60cc81e2813f1384355409b8332051204ac19904c901e626e86aa80b7068c355403f83be1aaa012c0131195005e05b870700ca005c012801f0e110096012868300b6005c05b87070baa174c42d85c70d9a1674145820105ee00fc374402580b6))) (q (q (ReplayFast.packedGroup 6 0xfc06984a90ac1010609281db01b60acc11286b8805b15840ed8523040500360b586b88013026c00a80070dfa00243528683024a0104006802d0dbe0e3c24a854105460cb43f5809100ee0544021409181220674215409181860bd41ef815480ef052c09581d903c100b6432836306ce1bb408e819b085e078c18881310059003634181250a820a8c1348173039e081c0e686c301b600f443287eb0cbe01c400686df02121bb4040802f062a150c30f81e900a500361b183670dda066c319400981ea024400a8041000e1bf4004886506c6003406d811503b600ca006c6fd0082001c00a8091012607fc0048565056608e4127800d0d81010e32a817902f609fc021400d871e00cc0ed800c8067077c21584eb07be0f4c02a81d905e9003643284950a82066c06186e900360034219888b06860c3a006c14b001a01da00dc50f0a4204ac17a82c107be0922006c3150036187c02983df01aa033c17a812b01e5002624a8541054609a40b98207007a07943608589048208fc32a865f0fd602d406e812d0066178407d861d02fa0644004800c812303d400a80070dfa0244049c1250d05024636e84950546201c1f9894d06c610ac0cd86e881170c5430f408780760bd418a862a80c30494112816b0566044c04a8039021e07cc3d380e30456021c06240498296081c10f4015802a1c1a021c04301f5005600a80f5130a001c0b786b9000e01244c28181091a011c0f286e7022204ec0e04049800e011c34140158e0e1c2400a8049000e01840518049002a018400382a30122261433d86b1044a027c072816b0a2a143c10c81e1043608ac04a8479037e03aa030c1ff00c203d437e84d1114a1b7404c809280c31bf4268800700c21a6c33a815f0466123407240618dfa13444c28007114a1a0c092823307360394030848d0a1e213404a83b702e610c410f8051056500560248709000e022c00a80a38d721b740de808c802b0a8c00a809181221a0a00ac67b0d620494112809f043a005406d408b83fe1bf404580990dba01cc049c093011b0d54374408b800e0a8c34180910db90126383804900821bf407a870909a2065203bc03b03660782024c70701ea012402080070e121bf416b846513a215f411386b880931c1c38480490dba1bf402080f509a202640ff88a501261ba409b831b06d2194c45980e10155012602087090d061bf426880070b0210cc2b98456806b012401a4041831e001a016c12b05e900560ed80c6800f005c003400d8996237a003c0f50d9a01dc06080070dfa0e3c04c8707130a14c411d85750d72123438380150dcd001e36686dd005a1a0c36e86cd000e010406086fd014e040c0458707001a1ae2045c38303360474046884f06b6169c16585210866022c23740418dba17541c1819b0dfa1c1c00686b9011a027c05f85a6801b01cc0ac89d10a2208d2003c6cd0dba1bf4003800d0182010203fc4310c8e083c24481d880831bf4020870701461c22020c7070e121ae403981a4801b0e6436e85d5014e1ba4383831b130a003435c822d013e15f428a848d13a210cc36586c10082054c497400d879a0c6c19c8121014e0794074814d02be269c3b0800d0b0e161432a86990c820a9c03f86110b71053622885a50a15038e089810f0082054c071824c827f075c0e24007800e1b3403bc0010d05001e06080f50d9a001c03b87ae820715cc38481a50e0d01de37e87090e0e069405180770d7103ce22281d9098d001e00385d50d9901060878200800f1c1c3d786fd0d9a0104106839b01ea001c35c822d0afa0b5c4e8400781ea13440f287e102b214442898103033e048437480e901e6003432a817704e6001a079c17d02f2053400340418d9a0e6c37e80690dba0104116809f0afa143c24689d10866061c36080f50f1a229436582b709960c7418d863b0dd209ec045c4eb0415010635c81e5014e1bf403980f513a20bfc28882350dd20c6c07481870d82162413580f30fd6056c11f8149032206c430d8040806f089c0b589850b021fe428a850f006e268c10c82230406022c0e1813e837b089c0cd81bd0a1e080a11dc1130e5902b618280ac846f12f425d856e846b0dfc0cd85ca845f1194482422b8186080a071c0e30431084e1c18212845304ac0f1422382d6044c0f042218336078a0cec3d3033904be0a581d9025604bc245421f83c20acc0d980b0843b05ac15942178896026a109c19b085d083e429874a838b044c0e281e08417066c08e81e68403044c100420982960782103c1cf039a00ea101c11302d6078a09cc4470271042608e819b021108060a981e083ef0b9c170801d062d013e116804e83eb0c5402941bd930a1882063c50f0a1a06f40f1406d818e01b2018c0c70061031606380c483e30f9c34941ef87ae1a4a08cc1190d2507ae2d984f883cf16f438541e38b821c2a0f0c5bf0e15077e28b870a83b7102c38541d989e21c2a0ebc4f30e15073e14a870a839b0a4c38541c5853a1c2a0dec29f0e1506d6206870a836713d4385417385161c2a0b5c2910e15058e2dd870a82a70a5c385414b89ee1c2a098c59b0e1504ae2cc870a823b156c38541138aba1c2a087c59d0e1504261bd873c820715541c24077805a01da001c565000503fe1b7894c81f3163407c40fd835a05ca079c1ed037903a62a6811c80e7) (ReplayFast.packedGroup 6 0x244038804980920bd203ec7070b4602ac0c4807d0d71002e00586cc80fb005c0a5806300a608d429c82cb014e03d434186e906de01f428483db129902ae03a87088137168404d405b80b6025a003c1b7000d029605280068027004c003407980f2001a005c00b000d000e001800681530e8c00340a381e2001a04fc3e9000d026e0fc80068133098c00340978c4a001a049c24b000d02461778006811f0844003408984b6001a03fc0b3000d01ce3b7800680e311fc0034067893a001a031c43f000d016606b800680a7126c003405184e2001a010c021000d013e2e88006809b1d44003404b9112001a024c4d7000d011626d8006808714cc00340398586001a01bc2c5000d00962528006803714bc00340158a6e001a008c1310455001e00380250742006c01b80110072005436e4039804a006c00381570d9a068c00381570d9a006c0c7800702ae1b3400d824f0dfa001c0ab86cd0d8203d401c83cd014e269c34184cb099e010c1aa86b900921194113857d091a2744274843306560c7418f804480930094383404383da001c14085470b16006c3f5866f0292062a012c025007300e402140458e3e18b42b44015802a010e003802f82ae1b3200ac015008e010c3834015808600540b28706802b010c07a86830d7200bc36080070502005432f86e700e201f402c86ea8087001c2e38039803600de19e8708805f006c12740278ade08dc30181c303d500962e380068037065c07a40158a8a001a008c5c9000d002608e8131036a078a003c009000e174c0038009020e1c1a006c14b088a076424240098e12003419e8008801b003400d806b000d003637e80a70036001c00680f507ee1a0a006c00d0036004400480430fda1bf40a5800701ea05b400a86dd0a6a009426485b10e4e111403b81d902d6073c0f3812f05a2046a012c5350fda052c35a836306d61ba4191808905a20014091845d02720ad4245892503b21c9a00dc0070e0e006c0cc4023820e1b7a00dc7070a5a006c00880070dce1564047401b800e00340cc87068023006c07a8011000e1bf4341853d07ed006e00386fd01ea006c0cc82d70e19006e07a80110012001c37e87ed001a1c1c296849108661a0c08088b308ae132426982530b621b041db8337004d004637e8007001203d4008801b044a05ac022836b01521ba2008c6b900221bf200dc0f500221ae401b87068023152439a88a5099a07043f080df01f900360b48009802e03d400480010d99002604d8009001a1b7436687ed000e00442ec80090dba0ecc3608707009e1ae40ea86e6801b1b3400480070dfa176400686830326006c0e984610e0d006e0e9870705fe01cc35c401586e20f1c42e400d82ba002600381dd0d99001e00b801500121fb4003800d0066008c08982030446076c01285650086029c017893703860244322803b003615b2017c00700121fb4011820303b6088c00a8125043a06ec01d8051005e001c0928009000e0054011821d0fda080c0ed8223037600ec02880250086159400680330d6a0d8c218864700ee0b4c03f4025800e00243f680230406076c1118113001a00cc00a85a3004a24dc0a381c3027a071c01c86a3020605e201cc52d045d00be1c783e10861008e004800d0132010c0178022806b06cc104402f8fda00cc0a74023800e00243f6800d00660cf400a8683024a0acc01c8023071e0f8403380350862025c01d80af03760b7c19981e08047001c00a800d00121a0c09282b30132010c37e87ed00660cf402981ab009a0122006c6fd0012001c00a826902d6073c10381cd055e0ab404c8043014e008c00680430aca024c1f0801b0352018a011c6830046066c05c40238d06008c1c783e100ce10c404b804b015d008e1298169054606ac34180a70d8200bc403802281331c1c00a8009130a0512049c1af035603fc031405380a2001c093868304261a0c0038127002a0e6401a4015802e00243f68007002a05ac1138225044600cc3418053056202440498301097602dc182838b0861024e3838043014e06bc2b6409180120f84003800902d6024403b86468123001c00487ed0406108c210816b00661224169820e802b00243f680150066024404989850471024e00487ed002a00cc048868304721ae400487ed03c213ac01981a5034203d2048c009002a1fb437e80930122078a049c7ed02961ae402683010da603d2048c0150122002402180530fda078404c8093035502661c7830107c202b425d80b681271bf40048007002a1fb40f081db009a01dc0d98647011600ea048c00700120096012870680a7002419e8006809b01cc36e40438aca0132017c1ed013200f434d86d510ca0d8c10287eb010200bc2a1831500a607a421840238d82029c04c803d0d3a1ad432f83630fd6150c18a80530862008c1db80cd01b200ba006c19b001900ce08e822080370d8c05e4009802e002200ac2ab000d002607a8009002a010c003803304061bf409884950bfe006c36e40438dfa0054048800880671bf400380430122077c04986450d7212542ff88650dba0d8c019409389d606cc02a86b88123066c24a814e80871bf400386b9040e12542a08043001b00342b640438a8212540cd8041820a15b2006c3630c65002637e821700121a0c003800d024a01040ef86b9044a080c10e85230256)) (q (ReplayFast.packedGroup 5 0x5c1f9861f011610ac188819b03b60bd4374803b02560d9c09f81850d710016383800100fa03d424986830bfe1b7400a803702fe08540a74001800a002c002800f00060014007801b0282089c0b485590002027c044867b0daa2634358400f801e00144e8801b1156002a007c0050022003c04f401181120012007c0050036156400780110d7a1a1c20c86ec8023041c002400f800a000401140058e0e03040028011001e00640478001067a03bc03640118002004404286cc8023003c0028071003a05ac03b801f00220bd200fc68300d203d4053801f139500760078019067a014c00086830086024c03185cd0dba0dd412980f50d8217fc03c85b10992009c02683a900ae1ba404e81c902ea0c6c43c80f7019203e40e5401982d2003e033800f000a00740158709003200a411285d3024a087401f802d01b500a62e98060803b003c002802b0e12014c00e816b0232089400c85d3043a063c03b80b100b6022a007c0c1001e1c2200ec4ad00c606cc0b3400f800a00ac00785d302d601dc008805300d20bd401c83110c5e0ef4374400f800a00ac0b582a3095a018c02980690ba6004408f8077014e0fcc34182f506ea00e4188862f085a1ba41fc81db124e1f1c16582cf00f6120c17286350366003c30b803b014200f40854017818607bc21540058e0e0014060400d8126010c0228618800b011c02f8005003a014c0388017040e073409383151132005c0a58063001a121417a816301cd00760b4833d0126128c01a80590c8a005c0e782070ee200c400e81f4802f052c04981e300ee0172002c02f00be005c00286b900021b7412980f50dd21b0433783670052253202fc04700be00ac38486b900d20ef403186e900a608d2034c0010db9017e02f80678e7e1b3202fc02b008e1c24029811f0546000403186dd07e603d435c82350dd20d9c35a8029026e195434182690732187c03b842b0622017606182f480b707bc0f882f4808f1c1c38885cd00d605a40a5800100da017402f8098806b052c0d98034800b13bc02d400180020014023800a800b001400080370726014c038807f021a0bd202dc06300a606e201ac16100cd0016002803500b50036029800c806b000404a8068800b01f405587070182018c000814b071e0014087812502e601dc0f1803503b6021a03ec06b0e0d001600a83250196026c00240018dce1a0c00086cd012e01f419e8093015203bc4f240978e0e1a0c00086cd00b601ac03e8143015a00440b58077012e0e2c07782f501da0c1437c811f086101f605680af029601f404b80a5064a026409a879b03f902be03e8708815b1c1c05585cd012e) (q (ReplayFast.packedGroup 4 0x34003800901760064000400980260034004801100021ae407a86dd02e21ba2004c0090009004e3838001000e004c00a82250b9a05ac08981fb0ea9004e0098001002b14f436e83710ada124c07a4013800e001400080370726043404980430d7203d402680550b6213ac393801302661d52003c707000e1a0c006800101ea1b7424985fe80230014049837f033600cc3198206801b001400680930122012418040098002094c35c80f50a8a1b02003c707000214f407a868309260912002c001000a0054003801b004a0e040c1818d1156014400886dd011a1a0a003c709002e01d438380070002002400cc6dd01ea020c3744007800a00540398007000214f407a80a30dd2124c03086b900aa07943ef818502a21a640e881ad01020d1417180d0801300541bf819b0c66081c004803302560bd418881a70851005e002806f0002005c1698015071603d40b68021091a00042f9870700821a0a00bc01500ea001e1c58323000e02440cd811d0c660bd41038228802b066403e400f809e0e4401b802503ee08c42bd8853066500160028025127e0014007801480231a1c35e80110d490056012801b07021194482800113ea03d434186b902521ba40a889168023045c376400f833200163838709000201f40028399023e0a8c07a87af0b8e) (ReplayFast.packedGroup 1 0xc38380010015000e03286cd00030004006800280030004003800500960b4c0128651001e000e003800500061b72003c7070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484916 : (runProg 6 (evenMask 217) (s2484916,get4 s2484916 0) p2484916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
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
  intro h28 h56 h58 h64 h74 h82 h94 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u26 := (R (R (R Z4030 u56 56) u90 90) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2484916 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1358,(R Z2406 u39 39),Z3386⟩,⟨Z512,Z1566,Z2639,Z3955⟩,⟨Z771,(R u101 Z1932 101),(R u57 Z2923 57),Z4159⟩,⟨(R u82 Z999 82),Z2255,Z3105,(R u82 Z999 82)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1393,Z2462,Z3610⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1600,Z2682,(R (R Z3995 u56 56) u120 120)⟩,⟨Z801,(R u57 Z2083 57),(R u121 Z2940 121),Z801⟩,⟨(R u94 Z1110 94),(R u37 Z2278 37),(R u121 Z3150 121),(R u94 Z1110 94)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1470 u30 30) u157 157),(R u121 Z2519 121),Z3670⟩,⟨(R Z625 u5 5),(R u100 Z1749 100),(R u101 Z2738 101),(R (R Z4061 u56 56) u120 120)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2170,(R u57 Z3003 57),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u71 Z1172 71),Z2339,(R Z3260 u128 128),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u94 Z1546 94),Z2579,Z3820⟩,⟨(R u7 Z723 7),(R u100 Z1865 100),Z2799,Z4139⟩,⟨Z950,Z2222,(R u121 Z3040 121),Z950⟩,⟨Z1225,Z2367,Z3319,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1372,Z2414,Z3428⟩,⟨Z523,Z1580,Z2645,Z3959⟩,⟨Z777,(R u101 Z1937 101),(R u57 Z2928 57),(R (R Z4163 u56 56) u120 120)⟩,⟨Z1025,Z2259,(R u57 Z3112 57),Z1025⟩⟩,⟨⟨Z266,Z1428,(R Z2482 u128 128),Z3635⟩,⟨Z579,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u100 Z2689 100),Z4010⟩,⟨Z805,(R u121 Z2102 121),(R u121 Z2944 121),Z805⟩,⟨(R u7 Z1135 7),(R Z2299 u173 173),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1476 94),(R u121 Z2532 121),Z3746⟩,⟨Z656,(R (R Z1763 u66 66) u97 97),Z2753,Z4072⟩,⟨Z919,Z2183,(R u57 Z3013 57),Z919⟩,⟨Z1183,Z2346,(R u64 Z3267 64),Z1183⟩⟩,⟨⟨(R u74 Z479 74),Z1553,Z2597,Z3850⟩,⟨(R u71 Z739 71),(R u100 Z1869 100),(R Z2805 u120 120),(R (R Z4143 u56 56) u120 120)⟩,⟨(R Z964 u67 67),Z2227,(R u64 Z3058 64),(R Z964 u67 67)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2371,Z3326,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨Z155,Z1379,Z2427,Z3449⟩,⟨Z538,Z1586,Z2651,Z3975⟩,⟨Z790,(R u100 Z2048 100),(R u121 Z2932 121),Z4167⟩,⟨(R Z1046 u5 5),(R u100 Z2263 100),(R u121 Z3132 121),(R Z1046 u5 5)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1438,(R Z2487 u128 128),Z3645⟩,⟨Z602,(R u94 Z1644 94),(R u37 Z2710 37),Z4041⟩,⟨(R u82 (R u65 Z840 65) 82),Z2117,(R u121 Z2975 121),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1143 7),(R u101 Z2317 101),(R Z3205 u128 128),(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1529 94),Z2547,Z3755⟩,⟨(R u94 Z688 94),(R u100 Z1799 100),Z2771,Z4077⟩,⟨Z926,(R Z2195 u171 171),(R u121 Z3026 121),Z926⟩,⟨Z1194,Z2353,(R u64 Z3274 64),Z1194⟩⟩,⟨⟨Z493,Z1557,(R Z2616 u179 179),Z3890⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z2843,Z4148⟩,⟨Z977,Z2235,Z3094,Z977⟩,⟨(R u57 Z1253 57),Z2377,Z3353,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨Z184,Z1389,Z2439,Z3505⟩,⟨Z546,Z1594,Z2675,Z3984⟩,⟨Z796,Z2064,(R u121 Z2936 121),Z796⟩,⟨Z1076,(R u100 Z2267 100),(R u121 Z3142 121),Z1076⟩⟩,⟨⟨(R u71 Z330 71),(R Z1444 u90 90),(R u57 Z2499 57),Z3663⟩,⟨Z609,Z1730,(R Z2722 u181 181),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u65 Z851 65),(R (R (R Z2142 u10 10) u58 58) u170 170),Z2999,(R u65 Z851 65)⟩,⟨(R u71 Z1163 71),Z2330,Z3253,(R u71 Z1163 71)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u94 Z1536 94),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3810⟩,⟨(R u7 Z710 7),(R u100 Z1853 100),Z2788,Z4134⟩,⟨(R Z940 u3 3),Z2218,(R u121 Z3036 121),(R Z940 u3 3)⟩,⟨Z1213,Z2361,(R u64 Z3283 64),Z1213⟩⟩,⟨⟨Z499,Z1562,Z2627,Z3945⟩,⟨Z764,(R u37 Z1910 37),(R (R Z2856 u103 103) u120 120),Z4152⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2250,(R Z3101 u128 128),(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R u121 Z1279 121),Z2382,Z3380,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1363 u28 28) u155 155),(R Z2408 u39 39),Z3388⟩,⟨(R Z515 u3 3),Z1571,Z2641,(R (R Z3956 u56 56) u120 120)⟩,⟨Z774,(R u101 Z1933 101),(R u57 Z2924 57),Z4160⟩,⟨(R u82 Z1000 82),Z2256,(R u57 Z3106 57),(R u82 Z1000 82)⟩⟩,⟨⟨Z247,Z1425,Z2463,Z3613⟩,⟨(R u74 Z573 74),Z1606,(R u100 Z2683 100),Z3996⟩,⟨Z802,(R u121 Z2093 121),(R u121 Z2941 121),Z802⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u37 Z2285 37),Z3158,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1472 u30 30) u157 157),(R u121 Z2523 121),Z3689⟩,⟨(R Z646 u69 69),(R u100 Z1750 100),(R u101 Z2740 101),Z4063⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2172,(R u57 Z3010 57),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨(R u71 Z1174 71),Z2340,(R Z3261 u128 128),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z431 65),(R u94 (R Z1547 u90 90) 94),(R u82 Z2586 82),Z3821⟩,⟨(R u7 Z725 7),(R u100 Z1866 100),(R Z2801 u120 120),Z4140⟩,⟨Z952,Z2223,(R u121 Z3041 121),Z952⟩,⟨(R Z1231 u120 120),Z2368,Z3321,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1373,Z2418,Z3430⟩,⟨Z525,Z1583,Z2646,Z3963⟩,⟨Z782,(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z4164 u56 56) u120 120)⟩,⟨Z1028,(R u100 Z2260 100),(R u57 Z3118 57),Z1028⟩⟩,⟨⟨Z267,Z1429,(R Z2484 u128 128),Z3641⟩,⟨Z580,(R u94 Z1633 94),(R u100 Z2693 100),(R (R Z4013 u56 56) u120 120)⟩,⟨Z811,(R u121 Z2106 121),(R u121 Z2945 121),Z811⟩,⟨(R u7 Z1137 7),(R u101 Z2304 101),(R u94 Z3193 94),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1481 94),Z2541,Z3752⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1765,Z2758,Z4074⟩,⟨Z921,(R Z2191 u171 171),(R u57 Z3014 57),Z921⟩,⟨Z1184,Z2347,(R u64 Z3268 64),Z1184⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1554,Z2601,Z3854⟩,⟨(R u71 Z742 71),(R u100 Z1870 100),Z2806,Z4144⟩,⟨(R Z966 u67 67),Z2229,(R u64 Z3069 64),(R Z966 u67 67)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2372,Z3327,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨Z158,Z1384,(R Z2430 u103 103),Z3469⟩,⟨(R Z540 u67 67),Z1588,Z2656,(R (R Z3976 u56 56) u120 120)⟩,⟨Z791,Z2052,(R u121 Z2933 121),Z791⟩,⟨Z1060,(R u100 Z2264 100),(R u121 Z3136 121),Z1060⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1439,(R u57 Z2490 57),Z3649⟩,⟨Z603,(R Z1657 u128 128),(R u37 Z2712 37),Z4042⟩,⟨(R u82 (R u65 Z843 65) 82),Z2119,(R u121 Z2977 121),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1146 7),(R u101 Z2320 101),Z3211,(R u7 Z1146 7)⟩⟩,⟨⟨Z386,(R u94 Z1530 94),Z2553,Z3756⟩,⟨(R u94 (R u74 Z690 74) 94),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2772,Z4078⟩,⟨Z928,Z2203,(R u121 Z3027 121),Z928⟩,⟨Z1199,Z2356,(R u64 Z3276 64),Z1199⟩⟩,⟨⟨Z494,Z1558,(R Z2618 u179 179),Z3892⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),Z2847,(R (R Z4149 u56 56) u120 120)⟩,⟨Z980,Z2236,Z3098,Z980⟩,⟨(R u121 Z1274 121),Z2378,Z3359,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z1390,(R u64 Z2447 64),Z3519⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1595,(R u100 Z2676 100),Z3990⟩,⟨Z797,(R u57 Z2067 57),(R u121 Z2937 121),Z797⟩,⟨Z1086,Z2268,(R u121 Z3143 121),Z1086⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1446 u90 90),(R u57 Z2503 57),Z3665⟩,⟨Z611,Z1732,(R u101 Z2729 101),Z4047⟩,⟨(R u65 Z853 65),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z3000 57),(R u65 Z853 65)⟩,⟨(R u71 Z1165 71),Z2333,Z3257,(R u71 Z1165 71)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u94 Z1540 94),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3813⟩,⟨(R u7 Z713 7),(R u100 Z1854 100),Z2796,Z4135⟩,⟨Z945,Z2219,(R u121 Z3037 121),Z945⟩,⟨Z1219,Z2362,(R u64 (R Z3288 u56 56) 64),Z1219⟩⟩,⟨⟨Z500,Z1563,Z2630,Z3951⟩,⟨Z765,(R u37 Z1911 37),(R u57 Z2920 57),Z4153⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u100 Z2251 100),Z3102,(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R u121 Z1280 121),Z2383,Z3382,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z1364 u28 28) u155 155),Z2409,Z3390⟩,⟨(R Z519 u3 3),Z1577,Z2642,Z3957⟩,⟨Z775,(R u101 Z1934 101),(R u57 Z2926 57),Z4161⟩,⟨Z1004,(R u100 Z2257 100),(R u57 Z3110 57),Z1004⟩⟩,⟨⟨Z261,Z1426,Z2466,Z3632⟩,⟨(R u74 Z574 74),(R u64 Z1615 64),(R u100 Z2687 100),Z3997⟩,⟨Z803,(R u121 Z2096 121),(R u121 Z2942 121),Z803⟩,⟨(R u82 Z1121 82),(R u37 Z2291 37),(R u64 Z3160 64),(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1474 94),(R u121 Z2525 121),Z3690⟩,⟨(R Z647 u69 69),(R u100 Z1752 100),(R u101 Z2742 101),Z4070⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2174,(R u57 Z3011 57),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R u71 Z1175 71),Z2341,(R Z3262 u128 128),(R u71 Z1175 71)⟩⟩,⟨⟨(R u74 Z467 74),(R u94 (R Z1551 u90 90) 94),Z2588,Z3823⟩,⟨(R Z728 u143 143),(R u100 Z1867 100),(R Z2802 u120 120),Z4141⟩,⟨Z958,Z2224,Z3052,Z958⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2369,Z3322,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z1375,Z2420,Z3443⟩,⟨Z529,Z1584,Z2647,Z3972⟩,⟨Z783,Z2011,(R u121 Z2930 121),Z4165⟩,⟨Z1032,Z2261,(R u57 Z3123 57),Z1032⟩⟩,⟨⟨(R Z269 u5 5),Z1430,(R Z2485 u128 128),Z3642⟩,⟨(R u74 Z584 74),(R u94 Z1634 94),(R Z2695 u120 120),Z4034⟩,⟨(R u1 Z823 1),(R u121 Z2109 121),(R u121 Z2973 121),(R u1 Z823 1)⟩,⟨(R u7 Z1139 7),(R u101 Z2307 101),(R u94 Z3194 94),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1499,Z2542,Z3753⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2760,(R (R Z4075 u56 56) u120 120)⟩,⟨Z922,(R Z2193 u171 171),(R u57 Z3015 57),Z922⟩,⟨Z1187,Z2348,(R u64 Z3270 64),Z1187⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1555,Z2604,Z3866⟩,⟨(R u71 Z746 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2829 u39 39) u56 56),Z4145⟩,⟨Z970,Z2230,(R (R (R Z3076 u28 28) u58 58) u188 188),Z970⟩,⟨(R u57 Z1248 57),Z2374,Z3328,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z1385,(R Z2432 u103 103),Z3472⟩,⟨(R Z541 u67 67),Z1589,Z2662,Z3980⟩,⟨Z794,(R u100 Z2055 100),(R u121 Z2934 121),Z794⟩,⟨Z1067,Z2265,(R u121 Z3137 121),Z1067⟩⟩,⟨⟨(R u71 Z320 71),Z1440,(R u57 Z2493 57),Z3651⟩,⟨Z605,Z1712,(R u37 Z2714 37),Z4043⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2978 121),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u7 Z1149 7),Z2325,(R u64 Z3220 64),(R u7 Z1149 7)⟩⟩,⟨⟨(R u1 Z398 1),(R u94 Z1534 94),(R (R Z2562 u58 58) u178 178),Z3769⟩,⟨(R u94 Z694 94),(R u100 Z1850 100),(R Z2777 u56 56),Z4132⟩,⟨Z932,Z2205,(R u121 Z3028 121),Z932⟩,⟨(R Z1206 u56 56),Z2358,(R u64 Z3277 64),(R Z1206 u56 56)⟩⟩,⟨⟨Z496,Z1559,(R Z2619 u179 179),Z3940⟩,⟨Z758,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2850,Z4150⟩,⟨Z989,Z2239,(R Z3099 u128 128),Z989⟩,⟨(R u121 Z1276 121),Z2380,Z3372,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z1391,(R u64 Z2454 64),Z3524⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1597,Z2677,Z3991⟩,⟨Z799,(R u57 Z2070 57),(R u121 Z2938 121),Z799⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R u100 Z2269 100),(R u121 Z3144 121),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨Z334,Z1447,(R Z2511 u33 33),Z3666⟩,⟨Z615,(R (R Z1734 u33 33) u36 36),(R u101 Z2732 101),Z4048⟩,⟨(R u82 Z894 82),(R u74 Z2161 74),(R u57 Z3001 57),(R u82 Z894 82)⟩,⟨(R u71 Z1167 71),Z2335,(R Z3258 u128 128),(R u71 Z1167 71)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R u94 Z1541 94),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3816⟩,⟨(R u7 Z716 7),(R u100 Z1856 100),Z2797,(R (R Z4136 u56 56) u120 120)⟩,⟨Z947,Z2220,(R u121 Z3038 121),Z947⟩,⟨Z1220,Z2365,Z3317,Z1220⟩⟩,⟨⟨Z503,Z1564,Z2632,Z3952⟩,⟨Z769,(R u37 Z1912 37),(R u57 Z2921 57),(R (R Z4154 u56 56) u120 120)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2252,(R Z3103 u128 128),(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R Z1282 u90 90),Z2395,Z3384,(R Z1282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1365 u28 28) u155 155),Z2411,Z3427⟩,⟨Z522,Z1579,Z2644,Z3958⟩,⟨Z776,(R u101 Z1936 101),(R u57 Z2927 57),(R (R Z4162 u56 56) u120 120)⟩,⟨Z1021,(R u100 Z2258 100),(R u57 Z3111 57),Z1021⟩⟩,⟨⟨Z264,Z1427,Z2476,Z3633⟩,⟨(R u74 Z576 74),(R u64 Z1616 64),Z2688,Z4009⟩,⟨Z804,(R u121 Z2100 121),(R u121 Z2943 121),Z804⟩,⟨Z1129,(R u37 Z2294 37),(R u64 Z3172 64),Z1129⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1475 94),(R u121 Z2529 121),Z3692⟩,⟨Z652,Z1755,Z2748,Z4071⟩,⟨Z917,Z2179,(R u57 Z3012 57),Z917⟩,⟨Z1182,Z2342,(R u64 Z3265 64),Z1182⟩⟩,⟨⟨(R u74 Z470 74),(R u94 (R Z1552 u90 90) 94),Z2594,Z3824⟩,⟨(R u71 Z733 71),(R u100 Z1868 100),(R Z2803 u120 120),Z4142⟩,⟨Z961,Z2226,(R u64 Z3057 64),Z961⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2370,Z3324,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨Z141,Z1378,Z2424,Z3446⟩,⟨Z535,Z1585,Z2649,Z3973⟩,⟨Z788,(R (R (R Z2034 u36 36) u39 39) u56 56),(R u121 Z2931 121),Z4166⟩,⟨Z1041,Z2262,(R u57 Z3124 57),Z1041⟩⟩,⟨⟨(R Z271 u5 5),Z1437,(R Z2486 u128 128),Z3644⟩,⟨Z597,(R u94 Z1635 94),Z2700,Z4035⟩,⟨(R (R Z833 u18 18) u145 145),(R Z2112 u97 97),(R u121 Z2974 121),(R (R Z833 u18 18) u145 145)⟩,⟨(R u7 Z1141 7),(R u101 Z2313 101),(R u94 Z3204 94),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1528 94),Z2544,Z3754⟩,⟨(R u94 (R u74 Z684 74) 94),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2770,Z4076⟩,⟨Z924,(R Z2194 u171 171),Z3024,Z924⟩,⟨Z1193,Z2349,(R u64 Z3271 64),Z1193⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1556,(R Z2615 u179 179),Z3868⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),(R (R Z2830 u39 39) u56 56),Z4146⟩,⟨Z976,Z2233,Z3093,Z976⟩,⟨(R u57 Z1251 57),Z2375,Z3351,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z1388,Z2435,Z3475⟩,⟨(R Z545 u67 67),Z1592,(R (R Z2668 u36 36) u56 56),Z3982⟩,⟨Z795,(R (R Z2061 u103 103) u120 120),(R u121 Z2935 121),Z795⟩,⟨(R Z1072 u69 69),(R u100 Z2266 100),(R u121 Z3138 121),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1441 u90 90),(R u57 Z2497 57),Z3661⟩,⟨Z606,Z1729,(R u37 Z2719 37),Z4045⟩,⟨(R u65 Z849 65),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2980 121),(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),Z2329,(R Z3237 u191 191),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R u94 Z1535 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3793⟩,⟨(R u94 (R u74 Z697 74) 94),(R u100 Z1852 100),Z2784,Z4133⟩,⟨Z935,Z2217,(R u121 Z3029 121),Z935⟩,⟨Z1210,Z2359,(R u64 Z3280 64),Z1210⟩⟩,⟨⟨Z497,Z1560,Z2626,Z3943⟩,⟨Z759,Z1905,(R (R Z2855 u103 103) u120 120),Z4151⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2242,(R Z3100 u128 128),(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨(R u121 Z1277 121),Z2381,Z3373,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z1392,(R Z2457 u176 176),Z3550⟩,⟨(R (R Z571 u28 28) u140 140),Z1598,(R u100 Z2681 100),Z3992⟩,⟨Z800,(R u57 Z2074 57),(R u121 Z2939 121),Z800⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2276,(R u121 Z3149 121),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1469 u30 30) u157 157),(R u121 Z2516 121),Z3668⟩,⟨(R Z621 u5 5),(R (R Z1735 u33 33) u36 36),(R u101 Z2736 101),Z4049⟩,⟨(R u82 Z897 82),Z2164,(R u57 Z3002 57),(R u82 Z897 82)⟩,⟨(R u71 Z1171 71),Z2336,(R Z3259 u128 128),(R u71 Z1171 71)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u94 Z1542 94),(R u82 Z2574 82),Z3818⟩,⟨(R u7 Z722 7),(R u100 Z1857 100),Z2798,Z4138⟩,⟨Z948,Z2221,(R u121 Z3039 121),Z948⟩,⟨Z1222,Z2366,Z3318,Z1222⟩⟩,⟨⟨Z509,Z1565,Z2633,Z3953⟩,⟨Z770,(R u37 Z1915 37),(R u57 Z2922 57),(R (R Z4158 u56 56) u120 120)⟩,⟨(R u82 Z997 82),(R u100 Z2254 100),(R Z3104 u128 128),(R u82 Z997 82)⟩,⟨Z1341,(R Z2404 u39 39),Z3385,Z1341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484916 ok2484916)
