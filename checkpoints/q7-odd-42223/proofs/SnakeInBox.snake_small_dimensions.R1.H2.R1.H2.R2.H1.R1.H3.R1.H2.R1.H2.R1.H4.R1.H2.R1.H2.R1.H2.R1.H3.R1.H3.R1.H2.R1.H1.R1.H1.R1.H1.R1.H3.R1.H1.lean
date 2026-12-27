import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131952938975276) (lf 286739) (lf 286739)) (lf 8412526040113556504708) (lf 647245) (lf 62129722695761)) (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 7449468967) (lf 119311307415701) (lf 3547567)) (node (lf 47830836387863) (lf 35737953542185) (lf 123709890863261) (lf 3375445)) (node (lf 1318945) (lf 105015911309487) (lf 15638257893) (lf 16107233392))) (node (node (node (lf 1409392645) (lf 105565330604086) (lf 1409392645) (lf 1409392645)) (lf 8486285992611741450374) (lf 6241787981) (lf 827445)) (node (node (lf 10805715085) (lf 131955757547606) (lf 10805715085) (lf 10805715085)) (lf 62125695672361) (lf 999917878962176198) (lf 3375385)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 140202699579551) (lf 3359079)) (node (lf 88521223381137) (lf 11806208975238779568160) (lf 16040960235) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 12483264570) (lf 1368199) (lf 1368199)) (lf 1044928033423917192) (lf 1712335) (lf 2089087)) (node (lf 945840594210685075) (lf 132503030800529) (lf 15101272277) (lf 3391789)) (node (lf 102814874558611) (lf 106115557187765) (lf 15772459235) (lf 3375485)) (node (lf 11476967587) (lf 1630403) (lf 68727060930605) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 1053944579064422562) (lf 14430150867) (lf 17249067249)) (node (lf 86321931657349) (lf 1396149973103861798) (lf 1810525) (lf 3440961)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 1612349146718330918) (lf 11543830572)) (node (lf 99517145063587) (lf 12027664488512300269574) (lf 62129856929895) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 105565196386356) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 1695949) (lf 13577312605488242360368)) (node (node (lf 1433745) (lf 1015887) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 972894631594852500) (lf 3195149)) (node (lf 100615985504407) (lf 1531963) (lf 1008927827197264028) (lf 3473751)) (node (lf 53328528777241) (lf 140200551866527) (lf 15638257833) (lf 85772107743256))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 57727649128487) (lf 14832771277) (lf 2097384)) (node (node (lf 14026940553) (lf 15033401440) (lf 14026940553) (lf 14026940553)) (lf 62126769446953) (lf 1777753) (lf 3522841)) (node (lf 88520954929289) (lf 33539064438813) (lf 53332690051153) (lf 3539303)) (node (lf 123708011454621) (lf 141300197744829) (lf 16846282987) (lf 10201563160))) (node (node (node (lf 22541666230281) (lf 117660629778496) (lf 22541666230281) (lf 22541666230281)) (lf 32438747504683) (lf 1712209) (lf 1720444884026638398)) (node (lf 15944596496389) (lf 8855301943827497287824) (lf 14564368537) (lf 3408183)) (node (lf 981886983952621714) (lf 103916399599773) (lf 15772442787) (lf 3506557)) (node (lf 15235113123) (lf 11953868503918561476612) (lf 132507057873125) (lf 10469998620))) (node (node (node (lf 9887797121270329483268) (lf 15436636262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421238059478307602444) (lf 14430134419) (lf 17248952513)) (node (lf 117108257235077) (lf 1396149973036613654) (lf 53332555767885) (lf 3547567)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 127008828350631) (lf 12483354682)) (node (lf 125906229436579) (lf 14564253893) (lf 62129856897071) (lf 11275305000)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 1794255) (lf 2056419)) (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 1540282755513507910) (lf 3211535)) (node (lf 118209782210711) (lf 105015911211163) (lf 69825498701915) (lf 3318163)) (node (lf 53330676293657) (lf 9371810785588483047582) (lf 1908965) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 89462576903014139050622984) (lf 15906611405) (lf 17181769944)) (node (node (lf 1204243) (lf 139653278580836) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 53332287332377) (lf 3326235)) (node (lf 972865490711117960) (lf 68723839311925) (lf 12986944727638820388896) (lf 3408241)) (node (lf 8265006124671624773784) (lf 141300197728417) (lf 1941613) (lf 98966515908636))) (node (node (node (lf 9731907717) (lf 139650862661696) (lf 9731907717) (lf 9731907717)) (lf 10994736881380318601250) (lf 12396716465226540220432) (lf 141304358887647)) (node (lf 46730922074117) (lf 12617949348) (lf 1777817) (lf 3522871)) (node (lf 85837127663781805736230924) (lf 103915996946589) (lf 128108474179749) (lf 3408255)) (node (lf 55528088969251) (lf 15369674949) (lf 132507057823917) (lf 100066832859176))) (node (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (lf 97318390243469) (lf 121510599237843) (lf 3187075)) (node (lf 117110136348821) (lf 12282282134) (lf 53332555702301) (lf 3227975)) (node (lf 12819112095) (lf 69823216705567) (lf 1071984270166769830) (lf 14227767303)) (node (lf 125906229469349) (lf 14564237449) (lf 140203907735783) (lf 102266124582956)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 1925339) (lf 1024101)) (node (node (lf 1140957193) (lf 14228095060) (lf 1140957193) (lf 1140957193)) (lf 35737416622121) (lf 119311441748119) (lf 3326223)) (node (lf 7896026205551422750854) (lf 1126003273486385306) (lf 105784551419033653416149022) (lf 3490145)) (node (lf 123705863954589) (lf 35738356228145) (lf 16175145129) (lf 10201194520))) (node (node (node (lf 319495) (lf 116560715481146) (lf 319495) (lf 319495)) (lf 128104447402149) (lf 663631) (lf 16846250171)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 15101272279) (lf 3375401)) (node (lf 50031738724379) (lf 68723570810925) (lf 141302345474209) (lf 3252619)) (node (lf 1335331) (lf 1153027620096835744) (lf 68727060930661) (lf 13087506460))) (node (node (node (lf 10268844169) (lf 14228676692) (lf 10268844169) (lf 10268844169)) (lf 102816082649251) (lf 132505178579089) (lf 1153061709118554302)) (node (lf 117108257235091) (lf 103366241058964) (lf 14832853147) (lf 3178813)) (node (lf 121506572230805) (lf 1564735) (lf 1062975421309026468) (lf 3539327)) (node (lf 55528894308389) (lf 117111747289221) (lf 1080994218402152620) (lf 11274936360))) (node (node (node (lf 918828891648401540) (lf 14362992726) (lf 918828891648401540) (lf 918828891648401540)) (lf 6936768500368374268044) (lf 121510330785941) (lf 3293443)) (node (lf 1237015) (lf 31339772813337) (lf 123709890977949) (lf 3244363)) (node (lf 12819095703) (lf 106115691372719) (lf 62129454243881) (lf 15033491552)) (node (lf 125905692565637) (lf 1044949476048404616) (lf 8855513644349823500462) (lf 116559775957036))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543740460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 745551) (lf 13577312605488510992464)) (node (node (lf 9961593105864873607174) (lf 15436734566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 121510330671253) (lf 3383707)) (node (lf 47832447000599) (lf 35737953542169) (lf 121510330736797) (lf 3391829)) (node (lf 18144022470681) (lf 105015911309471) (lf 16175145191) (lf 1015815))) (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (lf 8486322024707295297670) (lf 5436448781) (lf 696373)) (node (node (lf 11879456909) (lf 14362312790) (lf 11879456909) (lf 11879456909)) (lf 35737416605713) (lf 999917878962176150) (lf 3408153)) (node (lf 84628054252196339615170568) (lf 35738222026781) (lf 8265145767599913156766) (lf 3424615)) (node (lf 106113677893785) (lf 11806208975238779502624) (lf 16846266603) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 1044931881915957384) (lf 1695943) (lf 210015244632158)) (node (lf 1220629) (lf 8855301943827497320616) (lf 123709622493337) (lf 3522861)) (node (lf 120407060603027) (lf 106115557187741) (lf 15369789603) (lf 3391869)) (node (lf 15235063971) (lf 1728707) (lf 62129722466349) (lf 125354795368476))) (node (node (node (lf 24740957921293) (lf 15301640259) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 14698586323) (lf 17249067233)) (node (lf 99516339658901) (lf 1396149973103861782) (lf 53332555817045) (lf 3473729)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 1612345848116068390) (lf 12080021511)) (node (lf 125905424130211) (lf 12027736546106338197510) (lf 69826572574827) (lf 125355600674856)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 1679555) (lf 13577312604388730732592)) (node (node (lf 1695889) (lf 1695868) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 990909030104334484) (lf 3244301)) (node (lf 118209782161559) (lf 34638576050203) (lf 1008927826794610844) (lf 3490135)) (node (lf 53330676293661) (lf 140200551833775) (lf 15638257833) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 126456051843126) (lf 13221601413) (lf 13221601413)) (lf 57728185999399) (lf 15906513101) (lf 2097368)) (node (node (lf 11879587985) (lf 126459138850916) (lf 11879587985) (lf 11879587985)) (lf 62125695639569) (lf 53332287348821) (lf 3195163)) (node (lf 972865490711134356) (lf 68723570860077) (lf 12986944728738600517712) (lf 3285391)) (node (lf 106113677861009) (lf 141300197744817) (lf 16040943787) (lf 139648178307096))) (node (node (node (lf 9740061023700435124228) (lf 125357211287616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 32438613270563) (lf 62128917192781) (lf 141304358985967)) (node (lf 29139004497941) (lf 1482805) (lf 1843417) (lf 3424567)) (node (lf 1286173) (lf 106115557138605) (lf 8634112179769926238370) (lf 3539325)) (node (lf 1017906985415508131) (lf 14295867589) (lf 132507057873069) (lf 139648446742556))) (node (node (node (lf 95117487743109) (lf 16107724912) (lf 95117487743109) (lf 95117487743109)) (lf 97318390292645) (lf 8043744303020015894674) (lf 17248821441)) (node (lf 117110136316053) (lf 104465886920854) (lf 68725987057749) (lf 3178821)) (node (lf 4228112411) (lf 34638576148527) (lf 1071984270166999238) (lf 12886007872)) (node (lf 99517413531813) (lf 15637995717) (lf 69826572574767) (lf 139649252048936)))) (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 1925327) (lf 2056403)) (node (node (lf 1695903) (lf 125358553464916) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 1540282755513507862) (lf 3244303)) (node (lf 6715326495144419672198) (lf 855787295844155546) (lf 69825498701911) (lf 3342687)) (node (lf 53330676293649) (lf 9371806279240076607646) (lf 15638241449) (lf 102264782405656))) (node (node (node (lf 7231862348606289805445) (lf 105565599039546) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347826477860678582308) (lf 14832738445) (lf 17114816747)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 14564384981) (lf 3391773)) (node (lf 1269787) (lf 35738221912093) (lf 141302345490653) (lf 3457393)) (node (lf 8265006124671624773776) (lf 869299194305052832) (lf 62129722712165) (lf 100066027552796))) (node (node (node (lf 10268778629) (lf 1695811) (lf 10268778629) (lf 10268778629)) (lf 102816082665643) (lf 15101206733) (lf 141304358887615)) (node (lf 46732801155093) (lf 12617949332) (lf 6376087579) (lf 3277113)) (node (lf 88521223397525) (lf 864795044787683500) (lf 1062977070778040516) (lf 3441023)) (node (lf 29140078370853) (lf 14295801989) (lf 132507057627309) (lf 102265856147496))) (node (node (node (lf 95118293049477) (lf 14227767375) (lf 95118293049477) (lf 95118293049477)) (lf 130304812916909) (lf 119311307530437) (lf 3195139)) (node (lf 117110136283269) (lf 104465886920854) (lf 68725987057693) (lf 3342663)) (node (lf 10671579287) (lf 106115691405495) (lf 1908841) (lf 14228185172)) (node (lf 125905424130181) (lf 15637979273) (lf 140203773485287) (lf 105564659515436)))) (node (node (node (node (lf 872488965) (lf 131953475846196) (lf 872488965) (lf 872488965)) (lf 127005875298467) (lf 1053962173398220994) (lf 1024085)) (node (node (lf 5435957261) (lf 139652204838996) (lf 5435957261) (lf 5435957261)) (lf 62126769446959) (lf 122610110881943) (lf 3490065)) (node (lf 1253401) (lf 1126004372998013082) (lf 140202833862871) (lf 3514795)) (node (lf 106113677910169) (lf 35737953509409) (lf 1908905) (lf 13892780056))) (node (node (node (lf 581639) (lf 117660227125306) (lf 581639) (lf 581639)) (lf 792726454291169416) (lf 647239) (lf 16846119099)) (node (node (lf 10403111059) (lf 17046683772) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 1777879) (lf 3424553)) (node (lf 10404368998033204142098) (lf 68723570810909) (lf 141302345375905) (lf 3449251)) (node (lf 2885984291) (lf 565315) (lf 62129722662989) (lf 13892812828))) (node (node (node (lf 11342585993) (lf 14362001475) (lf 11342585993) (lf 11342585993)) (lf 129205167022243) (lf 15101206673) (lf 1153061709118423230)) (node (lf 99516339626131) (lf 1499191) (lf 14967070875) (lf 3350935)) (node (lf 121506840682645) (lf 35738356244535) (lf 1062977070777794724) (lf 10201653272)) (node (lf 55528088969221) (lf 125908377182341) (lf 1080994218401956012) (lf 13892911144))) (node (node (node (lf 253969) (lf 15033172047) (lf 253969) (lf 253969)) (lf 8707709976289488486540) (lf 117112149942421) (lf 3350935)) (node (lf 30238247673875) (lf 35737953558569) (lf 121510733455517) (lf 3342667)) (node (lf 14966579351) (lf 106115691372703) (lf 62129454227497) (lf 15301640199)) (node (lf 125906229436549) (lf 1044953874094915720) (lf 9372026984762365821102) (lf 117659287601196))))) (node (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 876623) (lf 13577312605488510992432)) (node (node (lf 1187975) (lf 16107044943) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 990910679573217476) (lf 3178761)) (node (lf 84023517546408279781031942) (lf 35737953443865) (lf 1008927827197329612) (lf 3359063)) (node (lf 53328528793625) (lf 140200551866551) (lf 132506789404841) (lf 1106044))) (node (node (node (lf 4630618117) (lf 13893025846) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 5167947789) (lf 17248887001)) (node (node (lf 10805715081) (lf 139652339056726) (lf 10805715081) (lf 10805715081)) (lf 62126769446957) (lf 972895731106496662) (lf 3424537)) (node (lf 84628054252200188107210760) (lf 68723839311931) (lf 9371950412022486253726) (lf 3457383)) (node (lf 106113677893777) (lf 11806208975238511067168) (lf 15906726059) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 13893107776) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 1827023) (lf 210015244632126)) (node (lf 15944596496403) (lf 8855234388183685070992) (lf 1777877) (lf 3391797)) (node (lf 120409073885339) (lf 103916399665325) (lf 15772475619) (lf 3416479)) (node (lf 11476983971) (lf 1859779) (lf 68726792429613) (lf 126454307012636))) (node (node (node (lf 24740957888517) (lf 15302418532) (lf 24740957888517) (lf 24740957888517)) (lf 90671650296583557193433100) (lf 14295916691) (lf 17249067201)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 68725987057755) (lf 3506497)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 128108608643239) (lf 12080701492)) (node (lf 99517413499043) (lf 15503909063) (lf 62129856929839) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 12080242740) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 1794253) (lf 141303419363565)) (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 990910679573102740) (lf 3326221)) (node (lf 100615985488019) (lf 1414164371881812010) (lf 1826911) (lf 3539287)) (node (lf 35736342700049) (lf 140200551833759) (lf 16175145189) (lf 94568200896536))) (node (node (node (lf 11074183301) (lf 131953610063926) (lf 11074183301) (lf 11074183301)) (lf 57727112241161) (lf 14832738501) (lf 1900760)) (node (node (lf 14027071633) (lf 131956697071716) (lf 14027071633) (lf 14027071633)) (lf 62126769446929) (lf 48934106603545) (lf 3244315)) (node (lf 972861642219094152) (lf 35738221977645) (lf 12986944728738600517664) (lf 3309935)) (node (lf 123705863905425) (lf 141300197744801) (lf 15772442795) (lf 92369446043676))) (node (node (node (lf 84122371432581) (lf 131954281152576) (lf 84122371432581) (lf 84122371432581)) (lf 58827831877675) (lf 62128917192721) (lf 141304358985951)) (node (lf 46731190542357) (lf 11363464596172608667668) (lf 15101272217) (lf 3473719)) (node (lf 85837127537679366701088780) (lf 106115557138589) (lf 13134568226422339960868) (lf 3359103)) (node (lf 1351717) (lf 15369609413) (lf 130307900350637) (lf 94569274638376))) (node (node (node (lf 95118293082253) (lf 1015875) (lf 95118293082253) (lf 95118293082253)) (lf 103915460059301) (lf 1744981) (lf 1157564758318907584)) (node (lf 99516339626117) (lf 12752183462) (lf 53332555767837) (lf 3227973)) (node (lf 6375858207) (lf 69823216705591) (lf 1071984270166999206) (lf 1597575)) (node (lf 95119098552453) (lf 14564335815) (lf 69826438324271) (lf 98967589650476)))) (node (node (node (node (lf 1597603) (lf 123157382692916) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 1794243) (lf 1859795)) (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 1540279456911376406) (lf 3260687)) (node (lf 7895918115861830975622) (lf 1126004373065261226) (lf 53332690001951) (lf 3375457)) (node (lf 88521357631641) (lf 1581121) (lf 15638241449) (lf 105563317338136))) (node (node (node (lf 73735) (lf 13087752250) (lf 73735) (lf 73735)) (lf 89464347826477860678582280) (lf 8707854109071898083468) (lf 17114816731)) (node (node (lf 1234000593027235859) (lf 15436054630) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 106114751783081) (lf 14564384981) (lf 3490077)) (node (lf 32437673631771) (lf 68723839311917) (lf 123709890961569) (lf 3482023)) (node (lf 8265006124671624741008) (lf 1153027620231151792) (lf 68727060930667) (lf 102265050841116))) (node (node (node (lf 11342520453) (lf 1695939) (lf 11342520453) (lf 11342520453)) (lf 102815948431523) (lf 16174948557) (lf 141304358756543)) (node (lf 86321931657363) (lf 12148048020) (lf 1558297154291458074) (lf 3359035)) (node (lf 121506840682651) (lf 864795044787617948) (lf 1062977070778040484) (lf 3473791)) (node (lf 24741763391493) (lf 15369543813) (lf 130307497500845) (lf 105564391079976))) (node (node (node (lf 112710479093893) (lf 14228774996) (lf 112710479093893) (lf 112710479093893)) (lf 130304812884133) (lf 119311307530389) (lf 3227907)) (node (lf 6641530511650192507012) (lf 104465886920854) (lf 68725718556701) (lf 3162443)) (node (lf 12819095707) (lf 106115691405487) (lf 62129454243941) (lf 14362001415)) (node (lf 99517413499013) (lf 1044953874766020804) (lf 140203773452463) (lf 13087637548)))) (node (node (node (node (lf 1409359877) (lf 12080611380) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 1679437) (lf 1024053)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 119311441649815) (lf 3358995)) (node (lf 13745439023113) (lf 1548349) (lf 140202833862815) (lf 3539297)) (node (lf 123705863954585) (lf 96716463925156082222497824) (lf 1925227) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 125356808634426) (lf 1122439) (lf 1122439)) (lf 1044931881915957412) (lf 778319) (lf 1144052309766652090)) (node (lf 14161207443) (lf 132503030833297) (lf 14564384921) (lf 3162411)) (node (lf 10404369013426501148690) (lf 68723570745373) (lf 8302034753247350751392) (lf 3187075)) (node (lf 2886000675) (lf 581699) (lf 62129722662957) (lf 116558702215196))) (node (node (node (lf 11342651529) (lf 14362894422) (lf 11342651529) (lf 11342651529)) (lf 837765199746654370) (lf 16174948497) (lf 1153061708313116862)) (node (lf 117108525670547) (lf 34638307581975) (lf 14698569883) (lf 3375425)) (node (lf 121508719763613) (lf 35738356244527) (lf 1892455) (lf 10470088732)) (node (lf 88255274414894044026257412) (lf 8412670172895966150788) (lf 1080994217999302828) (lf 116559507521576))) (node (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 8707709974640019669132) (lf 121510599237829) (lf 3449251)) (node (lf 47830433718291) (lf 35737953558553) (lf 123709890928845) (lf 3178833)) (node (lf 14966841503) (lf 140200686117039) (lf 132506789404901) (lf 15301927012)) (node (lf 8412490009117514285188) (lf 1044953874766020744) (lf 1974385) (lf 125355869110316))))) (node (node (node (node (node (lf 1204357) (lf 102266661453876) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 12175328519692063703106) (lf 13577312605488510795824)) (node (node (lf 1302673) (lf 16107823216) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 990910679573217428) (lf 3178765)) (node (lf 100615582834835) (lf 11511056563710617616424) (lf 1008927827197329564) (lf 3424599)) (node (lf 35736342732825) (lf 140200551866543) (lf 1908967) (lf 17046757502))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 26940786663433) (lf 14027432133) (lf 17181769944)) (node (node (lf 11879456905) (lf 125359358771296) (lf 11879456905) (lf 11879456905)) (lf 35737416572945) (lf 999917878962077846) (lf 3490073)) (node (lf 84628054252200188107194376) (lf 68723570860085) (lf 1843297) (lf 3506535)) (node (lf 123705863938193) (lf 11806208974138999439392) (lf 16040943843) (lf 131951596797976))) (node (node (node (lf 22541666164741) (lf 116561118134336) (lf 22541666164741) (lf 22541666164741)) (lf 1400875) (lf 1958095) (lf 210015244501054)) (node (lf 46730922074131) (lf 8855301943827497320592) (lf 14564368537) (lf 3359031)) (node (lf 981871590655615122) (lf 103916399665309) (lf 15504007331) (lf 3473789)) (node (lf 15235080355) (lf 1613893) (lf 59930162339885) (lf 131951865233436))) (node (node (node (lf 9887797112474236461060) (lf 15435874371) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238059478307651620) (lf 14698602707) (lf 17248952545)) (node (lf 99516071190661) (lf 11437260579666835849238) (lf 53332555816989) (lf 3522881)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 131407277777063) (lf 12214919222)) (node (lf 125905692565667) (lf 8486466157489704943750) (lf 69826572574823) (lf 131952670539816)))) (node (node (node (node (lf 1335431) (lf 13893009460) (lf 1335431) (lf 1335431)) (lf 96218610196643) (lf 1925325) (lf 141303419347153)) (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 1761367) (lf 3162383)) (node (lf 118209782145171) (lf 1414164371881811994) (lf 53332690034775) (lf 3539291)) (node (lf 53328528744465) (lf 9371810785588751483038) (lf 16175145189) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 12214829110) (lf 13221666949) (lf 13221666949)) (lf 57727649128457) (lf 15906480325) (lf 17181769944)) (node (node (lf 7674638256168252833928) (lf 15301836900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 53332287348761) (lf 3277083)) (node (lf 972865490711134344) (lf 35738221977629) (lf 12986944728738332016672) (lf 3375473)) (node (lf 123708011454617) (lf 141300197728433) (lf 9224444023324234498218) (lf 94568469331996))) (node (node (node (lf 92918464454789) (lf 12885917760) (lf 92918464454789) (lf 92918464454789)) (lf 10994736874783114616866) (lf 12396644407632502292496) (lf 141304358985919)) (node (lf 29138736029701) (lf 103915996881045) (lf 15101272217) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 125909316706469) (lf 3383707)) (node (lf 24741763391523) (lf 13758931077) (lf 132507057823949) (lf 98967321215016))) (node (node (node (lf 112710479126669) (lf 1597564) (lf 112710479126669) (lf 112710479126669)) (lf 130303739125925) (lf 12544200349672429617172) (lf 3162371)) (node (lf 117108525670533) (lf 12752183446) (lf 68725987057741) (lf 3211591)) (node (lf 10805829787) (lf 69823216705583) (lf 1044962122311188646) (lf 1695879)) (node (lf 99517145063557) (lf 14564253833) (lf 110621361578709332567638062) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 125356405981236) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1925315) (lf 16779067602)) (node (node (lf 927837191354318982) (lf 131955623329876) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 122610110882003) (lf 3293455)) (node (lf 7896026205551489900678) (lf 1126004373065261210) (lf 69825498701855) (lf 3440993)) (node (lf 106113677910173) (lf 35738356260897) (lf 1974505) (lf 13087473688))) (node (node (node (lf 188423) (lf 13893058618) (lf 188423) (lf 188423)) (lf 89464347826477860678565896) (lf 1695823) (lf 17114816699)) (node (node (lf 10134659219) (lf 16107143280) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 119311441764505) (lf 3309861)) (node (lf 32437539397651) (lf 68723839311901) (lf 141302345474257) (lf 3506545)) (node (lf 8265006124671490523280) (lf 1153027620231151776) (lf 62129722712109) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 14227767363) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 14027432081) (lf 1153061709118554334)) (node (lf 99516071190675) (lf 103366241058964) (lf 16846135515) (lf 3391803)) (node (lf 103914386186389) (lf 864795044384964764) (lf 1044961022799544484) (lf 3506559)) (node (lf 55528357437477) (lf 125908377247941) (lf 1080994218402152652) (lf 13087604776))) (node (node (node (lf 112711552966797) (lf 14362001487) (lf 112711552966797) (lf 112711552966797)) (lf 130303739076749) (lf 121510330785989) (lf 3252619)) (node (lf 7822122132367603810436) (lf 35737953558581) (lf 123709890978005) (lf 3195211)) (node (lf 14966579355) (lf 106115691405471) (lf 57731273498665) (lf 14362402902)) (node (lf 125906229502117) (lf 972891882010476680) (lf 9372026984762366017742) (lf 13892943916)))) (node (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 5436448837) (lf 827477)) (node (node (lf 82209907429036952849055752) (lf 125358687682646) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055115281) (lf 122609976533143) (lf 3277079)) (node (lf 84628054144109948558278664) (lf 35738222026805) (lf 140202699612375) (lf 3391845)) (node (lf 123708011454623) (lf 11806208975238779568176) (lf 7449960491) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 126456320278586) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 909391) (lf 1711436585126035516)) (node (lf 14161240211) (lf 106114751733905) (lf 15101272277) (lf 3309867)) (node (lf 102815008792731) (lf 95509714830349899516968988) (lf 15504023779) (lf 3219847)) (node (lf 11208532131) (lf 1614019) (lf 68727060930637) (lf 117658213859356))) (node (node (node (lf 6198790635083801870468) (lf 15033172035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 8855446076609906966672) (lf 1148555359906676926)) (node (lf 117110136283283) (lf 11437260579666835849238) (lf 9224371956933029675162) (lf 3408193)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 1612349146718330950) (lf 11275395112)) (node (lf 95119098552483) (lf 1630279) (lf 1957999) (lf 117659019165736))) (node (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 121510599237781) (lf 3514795)) (node (lf 30238650343447) (lf 31339772715033) (lf 123709890928797) (lf 3211601)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 15638257893) (lf 15436144742)) (node (lf 8412526037914533249156) (lf 1044953874766004360) (lf 62129856946257) (lf 126455380754476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22f617b82fd0f1d 0x121245fc2a5073d 0x13c429848c187a2 0x12bc24a44f18896) (w 0x8342b048c38206 0x105e20b8016918b 0x16162c282190485 0x6660d38199012d)) (q (w 0x1b120d3c1eb05a1 0x1ce437c46c58e8a 0x231e00184070cea 0x1b9a381c7450e05) (w 0x19dc33a48c98d02 0x1a2c33bc0030ceb 0x1a42465c069026e 0xc04186730e7e))) (q (q (w 0x19409b8135119b 0x1b82032c151029e 0x166431448cf8e76 0x1c00881fc91a3) (w 0x23563a786c691a7 0x236617088d78dba 0xbec14e820d073a 0x23763a7872091b7)) (q (w 0x1d0a46fc4c90c55 0x238636f87438e8a 0xb4a471c7450dbd 0x17442aa48e58186) (w 0x17440fb855491cf 0x239e2c688e691d3 0x1a62475c4f30a59 0x1bcc33dc0830cf6)))) (q (q (q (w 0x23b607882d68d33 0x12c347873d0d09 0x6b404b404b8106 0x36423284868d0b) (w 0x23c623084a091df 0x185a479c74f0db9 0x1cec38348f588c6 0x124c47cc75311ef)) (q (w 0x151414885fa91f7 0x864176856f0ae2 0x1b2e39d86ca91fb 0x1a043ac48ff8ea6) (w 0x240e0c383a69203 0x1812482c5130a59 0x1c1424949078bce 0x2ec08946838d06))) (q (q (w 0xc141d2490982e6 0x24363a7874c9217 0x1b42487c5930aa9 0x1cec39146d18d02) (w 0x1b9c48086468e47 0x1d36479874c8dcf 0x1cba479c0df05a5 0x18143218901921a)) (q (w 0x244e3a187309223 0x18b248ac4610949 0x154424449178992 0x1c6c38c45518c4a) (w 0x246629686e50e33 0xd9c46cc8d9073d 0x24762bf86289237 0x45248fc4ff090d))))) (q (q (q (q (w 0x248617682f102f2 0x101c348873f0ded 0x17a42f089238106 0x1b1c3a786a08bc3) (w 0x1d3c39746c78242 0x249e25a862a924b 0x1ae20bbc177028d 0x243438a492991aa)) (q (w 0x236a496c6431257 0x15fc31348db86b6 0x24c62688630925f 0x24ce44886631135) (w 0x24d626880eb0259 0x6be26681af025d 0x5a318c5910c61 0x3023b4c8350ed2))) (q (q (w 0x21d404b483588ca 0x216400b49378ee6 0x238e47186b290b3 0x24e616686c50dbd) (w 0xb4a49dc5910c59 0x1d14360493d81ae 0x1aae39f86aa8d83 0x18b249fc4d11275)) (q (w 0x19f438b494189a2 0xfec21383dc8cfb 0x166c316442787fa 0xb424a2c4d11287) (w 0x1d1438f494783c2 0x252615a80968e3f 0x252e220844307f9 0xbca4a6c171012d)))) (q (q (q (w 0x25a4a7c21506f2 0xf041fd437786ee 0xf2c22f4951877e 0x155a4a9c3fd07f6) (w 0x1314316495587a2 0x109a4acc59b12af 0xf94252495392a6 0x257631b831a92b7)) (q (w 0x257e31086231125 0xfec1fe83cd08bd 0x9cc16349619296 0x25961c682ee92c7) (w 0x154a359c7450d65 0xa2404b49678a7e 0xcb4198880292d3 0x25b630e889892d7))) (q (q (w 0x394096496f8c46 0xdcc17749718992 0x1c86492872092e7 0x912275c4eb0a61) (w 0x25a492c243037e 0x1d024bac37d06fe 0x132c3164977921a 0x189a4bdc59b12f3)) (q (w 0x166c498497d8b2e 0x26061c082ea92ff 0x25a24c1c38505dd 0x25a618b831902e2) (w 0xdda4c2c5130c8d 0x18dc45d437586ea 0xd641b3831706ef 0x262612a8318930f)))))) (q (q (q (q (q (w 0x25a4c5c51b0cb5 0xb524c6c3870712 0xc84420498f83e2 0x264e49c83a69323) (w 0xc5233fc67f0d69 0xd1418b46b58702 0x1bde37b8406932b 0x1ad24cbc3d10aa5)) (q (w 0xe0c18b46b584a6 0x1ad404b8999827e 0x26761b682e29337 0xa1614782850485) (w 0x6c60d88087036d 0xf944ad86150add 0xab4226860a836f 0x179c289864892b7))) (q (q (w 0x19c437a8406933f 0xade15b80969343 0xe7a4d1c5a90c2d 0xf6c2ab49a586ce) (w 0x16042ab41f383e6 0x113a4d3c53f07a2 0x20c34786710dfa 0x19c61a082d0889f)) (q (w 0x26a605c84d9028d 0x1232382c74f0e09 0x1cf434349ab8982 0x113420380670dea) (w 0x5cc0a346f58896 0x26b618a83130c76 0x8ca48dc32d1235 0xb824d7c577041a)))) (q (q (q (w 0x161c0db49b1841a 0xf942c0856e836f 0x42c17849b38a7e 0x6760ce8684936b) (w 0xe74342c8cf0d49 0xbb407c83590242 0xf542ab49b785e2 0x1a9e38d86a69373)) (q (w 0x98614381c504c1 0xe7a4ddc07704fd 0x75411b49bd8642 0x26fe1eb855883ab) (w 0xbba4e0c21105d9 0x133c31549c38216 0x271e2658630938b 0x18aa4e4c5930c51))) (q (q (w 0x12ec31549cb89a2 0x12c40c88120939b 0x27460c383a0939f 0x274237cc6f9080d) (w 0x233c35d49d18646 0x274e0f882d0919f 0x8da35dc73b0d75 0x2dc16948cf919e)) (q (w 0x275e30f88b093ab 0x1a3a4ecc21905d9 0x114404186fd0e7a 0x275e2c889d693b7) (w 0x9f24eec4cb0c55 0x161c31349df80ee 0x1b8436589b093c3 0x279607882d293c7))))) (q (q (q (q (w 0x12124f3c0eb05a5 0x1a4404149e9898a 0x27ae260862a8d23 0x1a92340c6810d51) (w 0xd2c16846a58e76 0x1304335862a8d53 0xaec15880968e77 0x27b608182e28563)) (q (w 0x18aa4f7c2111241 0x3ec46649f18972 0x132c31749f381fe 0x235c4f649f58b2e) (w 0xbf41ad839d13ef 0x166c02e83fa93f3 0xd3416c49fb89a2 0xbbc146894c93fb))) (q (q (w 0x13fc4d5494d85e2 0x49434283a69357 0x18ac2cb866c93ff 0xd1416b4a018c5a) (w 0x27b446b83a09407 0x101e37d8406940b 0x19f6296867d0e0d 0x1bee08181890926)) (q (w 0xa376c7390dd9 0x5a2337c73d0cde 0x1242383c06d0342 0x9540e54a078a1e) (w 0x282e2d5825e9413 0x141e285840d0a0d 0x15aa285c58f0aa5 0x17d42b64a0d8a7e)))) (q (q (q (w 0x17044564217842e 0x42c09745f58b8a 0xe2c1c68096941f 0xbb410c85f89423) (w 0x197432d84470b52 0x197615f89488b53 0xde61bd8379012d 0x15c21bdc0f90925)) (q (w 0x4b24a4c4470886 0xefc1ee4a13808a 0x2856036815e87bb 0x129a34ac72b0d29) (w 0x80c170472b87ca 0x18e412b8314942f 0x1041754a198692 0x286e04b82eb807e))) (q (q (w 0x93a088c11105dd 0x1282000c13b0002 0x19d4356424f8a1a 0xc5233ac13b0006) (w 0x95418a46ad8c72 0xaf41598096943b 0xaf615c80968567 0xa36ac74f0da9)) (q (w 0x40c17246738ce6 0x288631b865e943f 0x20a511c5df0cbd 0x40c24946958d2a) (w 0x289e1f2856a944b 0x2422514c5e70ac1 0x5644d44909807e 0xa2e1458a0a82b3))))))) (q (q (q (q (q (q (w 0x148a1f3c3c107cd 0x11142924523888a 0x152e1e2854a8a4b 0x17da2fdc4470bf5) (w 0xf0c23545f7888e 0x88e020822288d7 0x17e210fc041043d 0x10411045f9888e)) (q (w 0x45e01f81168443 0x462089c03f0225 0xfc08a4119807e 0x117e220845e822b) (w 0x27d202fc03d00bd 0xe1451049a98cce 0x41601b810493eb 0xf8a1f0c03b07c1))) (q (q (w 0xeec1e443e38076 0x146621e85188793 0x17ba228c43908a1 0x12ec0db45ef887e) (w 0x282e2568a24836f 0x109a025c0350095 0xc8446d442792a2 0x1bd621c86f491b7)) (q (w 0x254a4f9c03713e5 0xca4032495192a2 0x168430685fa80cb 0x19e4001460d8ca6) (w 0x19e634980828007 0x20a347c68f0105 0x1a6c04f40838d2e 0x2d634e80b4813f)))) (q (q (q (w 0x2d226ac70f09a9 0x1cd439240b58e9e 0x1a5e39a87328d27 0x27a34dc71b0e15) (w 0x1d1436b409f8e36 0x1b0e37486c28d3b 0x1a3a35ec73d0d79 0x1cfc344468f8e7a)) (q (w 0x19ce39f86728d13 0x1bc236bc73f0ded 0x1c4400146e98e72 0x20e38880828007) (w 0x1ac2346c6db0d19 0xf1400b46b18db6 0xefe1df8016878b 0x5a205c40b002d))) (q (q (w 0xf0400b43c38786 0x105620a80168783 0x5a36dc855002d 0x1f5c00b46f18fea) (w 0x1c2e43880168def 0x5a387c865002d 0x21a400b47118f72 0x1c9642e80168e37)) (q (w 0x5a399c80b002d 0x208c00b47359086 0x1cf63cb80168e73 0x5a39fc86f002d) (w 0x21ac00b474590c2 0x4e009841a802f 0x106a005c00b0835 0x1db420d4015802a))))) (q (q (q (q (w 0xf861de83e08837 0xf821dec3bd07c5 0x10ec1de43e18876 0xf8e3b786da877b) (w 0x18321f3c44307cd 0x10c1e0460d8522 0x106e3b7841a8783 0x1bda36dc7610de1)) (q (w 0x1e1c38546f18ebe 0x1c2e3be870e8def 0x1c6a387c75d0e21 0x1ddc39247118efe) (w 0x1c963b988588e37 0x1cd2399c7650e65 0x1d9c39c47358ed6 0x1cf63ad873c8e73))) (q (q (w 0x1d1239fc7850e7d 0x1e0400b47458ef2 0x1d3e1a4899a802f 0x25423aec2f71235) (w 0x2c0ff476192c2 0x9e42e585d1002a 0x184c24441ff84f6 0x136431d83188ba3)) (q (w 0x25c09f831289b3 0x13c057476d86ea 0xe1431b83148ef3 0x1ee61c2895c8f2f) (w 0x523ebc5410c2d 0x9fa3fac2550d5a 0x202e1ed80310bae 0x208e15c82af1435)))) (q (q (q (w 0x210e2f985450b5d 0xa6e14d85b51245 0xb8242ac613090d 0x80c0db48598412) (w 0x2674170885d81f2 0x219625d888e90c3 0xa0c1c980870589 0xe4e10282e0858b)) (q (w 0xc32434c685024d 0x1fc2435c9f30492 0x21aa437c3230666 0x21b444488410726) (w 0x48436e86d511aa 0x1a940938049008e 0x33414e83a70dc2 0xd6c4204393830e))) (q (q (w 0xc843da43938726 0x1e2a435c86f0f5e 0x22ea437c2fb05fa 0x189c430c66310c2) (w 0x228c45488b50b0e 0xd6c46d84b1095a 0x61c1d386dd11aa 0x187c4144871853a)) (q (w 0x246e150860a91b7 0x27ca4a8c61f115d 0xb8442c8953840a 0x12402388d512bb) (w 0x266e2c8895092c3 0x544102806300c9 0x1acc170885900cb 0x216635086a311aa)))))) (q (q (q (q (q (w 0x191c12584d30ce9 0x258233ac30d061e 0x20ec42d887706b6 0x1a9409381210206) (w 0x61c1d386dd0dc2 0x20ee14e82ff019a 0x1f043df819113f1 0x132c25d883b0f6a)) (q (w 0x20ee14e886b0952 0x1acc1b5806505c9 0x1a84351885911aa 0x13b40c481030242) (w 0x132c25d88a91146 0x1e0c4368889019a 0x210417f84a90f92 0x19419487c880cb))) (q (q (w 0x8244a940659082 0x217c43d895c86d7 0x10e41dd895c90bf 0x217c276853108de) (w 0x49c09080470092 0x1244ae485f819a 0x21ae0938121008e 0x21ac25888611151)) (q (w 0x1c3a430c8a3116a 0x1da2387c0150026 0xfda43bc0150026 0x12ec451487b87ca) (w 0x267250dc9ed12a7 0x25761b682ff12ba 0x26c24dec29d1379 0x1a7436f4a2191aa)))) (q (q (q (w 0xa74190839f061e 0x28ae2c18628944b 0xb4a516c5870ad9 0x3b40b44a2f81b6) (w 0x18542b54a3180e6 0x28d60f282d09467 0xd4416980db0e7e 0x218251bc3511462)) (q (w 0x235435289ed1362 0x3344e886dd0dc2 0x21bc51b87c9030e 0xd6c3d4888910da) (w 0x254a51bc62b10c3 0x1b2c3a986470a26 0x4c2ce85ee9473 0xef439f85610286))) (q (q (w 0x1cb437980770372 0x19e40b181690cee 0x89c11780830cf6 0x145406180c701a2) (w 0x282c46189cf024a 0xaa451c89530206 0x6441d282a70532 0x222443687831132)) (q (w 0x12a41ad87a91116 0x1a6c35386cd0d26 0x50e46a86dd0d9e 0xd440a184cb1151) (w 0x1ea44378a371436 0xd44518889906b6 0x8be25d86268287 0x1bce45a867b8b0e))))) (q (q (q (q (w 0x23544f689b11146 0x50c3e489d10dba 0x1ea444c886f10c2 0x1ec4ae414386b6) (w 0x1944519407b8cea 0x109a33ac4a7094a 0x49410180451366 0x22ec33a80f905be)) (q (w 0x21ac06380d100f6 0x1e0c44c858707ca 0x22d4451888910da 0x64425889ed1362) (w 0x243436a83211132 0x1b7446a86e10d4a 0x1c4a16fc35b137a 0x134c09d85190d62))) (q (q (w 0x289432380fb01fe 0x22a433188bb133a 0x23544f6890d05be 0x4ee1ad89bd0dba) (w 0x1ee4ce80fb00f5 0x11403a845f07f9 0x44c0928161010e 0xf9433a80f91212)) (q (w 0x22a40c884b10b0e 0x1ec45d86630cc2 0x4ec003801901da 0x1e0c44c82db13c2) (w 0x1b54190888910da 0x228c37086a5121a 0x23544f689b1116a 0x1ea41ad89bd0dba)))) (q (q (q (w 0x27b445184bb0296 0xd6c4de86dd11aa 0x21c41c940198f52 0xc8400c87c91076) (w 0x210440e81431006 0x6643788990f52 0x6203ac4b90c5d 0x23fc322401992de)) (q (w 0x1ee10485eb05c2 0x1914269859f0001 0x1d4c187830d0c8e 0x636486cb0d3a) (w 0x54009800b0e69 0x4c00587328277 0x188c4234143802a 0xbfc0c4885e85bf))) (q (q (w 0x9a2187c4b10a4e 0x2d214fc29f00c6 0x113449140b581f6 0x1d4c32285e30a2e) (w 0x14b429886cb0a22 0x1c0438a830f09e2 0xbfc03d84b10d42 0x49a07dc4ed0312)) (q (w 0x3ec42c812112c2 0xca4066818909da 0x49a187c4b105fe 0x248a194c049031e) (w 0x21da1c9c5110a2e 0xcfc00045198016 0x1a5436c86bf0d5e 0x191c28b868f0106)))))))) (q (q (q (q (q (q (q (w 0x1a9c07d87530652 0x12c436788d50d96 0x617f836d00f6 0xb84451885d1169) (w 0x3ee4f689b1133a 0x222443687830002 0xdb433488b705fe 0x19ac45486651176)) (q (w 0x12ec316433f909e 0x112c30585730d3b 0x178c45183930b86 0xca432386450a26) (w 0x1b2c34b86a70ea6 0x21b43c186cd0d9e 0xcfc07d82a11112 0x1ec33588a90962))) (q (q (w 0x22ec1b68669116e 0x1ee42782ff0cca 0x1f2207dc81d11ca 0x3ec1a6807b019a) (w 0x1ee4278623103a 0x44f689530c55 0xbfc444886d0f06 0xb141db400186da)) (q (w 0xc3c3e4834d0772 0x1e0c16d800104c6 0x213c40e888910da 0x17f4420836d0c82) (w 0x3ee2cb86288003 0x27744548001116e 0x1f241a682d28003 0x185a162c0c3019a)))) (q (q (q (w 0x137416881c38386 0x36c39f81490c6a 0x1940b4816501da 0xdfc15d80a31006) (w 0x222c1dc83b712ea 0x445d862b0f0a 0x6427881d058a 0xd2c1a680651005)) (q (w 0x213c40e862b0002 0x19625d86308003 0x8ba051c20d0ac5 0x1ba41de41498b2e) (w 0x188c00041658cf2 0x22643d4884100f6 0x179c32240018032 0x1ee2c3862c8033))) (q (q (w 0x1d3400c42bb8976 0xd84187c39f058b 0x190c47c8490867f 0xe4e2c8862886ff) (w 0x15522e1c58d0c51 0x17ec10f85a1037e 0x14fc4d9856b051e 0xa3c2fd46af87ca)) (q (w 0x1a72358c56b0ade 0x2407b46bf8b22 0xc7416946c98022 0x14fc2bf85548d97) (w 0xbc414682208d9b 0x6fc11046d985de 0x1c4e38286a08e03 0x2dc08a483b8926))))) (q (q (q (q (w 0xbb4178817910b3 0x30c07c812290bb 0x73410182d505e2 0x50a42fc237046a) (w 0xd844c24143901e 0x21ae2cb884c90c3 0x15aa438c1d31325 0x1c3a43bc3df0bbe)) (q (w 0x211409d470f8016 0x1a2e376868a8277 0x19c12689a10d0d 0x2742472c26904ce) (w 0x2404302495386c2 0x15e42f389109203 0xf342c085529223 0x9a403080ae92bb))) (q (q (w 0x142e1e6850a92c3 0x22d24bac5e70c85 0x188c40e49a180f6 0x228a512c8991437) (w 0x644c288b50576 0x24841d489d49463 0xbba4eac2ed05e2 0x28c407c8a3386b2)) (q (w 0x144c382890d0926 0x28de06d873e9463 0xb4416981fb03d2 0xb451b4a39869a) (w 0x14b251dc2d3037e 0x228c2898a310e2a 0x1f240c484ed0d7e 0x12c430f88af1472)))) (q (q (q (w 0x28c63d4866b1152 0x1f240fa81e5146d 0xc8c16882d31006 0x1ea51cc31d0642) (w 0x28fe45a8a3d8996 0x19b41828a39067e 0x17f43d48a31109e 0x7dc4a84a318c82)) (q (w 0x200c427834b05a2 0x28c651882a10552 0x53c27888cb02a1 0x200c1a887c909da) (w 0x7340eb81d105a2 0x1e0c4db82030466 0x1c6436f86b310da 0x217c02480470dca))) (q (q (w 0x1aec25886a50af6 0xc140c883a70dc2 0x2ba465c2a91472 0x284422480610586) (w 0xbb430582690716 0x8cc40182030b7a 0xb4c3e481cd06a2 0x232c06180cd05aa)) (q (w 0x222c2bd885f008a 0x1b0425885fd0f0a 0x1b8435d86a50dbe 0x6441d386e30d2e) (w 0x213c1548a39060a 0x200c161896090bf 0x155c2a981f70b62 0x14fc2b583ed07d2)))))) (q (q (q (q (q (w 0x17f41198579116a 0x772161c84f0552 0x19dc35b86790492 0xb0c18681bb0006) (w 0xd641c586531422 0x3f4022804705de 0xca410180f90202 0x1e0c4db89cf024e)) (q (w 0x1e14445888910da 0x28e415483050596 0x12c4332884f0322 0x164431686631152) (w 0xe45786bf1146 0x137c03785410025 0x2ec05e81610c2e 0xbc432786551422))) (q (q (w 0x192c161406f85da 0x43405e80970c2e 0x8c402287851116 0x8cc2bc88b50a7e) (w 0x28420b0c84f0552 0x58417786530586 0x1142bc88b5043a 0x1bc10182310466)) (q (w 0x7340fd81e90e7e 0x30c06682d50f92 0x22bc2c8862d0006 0x1b0435286bb10be) (w 0x1b7436f86e10daa 0xaa451c8191074e 0x198c42788a9060a 0x222c51888bb0cca)))) (q (q (q (w 0x18a2001c7850f52 0x4408a406f9336 0xc03741618442 0x20bc4208a251132) (w 0x3ee33480fa8007 0xd84430874d0741 0x12ec0c888bb1146 0x18a431688a90cc2)) (q (w 0xc1451c85971352 0x188c40e80fb109e 0x1ea44208003116e 0x62000c0011132) (w 0x16ec37c400386c2 0x7760fa82d88377 0x7dc16842c381da 0xfb62ef856c87d3))) (q (q (w 0x27a000c0010fd1 0x63c02482ab089a 0xaae2c086ae813f 0x16ee21c843d0a5d) (w 0x193e1e183c50c2d 0x107e210841f08dd 0x1abe21c843f0c11 0x1ade01b80350249)) (q (w 0x1be242fc4e30a59 0x19cc33b86910bca 0x36c076873c8bcb 0x8cc00f82349197) (w 0xc8c0c583a0846b 0x1240c6812692c3 0x36c0768768936f 0x28c62db86d6944b))))) (q (q (q (q (w 0xe82520c2030ac1 0x4c39f4a438322 0x291644580150016 0x8da523c0730065) (w 0x15620edc04703b6 0x150c1e24a498a86 0xb841b582e29497 0x73c102823286d7)) (q (w 0x75602381d4949b 0x27b410189b31145 0x248a527c36d05c2 0x294643f88630ef6) (w 0x3fe0c280ff0249 0x636153818d074d 0x19122f6c5ed0c89 0xc9c4044a5386da))) (q (q (w 0x7dc3544327864a 0x151c10d856c94ab 0x3b406d872494af 0x296e27987bc94b3) (w 0x23a252ec1cf04c9 0x36c3884a5f8a7e 0x23fc00c4a618f8a 0x19943144a639362)) (q (w 0x261447f89ec94cb 0x112c2f04a6786da 0x17863058605089a 0x4d609a8183029d) (w 0x12c4226818f09d5 0xbfc18288208307 0x240e154890289d7 0x1ce2534c663138d)))) (q (q (q (w 0x2982535c7b301da 0x1b6a530c7c501da 0x14aa536c7af145e 0x19ac4e3452b925a) (w 0x29be2c88978925b 0x15bc2b5828f043d 0x80c0e6823094e3 0x3e406182f105aa)) (q (w 0x299a539c125024e 0x21dc3214a7585fe 0x1246382890d0922 0x296243bc5130c85) (w 0xd4416982d103ca 0x79451282d294ef 0x201c3f887b505a2 0xc741988335066e))) (q (q (w 0x29e63528716944b 0x282a53dc34d0f69 0x122233ec4b10cfa 0xf442ab8a7d8c2a) (w 0x26bc51086b894ff 0x40407e88cc8d73 0x96e12d81ca935f 0x32602380c9024d)) (q (w 0x157c105869907c1 0x1a2434846998ac2 0x53c0a8816b00d2 0x158434986e282d7) (w 0xbc41ac8203074a 0xd14168468985de 0x199c4be4a8183d6 0xade16082b69507))))))) (q (q (q (q (q (q (w 0xc5a160c1c504bd 0x287439f4a858282 0xa1c1604a1d950a 0xe9c00f88688583) (w 0x196200fc0cf1326 0x23c2067c28d051e 0xc7c40e428f896a 0x1a5c37148699472)) (q (w 0xa942e083a30c16 0xcc4168881091e3 0xc945124a39863a 0xcc41928806944b) (w 0x2a261e88488950f 0xf44545c4c50911 0x7ec0f4876908ca 0x233e46783a6951b))) (q (q (w 0x2102546ca8d05a9 0x2a34547c8070c3a 0x2a46262862a951b 0x1232549c90110ed) (w 0x18644204a95898a 0x20f2546ca8d107a 0x235c1d24a978b22 0x186c4204a999362)) (q (w 0x2a365468a9b9072 0x4824f4c3d113d1 0x7a42ab4a9d8312 0x201c41e84810a86) (w 0x186c30e86191072 0x1c4c0904807951a 0x201c316483d8926 0x186454b48079082)))) (q (q (q (w 0x1da2403c8071082 0x201c54680df01e6 0xf6c016855a8ed3 0x2a3c3b48a9a900f) (w 0xd9c4f189a48ed3 0xafc1dc4a8d8552 0x1c842af4a8f834a 0x242e0c8890a952f)) (q (w 0x18124f0c4c513c1 0x235c1714a9b8b7a 0x2a862c48628953f 0x29c2551c59b0c51) (w 0x1a0c36e4a71837e 0x1212552c4af1486 0x1d4c3214aa787a6 0x2aae2a286169553))) (q (q (w 0x2ab639486d11361 0x6ea557c4610909 0x179c43b41bb8b66 0x1a3c34380668b67) (w 0x2ac625d83e68d0f 0xd6407c88fb0c91 0x124a47dc2ed05e2 0x1b3e3678ab38d36)) (q (w 0x12840bd80b70225 0x1b1c17144a5894a 0x2ad615883b48d8f 0x18aa55bc335073d) (w 0xc141d34ab98cca 0xb5255dc1910552 0x28a255ec0eb03ee 0x179c2af4a298aea))))) (q (q (q (q (w 0x12ec4a1455f8aea 0x194c148838e957f 0x2b0e2c485709583 0x255a562c4c5090d) (w 0x178c4914ac78b2e 0xde455a45e38bd6 0x25f22f5c1a5032e 0x199446f4923898a)) (q (w 0x2a3617d8a8c92fb 0x18b255ac57f0c59 0x198c4e24ac98b26 0x234633088d09597) (w 0x62566c6610c51 0x179c480497792ee 0x3443394acf8032 0x24043224ad1818e))) (q (q (w 0x2b4e078891e9203 0x14b256ac8ff05cd 0x1d6256bc6471256 0x6444c281250d02) (w 0x83456a801895b3 0x1294299848695ab 0x14ce232891e894b 0x196a56dc3e50ce9)) (q (w 0x184c234811302f2 0x44e28d84a1094e 0x81610482051199 0x18aa250c66b0c5d) (w 0x20ec09244a78cc6 0xa6a0c2c1850a2a 0x1d34521429b8b7e 0x1d362ba8ace8a37)))) (q (q (q (w 0x20ee2cd84cb0941 0x121a466c191074d 0x48a56ec461096a 0x10cc03c4adf8d02) (w 0x25a03cc16302be 0x297a0d2c1a5032e 0x42409744338afa 0x19bc37583c88afb)) (q (w 0xbce08482f28cdf 0xafc15a8379012e 0x23b61a888ec94bf 0x4c005841b0c9d) (w 0x4c00580f495c3 0x2b8600a8ae081eb 0x72a571c1e905a1 0x2912572c289051a))) (q (q (w 0x1eec3874ae78c76 0x2a8451e866c8e1f 0xbb41788179056e 0xe141aa47bb8432) (w 0xe0402d809695d3 0x2ba43dd824302f2 0x2dc16a81eb05a6 0x41c08789d505da)) (q (w 0xbc401f89491542 0x2b0c56085890432 0x2ba43dd824307de 0xb5416989d503d6) (w 0x252405b810f020e 0xfc2c4862d1542 0x86417682f102f2 0x16244a089208f77)))))) (q (q (q (q (q (w 0x864560c2f1007e 0xadc027858495d7 0x151c47e80970c9e 0x15bc32982910c22) (w 0x1eec575849d1586 0xbc4176803f02f2 0x18b455082191292 0x13c04b449d8b12)) (q (w 0xbb432781790522 0x15bc308854705e2 0x8642c489491586 0x194c2fd47bb807a) (w 0x17ea47ec54505da 0xbc405e88fd1346 0x23f617682910ca6 0x144c18183311549))) (q (q (w 0x1ec43db87cb0f92 0x1f063df87890f82 0x213a4d1c3030741 0x2bb64258aeb8c32) (w 0x213a4d1c1891346 0x268a19dc33b065e 0x32c08f86a50dc2 0x1ea208fc33b0312)) (q (w 0x47c4d1c7a30c32 0x205c30c881c823f 0x205208fc11f15df 0x1f0408f88a90c3a) (w 0x1141f7856f0a7e 0x199c33482b70b0a 0x2a844a4865311fa 0x12742c4862d0952)))) (q (q (q (w 0x5e407c800d0576 0xbb41ac82f1020e 0xa0c15e411f8432 0x14fc12082430402) (w 0x47c561856d07de 0x4417882ed02f2 0x8644a48007001a 0x2b0424e85890c5a)) (q (w 0x90208fc2190576 0x1232053c23d014e 0x452100c0e5098e 0x16c122417382e6) (w 0x91215ec59b056f 0x250a24ec59b00ba 0x22f440245858952 0x18fc09c829a8f83))) (q (q (w 0x209a14dc2ad029e 0x434177480592b2 0x202417c8794902b 0x1e84255879e917b) (w 0x12b444e4ac18f3a 0x12bc447489d8962 0x2b06560889d1122 0x211c3ca84ad1091)) (q (w 0x12862548ac10942 0xba2561c5750ac1 0x2acc39342e986da 0x2ace28985e71586) (w 0x20bc578c61b104d 0x205640a809695e7 0x84410a8a110e66 0x2bd602083030f82))))) (q (q (q (q (w 0x2bd44b2810d0e69 0xc0c3e04af58422 0x1f0445e88208f83 0x10457a80968f83) (w 0x21123e0c7c1042a 0x1f063e0880f0606 0x22f643a861b1115 0x43407b83510db5)) (q (w 0xb54168809705de 0x10410882151422 0x2bde30d882e95eb 0xbf41528af515e5) (w 0x2bee30d884e95f3 0x22f457c8afd908e 0xaf433287c112b2 0xa541228055047a))) (q (q (w 0x132c33647c18b36 0x2bfe30d889a95f3 0x1f0445d8b0192b2 0xde440a47c19546) (w 0x205630d887486f3 0x2042581c62d098a 0x256430e8b058c36 0x2bc617c8af0960f)) (q (w 0xde439f4b09960a 0xbe44178211042a 0xde6020888b103a 0x2dc37d82ef105d) (w 0xea43e480f709da 0x22a416882d5069a 0x22a428988990cd6 0x18a455f866b1146)))) (q (q (q (w 0xde62cd895906f2 0xdb417488ff1309 0x17043f742e98206 0x23fe30d88908df7) (w 0x186c44742e985d2 0xbbc57982e91617 0xd341d480f7016e 0x19ac3b482d105aa)) (q (w 0x2c1c3148abf0ce2 0x8f410182bd06f2 0x166c14a824500aa 0xba63e089590b0a) (w 0x25e42cd866d0c51 0x2be43144af38b36 0x17f45794af98c5a 0x2be2583c64115e7))) (q (q (w 0x17f43e0864105d2 0x28dc3e442e98b36 0x20bc276821105aa 0x1f06289861b15ae) (w 0x1f0451bc61b1151 0x1c9406d8a5a8f83 0x84416a851315ae 0x1f0441388911132)) (q (w 0x144c2798ad68f83 0x296e44888990f7a 0x1f04586cb0b1145 0x2c3e582881c8f83) (w 0xe6c18182fd0f82 0x19a444b47c18732 0xde44274b11908e 0x256430d8b1086f3))))))))) (q (q (q (q (q (q (q (q (w 0xde42cd86291627 0x15411e82bd0f82 0x2afc17489590b0a 0xa54122862d0996) (w 0x19a445c43798b36 0x43404b45858cca 0x85450882ef002e 0x22e417e882d0422)) (q (w 0x1f06020884d110e 0x226c58ac61b1175 0x16143e08661162f 0x8f415e862906f2) (w 0x166c14a824500aa 0x1e72174c2e912b2 0x1ea41bcc61b12b2 0x1ea2174c2e90f83))) (q (q (w 0x2c6e3ce8b198c36 0x188c3d181f10f1d 0xba44ac879d0c3e 0x2c7e0f88950963b) (w 0x2c8641782f9103a 0x18644494b239132 0xf40208242964b 0x2c7430d8b20964f)) (q (w 0x37c1df4b2185d2 0x5a594c487090a 0x2c92595c7350cd2 0x2cbe3168b2d898a) (w 0x2cbc598c9591131 0x2c8417481f10b36 0x187430c88169643 0x250c2628af0965f)))) (q (q (q (w 0x2bc658e82f9105e 0x20744a184c51611 0x2bc658e8b2115e2 0x2c1640e89591609) (w 0x2282584c61b1039 0x22da450c8490cd2 0x1eea590c84f0cd2 0x90c1f7857111fa)) (q (w 0x1eee2cd862d0432 0x1d4c1778359133d 0x2b0c559872301f2 0x188c44c47238bce) (w 0xeca599c95911fb 0x2cca59ac343034a 0x224a582cb050c3a 0x2ce630c8b378c36))) (q (q (w 0x2c1417481f112b2 0x22d410187229677 0x22a445d88af1146 0x1fe24eac66513aa) (w 0x23ea59ec847054a 0x144c39185e70406 0x200c152884e8e47 0x1eec59d89d511f7)) (q (w 0x2a8c14a8b270bfa 0x2afc17481eb03e2 0x2bc431684cb0952 0x22423ddc59b160a) (w 0x10844ed4af18c3e 0x124c297852d0202 0x26143ab869b0e32 0xe641cd82970546))))) (q (q (q (q (w 0x2c843c188891006 0x166c31684a903d6 0x132c57886190a26 0xa5e2cd862d12b2) (w 0xe6645b88d11175 0x22ba14bc2970c32 0x1086449839b8c36 0xa5e0f88959052e)) (q (w 0xa5c447861f113d 0x2c140f88abf0f76 0xba458e8aa312b2 0x2afc4ac8b0c852f) (w 0x36c4f78a5885d3 0x1c141bd452f8ee6 0xdee1ac871505de 0x14bc3de8a5b11d6))) (q (q (w 0x23fc0c885130c36 0xb544ac84a90996 0x1d5e55f859b0c5a 0x1d5c3b9c61b1009) (w 0x2cda3abc2fd05d2 0xde43ab81f112b2 0x1d5e279878886f3 0x1cfa1bcc61906f1)) (q (w 0x1e1406d80ed13de 0x14b41bd8ad68f77 0xb543dd87c909da 0x20bc30f88af03e2) (w 0x64428982fd157e 0xba425484c51132 0xde42cd89791152 0xde43d4859b0c5a)))) (q (q (q (w 0xe644688b0085d3 0x186c44b437985d2 0xba41cc837912b2 0xde630c88ac85d3) (w 0xba61748b131641 0x18a21bdc1f11649 0xb62174c59b05d2 0x36c3e1439983de)) (q (w 0xe5457948058e16 0xb141d149db85d2 0x2bc61a382d2858b 0xb4401681e114d9) (w 0x2bd2536ca8105a6 0xbc12282410572 0xb544a1859b07e2 0xb1c122424183d6))) (q (q (w 0x1cfc08a8055010e 0xbb405b8211042a 0xb543dd8ae905de 0x2c7c2cd8abf05a2) (w 0xfc61ca85fd04c6 0x8f4122805515e9 0x22bc2ad8273057a 0x7ac12082d10c3e)) (q (w 0x20bc44583f11006 0xba42cd89db0c36 0x227a139c46d05fa 0x186c45142bd8c32) (w 0x276e30c889887e3 0x29dc3fc4ae99126 0x156c12087f895e7 0x13cc31f85b10b82)))))) (q (q (q (q (q (w 0x7c416a852f0f7a 0x1b7c3a186191126 0x224443a8abf0746 0xe542fe866d12b2) (w 0x166c31489430996 0x9144b1855a8483 0x45402a802f010e 0xb4416a80b70e4a)) (q (w 0xbe55f859b03e2 0x2c924b1c28b0cbd 0xbb41088215005e 0x2564120835905de) (w 0x1fe2017c3950bfa 0xbc51c833503d6 0x22440c8889912b2 0x25644a188270996))) (q (q (w 0xba414b82fd04e6 0x1d4c1b68984805f 0x282c33888f70ed2 0x228c23685131646) (w 0x226426588a9109e 0x2afc41789591286 0x3b41cc4241805e 0xa5e30d824084e7)) (q (w 0x296a1bdc95906f5 0xe663de88910312 0x223c1cc834d05a1 0xdb441d89590942) (w 0x2c1c1bd86710ed2 0xba455f859b052e 0x9043b98241005e 0x166c5328afe8483)))) (q (q (q (w 0xdee30d8846852f 0x9040178959052e 0x213c53288ba8943 0xbc2cd82410942) (w 0x14bc30d87ba8483 0x186445344a185a6 0x275430d8b2c8a5f 0x128408f80f7001a)) (q (w 0xb4416989d303de 0x18a44ac82e9157e 0x90431684cb0952 0x28dc44844a18b36) (w 0x124c47c86428ea7 0x228c45a85130bce 0x113434a47738c36 0x13cc1b783710a56))) (q (q (w 0x1ef41cc85130bce 0x223c4398771112a 0x3e43a987731132 0xea408f876905de) (w 0x2afc250834d0682 0x12a4314895905d2 0x1b4c2cd862d0996 0xbc12082db060e)) (q (w 0x190457c82cb044a 0x9062cd82e90bfa 0x2bf453282971175 0x166c01789590482) (w 0x90618e82d0805f 0x1d32017c02f0f81 0x18743c742978b72 0x15d42f38a9285d3))))) (q (q (q (q (w 0x23741018ac2860f 0x18141ac872f05da 0x179c2dc8575052e 0x2ee05d817286df) (w 0x20420b9cb331039 0x1141fc437192de 0x5ca250c3c70892 0x256401783710c36)) (q (w 0x5ce3908604805f 0x7cc07786150915 0x13c0f682448a57 0xe2c17642458572) (w 0x29c16346d3842a 0xcd447842c7847a 0x1d4e06d82d48e9b 0x1dce01f804105e1))) (q (q (w 0x1eee3a184e10c7d 0x150428184fb0015 0x7ce0f983db0a56 0x14ae0f081ef0785) (w 0x148a3e0c46505aa 0x195e32c865702fa 0x211a478ca970c05 0x69247cc82705fa)) (q (w 0xdf61dc83b506fa 0x27563e180ed1009 0x5e6178817905d9 0x28e61a4814102cd) (w 0x69252dc7430c7d 0x6961da83b7056a 0xbb21dac11b005d 0xbb2549c8dd1482)))) (q (q (q (w 0x248254bc2150702 0x170445749218ee6 0x2be61b982ec95eb 0x51a15bc2bf056d) (w 0xc5c057843502aa 0xa4136826b04de 0x1ae03580070062 0xe920aac3051205)) (q (w 0x4c37b426b8dc2 0x296a136c88d002a 0x46409749038b82 0x18fa08cc08700ae) (w 0x1a140904a5b8b62 0x40c2578a9c95ff 0x2c0612b8318953b 0xb522ccc5990c5d))) (q (q (w 0x2c1e0738b0583de 0x8ca586c0b7025d 0x882589c5790552 0x2c1364b1d838a) (w 0x10c1f3426d911a 0x2ac60218ab087cf 0x1462573c63915cd 0x18cc4214519906e)) (q (w 0x232e07188ca9087 0x21a252cc0f114b1 0x173c2854869864a 0x257629f895c8a17) (w 0x6324dbc305136d 0x198c4f8418d860a 0x25363b9894c963f 0x28723b6c3430ed9))))))) (q (q (q (q (q (q (w 0x444f74a1d8692 0x19be1dd866e93df 0x2a623b0c94b0ec1 0xc0c00f4a9985f6) (w 0x26be01b89ae803f 0x1b1a102c0390409 0x10fc2f142f985f2 0xd3e1a785ea8bc7)) (q (w 0x2a92015c02b1015 0xbfc1b545eb8a26 0x179621f85e486d7 0xa6a2f0c6af0bc1) (w 0x103c2ee429b8646 0x18d428c45d98bb2 0x96a28cc6370c66 0x31c05a425b8a92))) (q (q (w 0x177600789ee816b 0x1c8a015c3d90055 0x29f42a946af8956 0x1c8e30a85528d8f) (w 0x202e31c85a50635 0x29124f7c14502cd 0xfb22e5c5d30b96 0xd2418b43ed8406)) (q (w 0x151c0ef8a08954b 0x15dc556856283bf 0x7d439f4a09841a 0x9cc39f4aad83ca) (w 0x1cfa591ca2f128e 0x17245224b27837e 0x38c57845c98b9e 0x105c20a863c8b9f)))) (q (q (q (w 0xa241c74b2d8c9e 0x5e60bc82ed0396 0x18aa1c7c4ef0c7d 0x1b9c5214b338cda) (w 0x22c41b388288dcf 0x1a5434f81049677 0x16962d286ac820b 0x18ec34ac145062d)) (q (w 0x1ab612982788d3f 0x9fa59fc6390631 0x2b8c46d427f80e6 0x52c51782d314d6) (w 0xad42d585fa91b7 0x162c0e5823d0ada 0x279441341cb8426 0x3f42f2423d91b6))) (q (q (w 0x18ec4c442b58202 0xb822f2c349028a 0x198445648db86da 0xaa42f749899162) (w 0x20c339872d046a 0x264a041c43f0d22 0x1212065c0cb030e 0x22ba11ac3cb0a06)) (q (w 0x19ce40e85ef8c42 0x18743f4472d965e 0x15d43f249938f9e 0x22ca5a0c7e30fce) (w 0x22b25a1c5770af6 0x2d045a188ab0af2 0x206c00c88189683 0x152431c86169687))))) (q (q (q (q (w 0x8d62f28235002a 0x23b25a2c5d50029 0x174c0ff4b4783ca 0x186445841ff84f6) (w 0xaf615e88a284f7 0x2b9414882770b5d 0x18e40ba874f0722 0xdd44c68549167e)) (q (w 0xd2403b806d002a 0x9de12a800f0bca 0x26fa148c5cd1689 0x1f3a2e9c1e70baa) (w 0x129a4dfc81b0552 0xa4413e4b3f8982 0x161c1f34b4583ce 0x22da5a4c3ff07ee))) (q (q (w 0x2d1c3964b4b8c3a 0xc5413b85e5168a 0x131411a82550c26 0x13fc29e42358692) (w 0x1f8c30c87e88a7b 0x2784306856c969b 0x1864425460d8b0e 0x10d62818434969f)) (q (w 0x1fd20efc21303bd 0x17941a4807704ee 0x1fd625d887a84ef 0x157c4ba83df049d) (w 0x2262127c8dd121a 0x2d46457887b8c3e 0x95413b8b45046a 0x20725a9c3490bca)))) (q (q (q (w 0x80c46c4b558c42 0x9dc5a2895e96af 0x8d41a485e504aa 0x132c2c383fe92bf) (w 0x2d1451a881696b3 0xd242f2825504ee 0x9de5a9861912be 0x289a2f2c6190fc5)) (q (w 0xafc3b6495f8b0e 0x72c49282850382 0x15b44a4800f07de 0x18b42a382130ade) (w 0x286a0e5c58914ca 0x84c2c480a703c2 0x4fc0e0831a814f 0x85c4c68097058e))) (q (q (w 0x77c2a3800f0c6e 0x2a820efc2131292 0x162405381df0cda 0x22644bc85fd0396) (w 0x29e2c489570b12 0x267c0e5cabf1145 0x179c302872f121a 0x84e0f1890e83bf)) (q (w 0x85e2d885bd115e 0x22a42d2835903bd 0x1554335842f0bb6 0x78c2c989c90aae) (w 0x85c2fe8621115e 0x77e4a3881d1006 0xd0c54783750349 0xdd42d285da834b)))))) (q (q (q (q (q (w 0x155c15b83cd0aaa 0x15cc2ba88af03c6 0x85e44585fd001e 0xc5414986390bed) (w 0x3c59a820f04b2 0x164c15b420f8686 0xdd431088af03c6 0x85c0ef8295041e)) (q (w 0x20740d286651176 0x17f40078343128e 0x222c13b80a7116a 0x78c2c982c6814f) (w 0xd1c4a341a596ae 0x692107cb5503bf 0x213c152832d05ee 0x2b94108882f014e))) (q (q (w 0x176c2d2825b06b2 0x164c2aa8557085e 0x17f410788af03c6 0x207444582771006) (w 0x150c2f740a783be 0x29e0ef881d014e 0x80c108875d105d 0x155c21785db04b6)) (q (w 0x150c0f185930aaa 0xa942fe8621115e 0x125c31641a59006 0x196409f86630a46) (w 0x106430b880b0cbe 0x150c2c985550b42 0xd6446c420f83c6 0xbdc101831d041e)))) (q (q (q (w 0x78c12d8211105e 0x77c40e8343109e 0x15542ab842f0bb6 0x17f42a181e30b26) (w 0xddc45d8803054a 0x29c1a1884f034a 0x222c13b81df103a 0x29e0ef881d0bde)) (q (w 0x84a0d2c95910e9 0x188444041df8a86 0x84e0818ade841f 0x2b8a10bc6191101) (w 0x2dc1f142598682 0x61c4fc425b85e2 0xd6c28c865e850b 0x111c506429386b2))) (q (q (w 0x186c0d242b78886 0x25242a3821e834b 0x110c04a84470ad6 0x120424c846a857f) (w 0x6fc2ab861705aa 0xbb411080110a86 0x104404a862d05de 0x28bc1f142f7856e)) (q (w 0xb4c1688ae3005a 0xce419e880f0e1e 0x10442098409063a 0x7940fa83e28687) (w 0x9fe0f6827e86eb 0x23321f1c20d05cd 0x7dc50143ef853a 0x125e1ad89608903))))) (q (q (q (q (w 0x111420484470525 0x1634581888a8527 0x12664458217110e 0xafe4418587057d) (w 0x87a15bc57f056d 0xf5402f4519838a 0x21d22a3c3f51296 0x22f22abc4c50c46)) (q (w 0x242a2bac62b098a 0x1c84462458d93ee 0x15e415085c10c0a 0x295410b45f78bce) (w 0x222c24c85f70fee 0xafc2ba8665111a 0x205215fc2db044a 0xb44445837501be))) (q (q (w 0x6fc57c437585a6 0xd0c19581fd0ed2 0xb4c01683750fee 0x222c112831d05a2) (w 0x96a195c2bf104a 0x85c15b8ae30442 0x25416882d3005a 0x220c2b98906812b)) (q (w 0x85c24c82b705ee 0x13cc31f87470d2e 0xd041a6863d0e1e 0xa842e080950752) (w 0x104420984090fee 0x19ac43e82250932 0x15d4332888d1116 0x96e19582bf104a)))) (q (q (q (w 0x96e12d834b06e9 0x223414989e3073d 0xbec24c82a90bee 0x1fdc19a8095104a) (w 0x211411283751116 0xadc10b409584b6 0x222c04a8883042f 0x85e10b888a812b)) (q (w 0xcfc1828abd0f35 0xaa42ba8663111a 0xc7424c825b108a 0xade10b8883012a) (w 0x14c442c85ff0d11 0x1d0c38c82d50c7e 0x12bc36f86e5104a 0x1e6c1828155050a))) (q (q (w 0x15e418e82a90126 0x21e424c82171106 0x7dc2218445051e 0xadc43e818b09e6) (w 0x220441b861b10ea 0x1c3c12d88450c32 0x1044209809506a2 0x18644408abd0812)) (q (w 0xf0a049c61b10ea 0xade0f481fb08ca 0xafe4a082d50aa2 0x73427784e511c9) (w 0xb5431f81d512b6 0x1b043a186bb0d2e 0x233436f86e10dc6 0xcfc446866310fa)))))))) (q (q (q (q (q (q (q (w 0x3c415f879b060a 0x1fdc1aa85c10296 0x20dc30d88750126 0x15d4429876f086e) (w 0xc7412d88450552 0x85c4418579012a 0x24e30c88810932 0x179c43e86631119)) (q (w 0x1a5c31f860509e6 0x126436f86e30e86 0xafe07582be85ef 0x62c17d82930739) (w 0x198c4fa887d104a 0x1a5c30285e7111a 0x21d427a863f0e8e 0xbdc0aa879b057e))) (q (q (w 0xd1438787f70b82 0x18644408093068e 0x104c2228409088e 0xaa42ba876f0822) (w 0x25418e825b108a 0x126410b88830af2 0x164410740939116 0x1344049880f0c5a)) (q (w 0x24c2ab880e812b 0x85c2c88546842f 0x894221808b0882 0x24c407820f012a) (w 0x24e28984928117 0x55204ac20d1451 0x814172420f866e 0x96e154839e842f)))) (q (q (q (w 0x29fa149c5bf071d 0x22c3ed42f7898a 0xab41d3408b834a 0xcb445f41938326) (w 0x22e045888a834b 0x245a156c5130d9d 0x13ec522432b8b12 0x226419fc7c90a06)) (q (w 0xdd625d872a8687 0xe3e26283d10919 0x27a2204cadd113d 0xeb4177441188c2) (w 0x104e013848c875b 0xcec3e483310f6d 0x3bc1ec848c8677 0x213c19c87f2886f))) (q (q (w 0xc9c427433992d6 0x66218fc769063e 0x22c04b41998116 0xc9e045874e812f) (w 0x672220c08b12d1 0x22c4a6419d8116 0xace04582b28887 0x2842222c08b1319)) (q (w 0x22c00a44478116 0x12660458822802b 0x4a158c08b0561 0x22c00540138116) (w 0xd3e045834e8017 0x2b820f9c08b03e5 0x22c07a44f58116 0x151e0458a5e81eb))))) (q (q (q (q (w 0x2d4a11ac08b0469 0x22c1be45518116 0x7fe04581fe86fb 0x1972148c08b0521) (w 0x22c13b45578116 0xf4439189e88117 0x185423b855884ef 0x15d615288cc88ef)) (q (w 0x162645d86631151 0x229a2fbcabf111d 0x88231ec8b10cc6 0x18dc30b465d819e) (w 0x1c3e1e9848c8d9f 0x10da10dc21b1241 0x150c30b44378a06 0x4c00a83be8e43))) (q (q (w 0xf5c3aec41b0e9f 0xe1417a43d787b6 0x1dbe31987d68edb 0x1e6e00680050e21) (w 0xf2218fc2cb063d 0x1dcc193468b8d16 0x1fce38383268fb7 0x117a3fbc4d100f5)) (q (w 0x148c32f480b8112 0x20560d08130901f 0x2052411c059012d 0x19842e1405980b2) (w 0x25c22381108b87 0x20962cd822e902b 0x1fca303ca230c0d 0xf5a3f9c6370692)))) (q (q (q (w 0x211631988378c6a 0x25a429c4fb07ad 0x38452348758342 0x96012816a90f3) (w 0x5ae0d5819b012d 0x197a0cdc6371509 0x197a43ec6350a3e 0x151c121449f893e)) (q (w 0x4244b242198432 0x151e2e685588487 0x220631986350029 0x220e06f80f30c9d) (w 0x19b210dc0110435 0x160e316862b0b06 0x21c2443c21d1301 0x38439f4871853a))) (q (q (w 0xc7c40e488b81aa 0xcc43f4488d950e 0xcd43f648a78f9e 0x210245ec96b103a) (w 0x59245fc8a310c2 0x7d43fd41658876 0x2366451871b066a 0x1cd2483c0931145)) (q (w 0x882487c1e903f6 0x245e17a8315050e 0x2496196829d073d 0xbd617a81c50629) (w 0x340a08a15012d 0x208e01e88229293 0x57a17ac2f5122d 0xa1c58e4917832a)))))) (q (q (q (q (q (w 0x253608386d89297 0xb520cac19510e9 0x7bc392487581ce 0x2b9c220496583c2) (w 0x1446288885e92d3 0x4b409580a50885 0xfd24b5c10b10bf 0x245a2c7c3d10b1e)) (q (w 0xd144014917827e 0x74c49c892492f3 0x11aa0e9c301065a 0x30c16644dd89ba) (w 0x24963b9864e859b 0x202249cc2a906dd 0x134450042df85be 0x26361f981309303))) (q (q (w 0x267e1e8859507f5 0x27de06b81070259 0x1222097c1b3025d 0xfc0f0852b077e) (w 0x3ac09682d5160e 0x14ae221812a825b 0x27dc09649f9820e 0x7e443c412d80ba)) (q (w 0x27de2b9862c90f3 0x275e26889d70c59 0x207a487c90f05ad 0x1ce240fc36706c2) (w 0x7a4378473983f6 0x21c1c84a0d83f6 0x2a1430980c09423 0x29c42b740c18282)))) (q (q (q (w 0x288e14e8ab6942b 0x1ce20b8c1710721 0x274298473983d2 0xb8614082e0813b) (w 0x1cac513c0f905c5 0xc41fd472b91aa 0x2c040094a47884e 0x186c3e44a5f8282)) (q (w 0x77607381dc94e3 0x1fc2543c175028d 0x265a3f8c803064a 0x2a1c18c49978b22) (w 0x95c0054319862a 0x11941e18315086e 0x8d41a4861308c6 0x119450682d4846b))) (q (q (w 0xbec1b38a62886f 0x62c19983a094c7 0x1ab615786ac950f 0x10f621f843d0c91) (w 0xb52324c3331005 0x8345894a8f81ae 0xb5c15b84889543 0x7ec16c42b787a2)) (q (w 0x15541ea8a4a85af 0x1e8a1eac5910ab6 0x145c2f145559592 0x13a422585308bc7) (w 0x13a602381268897 0x178e32285e30c8d 0xfd2355c6ab0d21 0x109c1ee805f0152))))) (q (q (q (q (w 0x109e28b8ad687bb 0x1bf436b85ed0d1d 0x11462f184510dfe 0xccc1d388e3029d) (w 0x17b600d86868bc7 0x11bc20f83bb08a1 0x1a9425886b7087a 0x1b7c370890d0e06)) (q (w 0x12c429885110dba 0x107e30f870a8777 0x1a9438c809d024d 0x1bc204ec6e10dca) (w 0x1f3404580db01da 0x3b432744518f5a 0x1a1e07680168a23 0xca415386a504d5))) (q (q (w 0x36c343426b8322 0x216c0db88668d0f 0x10f621e836a8d6f 0x64425884270775) (w 0xeee04e86e50e32 0xed43e846d7950e 0x64425886d6876b 0x274236bc4ed019a)) (q (w 0xd840c884b10776 0xe921ddc4ed019a 0x1c4c09146fd95fe 0x22c4654123892a) (w 0x1c4e076873e8dff 0x216e182802f0f9d 0x289436586ff0f19 0x1bfe19b8789066a)))) (q (q (q (w 0x13a2433c8d506d5 0x36c1e244e981a2 0x22c24088e901da 0x10f6153843c91c7) (w 0x1b8443386a509d1 0x10f2433c4b10dba 0x2324340890b09d2 0x1c5438e88d5121a)) (q (w 0x280221ec1910962 0xdc08248e98976 0x4161a283e8806f 0xc141f4c02f0fd1) (w 0x228a525c7a913a3 0x2a1e296851311d2 0x12c40c88641072a 0x2b7e0168b2695af))) (q (q (w 0x28ee1a38a3b05a1 0x13b44e78a7915ad 0x3e451d87c9019a 0x210441782ef05da) (w 0x2b5e1ac836106ce 0x1ea42588191150d 0x19041ca861b1302 0x2c44c28036950f)) (q (w 0x30c39f8427139e 0xb4c401802d03ca 0xa9c14e829905a2 0x1a0452183a5063a) (w 0x1c7421e890d1192 0x22244368a870e2a 0x292c56b84b10322 0x2c2430d89810f52))))))) (q (q (q (q (q (q (w 0x19041ca846d12de 0x3e4178882e806f 0xa7448586fd10ce 0x1cfc13585511006) (w 0xb44169802d0186 0x1f241a38a3b145e 0x2224436803709da 0x292c56b84b10322)) (q (w 0x2c2430d89810f52 0x19041ca846d12de 0xb40f2873e806f 0xd4416882d3145e) (w 0x243447488be84d7 0xe544de82998dba 0xa9e3b48ad70c82 0x1f24153826b1005))) (q (q (w 0x1ea401b87690776 0x25bc584861b1496 0x19041ca898108da 0x25c3bc873e806f) (w 0x43c03082950892 0x5441d385310222 0x1acc3708717120e 0x1a8435186a50e0a)) (q (w 0x1f240668333139e 0x270407c8a3b0362 0x20bc54b82ef05da 0x6443c2835906ce) (w 0x260452587a90962 0x25bc5848a811006 0xe5423680370fd2 0x2c8a030c61b0c82)))) (q (q (q (w 0x13b40304111868e 0x200c08887c90dae 0x2c2452587a91502 0xdc3f4898112de) (w 0x19041ca846d0c36 0xc8414c8a42806f 0xd843e4826b1006 0x1ea401b87690776)) (q (w 0x26044b78b091496 0x19041ca846d0c36 0x18642d878e806f 0x251c14ac7130f91) (w 0xa663e4875305b2 0x64406684ed0bc5 0xde01b8a36854f 0x243446d83ed0c89))) (q (q (w 0x10bc01943bb91aa 0x7d40f286f087db 0x7bc36d44278f9a 0x78621381eb03c2) (w 0x7be0fe80311691 0x1eb2213c1f11419 0x7ba21ec7d3068e 0x7ec01481310a76)) (q (w 0x6fc11c873f01ce 0x271408581070c5a 0x14ee17784cf05da 0x206a2a8c09104bd) (w 0x186441445e39352 0x7a40fd80168daf 0x186c53788ae8e27 0x133c564471d8c3e))))) (q (q (q (q (w 0x161c267862c8f1f 0x4c408488228fa7 0x676266819d0256 0x2a6a266c4cf1569) (w 0x15c098485b854a 0x20b417d87e690cf 0x20ac17d87e4917f 0x241e30d87e891b7)) (q (w 0xc8c1624a0d860a 0x24e43d142c586c2 0x24e63d487a70f4a 0xda187c2a9061d) (w 0x253400b40378e3a 0x253630d88b68e3b 0x7a4521c6191155 0x292e16882d314c2))) (q (q (w 0x20ba543c61b1169 0x1fa445b88b514c6 0x297c31c8012952f 0x13e627c850114bf) (w 0x1b4220863b14bd 0x13e451c816300ee 0x7d438885018282 0x22c3cd8a611406)) (q (w 0x113e024844e8f37 0x113a164c2530591 0xaa458982370416 0x34280420b8af2) (w 0x1a1c50181f5002e 0x2b9c34a8a44889f 0x205c2e787c28a03 0x7d40f288048b9f)))) (q (q (q (w 0x1f0c1a882d105a6 0x114450146878ffa 0x22c22746958f9a 0x20043b487c7068e) (w 0x113e19a8325066e 0xa563e480db0529 0x1e6e3e2879b0ffd 0x13e451c807714bd)) (q (w 0x1f160fa8a0289f3 0x1a5422884f903c1 0x11463d687cd06a2 0x1e9c3c88a630f49) (w 0x20162678a8289f3 0x29860c380cd0df9 0x2b4241fc79b107d 0x33409041d183a2))) (q (q (w 0x16c43024a83830e 0xa1e143851895af 0x174a28cc3951119 0xd3411e45d38a86) (w 0x9de2c88276847b 0x592446c34914bd 0x13ac1da41658076 0xa161918284876b)) (q (w 0x2a82275c5771189 0xcbc06548c585f6 0x25261a489488197 0x17b2438c32d10e1) (w 0x4040c245ed8132 0x2760c7809c830b 0x2b622c6c2fd0b19 0x21c0354a5f895e)))))) (q (q (q (q (q (w 0x82e182820a80d7 0x21c2065c3030195 0xd42f648718602 0x6162578184806b) (w 0x82a035c40d00d5 0x15cc4a0420b8872 0x2474266866c8bdb 0x2fe05f84dc9543)) (q (w 0x13762d681c90a95 0x2b6618283030f9d 0xe601d80390ac5 0x240439783591525) (w 0xee2f385c10c0a 0x150c0bc86931481 0xd8400c873d0eaa 0xb543c980f301be))) (q (q (w 0xec3c681f7020a 0x1e9c2bc85e70552 0x157432083951272 0x158e33389ea82f3) (w 0xea0bccac702f1 0x1e7201dc29d0af2 0x224a0bcc03702f2 0xdbc31687938b22)) (q (w 0x3ac44b84cf0552 0x240632083951302 0xb4a49cc03b06f1 0x27ae30c87fd068a) (w 0x67400b808913f1 0x130c16a81f503ca 0x1dcc01b88971002 0x7940838b2c8987)))) (q (q (q (w 0x132416a81f50256 0xb1444987fd0302 0x1da426182a90c32 0xe544c0893913d6) (w 0x5e448087730c82 0x13242e842c5806e 0x41c32783bf0e4a 0xb540f481fb0db2)) (q (w 0xdc3b98901058a 0xb160bc855d044a 0x130c154836f0d0d 0x19041ca89811272) (w 0xdc0bc8901058a 0x1fe426485328987 0x1c7401d87af0db6 0xb540f481f703f6))) (q (q (w 0x89401b89010986 0xe540bc89810aba 0x260440282c50c82 0x5e6320839502f2) (w 0xe5451e84c50b05 0xdc3ce87a50c82 0x17642d742c582f2 0x14ce51e88aa8987)) (q (w 0x1b660bc85af8c32 0x271455082bf1129 0x19041ca86d90ee6 0x26041628179006e) (w 0x5e61628641072a 0x5e432088051301 0x1e8a0bcc395058a 0x37c39e42c58b22))))) (q (q (q (q (w 0x5e43d446d981e6 0x16f41ac8ace8db7 0x41c55688030a76 0x22bc0ce80890a56) (w 0x3ac15f82a905aa 0x18b444c88b70ae6 0x260440289c5099e 0x6763b98641072a)) (q (w 0x1b6c0ce87f71169 0x1e2a0bcc03702f2 0xdc3ce819d92b2 0x1e3c592452b82f2) (w 0x19041ca87dd1302 0xafc09685e48a77 0x5e429d88df0992 0x14ee3b980370a56))) (q (q (w 0x2264264812d0fd1 0x14ac0bc80370a76 0x15742b184f8825b 0x14ae30c87a282f3) (w 0x13040bc87a5156a 0x157456384f882f3 0x1e9c21987a289f3 0x288c154878d0c32)) (q (w 0x26143ac88c9134a 0x1e942c184b50f3e 0x1bfc0bc87a109f2 0xbec1b38641072a) (w 0x15520bcc7a90f22 0x13140bc878b0c32 0x4b401b879d0f52 0x298c4d4889682f3)))) (q (q (q (w 0x209c32083951302 0x22542668b248867 0x19041ca89810866 0x1e3c57444339132) (w 0xe544c084330fba 0xdc0bc812d0c82 0x23bc3dd87308867 0x20a42e087390c0a)) (q (w 0x179c1a286190fde 0xb4c16a82a90af2 0x1b2c40f8367105a 0xa5c41444cd81d6) (w 0xde414bca8d0552 0x2af437d44f9825a 0x2a341548579159e 0x3e450982308a77))) (q (q (w 0x1aec16a83e3039a 0x2adc36e86e111aa 0x20021f1c20d053a 0x22fc41683e3157a) (w 0x4b426684f90a76 0x3ac36582250992 0x23ba1f1c1790866 0x1c442e086df0f76)) (q (w 0x7ec0f487ff073e 0xd9c16a8abd0552 0x2a8441588db1166 0xe542b183e30b5e) (w 0x894264812d0c82 0x5e421980eb0d96 0x5e432083951302 0x22dc5318a3e87c7)))))))))) (q (q (w 0xf8c4c08563105e 0x10cc0968641072a 0x186459d43e382f2 0x7ac16a44cd8c82) (w 0x18fc2fa87fd09f3 0x1f043a1848709c2 0x643f1877d0ea2 0x3ac36584c90c32)) (q (w 0x1f4c3f2453b8ac6 0x14e44e245558a76 0x1f04243805d0262 0x3ac195877f0a73) (w 0x133429d85550992 0x99b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,14093884491596093202491),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(12,1720444884228038718),(15,217897094172643672122158424069),(18,1740983784122442582180239336839755547642213425324222423046),(21,594281948876630275651066503301),(23,11342643257),(26,23576857594766550171230217),(27,8523522113),(28,196819561537543),(29,453124442385416926903868432425),(37,23575750763100529028571140),(44,972863841443676305),(47,756688309946753156),(48,810731500172943412),(50,17181745367),(53,41542594117089027558991259578693460101),(55,17180885077),(58,140753059455191),(60,465517444485211665817465389188),(61,1892568),(65,14864949370218001117613549509815279361441611458073511965360134),(69,102815948365981),(73,12618144956902229598230),(74,108203546837467422882455593),(75,95668115996806),(78,794786825066937048360493940753),(79,129661463554701342867070988),(81,13208337187766832390185),(83,6899843481525132689521),(90,15237393441090730926099),(93,117658147291287),(95,117661972979867),(96,57430913249726052638556307),(100,693273020434064477219677478917),(101,2398315446753187569689),(103,1153061709118038183),(122,70730204146705234585125013),(125,1974465),(127,693275741697817797491660365832),(130,125906632220845),(136,842272647463280764),(137,633902377437122862257838407832),(138,963857191877664914),(139,963870386419859607),(140,534854781218009700555769921681),(143,127005875314844),(145,217903743633599932210637602824),(150,824258246134472728),(151,4543794599349214674518097890771080),(154,703177749821822150881258446868),(157,1053962173263904832),(161,1053962173263806516),(164,17181843671),(170,96718234826097956214775833),(172,121506639339669),(176,569517102022847943322591494295),(178,459406197741830160),(181,869290396399902854),(184,9371810785588483047585),(185,13245271212161739063344),(187,1004422574141300882),(188,815235103961128984),(193,106390084321065884673318929),(194,3579060194255640403976),(198,11806208974137992618001),(201,96718234970215894344990737),(202,783714856385847430),(204,1013405584475791494),(205,9408695264887715373203),(206,117108189233176),(210,96718234826099056733233197),(211,103366241132713),(215,1013416029299327112),(216,1008911880453062808),(219,127008022773910),(221,119687825596956837415600194),(225,137453047685283),(229,11342413910),(232,7971237063815150945123326367014918),(233,2398355981899217051668),(234,732891937394506636878170759173),(237,732891939054749633958316810245),(238,846776247359053957),(239,129757741392035),(240,815242252061605928),(247,4624924244414758110567559693877384),(249,8560320691625230835845),(255,4888600513163336140453903810756748),(256,990909029164490905),(258,1582191373794258791636246970105860),(261,3300664114128138246754772526737410947513786374),(263,96718677764131256136867865),(265,1072082673599156540547327492104),(267,421963096293700297373998323740817594908676),(268,574474000815766656490729963654),(269,1040449173949014168),(271,819750800968704162),(272,1035923583082487970),(273,1035927981531652258),(279,17181769943),(282,534854480056560543610554261638),(286,869294795788623926),(288,12148047933),(289,140200014766233),(290,1044930232648343685),(295,1022603762377029074485538250853),(300,1031430430090764451),(301,96718234826099057001693225),(304,128655344099495),(309,99517413433468),(310,1144042962843959422),(313,846776247090651269),(315,129757741809877),(317,139653278580861),(319,71333560125763489614766213),(322,26296534919090384597655577),(323,100067035119783),(325,131403183644834),(327,122060220833990),(328,1067479020399337635),(329,14020088508101597700156),(330,815240602996146204),(331,37886689592892520061553273762077966377),(332,6936791016167084883996),(333,2329605747565473735624486010010651455923950755715811016710),(335,742796666782169733297973993489),(339,1967604201008001366041118856396825),(341,76775645023141755612479656),(342,11474446824332237398038),(344,869292046472691846),(345,1085464828586475654),(346,1260143204043472814577201588117687783630356484),(347,69218973125747449649070214),(349,1892567),(350,15302574166),(351,9482657895311513690246),(352,128654404575399),(353,846776247359086725),(354,128103306002456),(355,594281343638853625652685619364),(356,594269254196203549972615200912),(358,11363865418738669363236),(363,1031427680908771461),(367,116561118920768),(368,11437481259347179135023),(372,98966248071192),(373,12752183431),(377,855784545655709849),(378,619039539887927506183302480022),(379,1044961021926867092),(380,217896187293811511616619069460),(387,314470926117851349313292787760),(391,314470925933212750347397169193),(396,75565907353110006476275858),(399,105565599014965),(403,75564763632451740893315206),(404,693275741697817789794676277265),(405,127007888580761),(412,105564659490869),(413,105563585749045),(415,1053963823134769180),(417,1053963817161752604),(423,77378373722802569438535814),(437,6287740115727710018373574700695556),(439,55313042283376089710239792),(440,14228553812),(442,127008492937366),(443,138001259675772),(444,131956697178224),(445,116561118470208),(446,77380661164111953040482438),(447,4685968442364189663302),(455,125908847075476),(457,2097381),(460,4543784684947424010530603158454297),(461,15301640277),(470,1157531219388539030),(474,864791187838910489),(477,8377209640310172884595161027772471),(478,21878325319),(479,887298196832829572),(480,109412279795844),(481,950348591616016516),(482,1022406185653944452),(484,1459212463857246212),(490,1062975417147867270),(491,1053968221517553861),(494,4706083593994918269281531493286020),(496,21878194247),(497,815221355904835608),(499,15436792007),(500,83571205677096),(502,71636418715908711663075461),(503,792310943992116007042155880473),(504,14362001493),(515,15053020595190753755202),(516,8412706206637498335318),(517,923326993851793540),(520,125908847091925),(521,8117540287062857556101),(522,986377388634980484),(523,1058434982672908420),(525,128657491853447),(527,1026909785281298517),(528,15302557796),(531,1031423831544315944),(537,954862635328217112),(538,71334482607099957166186636),(539,69218862436271958973906984),(542,6973684503757633945628),(544,75564800543947689550807174),(545,100616119697552),(546,1148522920890466438),(547,1148522920622030982),(549,106389641527145573804253216),(551,72543851026931179328118845),(552,557138911035487648456483602460),(559,1080987069898653840),(565,981902380739747986),(571,8707894648615906992292),(576,1031427131153162388),(584,1022608598670675400953705463895),(587,96717644530287048760156189),(588,7010587004059828691102),(590,96768365985945),(591,77078245444444386833711255),(592,1044943970637488137),(594,42706013458937791491478316401236033688),(595,17114603736),(609,619042563973575665557716697258),(614,310374907489881239899167353546575813550120),(618,1945606722245320730),(620,995415926790119594),(622,126459139874987),(628,693273021504043192437245681669),(629,13208364209366676987945),(632,106389641527145573267013661),(634,137454658732236),(636,99517413531796),(640,70729687574825176061419644),(643,123160135106716),(645,132506520928461),(648,75564542176938467574038662),(652,102266661511229),(653,115758226189219107797663769),(657,1008928926708973726),(658,1144036915530088606),(661,125354527137816),(663,125359358976096),(665,125359425896548),(668,557138307531808533531864498310),(670,68010268680586249578479773),(675,8671001163216125796516),(677,1053968771944571042),(680,1053936882281627807),(683,869292046204256390),(687,13208440776058035019846),(689,16175079637),(698,792315780876008606474164346905),(702,7969817686545936883848),(706,141300197212272),(708,141295700901984),(710,240186664156296374513909964825),(711,8892362086604223414470),(716,140753663361193),(722,1067482317055295675),(724,633902377990552192321987133609),(729,14093884491596093464663),(733,1585320401054588960),(737,17114734821),(740,1085497817693896828),(741,1085497816955330684),(743,8412557554861224656924),(744,1130522268021588116),(745,1031441426414936227),(748,131957302001836),(750,963870936913961112),(752,500914421643819640010762882085025894088710),(753,123707138637876),(754,125355600879656),(757,2576106206327918440218564139098134),(758,1253481),(759,15301836853),(762,1080989263283986477),(763,116559574646868),(764,1080995317913796782),(765,1144046262788374702),(771,7464558159129905195981896342437936),(774,8744797146711359742118),(792,17181745368),(798,1157550457016320096),(804,774687309991223325),(807,1125988977083465860),(811,77380661420844622813020374),(814,77380661420840221007995042),(823,25390246427773483714920452),(824,106115422920868),(825,15302295676),(826,636378257774015594384877731990),(827,14647012050793696116740),(828,14610172612439680614406),(829,17181761751),(830,240188780772717486579109855257),(831,3514653),(832,3547417),(833,1860038329056813078),(834,2629913),(835,1026920227554033692),(836,3712052372729338727740950119317536),(837,1211514484351868932),(838,3350797),(839,14351918195407746891782),(840,14462598659850004201478),(841,3481959),(842,56523960545033497080037404),(843,3481969),(844,59485184133954048180597458016432947206),(845,3514711),(846,1900759),(847,986392784616775837),(850,3449113),(851,3514649),(852,106115020202148),(853,10441208451781321949190),(854,56826413392396192471875724),(855,453124441942650032041201688661),(856,76775645036654204836135110),(857,3416349),(858,9224218816401341014189),(859,747680008361394243),(860,255046175757382102974789394468),(861,3449129),(862,3186987),(863,1876183),(864,3416365),(865,3547437),(866,3416373),(867,71335183677956398759051412),(868,954852741670437013),(869,12147916861),(870,129757876101284),(871,140202900865211),(872,3547447),(873,140200014897321),(874,3383611),(875,125356540403766),(876,7859128216003466666008),(883,314466089897892898503926415385),(884,3252551),(886,3252549),(888,756693807639068712),(889,140751917776998),(890,2292174757820739162940198795452420),(891,1144003375592931454),(892,14610298737421724516418),(894,1785012996066870552296478654775316),(896,1035923583082487973),(897,3416405),(898,3383639),(899,66497856833785376866992273),(901,1026909785281298532),(903,990910679572709509),(905,8855468579212129091696),(908,3514721),(909,963859390498111574),(911,3416421),(912,137454323122339),(913,1062977070777917636),(914,954852191243370580),(917,1022608296107134116349730029623),(918,1867956),(921,810737003167514676),(922,864780198695960640),(925,15101239489),(926,729666712316706840),(927,89070240825468),(929,3416445),(930,1008895386771816544),(934,309519165813032273039031902240),(935,8634058123378244501636),(937,99516809453715),(939,5756068766866727477272),(942,1053962173263945860),(944,594281344819634411846419677316),(948,1523770),(950,1148520721598955670),(951,140203505000658),(953,1499271),(956,62870636635070970534658181),(969,128107332534356),(971,1148521271623344298),(973,569520427085446293702431834140),(988,1148520721598988442),(994,842272647731642501),(1003,137454725931218),(1005,9224214310602019152016),(1016,837764093053476908),(1017,5172559199072495879951453772742790),(1018,1040449725382819976),(1019,1892505),(1027,8707908163812835106949),(1029,1080987069898653871),(1031,631424986680928959785380331678),(1034,9408807852128748044422),(1041,95668116070537),(1042,17181630633),(1050,959351393092796563),(1051,9408970009756571443397),(1053,15101075625),(1054,232759326963668701521337565204),(1055,569520427085419228671005523996),(1057,1148547663124029610),(1058,1148555909058437317),(1065,8634107672321068671133),(1066,1130524467246309524),(1068,963857191877664917),(1069,111225344864159682825560109),(1070,963870936712544405),(1071,972878135094853780),(1072,14093884482798926438459),(1074,119311239397460),(1075,7969754636150751002769),(1076,4362575931),(1077,128105990455360),(1079,756688304644497463),(1080,2398315445104255696916),(1082,99516809420933),(1083,1720444884026662999),(1084,69218235075823471862808709),(1085,14228095077),(1086,1148548761561784510),(1088,140204578537635),(1089,9224331403092080894086),(1091,1040434330542137494),(1093,729669461565677692),(1094,8043699253277296402579),(1102,1008923970248548377),(1104,1157542759495286848),(1107,810740296265998376),(1118,98967589756989),(1120,1031445275444158674),(1121,12618009843414642122777),(1122,89464680079549716725309476),(1123,2150158270771006118228631549427716),(1124,3547457),(1125,815240603533221912),(1126,96717644530287598515912729),(1127,2109531549120834369277268628602888),(1128,17114734761),(1129,1026915284316102803),(1130,3383607),(1131,2629943),(1132,529893046795635527360887398461),(1134,3383655),(1135,17181614233),(1136,3121473),(1137,596757225082541999400217190534),(1138,224496517633718386492145986908729745885438107503951876),(1139,1085493419445690532),(1140,139653010874560),(1141,106390084249006641569333277),(1142,959366238043406493),(1143,990910679572750483),(1144,34156213174255431560331334),(1145,117110606307475),(1146,137454121869525),(1147,3449175),(1148,7822284278442500759577),(1149,864785694777548849),(1150,14228095029),(1151,123159530414176),(1153,15385147569555768836141),(1154,106390158035981836896362528),(1155,11274985512),(1156,100065961246871),(1157,96717644530288697490612249),(1158,3383679),(1159,69218087569438070401024064),(1160,38387564223370525569056809),(1161,3121521),(1162,972895731307823254),(1163,56826413320329801267052684),(1164,11843246596168608317472),(1165,111225344855152482161369129),(1166,17181761765),(1167,8302007727800892760212),(1168,963870936712544402),(1169,17181843669),(1170,1126000523029397636),(1171,17181630677),(1172,2548009),(1173,3137889),(1174,15369773249),(1175,140752992379096),(1176,17181769881),(1177,1157541660923265108),(1178,959366236701114504),(1179,954858789118541908),(1181,1876184),(1182,103366240968851),(1183,1876121),(1184,1900697),(1185,1769641),(1186,1384601),(1187,103366241099939),(1188,463042169349179571497212215443),(1189,126455314186407),(1190,16107044949),(1191,869295345141883030),(1192,15301836885),(1193,96718751334931471333040153),(1194,1044961022799683748),(1195,1900757),(1196,1745065),(1197,111225344855152483302383633),(1198,129757876101325),(1199,130857387704535),(1200,96717644530288698228932637),(1201,77078245372373047088341154),(1202,7822234731705210650708),(1203,1062977070912282820),(1204,505136362441764487509492940924),(1205,972895729294188692),(1206,14227767349),(1207,1736757),(1208,959353042561581192),(1209,106115422937238),(1210,1720444884228038750),(1211,1715941284600668222),(1212,851283146057941036),(1213,1843369),(1214,140202028310681),(1215,17181253785),(1216,139653010686105),(1217,140200283398294),(1219,56826413297793655282065463),(1220,1157550457016418404),(1221,9445881521098324631742),(1222,8597155624180797087892),(1223,125906229469332),(1224,837737704774410285),(1225,12080971816),(1226,9224227823600461521050),(1227,129757741859029),(1228,9224218816401340883101),(1229,15637381205),(1230,11437553315291949621270),(1231,8449581680389763965064),(1232,14496530534),(1233,15302066200),(1234,96718751334932021089067056),(1235,127008962683044),(1236,1974497),(1237,1013427027301343380),(1238,57430913249733199866814610),(1239,1764762774112797123438590556241924),(1240,11437445230550160171049),(1241,127008962699430),(1242,118209782268057),(1243,84628054292737532555853841),(1244,1044961022799282309),(1245,71334187369106840803901597),(1246,96716463925155532466659369),(1247,8855247895676850700337),(1248,104465886945443),(1249,118210252169369),(1251,17181745377),(1252,17181745321),(1253,2097305),(1254,2097367),(1255,693275741587177865995402526740),(1256,684615317443780633),(1257,125906699329705),(1258,8412530538214551486492),(1259,139648245416021),(1260,127006345191593),(1261,14227906644),(1262,2097377),(1263,71334187369105191335133341),(1264,17181761749),(1265,11843273600171770306601),(1266,117110606307485),(1267,117110606307481),(1268,125908847075538),(1270,11437373172956122243097),(1271,66499000599488434212601996),(1272,17181712599),(1273,1582191373794443236556237485244420),(1274,1148548761762881719),(1275,1769577),(1277,108864805871769),(1278,869294244891959444),(1279,1785012995462407642489164067422216),(1280,139653010882752),(1281,842272647731773588),(1282,215421214167891417464180047897),(1283,12618009845614873600070),(1284,31133566412665653113053225),(1285,12617996332616766644249),(1286,756651471004966937),(1287,7969961814378463568008),(1288,9371810785588483047569),(1290,70126220951332925597876389),(1291,1396207697866981431),(1292,1058450378587480221),(1293,12080611413),(1294,75564874330930581660008572),(1295,11437373169657520111641),(1296,15237474509734327803945),(1298,102262970523709),(1299,1396198901773959223),(1300,13208440776058035019814),(1301,17181843687),(1302,130857387704486),(1303,103366241001619),(1304,973055027054508584266096984109),(1305,12282150975),(1306,103366241132707),(1307,15033172053),(1308,66497819940297229112336524),(1309,842272647329063036),(1310,1892577),(1313,126459139039334),(1314,128657491853436),(1315,70126110225840184721973384),(1316,1062975419295498403),(1317,8486349050150531153948),(1318,732891937394538163725098360867),(1319,6288118974645856881521686917603353),(1320,564532698138107373520033136656),(1321,1720444884026351671),(1322,125907034874029),(1323,1071984270166646947),(1324,815240603533221972),(1325,1711498158918041660),(1326,742782159229612500528939687948),(1327,2576106206327918440216363035443208),(1328,1785062514575357729184924395839510),(1329,4685981958109330333737),(1330,17114661057),(1331,38386973832960382882734105),(1332,17114636513),(1333,55012803243485373355442204),(1334,6936818044362253762588),(1335,1876193),(1336,10469679132),(1337,402940849126372731157098446741605405892616),(1338,38386973832960382815510553),(1339,954862638415978580),(1340,2892057),(1341,7121294495048188510236),(1342,1022435876964696212),(1343,8560320693277451124884),(1344,102816485318825),(1345,693273021504083733080027897878),(1346,9224227824150619857043),(1347,15435874389),(1348,1031443076219551892),(1349,117112082825364),(1350,38387564200831634429632553),(1351,99516809420947),(1352,2097365),(1354,120960574849172),(1355,72544035498899156558118977),(1356,31132238211059700178690080),(1357,111225344864159682825420845),(1358,693275741660924309344107044884),(1359,1445689569004937238),(1360,9372026980363983650969),(1361,2097321),(1362,9224227823599924519066),(1363,990910679573217413),(1364,230905965559902),(1365,137454725947602),(1366,815246651384021116),(1367,990910679707459780),(1368,15436816583),(1369,2576145825246207174060566898851862),(1370,15504023768),(1371,96718677547956825762431021),(1372,17114529985),(1373,96718234970215894344867865),(1374,1031441424804323481),(1375,1761449),(1376,1008923978503487577),(1377,13208377724013984391206),(1378,120960574963860),(1379,1974485),(1380,15369699497),(1381,17114603673),(1382,17114734824),(1383,38387564223371075928965168),(1384,118780098020886115820675078),(1385,8302007727800892956829),(1386,314470925933199236249644507158),(1387,13577871053491706593328),(1388,810740296265965593),(1389,77682892794679637986435222),(1390,120960709206164),(1391,752191857480581244),(1393,125906699329699),(1395,138002401026172),(1396,15302557780),(1397,12885729344),(1398,15302393920),(1399,15302295604),(1400,102816485187732),(1401,954862637341638700),(1402,1026882844763127853),(1403,12214509622),(1405,12885598272),(1406,14228652096),(1408,9224430486133851660442),(1410,99517144924293),(1412,12080291892),(1413,117661972275286),(1414,7969714099905545527432),(1415,14228553780),(1416,1157541659983642688),(1417,732894659211671279963491057700),(1418,17046683733),(1419,17047388286),(1420,10201243672),(1421,14228324376),(1423,17114603735),(1424,141295566585920),(1428,544758907139085341769740632196),(1429,9482356117299551666240),(1430,9371783748045383975044),(1431,15302295677),(1432,11342413908),(1433,1144046261781594304),(1435,125358553669732),(1436,15302557821),(1437,9371972910221762240575),(1438,7822284272946888998961),(1439,17114603733),(1440,1080990369708310633),(1441,115461271246279345634263092),(1443,959366238043398301),(1445,16107044917),(1446,15302197288),(1447,125357211492416),(1448,15302557820),(1452,1040455222940958856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ee1b3898f0fa1 0x1f3427085c10c7d 0x3ac21b8abd090e 0x14ec56487e512ee) (w 0x19041ca84cd1542 0x158c07586cb0992 0x13344ac87e6899b 0x19041ca89810ac6)) (q (w 0x1e1429c87e8899b 0x13344c084c901d6 0x19041ca843307c6 0x2232096c179025a) (w 0x1ea20bcc50309f6 0x2042174c12d05d2 0x29bc44943e3806e 0x13360968b2e8867))) (q (q (w 0x4b6096862115dd 0x4b609684cd115d 0x19041ca8a6f1301 0x177c50b856c899b) (w 0x1b7446a890d0c8a 0xd9c29f857f134a 0x18ec1eb84848a73 0x4b229dc6130c72)) (q (w 0xefa096c2e9099a 0x3a438742e98062 0xd9c0818a5e81d3 0x15561a882d0899b) (w 0x158e40d8ad30f8d 0x15fe07980df002d 0x17aa2c1c34713c9 0xefa2d7c3670206)))) (q (q (q (w 0x17ae2428aa701ba 0x2362365c4ff123e 0x22c4768ad308ca 0x1eca36dc7fb0f7e) (w 0x89c17346fb93ca 0x89e26682ad0b1a 0x1b2a156caa71651 0xa7446744cd8116)) (q (w 0x1bfe55688028b1b 0xc7419982d111e6 0x8d611a84cc8e23 0x1cfc266c0ef02d1) (w 0x66404b846500da 0xd241c183810d96 0x13fc3c282350116 0x17ae2f584868e3b))) (q (q (w 0x1f72398c6dd0741 0x225239cc305141a 0x1e361548a8d0a72 0x1e3e0458a590901) (w 0xcd419b87f90f7a 0x204441388970f1a 0x13f40a1478d806e 0x50e31c863b0a76)) (q (w 0x1e961ca82fd0769 0x1cc651081870e61 0x118414784a500e9 0x1c7419d40758982) (w 0x12960eb858c8677 0x225a260c6390fad 0xdc448458d806e 0x146e28d88608e3b))))) (q (q (q (q (w 0x18608d830300c1 0x2ba228dc3610a35 0x1f0653787bb806e 0x1ebe1a383450f5d) (w 0x46c182802f1699 0xec29947d3825a 0x1434395889e8077 0x6432389ed1156)) (q (w 0x1f8c01d8b3b1052 0x4b426586410c32 0x22d200cc90d11aa 0x11242f383c716b2) (w 0x182c42d854d008a 0x16f42bd81d7094a 0x1b7400c88af0fd2 0x1b8c34b86df0e3e))) (q (q (w 0x25ec3e982a5074e 0x1161bc88b68077 0x1ff201dc9a90076 0xec4bc84a58c32) (w 0xd1418e812d030e 0x1f0c30c87c88a67 0x14ce1a385330c8f 0x16f42bd81d70a99)) (q (w 0x1c7c00c88af0fd2 0xa941cf86dd0dbe 0xf1c4a180450fa6 0x98c1aa80f11356) (w 0xc744d484cb072a 0x66299876906c2 0xc30c807b1155 0x4b44a986dd121a)))) (q (q (q (w 0x1ff41a887c2878f 0xf1e26583c70c32 0x1b7448680031341 0x200c1a887c912a6) (w 0x4b43e984cb078e 0x11400c85330ed2 0x2062001ca6f1352 0xc6c1ac860d061e)) (q (w 0x1ccc4aa81c1037e 0x3bc0ab80dd0c2a 0x13fc4d589e904ee 0x50c1e88591063a) (w 0x73410540198996 0x18242d885bf0ab6 0x1aec2f385790c0a 0x11637186970dc2))) (q (q (w 0xf444d3827512cd 0x2d0c1b480448287 0x1b7448681431032 0xe543d8835702aa) (w 0x20743b1831d025a 0x17f44df87cf07a2 0x185413a8954808b 0x644f4827706a6)) (q (w 0x2b643e7804509fe 0x1644293812d072a 0x25ec3e0800315de 0xe3e080030bc6) (w 0x18742f7401992de 0xa105c003008b 0x7044aa43698c3a 0x37430a831b0c9e)))))) (q (q (q (q (q (w 0x27a429d80ef02ae 0x164426584ff1356 0x2b5c2ad415787a2 0x7342f385790d2e) (w 0x55406588b50dc6 0xe541ab87c90286 0xf44165831d025a 0xd640ab41438552)) (q (w 0x1e141a4880303a6 0x55e1e889ab0186 0x25540ab827506a5 0x13fc4f482770c2a) (w 0xe541b487e90286 0x164400c80030596 0xc4d48b4b0416 0xe54500400392f6))) (q (q (w 0x2cec30c882e8033 0x2cca0a1c64106ce 0x13142fe8641072a 0x19b41c980030f76) (w 0x190400183950bfa 0x74e39c812c82af 0x62105c0371131 0x190400187bb098a)) (q (w 0x6426281d284eb 0x1c520e9c0030c82 0xbbc47580f90d06 0x209c1a383590f7a) (w 0x16bc0c887690dce 0x22441b8851b0a26 0x46c5608037111e 0xd4e001831d025a)))) (q (q (q (w 0xd5e0e982750d7e 0x183c02f88070d8d 0xf442c783fb08ba 0xf1e2c8895686d3) (w 0x23d21abc35704ea 0x259c28585c915ce 0x18c41b483e70a7e 0x46c451851b0ed2)) (q (w 0xf442628591025a 0x22a445b820b0d7e 0xc7413a81d306ae 0xd4a001c1570006) (w 0xc017859b0d3a 0x166c4ab812d0236 0x255c10541578006 0xe001859b02ae))) (q (q (w 0x1f9a0abc96f07c5 0x216417741d3854a 0x9d642e8091051a 0x1c941cc80b71465) (w 0x2b0401b888f14b2 0x6fc13a8221147a 0xb44169802d10ba 0xd4e001812d0236)) (q (w 0x2ce429c878d1449 0x16341548a63112a 0x4b43d282cb1352 0xd5e01b88270fba) (w 0xd5c56082270e39 0x1f7441383670206 0xd4c3d28037111e 0x89e096811b0416))))) (q (q (q (q (w 0x28f442e82750e01 0x290a1a9c2d105a6 0xde40a1c143052e 0x17aa14bca970bca) (w 0x114427f8b4708c6 0x2b543af87cd0f5a 0x1b6c1b38103089e 0xcdc3b486fb107e)) (q (w 0x2a5c0968325066a 0xadc079805e86af 0xfec1fa803d0152 0xd5c14b859107a2) (w 0x26a411384c507ce 0x46c00183530f4a 0x131400c8a3d025a 0x55c113c641044e))) (q (q (w 0xade1138b2e852f 0x2a402f85370825 0x271c1a9c3fb07ea 0xadc1abc59107a2) (w 0x132c096811b07ce 0x221c12f4369852e 0xc5405d81c104de 0x3d2137c5a5062e)) (q (w 0x174431d84fd09fe 0x1da42d2826f0a76 0x4b408d835906c2 0xf0207ac9a707a2) (w 0x27a42468465005a 0x177c2708a570ad6 0x24343a186450c7e 0x14fc4d386dd0dbe)))) (q (q (q (w 0x161c1e889670b62 0xe7c30e89be84df 0xf444b380f504de 0xc1b48587056e) (w 0x26a4265822715b2 0x14f2137c12d052e 0x664231845b0a4a 0xe0c1c086cb012e)) (q (w 0x1d943d882350116 0xcc45128337117a 0x132c113864104de 0x1b141664199852e) (w 0xe7c3e486df1356 0x259c0e680f50196 0x271c1a983e7134e 0x1884457859107a2))) (q (q (w 0x20742658ad90006 0x26a445b82a9044e 0x1fa4096811b052e 0xcec19c40f58332) (w 0x66440e80f5063e 0xa5c2658227072a 0x2cbc265835681eb 0x3d451e83e7152e)) (q (w 0x89c08d82971352 0x190400c40f5825a 0x89c07a8157098a 0xa40138a7e81eb) (w 0xfec1fa80a900be 0x1864219402787a2 0x252c4d6405f806e 0xd8417782ed0ed2))))))) (q (q (q (q (q (q (w 0x22aa0ccc00306b2 0x179430c88ad061e 0x29bc47987d30332 0x118456989a90006) (w 0x66607a84bb00be 0x20b42b183670e61 0x179423081431166 0x1f4c16584bb0332)) (q (w 0x26a407a805f0d7e 0x3d425d807b025a 0x1fe453b87bc80bf 0x17c01b8337066a) (w 0xdbc15d8a4a80f7 0x161c1f280748287 0x50c37d8a630f36 0x2b4c3e187ad0552))) (q (q (w 0x1da403d84610d7e 0xc9419a8337089e 0x4b408d89a900be 0x2cbc07a84bb0006) (w 0x12ec00c80f50d7e 0x1bfa00cc64101ea 0xb440c388f30076 0x118435f8ad30f92)) (q (w 0xc09680371132 0x280400c80f50976 0x3d425d8641072a 0x2b4c38887c88077) (w 0x12ec01b889908c2 0x23a401d801901ea 0xde07a8641072a 0x207407a86bf0bdd)))) (q (q (q (w 0x1d7200cc019006e 0xde55384850796 0x9e2628591004d 0xc0ab89d31671) (w 0x2564105801912b2 0x12bc48240038032 0xee0df885c8033 0x17e00680050e79)) (q (w 0x264203ac32f1039 0x1d203dc7f1066a 0x1dc4464075866e 0x1b44b440f59472) (w 0x50e0b3816300ee 0x1a520abc6391601 0x1eb43f5819b03c2 0x73416c41998f5e))) (q (q (w 0x522105c2dd0462 0x1a140c641498cc2 0x1ebc536418d936e 0x8c6331898a844f) (w 0x1f2a0ccc2270331 0x82a113c63715e2 0x1aec0c689ff0186 0x63602483a70dc2)) (q (w 0x36c4e080ed0815 0x1e1c41887cb04da 0x18e431d82270fd6 0xbc21e420b8c6e) (w 0xb416842278612 0x2e40e282c1082e 0xc5c18a82d305da 0x82e175820b044e))))) (q (q (q (q (w 0x1962113c5ab0581 0x72430b42358516 0x196418a846b0516 0x9be31b869f150a) (w 0x193a14bc0ed05ad 0xade0768a6b05d6 0xfba0bbc4db02ed 0x126c31542cd860a)) (q (w 0x2c1216bc2ef0cb6 0xbac4e0864f056e 0x169c40742b78296 0x185c0f8854b0832) (w 0xadc05e810d0ea6 0x2f617789d91382 0x8e428e885905a9 0x43633186290b52))) (q (q (w 0x2b3211cc66313b9 0x12e408942dd8b2e 0xbae34f800a8227 0xc3e3dc80bb1305) (w 0x12640f683ed1375 0x1de2027c06d009e 0x1c424c827f0856 0x9fe31b884080e3)) (q (w 0x22dc30d81491145 0x8c445143398c36 0xcee30d827f06b2 0x1f2440182a5054d) (w 0x28a1a9c1111502 0x22d446e83e10af2 0x19e40db86dd0dd2 0x1fa4154818d119a)))) (q (q (q (w 0x4cc4848353050e 0xd6408d8315062e 0xd941b188890f06 0x186c4548191105e) (w 0x134c355813c8147 0x273c04e852d0166 0x13b415386a50e32 0x1f2437086e5019a)) (q (w 0x25e41a38575054a 0xd8c1b281910146 0x1e0c444882f1152 0xce419d861b04fe) (w 0x1cfa04ec61b1146 0xb44087802d0382 0x28e18a82ef05a6 0x1a9409080f905dd))) (q (q (w 0x15d43e486e1019a 0x6440518979068e 0x9fc30d83591152 0x274451833b0c36) (w 0x2c243b483390c36 0x228c11888a8813b 0x9fc04e84b10147 0xb4204ec61b06b2)) (q (w 0x912059c2d315be 0x1cfc40a83551336 0x1e144e086d3056e 0xbb4177810f0166) (w 0x7444e7413d905e 0x1a9435d86910466 0x1b8402488af1682 0x23344ff82bb0d7e)))))) (q (q (q (q (q (w 0x80c09e87e90552 0x198417680f9116e 0x28c16b82ef0322 0xd741848359072a) (w 0x21b4444878306be 0x2741ad882f1146 0x2051c61b103a 0x2c4a09ec1b10a0e)) (q (w 0x22d445786bb03ae 0x200c4af86bf0dc2 0xaa41a8864b119a 0x2afc3f4813d139a) (w 0x80c0598149116e 0xbbc45482ed021e 0x11b41ca811b163e 0x28c308861b06b2))) (q (q (w 0x186c40e88a3105e 0x27604e835b0612 0x28e2bd81d70465 0x12c44518b1f1151) (w 0x9ba04ec61b013a 0x1f24457834711c6 0x1a4c54184eb0b2e 0x22d438687090d02)) (q (w 0x14342ef85f11416 0x19843f4865b0cb2 0x123c1ac846d11a2 0x9fc0818785095a) (w 0x2ce30d835b1082 0x9bc087c2c31439 0x1a0454187c9068e 0x196c2868a0b0e1a)))) (q (q (q (w 0x12b4247835908da 0xd6c420827f0206 0x2d410b41498c36 0x63436e804711aa) (w 0xaa409988cd13fe 0x4441a387e9062e 0xd94436888906b2 0x64430d835b1082)) (q (w 0x64c2788024816b 0x1c5c0a8846f0aea 0x1a9435987030dc2 0x33454184ed0d46) (w 0x64405a818d8f92 0x2cc45b81490b12 0xd6c1b1810304fe 0x22243c184ad105e))) (q (q (w 0x58205ac0030c36 0x33c28e8567021a 0x162432d86590c52 0x33e17682ef1152) (w 0x200c54186850ae9 0xd6451d89950f92 0x92c52e410d8c36 0x273c2258ad1006a)) (q (w 0x1b0435287190d22 0x1b7c37086e50092 0x23ec3f4857513fe 0x52c13580bd1006) (w 0x21b44448783072a 0xd74293819105b6 0x33c086884106be 0x46c05d82dd116e))))) (q (q (q (q (w 0xc17682ef01f2 0xd740c6861b06b2 0x33c0c8810d1082 0x22243c182dd116e) (w 0x2ec07c800305da 0x46c30d835905de 0x22a42c489dc817b 0x1352086c61b0006)) (q (w 0x92c46384e30a1e 0x734132824d0616 0x30c06380d105aa 0x1b043528035139e) (w 0x1b7c37088c913fe 0x9ac4018575054a 0x22243c184ad0296 0xbbc07c861b10da))) (q (q (w 0x6441af835d06b2 0x15d40c98024806b 0x1c0c370815108de 0x13b435186a50d66) (w 0xd43e480cd1506 0xb7445b810d0322 0x9fc522835d083a 0x3e405e86350c66)) (q (w 0x123c1ac80b505de 0x22243c1809d095a 0xb52012c61b103a 0x1fa42ee81f1052a) (w 0x228c4cd869c806b 0x21a413f409d8c36 0x20bc16e80ce816b 0x46c29386630292)))) (q (q (q (w 0xc247861b06b2 0x148c0e48962817b 0x43c235813f0c2e 0xc540cd83170d3e) (w 0x26c2ae8164819f 0x230c0a685310bf2 0x1c1435987170cbe 0x1a8435186a50a1a)) (q (w 0xd8c1b280b304a6 0x16b44018a9d0cfa 0xccc06684ed105e 0x2fc3e482ef0c2e) (w 0xc5c06781330176 0x22a44348841062a 0xd64236811b017a 0x20740128397063a))) (q (q (w 0x274256848f0c36 0x2744012861b016a 0x26ea012c11b0c36 0x172c159845900d6) (w 0xc5412980970d3e 0x13a04dc317027e 0xbd2027c07102a6 0x1fd41fb85f9093e)) (q (w 0x188c01240718976 0x96001861b1176 0xbb204ec2630331 0x9d411040b3870a) (w 0xb4c0e08510816b 0xd1c18a8a8505a2 0x2f63b98637070a 0x1bca067ca6912a1)))))))) (q (q (q (q (q (q (q (w 0xf7c53488af1412 0x198c417811b0226 0x27b40e5410d8fd2 0x1fa41d086dd11aa) (w 0x22a40c8882f004a 0x26c2087c61b019e 0x194c2b84113804a 0x242417383170406)) (q (w 0x8bc1f2867501f2 0x2542099c5870976 0x3e417382031366 0x12ec11783e50cea) (w 0x22d42c389ed1146 0xe8436e88d50226 0x33c4548191021e 0x43e30d8025105e))) (q (q (w 0x1fa455f803512a1 0xd630d810f0236 0x16dc5898207118d 0x145416a85e1039a) (w 0x124c06180c70a1e 0x64414e80250dfa 0x20a089c5790962 0x1a24126824b0492)) (q (w 0x3f41788203061a 0x228c08980f90202 0x15e430f88af0d7e 0x22243c18003116a) (w 0x1b7438286d510da 0x12427486e30d2e 0x1b8435d86a514e6 0x1b9438c84b10896)))) (q (q (q (w 0x9414e8191073a 0x1bbc51888e48107 0x125424983bd0a1e 0x26ba07ec4b1023a) (w 0x484186824b0492 0x12c4436888901fa 0xa5416a81cd0aba 0x20c15d88a30436)) (q (w 0x12416e88b70896 0x1aec38c84e914e6 0x1b5438286c10d4a 0x1b7436f86e10dca) (w 0x22a40c884b1073a 0x200c01a829d0472 0x43c05e826b1082 0x9408d861b0f92))) (q (q (w 0x20e30d8a1a806b 0x186c1f44035806a 0xd4182811b01fb 0x6fc07b82d4806b) (w 0xe2c11080110012 0xe82004c2ef05e2 0xaa454c41019232 0x47634283a08227)) (q (w 0x52607c82a914c1 0x1afc315861f0c79 0x273a0a6c0030976 0x2afc00480f9023a) (w 0x94236811b029a 0xd406681870296 0x2615d8083021e 0x14c2041c239146d))))) (q (q (q (q (w 0x1c6423781270942 0x1b8437287030d4a 0x186c4cd83a10dbe 0x940c380cd113a) (w 0x8e401a83e709da 0x260a041c0830012 0x22dc09e89070292 0xe5408d8083023e)) (q (w 0x186c087814b08da 0x8e4004889d05ba 0x3f2004c025006a 0x2608d8009060a) (w 0x2401ac0031629 0x2a0432487c88013 0x4cc45140838222 0x235408989ed116a))) (q (q (w 0x1fa4154890b0dba 0x33c45481910106 0xc74012811b0c6e 0x20e41788b70012) (w 0x2b6a07ec1eb0531 0x235433d8587144e 0x2a6436e88b50976 0x4344548191074a)) (q (w 0x1fa4154882f004a 0x242c454410d916e 0x27b446a86dd019e 0x1fa4154810d1146) (w 0x1ec3b4832301fa 0xc74012882f0106 0x186c16e88b70012 0x2dc05e80f680f7)))) (q (q (q (w 0xb4c3b48983005a 0x46c03d886905a2 0x1ee004831d08da 0x20e233851f0945) (w 0x287418b804f1489 0xc9c4cc869f1432 0x13e3c28637070a 0x1cfc32a84690945)) (q (w 0x33e0458637143a 0x148409f844102fd 0x8fc15c8097088a 0x1cc02a86ad0446) (w 0x12ec56d80cf03da 0x40c451859b104a 0x13c41782f901f2 0x8e445481910962))) (q (q (w 0x1e1431b831d004a 0x1f24045881d01a6 0x2445e851900ea 0x115c1e78070809f) (w 0x286450e8a4500a2 0xe1435a83270d3e 0x18dc004831d021a 0x64417c40718f0a)) (q (w 0x20bc11c81031152 0x15a41fc40cf903a 0x1b3c22b83cf0aca 0x2914028876d05ea) (w 0x286450e80bb017e 0xe14193869f062e 0x1c445184ad019e 0x20743e480d3009e)))))) (q (q (q (q (q (w 0x1d431b861b0f0a 0xb7403d8519117a 0xc74012846d0236 0x2840b140258012) (w 0x194c261404f82ce 0x1c6148855880a3 0x1d619b83250f69 0x1ee1c2809d0415)) (q (w 0x1ec3b4832507d1 0x1ec19b83e880f7 0xbf418287a500c2 0x24001811b004a) (w 0x36c37b4009806a 0x2a7c1d0402581da 0xb444f2896480c3 0x181203dc347145e))) (q (q (w 0x276152885b15ea 0x2863ee8b3f0fc1 0x69205fc00906e1 0x2cfc59c40cf953e) (w 0x3f633186290b26 0x2407e8b3f1131 0x3f44ac889081fb 0x2405080fd8012)) (q (w 0xd1c4f287dc8143 0x4361ad876900f6 0x43e3ee89ed0bed 0xf5a088c0f1131d) (w 0x2b7424484fb0ede 0x4443ef84b508c2 0x1864204411181e2 0x1f8a089c63f09c2)))) (q (q (q (w 0x44c2e285f511a2 0x43c07889ed0222 0x1b7436f88d50e86 0x4340c883350742) (w 0x25643f4410f8012 0x43e004810f1132 0x18644f681110ff9 0x28941d086dd11aa)) (q (w 0x1fe440187cd00f6 0x644004810d021e 0x15d448186de80f7 0x138430e881b021b) (w 0x12d431386610822 0x44630e8812821f 0x16ec151801d0095 0x1c644668121024a))) (q (q (w 0x1d2c3a488c90d02 0x248a00ec4af0322 0x14a4303404b8cc2 0x7208ec4930a1a) (w 0x76081836506c6 0x18fc38286970239 0x170415286dd0dc6 0x74025881b0aea)) (q (w 0x44408184af0c3a 0x18dc1ac8593021e 0x1f3a00ec35b0ed2 0x19842cc410f8c3a) (w 0x43c00e8b2e8223 0x1384208401d817e 0x44440d85c10c7e 0x27b43e78813096a))))) (q (q (q (q (w 0x1d0c36e88d50c3a 0x2cbc0c883a10dbe 0xcfa00ec01d017e 0x118405fc4110fae) (w 0x154408b410f8296 0x50441a84c10636 0x45e39f846501ba 0x150c45b88f50b91)) (q (w 0x43c08b80a703be 0x9fc2f7859303e6 0x46c1ac835b0ed2 0x2fa053c0091132) (w 0x33c07c84a30c9a 0x11840888627116e 0x164c40e814b096a 0x2fc50288a2817f))) (q (q (w 0x2444c88bd0322 0x1fa440e80a70bde 0x28403d88bd003a 0x200c30e87ec803b) (w 0x76050807b003a 0x2441389590fa1 0x84452c401d803a 0x7c436982d5058e)) (q (w 0x204203dc8d10b26 0xe5403d80a18c3a 0x226400e8b390012 0x122a00ec9590012) (w 0xb5421b86170a9e 0x2114245407b81e2 0x1f3c078843700f6 0x1d0c31f84e10c3a)))) (q (q (q (w 0x29a43f085750dbe 0x243ee85c30fce 0x12c3f3407b866a 0x243ee807b0b82) (w 0x7600e87e90bca 0x1f3403dc9590ff1 0x225a00ec01d0012 0x166c00488d112ae)) (q (w 0x244ac87bc814f 0x434004807a817f 0x2cc203dc33709e6 0x10c42ed40cf8012) (w 0x2fc03d80ce821f 0x1ee00e80a701fa 0x432053c4c50c61 0x33e44b80bf89e6))) (q (q (w 0x3f60048aa30fb9 0x198449980cf1131 0x1fe43de833301fa 0x33e00e86410012) (w 0x248205fc333017d 0xb540fe80070cba 0x2a4406740fd9106 0x1f8405f87e6819f)) (q (w 0x1ec3d687cd0fd2 0x7406786630cc2 0x1861ad8060803b 0x224c0c889331391) (w 0x235436e86190742 0xd6c55f888f13da 0xa6c1d3407b8012 0x1a9435987430dc2))))))) (q (q (q (q (q (q (w 0xbbc07c81210d46 0x2fe0c3835906be 0x17fc30080f90d11 0xa6c31f81210a62) (w 0x1acc3a186a50e32 0x1b7c37086e50a2a 0x13cc05f89610202 0x2a8c33189331582)) (q (w 0x61c44a8abf111e 0x209c53b87bd023e 0x225c120876900f6 0x204446881eb1502) (w 0x1dc443986410236 0x226430e800910ae 0x1ee00e80090fba 0x1f7400e84f90141))) (q (q (w 0x226403d80c30012 0x2864ac807b8012 0x2fe2448853090d 0xcc015825704f1) (w 0x27ba015c34900e6 0x11ec52440cf89f6 0x220447a86170522 0x37c37885430ba6)) (q (w 0x17940fb82d501e6 0x2843f4807b003a 0x18200ec0a11326 0x8d43dc40618206) (w 0x5dc18d407b8c6e 0x148a050c0110392 0x2602080c65f0cc6 0x213a088c1ad02d6)))) (q (q (q (w 0xe141b988bb0006 0x4760df82ec822f 0x2aaa099c63509bd 0x1194545413d8c66) (w 0x22040e1414981e2 0x1dbc26280be829b 0x25640fe40bf81e2 0x54e005801505aa)) (q (w 0x4020b0c7730789 0x248411080910716 0x122425a84c901fa 0x2c1400282d50062) (w 0x185c2d3854902c2 0x3f60a98633027a 0x7f40a4847d1285 0x3f4003801105aa))) (q (q (w 0x140c27d80f1017e 0x882003c9e506a2 0x97205fc1ef1016 0x248405f8843043a) (w 0x7ec33081310bb2 0x2c1416a862b0052 0x198402840bf924a 0x18ac08e81c103d2)) (q (w 0x13fc07880bf05aa 0x27940ae8351068e 0x11c423284610c2a 0x13ec003861309ea) (w 0xa740e940078a06 0x1dbc41b861680a3 0x16408a40bf8916 0x111c178846108e6))))) (q (q (q (q (w 0x4740df814d071a 0x1dcc07882d50022 0xd444ac81fd0796 0x3c416a803105a6) (w 0xba423280be8063 0x1c01881e90a9e 0x2a543b980f105aa 0x26c2003c0f1000e)) (q (w 0xa84051403186b6 0x28e25a8aae80b3 0x37c39a81e915d9 0x1884404402d805a) (w 0x3f62b98956817f 0x212a016c02d017d 0x1eaa016c02d078e 0x2fe001889b0012))) (q (q (w 0x217208ac0cd1539 0xccc1d340b5816a 0x186c39f413d8316 0x170419e863e8293) (w 0x54e4358628829b 0x212c0b0c2bf11bd 0x1dac30d8619108e 0x186c5904177909e)) (q (w 0x5fc563884682ff 0xb4168418d909a 0xd1c3db402d85a6 0x6662a188e68327) (w 0x66e07983d30911 0x54a0d2c0b9062d 0x23541724153831a 0x45608181150d42)))) (q (q (q (w 0x6362ea85cd0275 0x171c13484250a99 0xefc1e18484835b 0x106c00a800b0026) (w 0x18542a480368363 0xf4c1e5874e836f 0x536279814c837f 0x70628183cb0401)) (q (w 0xf0a0e1c66311bd 0x1c630a846500e2 0xbda0e4c2911491 0xbc00e41d18b22) (w 0x77e03984cc83a7 0x22d44ab85911485 0x7a4543889483d3 0x118c23d807083d3))) (q (q (w 0x7be07982d880e3 0x246a0f8c4c51571 0x132431741f38b82 0x81e25e8a0e8403) (w 0x42c103894f02d5 0x1dcc3b3420b80ba 0xfc25989148423 0x16443be42178086)) (q (w 0x8440818092843b 0x7dc2a085468127 0x88e30c87848443 0xfe41e6822f8efa) (w 0x10c01e859708aa 0x15e42b8877e8463 0x8ce02180410ae6 0x17c393869b0125)))))) (q (q (q (q (q (w 0x13442b087450eee 0xfec22984a90976 0x1400683cd07f2 0x179c119803d001e) (w 0x7a410687870f02 0x17ec02180410ae2 0x8440478231081e 0x88c10e4041845e)) (q (w 0x24e2898aa880bf 0x24da020c05f0081 0x234042861f03e2 0x195a02fc041011e) (w 0x1942fc85530c22 0x25745348591079a 0x1034047805f0efa 0x1043328231081e))) (q (q (w 0x17e2688ab88083 0x196392861b0f09 0x876007800d000a 0x64432f83590df9) (w 0x40c25786130186 0x12343a285230bf2 0x114c2c38777090a 0xfdc1fd89150852)) (q (w 0x2449b83cb098a 0x214021803d007e 0x1034108808f011a 0x1400686f7081e) (w 0x4ba111c003001e 0x21401e803f0382 0x1d6c10e84d1011a 0xbec3c082a90446)))) (q (q (q (w 0x3400287350422 0x88c3ad8acb001e 0xbec00182a90dee 0x1400680410e6a) (w 0x8c43c08211001e 0x1bdc565875a8083 0x1439280030012 0x1daa0e0c00f001a)) (q (w 0x1bda111c1c11076 0x1cec39a8003167e 0x3c002800d0446 0x192111c0410ebe) (w 0xf42cd8761098a 0x1d7c11880850086 0x1400682230082 0x1e9400e4041801e))) (q (q (w 0xc37b821105b6 0x1960078005001a 0xfc2648971025d 0x4be0468085007a) (w 0x1644392861f0ef9 0x341fb83f9098a 0x10c01e800f000a 0x106020842b085e)) (q (w 0xf9a111c91d03d1 0x14fc0f4422f8aba 0x8ce2a281e88463 0x7a211ac55d0a95) (w 0x15bc0f442398ad6 0x9062b681e8847f 0x7a2122c58103d1 0x162c0f442498b0e))))) (q (q (q (q (w 0x9962f981e884bb 0x7a2135c3e503d1 0x26cc0f4426f925e 0x9fe4d381e884eb) (w 0x7a2143c2ab03d1 0x1b340f44291949e 0xa6e24881e88533 0x7a2151cab503d1)) (q (w 0xaec0f442a793c2 0xade4b381e88557 0x2ac215dc6b103d1 0x47c0f442bf8aba) (w 0xb1e51681e8823f 0x7a216bc32b03d1 0x86c0f442198432 0xb9e50a81e88437))) (q (q (w 0x2d2178c3bb03d1 0x1fdc0f440b58aba 0xbde1ba81e885eb 0x13720f4ca2b03d1) (w 0x129c37b42f98aba 0x3c00687350006 0xc3655c830b800a 0x1b444f88a1f0e35)) (q (w 0xbfc33580950e52 0xfc01e81af0e7a 0x834007800d000a 0x24b418540958422) (w 0x92415383dc862f 0x1bdc18b870b012a 0x1bc40208043061a 0x6bc002800f001a)))) (q (q (q (w 0xc2c335803f007a 0x1044d480168083 0x1060078005001a 0x70c37b40959076) (w 0x19400181c10e7a 0x10411280950e6a 0x132c0078005001a 0x1961a087688083)) (q (w 0x2cac33080030ded 0x3c002800d002e 0x1044be812e812b 0x1400686f7043a) (w 0x186439f412f801e 0x4bc01381af8e16 0x3c0068043043a 0x1884385412f800a))) (q (q (w 0x87402180270383 0x70e002800f001a 0x70c10085910381 0x14007800d043a) (w 0x1c2c55980168383 0x9c2cb8103095e 0x1ccc49a862f0e7a 0x10c01e803f0382)) (q (w 0x85c38d80410e8a 0x834097821d098a 0x3c00686f10422 0x1a4c5144017800a) (w 0x190c2c887550e16 0x25433485e70ec2 0x10c01e820d002e 0x131410886f1010a))))))))) (q (q (q (q (q (q (q (q (w 0x87410b871b0a26 0xc39a80410e8a 0x3c0068005025e 0xa9c3348760802f) (w 0xc39a80170492 0x3410e84c5025e 0x10c01e800f000a 0x24da00bc041010a)) (q (w 0x23404289590c36 0x1400b873f011e 0x1c2a002c00f001a 0x741128619004e) (w 0x1c9408d80030dee 0x1bc2006c3c10012 0x46c0068305005e 0x189415d400d8e7e))) (q (q (w 0xf6421a400f8cd2 0xf6264812a802f 0x110201fc005012d 0x141594041800a) (w 0x21600284448087 0xf0a046c0050815 0x1420b408f800a 0x25e0028414812b)) (q (w 0x193a095c0050561 0x141a7412f800a 0x70e0028b288383 0xdf2100c0051659) (w 0x142ab4211800a 0x8760028882842f 0x5aa10cc0050431 0x143f9416b800a)))) (q (q (q (w 0xac600283d4854f 0x50a156c0050559 0x1404d4143800a 0xace00282e88137) (w 0x6fa0cac0050329 0x1408841bf800a 0x1c600280708223 0x82a0b0c00502c1)) (q (w 0x22c18c4005800a 0xaaa105c01104aa 0x2c4a127c4bb049e 0xba610689b11252) (w 0xbce1d582f3042d 0x18a2176c1c705d9 0x8940e9430b8492 0xc36117802683a7))) (q (q (w 0x1afc1178943004d 0xc5e262811b0546 0x131418cc2490c59 0x22a418b852e864f) (w 0x1e8218bc8a911fe 0xc5e49d831709a2 0x15e42e082a1159d 0xc5c29788a88657)) (q (w 0xce617d825a862f 0x86612e805d0431 0xfa12ec1ab10cd 0x173413e433b827e) (w 0x1040b1427d84ae 0xabc01f4041809e 0x16c414c404f8572 0xabe07987c482c7))))) (q (q (q (q (w 0x2b9c28183d90915 0xbc219ec0ef0c26 0x186445d42f186da 0xd3e4ab80be867f) (w 0x23c21a9cb3d112d 0x187444443578b72 0xd7e265831686bb 0x8fa1b0c61910fd)) (q (w 0x12fc18b423f84d6 0xda6331831684d7 0xc5a0d4c1a9062d 0x19ac18b436f8972) (w 0xdd6267831686e7 0xc5a1bec667062d 0x14d418b438d89fa 0xe6627b8316872f))) (q (q (w 0x141a0cfc19f062d 0x149c22f43178a4e 0xe7e2938504873b 0x6d21d0c5270a11) (w 0x149c0d941b58a4e 0xe96293866c8367 0x442074c4c701d1 0x46c0e941118112)) (q (w 0xb3619a82cc83a7 0x43203dc38500f5 0xbec174410d866a 0x3e332800e85d3) (w 0xd5a1b7c36f0c55 0x222421f843b0872 0xeae135862a86af 0x15dc1ab8ac71109)))) (q (q (q (w 0x1f6415586bf10fe 0x2212155c4c51286 0x18b4563857306ae 0xc662628319098a) (w 0x294415189590619 0x1f408d82ab0632 0x100c200808100fe 0xd8203ec4c5080a)) (q (w 0x222403e879902c2 0x222203ec35d101a 0x1f603e88730c36 0x30c06689fd0f8d) (w 0x20630d880280ff 0x1be2155c07d13e5 0x1f4347430d80fa 0xd5e03e84068633))) (q (q (w 0xdaa1aec07d11c9 0x1f434c436180fa 0xeee03e89ae86d7 0x231a102c07d0409) (w 0x1f40dd43bd80fa 0x6ee1af863080fb 0x6e00d842300d1 0x1a61e486ed0619)) (q (w 0x9b2186c34d145d 0x2302136c38d0732 0x1021c6c4630732 0xffa020c63b028a) (w 0x1f6a1ccc4d10492 0x24f439243bf8c6e 0x2ce20eec34b03ba 0xf1644c83c38726)))))) (q (q (q (q (q (w 0xd6c17d89e304b5 0xd7c315425b864a 0xf4e1af862e879f 0x26f21eac3411071) (w 0xbec1ad803111ae 0x1fe43c788388063 0xcdc19a83250f7a 0xf6617d82e487af)) (q (w 0x3e408182f7111d 0x42c088844285ef 0x16544aa4111840e 0x9141188240840f) (w 0x1bdc0fd89fc87bb 0x965718a2f004a 0x1eca0f4c66903d1 0x93c3a043e1847a))) (q (q (w 0xf8e53d8832849f 0x64e1f183410325 0x25221eac3d5108d 0x2141c383890342) (w 0x18dc1a480d5150a 0x26ec05482c881ab 0x2c2ea801713be 0x1cc01980cf04fa)) (q (w 0x23a00bc34907b6 0x17411d408f88ca 0x15f410b40a985e6 0x8540b5805d093a) (w 0x2a64bf84d10152 0x25c04683a10361 0x8bc523416b812a 0x166c4ac893f09a2)))) (q (q (q (w 0x2a410c805d000a 0x27d43198260800b 0xda431540a98cbe 0x275a10ac3750363) (w 0xf210bc2430006 0x110c10b889b01d6 0x21c08482430006 0xdb403283b2807b)) (q (w 0x5f4411406586b2 0x270c4da8111051a 0x42c25b84610946 0x12ac289829a8217) (w 0x5f613581b08223 0x18aa0d8c37307a5 0x8661af821786e6 0x129211dc245056d))) (q (q (w 0x1fe440189570b22 0x168414c40818102 0x8c411c82bb05ce 0x150c0f182068473) (w 0x81e1b182e083c7 0x8ea121c26b0719 0x3ec44b423b87a2 0xde262803684c3)) (q (w 0x6ba146c57314c9 0xd34139830d128e 0x164459741af8c8e 0x13aa139c81d0c5a) (w 0x238419c417382e6 0xe1c18a42b78c7e 0xb2634683568577 0x2c3a021c04303fd))))) (q (q (q (q (w 0x8e20ffc273098a 0x186c0374273848a 0xb64138815e80df 0x1be03783c484e3) (w 0xb860468097073d 0x5aa138c0f104e1 0x1c6a173c0f308fe 0xb9c16942f394ea)) (q (w 0xeac4798a3505cf 0x4ac0ba806f04e2 0x1be1a583b9076e 0x4ac0cf819705cd) (w 0x4ae1a588f3146a 0x23404b83a10755 0x23cc51a82d903ea 0x11fc31541758696))) (q (q (w 0xbcc39e417582ea 0x1da40f081f50dee 0x160c11e82d10422 0x4ac0ba81a90382) (w 0x98c4f388f3124e 0x4ae037834b146a 0x56c16c81f505c1 0xd2c51a81a9061a)) (q (w 0xc5c1cb862a82b7 0x1be037812b02b6 0xc5c18682c305c1 0x1c2a095c34b146a) (w 0x7dc556815b8c32 0x4ac47982d103ea 0xd2c51a806f06e6 0x1cf4006873480df)))) (q (q (q (w 0xe82095c9e711e6 0xaf2046c08d012e 0x5d60c882fd00c2 0x65e30b8235064d) (w 0x65a0cfc1770f29 0x234232841909ae 0xe842168a8a832f 0xb3c0468465032e)) (q (w 0x7d4037812b06a2 0x20ba046c1f703ca 0x5d4417412b8dae 0x5d409541978f52) (w 0x2baa0d4c1970a56 0x63423b41c180de 0x37c15841e188c6 0x1bc0c6821183a2))) (q (q (w 0x25542a18096831b 0x66c0e8859101be 0x212c0f0818d098a 0x25e037808d0382) (w 0x87412a84d90415 0x6361a28a030c6e 0x70639086350391 0x11e437886190fc6)) (q (w 0xb5407980df0906 0x78604689590fd2 0x155211ac01d0f15 0x3ac16a423d811a) (w 0x9c630c87a304ab 0x9c613882550f51 0x11e439085d31101 0x9c40b082d50db2))))))) (q (q (q (q (q (q (w 0x11c11b4271811a 0x4dc0dc83bd0046 0x5440a7816b0272 0x30c07980df0ae6) (w 0x1dec3e182d50c5a 0x16d4262821110c6 0x1aec31f85b10b7e 0x1b7c37086b30e86)) (q (w 0x138419286191576 0x8e15483050322 0x6e42f0867700f9 0x53c0b58139026e) (w 0x30c07980df026a 0x15ec0ed82d5064e 0x1e0c1548305115e 0x1aec36f86b310da))) (q (q (w 0x131437186970dc2 0x13843e4832302aa 0x8c262893b0322 0xa643a18a5a8047) (w 0xd6c24b89e30dbe 0x7042bf407d864a 0x4de16a848308f2 0x22dc09b86191311)) (q (w 0x78411e82710046 0x234330818d0ed2 0x9ea011c0970006 0x18fa046c00303ee) (w 0x25e2e081f31226 0x7fc09bc95711f9 0x6ba09cc59b069a 0x255c4b781ff13a6)))) (q (q (q (w 0x4e60a581390b36 0x3e44e983a905dd 0x334357883d115e 0x144c01789571132) (w 0x2c8425488bb0312 0x18a43168a6506e6 0x143d4839503fe 0x4dc09c811f0f92)) (q (w 0x36412e411f8b36 0xff41ce81ab0232 0x166c4fd805d0796 0x256443d40d9898a) (w 0x2c3412e4137915e 0xff41ce81ab0232 0x13444fd805d079a 0x23dc049405d8b36))) (q (q (w 0x24e28985e71416 0x4dc02e87a91662 0xdcc3328b211176 0x47c41783950cd2) (w 0x5ca02ec48f045e 0x9d445841198af6 0x243d1411f914a 0x2417a87a2826f)) (q (w 0x834193820d1126 0x4e4532884a8273 0x8c04041398ae6 0x24193889682ab) (w 0x83417a416b8f4e 0xb74146815302d6 0x4e610681390af6 0x40c06984ad0245))))) (q (q (q (q (w 0x2c00983c081a7 0xa34427416b802a 0x18b4262837a82e7 0x15cc53281730ae6) (w 0x6360f3808082e7 0x6ae0ff80fd12dd 0xda40d7c35f04dd 0x83411181388383)) (q (w 0x13440048b1883c3 0x64417b89fe83cf 0x79c3ce889907ae 0x15cc25484d112ae) (w 0x7040f086510c5a 0x8b4114822b0356 0x15cc09c82310482 0x4e60b9820d0406))) (q (q (w 0x5ce28984ab06fd 0x54c00185ed0f55 0x6ae09c85fd01f6 0x1eac2bd893f1161) (w 0x7060d581391172 0x704001819f05bd 0x24c40d787a283c3 0x1e7a0d7c57306e6)) (q (w 0xf7c3ce828702e6 0x177c4a082db04e6 0x25043d1417387ba 0x15ec0f081af02e6) (w 0x4e42b98203044a 0x5ce0e081ab041a 0x15cc0b989410f4d 0x212a07ec0fd0356)))) (q (q (q (w 0x54a0b9c8b10006 0x2fa0d5c8b90006 0x28420d7c851064e 0xa2c03c83130112) (w 0x243c14b80110282 0x60441981930902 0x1a043688125133a 0x30c066870d0f6e)) (q (w 0x12b409181ff092a 0x40c4ab884701a6 0x6bc00182751092 0x5cc1ee827307be) (w 0xb6c11285fd0af6 0x8b411585730406 0x3f408d820d0272 0x1e41a7815280f3))) (q (q (w 0x3f408d81390ae6 0x34e106832680f3 0x21dc447412592de 0x8c41ee823f0bbe) (w 0x5062b988931136 0xf0414580b90625 0x96408282d303f6 0x1da41ac83410ce2)) (q (w 0xfc205cca530c8a 0x6be2b9862d0976 0x20f4091818f02c9 0x6bc0818513030a) (w 0x3f4116822b0412 0x18b4254862906e6 0x2c54106857300f2 0x84c3ac41238272)))))) (q (q (q (q (q (w 0x15ec25d8141111e 0x8ac10181231622 0xe5407e8139045a 0x12a4314837301a6) (w 0x8342b980790c5a 0x29d41ea82d28247 0x64c16941419136 0xd3401288b082cb)) (q (w 0x299c2c287cb0af6 0xe540a080cd02ca 0x47a012c0c306e6 0x228208fc5850af6) (w 0x1c4a0a0c57b0976 0x22b43e3807f061a 0x60c148407f819a 0xb8c07c86b7040a))) (q (q (w 0x2e407f87590da2 0xbc42ef86a10e2a 0x89411883dd0472 0x12a41b9822d05b6) (w 0x47c1b680c701a2 0x30c06681650406 0x34c012814100fe 0x18a4316822b0272)) (q (w 0x7a409183950ae6 0x1e409281ff041a 0x12ec44f407f81fa 0x2e403f88648173) (w 0x18b409180250282 0x34c09281ff0c52 0x4e407e8079072a 0xdaa012c22b0ae6)))) (q (q (q (w 0x179c22685130a2e 0x134c16440798af2 0x14c404c801b0846 0x49c0a8814f0a5a) (w 0x624353867f0e32 0x18b42c8852a8037 0x26630e81fe80ff 0x1eac31882770046)) (q (w 0x13cc31f85b10006 0x1b7c3a1814d0102 0xcdc0c582a9074e 0x186c3ce84c50f2a) (w 0x186c3ce4023833a 0x8c02587a68173 0x1e5400187ab0172 0x12e11080808047))) (q (q (w 0x2e60fd82451371 0x2a6a063c1f70101 0xec05a40cd8542 0x20201dc2d105a6) (w 0x9e404040d18392 0x3e6129808081a7 0x20207ec93f1159 0x240bf40ff9502)) (q (w 0x2564130411f8f4e 0x36611780d88247 0x48c08d811f1545 0x48e4a287a6823f) (w 0x74c091411f823e 0x47e08f884d0356 0x202091c94d112d 0xd4404041258696))))) (q (q (q (q (w 0x5061a480808273 0x2020a7c1eb0101 0x7e404041518572 0x60e0fa808082ff) (w 0x2020c2c1e50101 0xd14040418f83da 0x67613183548327 0x2020d5c5d50101)) (q (w 0x98c12f407780ee 0x70613181fc835f 0x202039c0730101 0x95c04041c98b9a) (w 0x1b6036808083c3 0x2020f2c7070101 0x287404041e794aa 0x7ae13182c083d3))) (q (q (w 0x2020f6c6a90101 0x22c040406b80d6 0x7ce15380808117 0x2020fac8790101) (w 0x252404041f7911a 0x416082808083f3 0x2020fdc263044d 0x50c040415782ae)) (q (w 0x69e0d380808287 0x1ea0bcc1790101 0xac040407b84c6 0x26e04d80808057) (w 0x2020fec26311a5 0x2a9404041998332 0x43e131810e840b 0x2020efc1df0101)))) (q (q (q (w 0x1c40404209946a 0x84650c808080e3 0xd4a027c04f0101 0x82c040421384c6) (w 0x88615780808417 0x202111c27d0101 0x5c0404227877e 0x3d607a8080802f)) (q (w 0x2020eec1dd0101 0x10c04040d581aa 0x1be03780808087 0x452040c08d0101) (w 0x2a3a046c2ff041a 0x18444cb411583fa 0x83630c817283fb 0x10c424241fd83fa))) (q (q (w 0x90c2eb4229885e 0x7f42d182290276 0x9ac1b980030c26 0x4ee1b98003108e) (w 0xf44242804b04d9 0x226c13586191162 0x211a025c6130276 0x614159413b817e)) (q (w 0x614068820c83fb 0x118c1b9821d08f6 0x8a60c282d481a3 0x8a4047818305a9) (w 0xed43c840d181a2 0x8ae1b98aea8453 0x5cc1158003067d 0x5ce1b982d5018e)))))))) (q (q (q (q (q (q (w 0x4bc115c7210419 0x12c06f80f301a2 0x186c1be83730276 0x5cc1b98177109e) (w 0x8aa01ac03502ef 0x3cc02586f701a2 0x22ec01a889b01be 0xdcc0b981770006)) (q (w 0x10407a403586fa 0xd601a83ce8083 0x34a025c1371095 0xf3a068c2890506) (w 0x1c3a01ac03506d2 0xab4309808f043a 0xc9403040f5898a 0x4de006873c80c3))) (q (q (w 0x1b5a0b9c6151589 0x1da20bac19702ea 0x217418e81930352 0x1e9a0bbc0350412) (w 0x1d436b817504b6 0xc8c0cb40758ed2 0x1d63b480750f92 0x71c2a180eb02ed)) (q (w 0xd40aa8173043a 0x242409941758c22 0x18540db851f0106 0xfac1474083896a) (w 0x20c176862d0caa 0x8740ba84b50146 0xd40aa817301d6 0x21bc11440838c22)))) (q (q (q (w 0x20c5484133872a 0x5ce31a88f48107 0x2e009800b026d 0x12d41d0842d0911) (w 0x82c047401395ba 0x4de30981930442 0xd4117802700e9 0x8d45488661064e)) (q (w 0x18cc0df40758266 0x28e23080a30c2e 0x4dc30b417582e6 0x5d403a41378c6e) (w 0x4dc01a8a9102aa 0x1ea203ac08302e6 0x186434341758eae 0xda0bbc03509e6))) (q (q (w 0x2a440aa86170c66 0x65e0418173006a 0x6a60c18185011d 0x1d0c00d85b50c7d) (w 0x218c34386df0dca 0xc1401a86191576 0x19840bb85e506f2 0x3242f483ba8037)) (q (w 0x1a9456181210652 0xc1436e86e111ba 0x22dc3f488a31576 0x6443e488af10da) (w 0x21a433080350036 0x6c03f87a88037 0x20c0b981370ed2 0x6e403880c30406))))) (q (q (q (q (w 0x2484309821d08ea 0x11940d482d501e6 0xc9c5488075032e 0x268c25782bc8037) (w 0xb5407980710036 0x28c01a81970352 0x2a440aa808302e6 0x4e44f2401b806a)) (q (w 0x1c44ac801a80e3 0x23bc0fe848c8037 0x6c07584c904aa 0x6e01a8a9102aa) (w 0x82447981830019 0x6c4f387ab05a2 0x37c100400d8006 0x20416a407181e6))) (q (q (w 0x22ec006819300e2 0x29a006c01b0006 0x22c40cc8071874a 0x22ec00681850c32) (w 0xd41ca80030036 0x54c2fe8070801b 0xd40f6884f041a 0x29e454e401b801a)) (q (w 0xb42038c1890032 0x83442740758326 0x1fe00d80c7001a 0x494479815b0dfd) (w 0x31c0c1818500fe 0x2ae4016401b8036 0x6e00d800d098a 0x3442783c7169d)))) (q (q (q (w 0x2bf4006c01b024a 0xb600689da8037 0x1fe0e989450f39 0x1f8a016c61f0059) (w 0x8c3c44081928a 0x13cc03e40238f52 0x2441388990f7a 0x8e11281330046)) (q (w 0xb52025c04b1125 0xb4006804b018e 0x209c12d889880fb 0x1f649f807c8107) (w 0x1f4457800d166d 0x494169407d805a 0x52452c407d80fa 0x3407b81390412))) (q (q (w 0x228a051c11b00fa 0x1fa417f80710d3a 0xa544cd814f09da 0xd433281ed1176) (w 0x213c008807d0186 0x8d2008c61b0012 0x23e43b481d30046 0x79c08288470276)) (q (w 0x46c0068035018e 0x36c008802395d2 0x4616d807d001a 0x3b416d800d0045) (w 0x8e03e80110146 0x240c181ed15f5 0x4600880a30046 0x1f400680e71635)))))) (q (q (q (q (q (w 0x3458d40238022 0x77449e814880e3 0x34092820900e2 0x2c5a011c0230022) (w 0x22ba038c003001a 0x32630f80a3927e 0x20c3ee40df8c36 0xb6c06f894505ea)) (q (w 0x1c400686610246 0x2c6c0088023033e 0xada011c011001a 0x1e241ac83370b72) (w 0x1ea43c5804b02ea 0x48c09780d7034a 0xe5403886610c6e 0x41407f800d006a))) (q (q (w 0x82446580750306 0x4401187690326 0x107c0ee407180fa 0x1c40cf8b1b127a) (w 0x41403a82090306 0x4401187690326 0x3459c4011801a 0x32444c4023927e)) (q (w 0x1e42011c00d0046 0x1c641088270012 0x3458d81d315f9 0x18fc05a816280eb) (w 0x224c3a180c70d7e 0xcdc10786190dbe 0x2bcc36487bd09e6 0xd400488990fba)))) (q (q (q (w 0x6c58d807d001a 0x1984091807100ea 0x8c008800d0cca 0x25cc1d680008037) (w 0x60c30d873f016e 0x8c03e81ed034e 0x34092820900de 0x2ce2000c01115ee)) (q (w 0x34000889903ce 0x457d813a8003 0x34011801b017e 0x4600683c30003) (w 0x41e280090f51 0x44e58011001a 0x3400083c515f6 0x1f8c04688288023))) (q (q (w 0x9242c889d5113e 0x187c1e2401b939a 0x18a42cd801a80df 0xf1403e803505b6) (w 0x494104800d0002 0xc2a00dc02d0022 0x79c0a78829016a 0x2734016801b03da)) (q (w 0x824000807d0236 0xb12008c011024a 0x4400086290046 0x6006800100de) (w 0x1f9a005c0150015 0x3ec0a9400d823e 0x1ea400488988023 0x6e00081fe802b))))) (q (q (q (q (w 0x2fa011c5971281 0x4401182dd158e 0x29c43de40118bfa 0x8a016c9590047) (w 0x18b2011c24512ae 0x1afc3df4035857e 0x186449f87c280df 0x2444289806e80e3)) (q (w 0x170401687ad0542 0x1f1c30e81ff0002 0xb630c87c30022 0x1edc00483c70f79) (w 0x1e2401687cb0cca 0xb630c87c300e2 0xdcc3e580030f6d 0x1f0a016c02d06d2))) (q (q (w 0x8c01686190726 0x8e3e486190f86 0x226a016c37306dd 0x22ec2c8861b12ae) (w 0x942037c33f1162 0xc6406284e7026a 0x1bac33780690d7a 0xf2414081bd0b3e)) (q (w 0x1640668267053e 0x16f40ed81ad0a9a 0xccc00481d70af6 0x1b7c38f86c10d66) (w 0x1b8c34b86e10d76 0x1661508305027a 0x8a015c0ef0055 0x1384279848d01ca)))) (q (w 0x1400880d880d3 0x7fa002cabf05ae 0x18fc18e861d13ce 0x1704000809880e3) (w 0xeb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1482796),(1,1040449),(2,959372834844647521),(3,1148535015250239645),(4,5704785945),(5,1053962173263577153),(6,16107044904),(7,77682118004399246631510118),(8,241),(9,65894390228331164949708897),(10,116558434107457),(11,326709125716108939218073792607264607084588),(12,106390158035981836828803097),(13,426028),(14,1148453642865803289),(15,217897094172643672122158424069),(17,1277980),(18,57728051781671),(19,1031441425945133208),(21,4868305723856912533318966694682668),(22,14429986912),(23,11342643257),(24,3800322045599231090729),(26,15570886759),(27,1053963273715228882),(28,196819561537543),(29,64684468149412624524836967),(30,824258248282677313),(31,11678236816),(32,66497856896835771314626604),(33,4888600513163336113429556461928492),(34,1867829),(37,1026937276159164516),(39,97318121750572),(40,1080956273908129837),(44,18777394204012222819145922218060619782),(46,9482495741531846926423),(47,17114341529),(48,309511306356264159659604312089),(50,58337349310482044408029239),(52,65289853454955023696666717),(53,41542594117089027558982249079561560108),(54,86321394720812),(55,2080894),(56,14020484846860918161500),(57,86321126219820),(58,8389533805),(59,112710479093804),(60,7261417109033231368656794784440326),(61,77380661137087605557641261),(63,1148534464554106945),(64,125354594041896),(66,140200551866512),(69,102815277228076),(71,117112149655684),(73,314470925933356879281046085657),(74,129203489095812),(75,309519165813086324480763338793),(77,41543263436605948101071780681459138604),(78,111229587628810733640753197),(79,129661463554701342867070988),(80,75566239552130970614522012),(81,10268672100),(83,17181745365),(84,77077802650515278797299879),(89,140200283398310),(92,1031448571629576294),(93,117658147291287),(94,1148520721599078557),(96,57430913249726052638556307),(101,2398315446753187569689),(102,111225344864159682825396265),(103,66196547783655892404306060),(104,7047503009105268801580),(105,6936768498718703976492),(106,9408681737044121247788),(116,120960574496901),(122,120960574726306),(124,102816082649132),(126,131951663906916),(128,636378258438129907335257637022),(133,1144032517147779225),(134,309519165554831899202223972377),(135,1080994218402095149),(136,1022608598485762090109806239829),(137,940903346487586619658137681980),(138,8412530541513355190317),(139,105015911309436),(140,279807698323495990641417388073),(142,104465886912675),(145,16107864176),(149,15302311990),(150,8523358232),(153,819747501359243321),(158,96717644530285398955761693),(160,103916399468588),(161,544750443698878641908023787564),(166,14020088508101597437981),(168,97318121644076),(171,1058449279075696684),(172,121506639339669),(176,125908377051289),(178,815232900709957660),(181,128657491853511),(184,9371810785588483047585),(188,8154420250115126222892),(190,17114505312),(191,125905155432492),(198,125905155678252),(199,92919806599212),(202,95668317429913),(205,972894631594729605),(206,864795044787486765),(207,105565263495192),(213,130307497500716),(214,7221280614359363798183568682098724),(215,1053937981793255469),(216,15570837600),(217,7084274890716363227233),(218,7084274890716094791777),(221,17181745248),(224,8412471993069535789101),(225,66498890031626628634001540),(228,130307900350508),(229,11342413910),(232,125908376912020),(234,732891937394506636878170759173),(239,66498779238544706290884652),(240,129205167022124),(241,125908376952995),(242,66497856761725583470239788),(244,75564874330921783889199148),(245,128654337433645),(247,959370086870974597),(248,17114505409),(249,631415917855529273424274948140),(250,69218235003763677660749868),(251,8043699253276222578732),(252,463042168869555217831149330476),(253,131403116503085),(255,1474612),(258,9224227823598850752556),(259,11437481260996446576687),(264,1058450378587349036),(265,8855392024060341133357),(266,17114013792),(267,14497095776),(268,1581152),(269,963870936511217766),(271,819750800968704162),(273,71032841357924768278478892),(275,9408681751338040819756),(279,14362927207),(280,15369789542),(281,15772442726),(282,9408596165896515813416),(285,129757741752422),(292,1908838),(295,14057387373543807656037),(298,117110136406169),(304,116561185472596),(306,140203773485158),(309,14564368480),(315,129757741809877),(319,125908376911974),(322,26296534919090384597655577),(327,122060220833990),(329,14020088508101597700156),(333,1022608598485762090109604921431),(337,15369699430),(341,163424709612943488351884935172),(345,108312969625746),(346,1260143204043472814577201588117687783630356484),(349,9408965480865357750442),(355,130857051668582),(358,96718677692073662367473689),(363,117109331009638),(372,34155954726160522683949092),(373,70729687574825176061419653),(378,1253478),(380,125359560679527),(387,314470926117851349313292787760),(389,2097254),(391,9408803350728748122264),(399,105565599014965),(403,1744998),(405,38388006967746290587639849),(413,842268798367260816),(414,9261224894537699205244),(417,1053963817161752604),(430,27404360062709431466254141568975897514718521327620),(431,1777760),(432,767542773920603397479995670532),(436,17249067104),(437,7261375016351812522025246433345542),(440,14228553812),(441,17248559200),(443,138001259675772),(455,125908847075476),(460,936856484901355622),(461,15301640277),(462,1080978823225409633),(464,995415378107793505),(466,1157564758318645345),(478,262470491963644302907209203716),(480,109412279795844),(482,17181605972),(483,1876181),(487,2097248),(492,11437274089915022622742),(494,130857252995174),(496,869294795787780124),(528,15302557796),(531,1031423831544315944),(542,6973684503757633945628),(640,70729687574825176061419644),(687,13208440776058035019846),(708,141295700901984),(729,14093884491596093464663),(743,8412557554861224656924),(752,500914421643819640010762882085025894088710),(754,125355600879656),(758,1253481),(759,15301836853),(762,1080989263283986477),(825,15302295676),(837,1211514484351868932),(843,3481969),(846,1900759),(850,3449113),(860,255046175757382102974789394468),(861,3449129),(863,1876183),(864,3416365),(865,3547437),(888,756693807639068712),(890,2292174757820739162940198795452420),(898,3383639),(901,1026909785281298532),(908,3514721),(909,963859390498111574),(911,3416421),(913,1062977070777917636),(914,954852191243370580),(918,1867956),(927,89070240825468),(929,3416445),(934,309519165813032273039031902240),(937,99516809453715),(948,1523770),(969,128107332534356),(971,1148521271623344298),(978,100059920670745),(1041,95668116070537),(1066,1130524467246309524),(1071,972878135094853780),(1080,2398315445104255696916),(1082,99516809420933),(1083,1720444884026662999),(1086,1148548761561784510),(1093,729669461565677692),(1104,1157542759495286848),(1107,810740296265998376),(1122,89464680079549716725309476),(1124,3547457),(1127,2109531549120834369277268628602888),(1130,3383607),(1134,3383655),(1135,17181614233),(1145,117110606307475),(1146,137454121869525),(1155,11274985512),(1158,3383679),(1160,38387564223370525569056809),(1163,56826413320329801267052684),(1171,17181630677),(1173,3137889),(1177,1157541660923265108),(1181,1876184),(1183,1876121),(1184,1900697),(1185,1769641),(1186,1384601),(1196,1745065),(1197,111225344855152483302383633),(1205,972895729294188692),(1206,14227767349),(1207,1736757),(1210,1720444884228038750),(1214,140202028310681),(1217,140200283398294),(1219,56826413297793655282065463),(1222,8597155624180797087892),(1228,9224218816401340883101),(1231,8449581680389763965064),(1249,118210252169369),(1257,125906699329705),(1267,117110606307481),(1268,125908847075538),(1270,11437373172956122243097),(1275,1769577),(1283,12618009845614873600070),(1314,128657491853436),(1318,732891937394538163725098360867),(1342,1022435876964696212),(1348,1031443076219551892),(1349,117112082825364),(1352,2097365),(1354,120960574849172),(1371,96718677547956825762431021),(1373,96718234970215894344867865),(1375,1761449),(1383,38387564223371075928965168),(1390,120960709206164),(1393,125906699329699),(1396,15302557780),(1405,12885598272),(1413,117661972275286),(1424,141295566585920),(1435,125358553669732),(1436,15302557821),(1446,15302197288),(1447,125357211492416),(1448,15302557820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x180a03ec3d100d1 0x1d1c46e869700f2 0x1d403e80710e82 0xa8c2bc85e70eea) (w 0x1d403e807080f3 0x1e44ba87510e86 0x22843ef889f0546 0x16cc19340798006)) (q (w 0x1c40378741121a 0x4c41f9894080e3 0x8a03ec0e50346 0x1f6034807d09e6) (w 0x3f403e807500e1 0xe94002806f00f2 0x1afc45640718022 0x19419540758022))) (q (q (w 0x279c00083af0762 0x1f8c414861d03fe 0x1d4124893f0216 0x1403780710d3a) (w 0x1630c8011074a 0x1430c893f1125 0x18bc30c8792800b 0x1600288df000a)) (q (w 0x1961b988df0789 0x24fc5a74005800a 0x1344002806f0006 0x1402e81ca800b) (w 0x143f488df05ae 0x140378003109e 0x226202ec0051132 0x18840514071800a)))) (q (q (q (w 0x270c4174075800a 0x2b3c08c88a306b2 0x15ec19385e7060e 0x22dc00082a10b7a) (w 0x58445740798022 0x7fc0cf806500f2 0x1402e807100ea 0x1603780030236)) (q (w 0x176002893f0735 0x1602e861f0009 0x12cc544405d80be 0x9c2f2405f88c2) (w 0x196193848f045e 0x11840a6824f0fc5 0x1943ef802d0d7e 0x8c02e81f100de))) (q (q (w 0x241c3ee834d0fd2 0xb6008800d0002 0x2adc099898d0d39 0xd6c31f874b1192) (w 0x121c3e884e102ba 0x67407880070912 0x1bc028831d0612 0x170401687d50006)) (q (w 0x12d40008011001a 0x17648387dd08c2 0x70c18d81590025 0xbe443e85210142) (w 0x177c32f86bf0336 0xe8c30283590492 0x1d2c3a388c90d2e 0xda42b9818b029a))))) (q (q (q (q (w 0x14418e89270d3a 0x4008800d0b82 0x185c1a3843d096a 0x18dc48387dd08c2) (w 0xc037805d0ed2 0x402006c02d0faa 0x2a403d841902f6 0x2ec0e281eb03f6)) (q (w 0x260c1c280b3061e 0x4cc003819d0c6e 0x448387dd046a 0xb43ea800300de) (w 0x5842f24007801a 0x1fa448387dd000e 0x109c0f786f0800f 0x179400388f315c6))) (q (q (w 0x241c3ee40078fd2 0x5e40204007800e 0x4e0788022801b 0x123418a82b301a1) (w 0x22ba016c0f910aa 0x34a020c84b0662 0x12027c04f031e 0x4741594051842a)) (q (w 0x223c081882680bb 0x1c600a884e80cb 0x5ac4f484d711e9 0x5fc0d581c9011e) (w 0x8c413f823b031a 0x12bc14d4075804e 0x44438a40798a26 0x1f607c82ba80f7)))) (q (q (q (w 0x1fe001807f00dd 0x1b7c166893f0f39 0x20e03f87dd15d2 0x27dc17284bb00c9) (w 0x964138305004a 0xf642f0820307b9 0x81c1b082ab06ca 0x256c52681d50bbe)) (q (w 0x84c41380250c0a 0x1d0c31f84e5072a 0x1dc442b83050b82 0x1b8435d86dd11aa) (w 0x1e7455d86e30d2e 0x1f745748083127e 0x4444b833500fe 0x124c0e782b4804b))) (q (q (w 0x256c0ea852906ba 0x1c14182860b0c0a 0x1a5c37086bb0dba 0x49a032cabb0dc6) (w 0x9341de80470042 0x73413482670496 0x2e439280b10ea6 0x1942bc82310436)) (q (w 0x12a425d8769111e 0x1a94012862d017a 0xc1455d88110dc2 0x24fc3ce81910c3a) (w 0x2ba442b87710b22 0xe54109800300de 0xa4c360807f0fba 0x170419a863f09ca)))))) (q (q (q (q (q (w 0x20c3a1814d0046 0x8644c8011112e 0x86010800106e1 0xc01089330375) (w 0xd1c011402195d2 0xe0c0ca81f8804b 0x50408380c10702 0x20e0d7831a80ff)) (q (w 0x23604d821105d5 0x26607780dd0e7d 0x541ca81b504d5 0x341598a948137) (w 0x22c00a8099063a 0x8c1968395063e 0x5a050c331065e 0x26c016401782fe))) (q (q (w 0x59c0ef816f007e 0x264006873f00e6 0x34a016c08b002a 0xb405580730142) (w 0x264006873f03be 0x22c198831d002a 0x8c1968395063e 0x1ac015409b865e)) (q (w 0x7841888a45011a 0x1cfc19e8073019e 0x26c0458099001a 0xb405280ad0156) (w 0x1cfc03981df02ce 0xc7400a8099001a 0xe5418f808b0662 0xae196832f0046)))) (q (q (q (w 0xb2c02180170bdd 0x784039804f019e 0x1cfc236802b0686 0x22c04c831d001a) (w 0xcbc011831f002a 0x5e1988395065a 0xc4c0af808502e1 0x244043813f1332)) (q (w 0xac1a181e1002e 0x3439f8073067a 0xc7400a846d0132 0xe5418f808b0662) (w 0x361978023065a 0x3410880850009 0x8c1968395063e 0x9941634015865e))) (q (q (w 0x88c02040178466 0xc7c18e81cd03b2 0x87c17480168057 0x8441ac82db0722) (w 0x540448043116e 0x4fc02788a70056 0xb2c0f0831d02ae 0x10640fb873f00e6)) (q (w 0xc7c0458331081e 0xe54196832f0046 0x5408b882e802b 0x8c198832d0422) (w 0x561ca831f065e 0x10a4035842d0065 0xe140268501002f 0xddc11381f30f2e))))) (q (q (q (q (w 0x1fc39f807300de 0x8c001808b1116 0x73435c83988057 0x10b40fa8033115e) (w 0x5140268a450852 0x1cc48b815f007e 0x1f406a81950e7e 0x222c001806f06ee)) (q (w 0xac41780230116 0xe5418f800d002a 0xc0418e832d065e 0xcc400888b70552) (w 0x1f2016c2cb114e 0xfc001800506ee 0xb40f28143027e 0xcb4045888b063a))) (q (q (w 0xc7c1978023001a 0x5a016c331072a 0x65401f8169009a 0x1dc03e831503d2) (w 0x14040378377027e 0x222c1ac8367130e 0x10a452240178116 0x5440af80af028a)) (q (w 0x1b402b81e50342 0x812019c08b1116 0xddc042807d0676 0xb40198003000a) (w 0x54015882f002e 0xc741ca831f001a 0xcbc0118331065a 0x6ac0e4800a801b)))) (q (q (q (w 0x241c780208017 0x16240c88870802b 0x118c13b80a70016 0x30c00480210236) (w 0xc037801d002a 0x2401089e90606 0x8423f893a8017 0x14c200ac00b0012)) (q (w 0x1c6450382690dea 0x7c2ce87050d82 0x43c36e86df0dca 0x32c25780750b62) (w 0x8bc39181911576 0xf7c2c481cd1146 0x74402f85911516 0x46c0068027014e))) (q (q (w 0x21b411280090042 0x7400888b70552 0x1384181800300de 0x841e880150016) (w 0x1ba005c5ef0012 0x1874005400d82fa 0x5601088468017 0x52002c97d0009)) (q (w 0x8c405c401784c2 0x7e2bd80cc803b 0xdaa010c2fd00c1 0x18dc037402b8072) (w 0xce332806e805b 0x1ba01cc38b00dd 0x1964037404186d2 0x13628180228087))))))) (q (q (q (q (q (q (w 0x8a027c0e30045 0xd34011405781b6 0x1860d0802280bf 0x8a035c0ed0045) (w 0x574011406d81c2 0x1be0a581468047 0x6ca039c14b0741 0x52c0ce40758296)) (q (w 0x1f601c803e80ef 0x14e029806d0261 0x2d3c57d83c70029 0x16c1ce406d909e) (w 0xc6a02dc3fb07ea 0x434456407f80de 0x12a042c8af0022 0xbd2027c04f0026))) (q (q (w 0x263403440878062 0x1d3404b81811672 0x208c01c811c80d3 0x22e02981310382) (w 0xfc1fb803900b9 0x112404580610252 0x25ac42f822f00d2 0x25040188829007a)) (q (w 0x4b43f182f509a2 0xc8408a82d50236 0x14400888ad0002 0x1da41ca804f115e) (w 0x2ce2018c2cb0b9e 0x13440458023091a 0x20a401e811d0566 0x4b4018835906b6)))) (q (q (q (w 0x408a82d50236 0xe5402782d3115e 0x17b416585cf0ed2 0x3a401180528063) (w 0xc2011c9e7098e 0x25640254031928a 0x86a01cc3950062 0x4ac03280f50af2)) (q (w 0x2b740898021095e 0x13bc27286c10e86 0xb3404286df09c2 0x13c431877b0322) (w 0x1e8c18283950096 0xe43f1829d0062 0x22b400085f5066a 0xc4025800d0022))) (q (q (w 0xb4a010c003072a 0x13c0108769004a 0x1082010c8af072a 0x1fa018c11d04aa) (w 0x29f413388f5048e 0x1d2c44986c30992 0x17d40a6861b005a 0x73415988af00ee)) (q (w 0x1c2c073887505a6 0xbbc08381090062 0x1440c583a306b2 0xc0108333072a) (w 0x400888ad054a 0xc1401787e28063 0xe6018802f8f46 0x14401fc14d115d))))) (q (q (q (q (w 0xe436f8743005e 0x4445680210002 0x1b7c3a1803e805f 0x8400080510062) (w 0x22b2018c011115a 0x840008011007e 0xe9c36f8743001a 0xc43d1804b030e)) (q (w 0x841998395005e 0x4445682a50006 0x2afc3f1400d8002 0x22bc2798085060a) (w 0x1e8c02589270082 0x202017c003072a 0x1d2c464813d05f6 0x22b415288af029a))) (q (q (w 0x401080510022 0x27b2018c00d1052 0x2742ef804306b2 0x53413586270ae6) (w 0x1d0c36e88d5115e 0xe9c37186970dbe 0x61c00888ad054a 0x1e941ca804b0666)) (q (w 0x20a41428769005a 0xa9401887a3001a 0x840008011115a 0xfc02040398006) (w 0x227a01fc011115a 0x1d0c01f8039005e 0xa943d283a70dbe 0xc419987a3030e)))) (q (q (q (w 0xc00888ad001a 0x1082006c0010042 0xcc315402192b2 0xc9c2bc86050bce) (w 0x1d1c34b8b37098a 0x17d4006884b029a 0x401087e30542 0x864578011115a)) (q (w 0x1084017c01305a5 0x34425802100be 0x36006884b0432 0x360068045102d) (w 0x8600580070f9d 0x32018c041079d 0xfe00a80398c3e 0x22a020c6190019))) (q (q (w 0x21c3b44043898e 0x23141934045905e 0x9409e86e10d76 0xa7441782fb008a) (w 0x4445b89e703ae 0x18403e811c804b 0xb5401180430382 0xc4012803d01d6)) (q (w 0x2240414023801a 0x1cc03a806f081e 0x1224246813108c6 0x4740e082b30052) (w 0x8c03b802d022e 0x454012803d05aa 0x3400089e70992 0x1b433980eb0062)))))) (q (q (q (q (q (w 0x2d3402087a9007e 0x2c000881c8047 0x1a2c0334025909e 0x1c7c134854d035a) (w 0x1b7c02480470d82 0xb4c18e8abb119e 0x4445b857b0b7a 0x4c18281910012)) (q (w 0x75c14e800b103a 0x46c038800d004a 0x104011884f0062 0x10401280228013) (w 0x4e00888b68017 0x21b4004800b00b2 0x34020884f0f06 0x1f52004c0230062))) (q (q (w 0x2601180090042 0xfa005c0010e59 0x1c2004c00912b2 0x2a4444c40218c36) (w 0xcc00686190c3e 0xcc31440098012 0x2c8454880168047 0x10400480030072)) (q (w 0x1cb402f802e802f 0x24001806d16a2 0x18645a840258082 0x250c0034029801a) (w 0xb601484c50e5a 0x18c147809f0f3d 0x5b42af802b07be 0x244456788dd0a1a)))) (q (q (q (w 0x7c3978737060e 0x15ec15085bd0bce 0x360048017001a 0x85a00bc3270051) (w 0x940168017001a 0x24001806d000a 0xda001c029098a 0xc0054005811e)) (q (w 0xa004c5910007 0x274c001400b87a2 0x5e35f8002801b 0xa00fcae30005) (w 0x9c0014025933e 0xa61188002804f 0xa015c93f0005 0x78c001402d878e))) (q (q (w 0xe00e8002805f 0x62403c87150031 0x3200ec02909e6 0xc9c4b6403180be) (w 0xb4a01bc1ff0c46 0xf04007403980ae 0x7c3168039012a 0x924014805f0616)) (q (w 0x8400a40038006 0xc9c01b8003001f 0x74447400385ea 0xc19388990f3a) (w 0x18a4019862d06be 0x5600b82f50492 0x228c0c4807b0031 0x54276861b0f52))))) (q (q (q (q (w 0xc01482f5002e 0x18b4314803306be 0xbd400740038492 0x12001c3270006) (w 0x154206840f009a 0x9c012805b005e 0x24008800b098a 0x2401a896f000b)) (q (w 0x1c6a005c00303fe 0x24440b2851300d6 0xa842e0832b06da 0xc41f080070006) (w 0xe400b8001072a 0x24011805f003e 0xc006803a8003 0x226404988a2800f))) (q (q (w 0x1c1f080010f52 0xd400281230046 0x44005805f002e 0x240d880030012) (w 0x256401340018056 0x243443b8b0a800b 0x48c2f3814d0e82 0x5c01a8023000a)) (q (w 0x44000861d0036 0x62002c0030012 0x228c2f388771256 0x226427680170046) (w 0x4c3d48189005a 0xc0048001000a 0x3a000c2190056 0x158001005a)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h89 h92 h100 h122 h123 h124 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,Z915,(R u37 Z1873 37),Z2871⟩,⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1148 7),Z2158,Z3339⟩,⟨Z500,Z1405,Z2370,Z3707⟩,⟨Z758,Z1590,(R u100 Z2676 100),Z3932⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4035,(R u1 Z40 1),(R u1 Z40 1)⟩,Z966,(R u37 Z1907 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z362 71),Z4143,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1195,(R Z2217 u123 123),Z3432⟩,⟨Z569,Z1502,Z2427,Z3784⟩,⟨Z795,(R Z1629 u64 64),(R u101 Z2729 101),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4063 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1020 u92 92),(R u101 (R u71 Z1988 71) 101),Z3211⟩,⟨(R Z436 u89 89),Z1227,(R u124 Z2261 124),Z3528⟩,⟨Z631,Z1527,(R u121 Z2519 121),Z3873⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),Z2768,Z3973⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,(R Z1075 u69 69),(R u121 Z2093 121),(R u124 Z3295 124)⟩,⟨Z477,(R (R Z1363 u25 25) u59 59),Z2329,Z3616⟩,⟨Z700,Z1557,(R (R Z2616 u49 49) u59 59),Z3902⟩,⟨Z892,(R Z1787 u36 36),Z2807,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4019,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R u101 Z1889 101),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4128 u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),(R Z2167 u122 122),Z3373⟩,⟨Z525,Z1447,(R Z2379 u126 126),Z3721⟩,⟨Z771,Z1595,(R u124 Z2682 124),Z3939⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,Z977,(R u101 Z1933 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z367 71),(R Z4151 u126 126),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1200,Z2223,Z3439⟩,⟨Z577,Z1508,Z2437,Z3792⟩,⟨Z800,Z1636,(R u101 Z2740 101),(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z158,Z4071,Z158,Z158⟩,Z1025,Z2011,(R (R Z3236 u59 59) u64 64)⟩,⟨Z451,Z1233,(R u124 Z2265 124),Z3574⟩,⟨(R Z651 u69 69),Z1534,(R u121 Z2532 121),Z3878⟩,⟨(R u65 Z856 65),(R Z1734 u36 36),Z2780,(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4094,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1102,(R u121 Z2106 121),(R u124 Z3308 124)⟩,⟨Z481,(R (R Z1367 u25 25) u59 59),Z2340,Z3620⟩,⟨Z704,Z1563,Z2636,Z3908⟩,⟨Z899,(R u100 Z1846 100),Z2813,(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z330 71),Z4133,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R (R Z2191 u41 41) u59 59),Z3384⟩,⟨Z538,Z1487,Z2385,Z3756⟩,⟨Z777,Z1604,(R u124 (R u100 Z2687 100) 124),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z991,(R u101 Z1939 101),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z387,Z4157,Z387,Z387⟩,Z1210,Z2236,Z3449⟩,⟨(R Z598 u92 92),Z1513,(R Z2461 u64 64),Z3827⟩,⟨Z807,Z1648,Z2753,Z3962⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4078,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1049 u5 5),(R Z2034 u36 36),Z3245⟩,⟨Z455,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u124 (R u100 Z2269 100) 124),Z3579⟩,⟨Z678,Z1543,Z2583,Z3882⟩,⟨Z868,(R u100 Z1752 100),Z2792,Z3982⟩⟩,⟨⟨⟨Z289,Z4102,Z289,Z289⟩,Z1114,Z2144,Z3318⟩,⟨Z485,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2344,Z3645⟩,⟨(R u71 Z739 71),Z1569,(R Z2645 u123 123),Z3921⟩,⟨Z905,(R u100 Z1859 100),Z2837,Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,Z4029,Z35,Z35⟩,Z952,(R u101 Z1901 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u7 Z335 7),(R Z4138 u126 126),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1187,Z2200,Z3390⟩,⟨Z545,(R Z1498 u89 89),Z2404,Z3762⟩,⟨Z788,Z1611,(R u124 Z2691 124),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,(R u37 (R u7 Z1962 7) 37),(R u121 Z3149 121)⟩,⟨⟨(R u65 Z418 65),Z4164,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,(R u124 Z2255 124),Z3508⟩,⟨Z609,Z1518,Z2477,Z3854⟩,⟨Z811,(R Z1658 u92 92),Z2764,Z3967⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4086,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1060,Z2053,(R Z3259 u123 123)⟩,⟨Z470,(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),Z3598⟩,⟨Z685,Z1553,(R Z2592 u122 122),Z3886⟩,⟨Z879,Z1756,(R Z2801 u126 126),Z3988⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1123,Z2150,Z3325⟩,⟨Z493,Z1397,Z2359,Z3665⟩,⟨(R u71 Z748 71),Z1584,Z2654,Z3926⟩,⟨Z909,(R u100 Z1867 100),Z2855,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4015 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R u37 Z1879 37),(R Z2880 u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4123,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),Z2161,Z3341⟩,⟨Z503,Z1406,Z2373,Z3708⟩,⟨Z759,Z1591,(R u124 Z2678 124),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4037,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,(R u37 Z1909 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u71 Z363 71),(R Z4145 u126 126),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1196,(R Z2219 u123 123),Z3433⟩,⟨Z570,Z1503,Z2430,Z3787⟩,⟨Z796,(R Z1630 u64 64),(R u101 Z2734 101),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1021 u92 92),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z440,Z1230,Z2262,Z3534⟩,⟨Z632,Z1529,(R u121 Z2523 121),Z3874⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),Z2769,Z3974⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,Z1076,(R u121 Z2096 121),(R u124 Z3296 124)⟩,⟨Z478,(R (R Z1364 u25 25) u59 59),Z2330,Z3617⟩,⟨Z701,Z1558,(R (R Z2618 u49 49) u59 59),Z3903⟩,⟨Z894,(R Z1788 u36 36),Z2808,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u101 Z1890 101),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4129 u126 126),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1171 71),(R Z2168 u122 122),Z3375⟩,⟨Z529,Z1461,(R Z2381 u126 126),Z3722⟩,⟨Z774,Z1597,(R u100 Z2683 100),Z3940⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,Z979,(R u101 Z1934 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z368 71),Z4153,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1201,Z2224,Z3443⟩,⟨(R Z595 u92 92),Z1509,(R Z2456 u64 64),Z3823⟩,⟨Z801,Z1641,(R u101 Z2742 101),Z3959⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4073,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1028,Z2025,Z3239⟩,⟨Z452,Z1288,(R u124 (R u100 Z2266 100) 124),Z3575⟩,⟨Z652,Z1537,Z2537,Z3879⟩,⟨(R Z859 u89 89),(R u100 Z1749 100),Z2783,Z3979⟩⟩,⟨⟨⟨Z285,Z4096,Z285,Z285⟩,Z1103,Z2112,(R u124 Z3309 124)⟩,⟨Z482,(R (R Z1388 u89 89) u92 92),Z2341,Z3632⟩,⟨(R u7 Z719 7),Z1564,(R Z2641 u123 123),Z3910⟩,⟨Z901,(R u100 Z1847 100),Z2815,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z331 71),Z4134,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1177,(R (R Z2193 u41 41) u59 59),Z3385⟩,⟨Z540,(R Z1494 u89 89),Z2388,Z3757⟩,⟨Z778,Z1605,(R u124 Z2688 124),Z3944⟩⟩,⟨⟨⟨Z87,Z4050,Z87,Z87⟩,Z992,(R u101 Z1940 101),(R u121 Z3142 121)⟩,⟨⟨(R u1 Z398 1),Z4158,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1212,(R u100 Z2251 100),Z3452⟩,⟨Z599,Z1514,Z2464,Z3829⟩,⟨Z808,(R Z1653 u92 92),Z2754,Z3963⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4082,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1051,(R u100 Z2048 100),Z3246⟩,⟨Z456,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u37 Z2291 37),Z3585⟩,⟨Z679,(R Z1548 u126 126),(R Z2588 u122 122),Z3883⟩,⟨Z875,(R u100 Z1753 100),Z2795,Z3983⟩⟩,⟨⟨⟨Z290,Z4114,Z290,Z290⟩,Z1117,Z2145,Z3319⟩,⟨Z486,(R (R Z1392 u92 92) u123 123),Z2345,Z3651⟩,⟨(R u71 Z742 71),Z1580,Z2647,Z3922⟩,⟨Z906,(R u100 Z1860 100),Z2843,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4030,(R u1 Z36 1),(R u1 Z36 1)⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u7 Z338 7),Z4139,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1191,Z2203,Z3397⟩,⟨Z546,(R Z1499 u89 89),Z2414,Z3763⟩,⟨Z790,Z1623,(R u124 (R u100 Z2693 100) 124),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1017 u92 92),(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z424 65),(R Z4167 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,(R u124 (R u100 Z2257 100) 124),Z3510⟩,⟨(R Z621 u5 5),Z1519,Z2481,Z3861⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),Z2765,Z3970⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4087,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1067,(R u100 Z2055 100),(R Z3260 u123 123)⟩,⟨Z472,Z1341,(R u101 Z2317 101),Z3613⟩,⟨Z691,Z1554,(R Z2593 u122 122),Z3896⟩,⟨Z880,Z1758,(R Z2803 u126 126),Z3989⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4118,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,Z2152,Z3328⟩,⟨Z496,Z1399,Z2362,Z3670⟩,⟨(R u71 Z749 71),Z1585,Z2660,Z3927⟩,⟨Z910,(R u100 Z1868 100),Z2856,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,(R u37 Z1880 37),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z319 71),Z4124,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),(R Z2164 u122 122),Z3351⟩,⟨Z519,Z1411,(R Z2376 u126 126),Z3716⟩,⟨Z765,Z1592,Z2680,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4040,(R u1 Z42 1),(R u1 Z42 1)⟩,Z970,(R u37 Z1912 37),(R u124 Z3095 124)⟩,⟨⟨(R u71 Z365 71),Z4146,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1197,(R Z2220 u123 123),Z3434⟩,⟨Z571,Z1504,Z2434,Z3789⟩,⟨Z798,(R Z1631 u64 64),(R u101 Z2736 101),Z3955⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,(R Z1022 u92 92),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z441,Z1231,(R u124 (R u100 Z2263 100) 124),Z3564⟩,⟨Z635,Z1531,(R u121 Z2525 121),Z3875⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),Z2771,Z3975⟩⟩,⟨⟨⟨Z264,Z4092,Z264,Z264⟩,Z1097,(R u121 Z2100 121),(R u124 Z3297 124)⟩,⟨Z479,(R (R Z1365 u25 25) u59 59),Z2332,Z3618⟩,⟨Z702,Z1559,Z2624,Z3904⟩,⟨Z895,(R u100 Z1799 100),Z2810,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u101 Z1891 101),Z2887⟩,⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z3380⟩,⟨Z531,(R (R Z1469 u25 25) u61 61),Z2382,Z3724⟩,⟨Z775,Z1598,(R u124 Z2684 124),Z3941⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4046,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,(R u101 Z1936 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z369 71),Z4154,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1202,Z2227,Z3445⟩,⟨(R Z596 u92 92),Z1511,(R Z2458 u64 64),Z3824⟩,⟨Z802,Z1642,(R u101 Z2745 101),Z3960⟩⟩,⟨⟨⟨Z178,Z4075,Z178,Z178⟩,Z1032,Z2031,Z3240⟩,⟨Z453,(R Z1309 u25 25),(R u100 Z2267 100),Z3577⟩,⟨Z674,Z1538,(R Z2564 u49 49),Z3880⟩,⟨Z864,(R u100 Z1750 100),Z2786,Z3980⟩⟩,⟨⟨⟨Z287,(R Z4099 u126 126),Z287,Z287⟩,Z1107,Z2117,(R Z3314 u126 126)⟩,⟨Z483,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2342,Z3635⟩,⟨(R u7 Z725 7),Z1566,(R Z2642 u123 123),Z3914⟩,⟨Z902,(R u100 Z1849 100),Z2821,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4027,(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z332 71),Z4135,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,(R (R Z2194 u41 41) u59 59),Z3386⟩,⟨Z541,(R Z1495 u89 89),Z2389,Z3758⟩,⟨Z785,Z1606,(R u100 Z2689 100),Z3945⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,Z1957,(R u121 Z3143 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z4160 u126 126),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1213,(R u124 Z2252 124),Z3456⟩,⟨Z602,Z1515,Z2474,Z3830⟩,⟨Z809,(R Z1654 u92 92),Z2755,Z3964⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4084,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1054,(R u100 Z2049 100),Z3247⟩,⟨Z467,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2299 u41 41) u61 61),Z3589⟩,⟨Z682,(R Z1550 u126 126),(R Z2589 u122 122),Z3884⟩,⟨Z876,(R u100 Z1754 100),Z2798,Z3984⟩⟩,⟨⟨⟨Z291,Z4115,Z291,Z291⟩,Z1120,Z2147,Z3321⟩,⟨Z487,(R (R Z1393 u89 89) u123 123),Z2348,Z3661⟩,⟨(R u71 Z745 71),Z1581,Z2648,Z3923⟩,⟨Z907,(R u100 Z1865 100),Z2850,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4032 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,Z1905,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,Z2205,Z3401⟩,⟨Z548,Z1500,Z2418,Z3764⟩,⟨Z791,Z1627,Z2700,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1018 u92 92),(R u37 (R u7 Z1973 7) 37),(R Z3155 u126 126)⟩,⟨(R u65 Z428 65),Z1224,(R u100 Z2258 100),Z3517⟩,⟨(R Z625 u5 5),Z1520,Z2483,Z3866⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),Z2766,Z3971⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4088,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1070 u69 69),(R u100 Z2056 100),(R Z3262 u123 123)⟩,⟨Z473,Z1358,(R u101 Z2320 101),Z3614⟩,⟨Z694,Z1555,Z2594,Z3898⟩,⟨Z889,Z1763,(R Z2805 u126 126),Z3990⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1127,Z2154,Z3333⟩,⟨Z497,Z1400,Z2366,Z3689⟩,⟨(R u71 Z751 71),Z1588,Z2674,Z3928⟩,⟨Z913,(R u100 Z1869 100),Z2859,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z320 71),Z4125,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),(R Z2166 u122 122),Z3372⟩,⟨Z522,(R Z1416 u60 60),(R Z2378 u126 126),Z3719⟩,⟨Z770,Z1594,(R u124 (R u100 Z2681 100) 124),Z3938⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,Z976,(R u101 Z1932 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z366 71),Z4147,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1199,(R Z2221 u123 123),Z3437⟩,⟨Z572,Z1507,Z2435,Z3791⟩,⟨Z799,(R Z1632 u64 64),(R u101 Z2738 101),Z3956⟩⟩,⟨⟨⟨Z155,Z4070,Z155,Z155⟩,Z1023,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z444,Z1232,(R u100 Z2264 100),Z3572⟩,⟨(R Z647 u69 69),Z1532,(R u121 Z2529 121),Z3877⟩,⟨(R u65 Z853 65),Z1712,Z2772,Z3976⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4093,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1098,(R u121 Z2102 121),(R u124 Z3307 124)⟩,⟨Z480,(R Z1366 u59 59),Z2333,Z3619⟩,⟨Z703,Z1560,Z2627,Z3906⟩,⟨Z897,Z1817,Z2811,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u101 Z1892 101),Z2899⟩,⟨⟨(R u71 Z328 71),Z4132,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),Z2170,Z3382⟩,⟨Z535,(R (R Z1470 u25 25) u61 61),Z2383,Z3741⟩,⟨Z776,Z1603,(R u100 Z2685 100),Z3942⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z989,(R u101 Z1937 101),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z386,(R Z4156 u126 126),Z386,Z386⟩,Z1209,Z2230,Z3446⟩,⟨(R Z597 u92 92),Z1512,(R Z2460 u64 64),Z3826⟩,⟨Z803,Z1647,Z2748,Z3961⟩⟩,⟨⟨⟨Z179,(R Z4077 u126 126),Z179,Z179⟩,(R Z1046 u5 5),(R Z2033 u36 36),Z3241⟩,⟨Z454,Z1331,(R u124 Z2268 124),Z3578⟩,⟨Z675,Z1540,Z2577,Z3881⟩,⟨Z865,(R u100 Z1751 100),Z2791,Z3981⟩⟩,⟨⟨⟨Z288,(R Z4100 u126 126),Z288,Z288⟩,Z1109,(R Z2139 u41 41),Z3317⟩,⟨Z484,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2343,Z3644⟩,⟨(R u71 Z733 71),Z1568,(R Z2644 u123 123),Z3920⟩,⟨Z904,(R u100 Z1853 100),Z2830,Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u101 Z1899 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4136,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,Z2197,Z3388⟩,⟨Z544,(R Z1496 u89 89),Z2392,Z3760⟩,⟨Z787,Z1609,(R u124 (R u100 Z2690 100) 124),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z996,Z1958,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z415 65),(R Z4163 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1215,Z2253,Z3495⟩,⟨Z605,Z1516,Z2475,Z3831⟩,⟨Z810,(R Z1655 u92 92),Z2757,Z3965⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,Z1058,(R u100 Z2050 100),(R Z3258 u123 123)⟩,⟨Z469,(R (R Z1339 u89 89) u122 122),(R u101 Z2310 101),Z3591⟩,⟨Z684,(R Z1552 u126 126),(R Z2591 u122 122),Z3885⟩,⟨Z877,Z1755,(R Z2800 u126 126),Z3986⟩⟩,⟨⟨⟨Z293,Z4116,Z293,Z293⟩,Z1121,Z2148,Z3322⟩,⟨Z488,Z1395,Z2356,Z3663⟩,⟨(R u71 Z746 71),Z1582,Z2651,Z3924⟩,⟨Z908,(R u100 Z1866 100),Z2853,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,Z964,(R u37 Z1906 37),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z360,Z4141,Z360,Z360⟩,Z1194,Z2214,Z3427⟩,⟨Z568,Z1501,Z2420,Z3776⟩,⟨Z794,(R Z1628 u64 64),(R u37 Z2716 37),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4060,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,(R u37 (R u7 Z1974 7) 37),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u65 Z431 65),Z1225,(R u100 Z2260 100),Z3524⟩,⟨Z628,Z1526,(R u121 Z2516 121),Z3868⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),Z2767,Z3972⟩⟩,⟨⟨⟨Z188,Z4089,Z188,Z188⟩,(R Z1072 u69 69),Z2061,(R Z3263 u123 123)⟩,⟨Z476,(R Z1362 u25 25),Z2325,Z3615⟩,⟨Z699,Z1556,(R (R Z2615 u49 49) u59 59),Z3900⟩,⟨Z891,Z1765,Z2806,Z3991⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,Z2156,Z3337⟩,⟨Z499,Z1402,Z2368,Z3690⟩,⟨Z754,Z1589,(R u124 Z2675 124),Z3930⟩,⟨Z914,(R u100 Z1870 100),Z2862,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
