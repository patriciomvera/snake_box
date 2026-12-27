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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 11208532131) (lf 35737953509409) (lf 1908967)) (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915957412) (lf 5436448837) (lf 13577312605488510992432)) (node (node (lf 117110136348821) (lf 11543273516) (lf 117110136348821) (lf 117110136348821)) (lf 62125695639569) (lf 999917878962176150) (lf 17249067233)) (node (node (lf 88521223397525) (lf 14362001475) (lf 88521223397525) (lf 88521223397525)) (lf 33539064438813) (lf 8265145767599913156766) (lf 3424553))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 1630403) (lf 16040943787)) (node (node (lf 5435957257) (lf 10201096216) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 647239) (lf 827477)) (node (node (lf 84023517438318590189256710) (lf 13893009460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827363070096) (lf 1777877) (lf 3285391)) (node (node (lf 4228112407) (lf 15033172047) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 9445746397715736690848) (lf 3473717))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 6641602578041397330052) (lf 12027736546106338197510) (lf 15906726061)) (node (node (lf 1234000593027235859) (lf 105563585773596) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 130303739125925) (lf 8855446076609906966672) (lf 17114816699)) (node (node (lf 48930482233353) (lf 123157516910646) (lf 48930482233353) (lf 48930482233353)) (lf 104465886920854) (lf 14698569883) (lf 3211535)) (node (node (lf 35736342749209) (lf 123159664394326) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 1062977070778040516) (lf 3408193))) (node (node (node (lf 11342585993) (lf 12080021511) (lf 11342585993) (lf 11342585993)) (lf 127005338427555) (lf 1044953874766004360) (lf 69826438324271)) (node (node (lf 46732801155093) (lf 105564391079976) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 990910679573217476) (lf 210015244632158)) (node (node (lf 32437539397651) (lf 139650460008506) (lf 32437539397651) (lf 32437539397651)) (lf 34638576050203) (lf 121510330736797) (lf 3490073)) (node (lf 106113677893777) (lf 140200686117039) (lf 1071984270166999238) (lf 3342667)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235080355) (lf 11806208975238779502624) (lf 1908965)) (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (lf 1044931881915941000) (lf 5167947789) (lf 132507192107241)) (node (node (lf 7822230218758660702340) (lf 117659287601196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751783081) (lf 1777753) (lf 2105537)) (node (node (lf 121506840682645) (lf 15301640259) (lf 121506840682645) (lf 121506840682645)) (lf 11658617006051033448476) (lf 53332690051153) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (lf 99517413499043) (lf 11953868503918561476612) (lf 1941613)) (node (node (lf 10805715085) (lf 116558433779736) (lf 10805715085) (lf 10805715085)) (lf 129205167055019) (lf 1695943) (lf 17181769944)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 12617949348) (lf 15101272217) (lf 3449251)) (node (node (lf 10805829783) (lf 15435874383) (lf 10805829783) (lf 10805829783)) (lf 12953559197) (lf 15369789603) (lf 3424567))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 15637995717) (lf 15906676941)) (node (node (lf 10403111059) (lf 13892812828) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 14698602707) (lf 17249034461)) (node (node (lf 84628054252200188107210760) (lf 139650191573046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465886920854) (lf 53332555816989) (lf 3326223)) (node (node (lf 35736342732825) (lf 139652339056726) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148511) (lf 1892455) (lf 3522881))) (node (node (node (lf 24740957921293) (lf 12482723847) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 12175328519692063703106) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 13892911144) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 990910679573102740) (lf 141304358985919)) (node (node (lf 10404369013426501148690) (lf 13893107776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105016045559963) (lf 1826911) (lf 3244315)) (node (lf 123708011454617) (lf 140200551866543) (lf 1071983720075411622) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 24741763391523) (lf 141300197630113) (lf 1908905)) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 32438613270563) (lf 14832738501) (lf 132507057856689)) (node (node (lf 30238247673875) (lf 131952938975276) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 53332287332377) (lf 17248952545)) (node (node (lf 8117414157133615939732) (lf 16107044931) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 12986944728738600517664) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 15369674949) (lf 62129722662989)) (node (node (lf 11879587985) (lf 126454038577176) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 62128917192781) (lf 17181769944)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 103366241058964) (lf 6376087579) (lf 3383707)) (node (node (lf 12819095707) (lf 17046683727) (lf 12819095707) (lf 12819095707)) (lf 12684992669) (lf 8634112179769926238370) (lf 3359035))) (node (node (node (lf 1122313) (lf 10200743943) (lf 1122313) (lf 1122313)) (lf 30239724199971) (lf 15637995657) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 1744981) (lf 17248788669)) (node (node (lf 119307817394325) (lf 12482895930) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558569) (lf 51132995575837) (lf 3178773)) (node (node (lf 35736342700049) (lf 139653010145376) (lf 35736342700049) (lf 35736342700049)) (lf 69823216672815) (lf 13208364209916567142438) (lf 3227973))) (node (node (node (lf 9887797121270329483268) (lf 1597447) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89462576903014139050622984) (lf 1925325) (lf 9372026984762365821102)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 1540282755513507862) (lf 1153061709118423230)) (node (node (lf 102815008776339) (lf 125357211287616) (lf 102815008776339) (lf 102815008776339)) (lf 1126003273486385306) (lf 53332690001951) (lf 3440925)) (node (lf 8265006124671624773784) (lf 7084410014100092207262) (lf 62129454243881) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 1597507) (lf 16040960235)) (node (node (lf 1140957193) (lf 98966247473176) (lf 1140957193) (lf 1140957193)) (lf 58827831861283) (lf 14832738445) (lf 2056419)) (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320616) (lf 123709622509721) (lf 3187075)) (node (node (lf 1302559) (lf 14227767375) (lf 1302559) (lf 1302559)) (lf 12685107381) (lf 123709890961569) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 125908377182341) (lf 132507057873125)) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (lf 90673421238059478307651620) (lf 15101206733) (lf 2056411)) (node (node (lf 1253401) (lf 12214460470) (lf 1253401) (lf 1253401)) (lf 1396149973103861782) (lf 16846135515) (lf 3326217)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 35738356244511) (lf 130307497681093) (lf 3195197))) (node (node (node (lf 92918464454789) (lf 11274616839) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 972891882010476680) (lf 62129856929839)) (node (node (lf 29139004497941) (lf 94569274638376) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 121510330785941) (lf 140754267373756)) (node (node (lf 972865490711134344) (lf 123157785346106) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953542169) (lf 15101305045) (lf 3375385)) (node (node (lf 106113677910173) (lf 131956831289446) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405471) (lf 131407277777063) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 1695879) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824421) (lf 1925315) (lf 62129856946257)) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605713) (lf 119311441748119) (lf 17249067249)) (node (node (lf 1286173) (lf 1695811) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 140202833862871) (lf 3260711)) (node (lf 1335331) (lf 1581121) (lf 15638257893) (lf 3359067))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 11476967587) (lf 96716463925156082222497824) (lf 15638257833)) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (lf 8560081976655523119240) (lf 6241787981) (lf 13577312605488510795824)) (node (node (lf 117110136283269) (lf 13087637548) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446929) (lf 972895731106496662) (lf 17249067201)) (node (node (lf 121506840682651) (lf 14362894422) (lf 121506840682651) (lf 121506840682651)) (lf 35738221977645) (lf 9371954918371161129118) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 1728707) (lf 15772442795)) (node (node (lf 5436219409) (lf 13087473688) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 778319) (lf 827445)) (node (node (lf 84023517546408279781031942) (lf 116560312827956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 14564368537) (lf 3293443)) (node (node (lf 6375596055) (lf 15034081376) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 9445746396616225063072) (lf 3522869))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 8412490009117514285188) (lf 15503909063) (lf 16175177957)) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (lf 130303739125901) (lf 14430150867) (lf 16846250171)) (node (node (lf 84628054144109948558278664) (lf 125356540198966) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12752183462) (lf 9224371956933029675162) (lf 3244303)) (node (node (lf 53328528793625) (lf 125358687682646) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 1062977070778040484) (lf 3440961))) (node (node (node (lf 11342651529) (lf 12080701492) (lf 11342651529) (lf 11342651529)) (lf 127005875298467) (lf 630851) (lf 69826438291503)) (node (node (lf 46731190509573) (lf 11274838056) (lf 46731190509573) (lf 46731190509573)) (lf 12819226795) (lf 990910679573217428) (lf 210015244632126)) (node (node (lf 50031738724379) (lf 12885450816) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371881812010) (lf 14832803997) (lf 3522841)) (node (lf 123708011454621) (lf 105015911309487) (lf 1071984270166999206) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 11806208975238511067168) (lf 15638241449)) (node (node (lf 1302663) (lf 16107044871) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 14027432133) (lf 141303419363565)) (node (node (lf 7822230220957683957892) (lf 123156845821996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849705) (lf 53332287348821) (lf 17248952545)) (node (node (lf 121506572181645) (lf 15302418532) (lf 121506572181645) (lf 121506572181645)) (lf 11658630518499183001628) (lf 53332690018385) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (lf 125905692565667) (lf 11953940561512599404548) (lf 62129722712165)) (node (node (lf 10805715081) (lf 117657945423896) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 1827023) (lf 2097384)) (node (node (lf 100615985504407) (lf 126455917625396) (lf 100615985504407) (lf 100615985504407)) (lf 12617949332) (lf 15101272217) (lf 3482023)) (node (node (lf 12819112095) (lf 15436734566) (lf 12819112095) (lf 12819112095)) (lf 103915996946589) (lf 15772475619) (lf 3473719))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 13356277897) (lf 15906676909)) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488486540) (lf 14430134419) (lf 16846266589)) (node (node (lf 84628054252200188107194376) (lf 105565599039546) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 53332555767885) (lf 3457297)) (node (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 1612349146718330950) (lf 3547567))) (node (node (node (lf 24740957888517) (lf 12483354682) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663433) (lf 1695949) (lf 140203773485287)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 1761367) (lf 141304358887615)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 53332690034775) (lf 3277083)) (node (lf 123708011454609) (lf 140200551866527) (lf 1908841) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 1153027620231151792) (lf 1925227)) (node (node (lf 1695919) (lf 85772107743256) (lf 1695919) (lf 1695919)) (lf 58827831877675) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 47830433718291) (lf 139649520484396) (lf 47830433718291) (lf 47830433718291)) (lf 106114751733905) (lf 14564384981) (lf 17248952513)) (node (node (lf 8117414157133615939724) (lf 16107724912) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953559227) (lf 12986944728738332016672) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 14295801989) (lf 62129722662957)) (node (node (lf 14027071633) (lf 131951596797976) (lf 14027071633) (lf 14027071633)) (lf 24741897609229) (lf 62128917192721) (lf 17181769944)) (node (node (lf 118209782210711) (lf 105565330604086) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 1558297154291458074) (lf 3178761)) (node (node (lf 14966579355) (lf 17047347326) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 1876069) (lf 3391803))) (node (node (node (lf 22541666164741) (lf 10201653272) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 14564237449) (lf 1957999)) (node (node (lf 15944596496403) (lf 126454307012636) (lf 15944596496403) (lf 15944596496403)) (lf 7449485359) (lf 6241820693) (lf 15906611389)) (node (node (lf 7969714099905612644488) (lf 13893058618) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558553) (lf 15101305051) (lf 3211543)) (node (node (lf 53328528744465) (lf 126459138850916) (lf 53328528744465) (lf 53328528744465)) (lf 69823216672799) (lf 131407277777123) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 1105987) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826477860678582308) (lf 1794255) (lf 9372026984762097385646)) (node (node (lf 86321931657349) (lf 126455112319016) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 1540279456911376406) (lf 1153061708313116862)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 1126004372998013082) (lf 69825498701855) (lf 3522845)) (node (lf 8265006124671624773776) (lf 9371810785588751483038) (lf 62129454227497) (lf 3424599)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (lf 55528357437477) (lf 565315) (lf 15906726115)) (node (node (lf 5435957261) (lf 100065759117336) (lf 5435957261) (lf 5435957261)) (lf 10994736874783114616866) (lf 15906480269) (lf 2056403)) (node (node (lf 47832446984211) (lf 12080144436) (lf 47832446984211) (lf 47832446984211)) (lf 8855234388183685070992) (lf 1777879) (lf 3195139)) (node (node (lf 2080595991) (lf 14228774996) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 9445746397716005191888) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 8412670172895966150788) (lf 16175177963)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (lf 90673421184014633310388236) (lf 16174948557) (lf 2056379)) (node (node (lf 13745439023113) (lf 13893025846) (lf 13745439023113) (lf 13745439023113)) (lf 1396146674501730326) (lf 14832853147) (lf 3178765)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 130307497681061) (lf 3277117))) (node (node (node (lf 10268778629) (lf 11275395112) (lf 10268778629) (lf 10268778629)) (lf 100617059377319) (lf 1044949476048404616) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 98967321215016) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 117112149942421) (lf 137454792966332)) (node (node (lf 972865490711117960) (lf 125356808634426) (lf 972865490711117960) (lf 972865490711117960)) (lf 31339638497305) (lf 15101305037) (lf 3408153)) (node (node (lf 106113677910169) (lf 139653412798566) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 918828891648401540) (lf 14227767303) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104447402149) (lf 1925339) (lf 62129856716849)) (node (node (lf 117108257235077) (lf 100067101294636) (lf 117108257235077) (lf 117108257235077)) (lf 62126769446957) (lf 122610110881943) (lf 17249067233)) (node (node (lf 85837127537679366701088780) (lf 1695939) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738222026781) (lf 140202833862815) (lf 3309863)) (node (lf 2885984291) (lf 35738356260921) (lf 128108608659625) (lf 3211615))))) (node (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (lf 15235063971) (lf 11806208975238779568176) (lf 15638257833)) (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (lf 1044928033423917192) (lf 7315529805) (lf 13577312605488242360368)) (node (node (lf 6641530511650192507012) (lf 13892943916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494582086001678942224) (lf 999917878962077846) (lf 2105585)) (node (node (lf 121506572230805) (lf 15033172035) (lf 121506572230805) (lf 121506572230805)) (lf 35738221977629) (lf 9371950412022486253726) (lf 3506473))) (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 1859779) (lf 16846250155)) (node (node (lf 82209907429036952849055752) (lf 10201194520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167038635) (lf 909391) (lf 696373)) (node (node (lf 87421443301523) (lf 117659824472116) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 14564368537) (lf 3326211)) (node (node (lf 6375858207) (lf 15301640271) (lf 6375858207) (lf 6375858207)) (lf 12953559221) (lf 15504023779) (lf 3359031))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 16175177933)) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (lf 130304007577765) (lf 14698586323) (lf 16846119099)) (node (node (lf 84628054252200188107210772) (lf 126456051843126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12752183446) (lf 1810525) (lf 3260687)) (node (node (lf 53330676293663) (lf 126458199326806) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 1044961022799544484) (lf 3473729))) (node (node (node (lf 6198790635083801870468) (lf 12214255623) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6715398561535624495238) (lf 745549) (lf 110620845065368920025317422)) (node (node (lf 83418980732527781374738436) (lf 13087604776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 972894631594852500) (lf 210015244501054)) (node (node (lf 50029859659795) (lf 13087801408) (lf 50029859659795) (lf 50029859659795)) (lf 1414164371881811994) (lf 14832738461) (lf 3162395)) (node (lf 106113677861009) (lf 105015911309471) (lf 1044962122311188646) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 1017906985415508131) (lf 11806208974138999439392) (lf 1974505)) (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (lf 32438747504683) (lf 14832771277) (lf 141303419363505)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 48934106603545) (lf 17248952513)) (node (node (lf 6936696433977169445004) (lf 15435874371) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 53332689952801) (lf 3260715))) (node (node (node (lf 78582687194285503361908741) (lf 3408241) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229436579) (lf 14295867589) (lf 62129722712109)) (node (node (lf 11879456905) (lf 123155503644696) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 1958095) (lf 2097368)) (node (node (lf 118209782161559) (lf 131953475846196) (lf 118209782161559) (lf 118209782161559)) (lf 12148048020) (lf 1777817) (lf 3522821)) (node (node (lf 14966595743) (lf 16107044943) (lf 14966595743) (lf 14966595743)) (lf 12685058221) (lf 15504007331) (lf 3506487))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 15638077639) (lf 130307497500845)) (node (node (lf 14161240211) (lf 117658213859356) (lf 14161240211) (lf 14161240211)) (lf 8707709974640019669132) (lf 14698569875) (lf 17248919773)) (node (node (lf 88520954929301) (lf 12482797626) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813353) (lf 53332555767837) (lf 3490065)) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705583) (lf 1612349146718330918) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 12885426183) (lf 42334217805837) (lf 42334217805837)) (lf 31339370061861) (lf 1679555) (lf 131407411994799)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 52232641372183) (lf 1153061709118554334)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 1126004373065261226) (lf 69825498701915) (lf 3326235)) (node (lf 7084274890716363292816) (lf 140200551833775) (lf 62129454243941) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (lf 55528357404707) (lf 1153027620231151776) (lf 7449960491)) (node (node (lf 927837191354318982) (lf 92369177608216) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438747488291) (lf 13758931085) (lf 9445818464107209818288)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 14564384981) (lf 17248821441)) (node (node (lf 8117414155484147122316) (lf 17046683715) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399665325) (lf 12986944727638820388896) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (lf 125906229469349) (lf 15369543813) (lf 62129722466349)) (node (node (lf 14027202705) (lf 139648178307096) (lf 14027202705) (lf 14027202705)) (lf 33538393350181) (lf 12396644407632502292496) (lf 2089211)) (node (node (lf 6715326495144419672198) (lf 12214362166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 14967087323) (lf 3211529)) (node (node (lf 12819095703) (lf 117661971955796) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 13134568226422339960868) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 10469212167) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 15637979273) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 131951865233436) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 12544200349672429617172) (lf 140754267504860)) (node (node (lf 972865490711134356) (lf 116560715481146) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339772715033) (lf 14832853205) (lf 3227927)) (node (node (lf 53330676293657) (lf 131956697071716) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 128108608643239) (lf 3260743))) (node (node (node (lf 112711552868493) (lf 1597575) (lf 112711552868493) (lf 112711552868493)) (lf 89464347826477860678582280) (lf 1925327) (lf 9372022478413690945710)) (node (node (lf 99516339658901) (lf 131952670539816) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 122610110882003) (lf 1148555359906676926)) (node (node (lf 981871590655615122) (lf 131954281152576) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 105784551419033653416149022) (lf 3506467)) (node (lf 8265006124671624741008) (lf 9371810785588483047582) (lf 1621357445551800420) (lf 3490135)))) (node (node (node (node (lf 873787397950718084) (lf 3211625) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 581699) (lf 15906726059)) (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (lf 10994736881380318601250) (lf 1695823) (lf 1859795)) (node (node (lf 47832447049751) (lf 13087703092) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497320592) (lf 15101272277) (lf 3227907)) (node (node (lf 4228112411) (lf 14362001487) (lf 4228112411) (lf 4228112411)) (lf 12685107373) (lf 9445746397716005191840) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 1630279) (lf 15906726117)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307602444) (lf 132506252353741) (lf 17114816747)) (node (node (lf 48929945346057) (lf 116560447045686) (lf 48929945346057) (lf 48929945346057)) (lf 11437260579666835849238) (lf 14967070931) (lf 3195149)) (node (node (lf 18144022470681) (lf 131955623329876) (lf 18144022470681) (lf 18144022470681)) (lf 35738356211759) (lf 125909316706469) (lf 3350935))) (node (node (node (lf 11342520453) (lf 11543085063) (lf 11342520453) (lf 11342520453)) (lf 127005875314855) (lf 1044953874094915720) (lf 69826572574767)) (node (node (lf 29138736029701) (lf 100066832859176) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 121510599237829) (lf 140753327849660)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 15101304989) (lf 3424537)) (node (node (lf 123708011454623) (lf 139654083887216) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372703) (lf 131407143526599) (lf 3244363))) (node (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (lf 97318121824393) (lf 1053962173398220994) (lf 62129722499121)) (node (node (lf 117110136316053) (lf 102266124582956) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 119311441649815) (lf 17249067201)) (node (node (lf 85837127663781805736280084) (lf 14227767363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504365) (lf 140202699612375) (lf 3375401)) (node (lf 2886000675) (lf 35738356260897) (lf 16175145191) (lf 3277151))))) (node (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (lf 11476983971) (lf 11806208975238779568160) (lf 16175145189)) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 1044931881915957384) (lf 5436448781) (lf 13577312604388730732592)) (node (node (lf 7822122132367603810436) (lf 116559775957036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783085) (lf 999917328870719638) (lf 2105569)) (node (node (lf 103914654638229) (lf 15033983072) (lf 103914654638229) (lf 103914654638229)) (lf 35738221912093) (lf 1843297) (lf 3522857))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (lf 125905424130211) (lf 1613893) (lf 9224444023324234498218)) (node (node (lf 9731940489) (lf 13892780056) (lf 9731940489) (lf 9731940489)) (lf 102816082649251) (lf 1712335) (lf 17248887001)) (node (node (lf 100615582834835) (lf 123157382692916) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 1843417) (lf 3350935)) (node (node (lf 10805829787) (lf 15302516836) (lf 10805829787) (lf 10805829787)) (lf 12953559213) (lf 15772459235) (lf 3408183))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (lf 1368103) (lf 14564253893) (lf 16175177901)) (node (node (lf 14161191059) (lf 10469629980) (lf 14161191059) (lf 14161191059)) (lf 130303739076749) (lf 14295916691) (lf 17249034477)) (node (node (lf 84628054252196339615170568) (lf 131953610063926) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12282282134) (lf 53332555817045) (lf 3293455)) (node (node (lf 18143888220177) (lf 131955757547606) (lf 18143888220177) (lf 18143888220177)) (lf 34638576148527) (lf 1062977070777794724) (lf 3506497))) (node (node (node (lf 1155085) (lf 12214919222) (lf 1155085) (lf 1155085)) (lf 8486285992611741450374) (lf 876611) (lf 140203907735787)) (node (node (lf 86321931657363) (lf 11274936360) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 990909030104334484) (lf 1720444884026638398)) (node (node (lf 10404368998033204142098) (lf 12885549120) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1414164371814563866) (lf 8265136760400524181660) (lf 3195163)) (node (lf 123705863905425) (lf 140200551866551) (lf 1071984270166769830) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 141300197744829) (lf 16175145129)) (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 58827026571307) (lf 15906513101) (lf 132507057856721)) (node (node (lf 17044108140563) (lf 126455380754476) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 53332287348761) (lf 17248821441)) (node (node (lf 8117288054694580748428) (lf 15436636262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187757) (lf 12986944728738600517712) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 15369609413) (lf 59930565189677)) (node (node (lf 14026940553) (lf 125354526933016) (lf 14026940553) (lf 14026940553)) (lf 1053944579064422562) (lf 1712209) (lf 1900760)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (lf 103366241058964) (lf 6376104027) (lf 3547567)) (node (node (lf 10671579287) (lf 16107823216) (lf 10671579287) (lf 10671579287)) (lf 12685058205) (lf 15772442787) (lf 3522871))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 14564253833) (lf 15906480301)) (node (node (lf 945840594210685075) (lf 123155772080156) (lf 945840594210685075) (lf 945840594210685075)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 17248919741)) (node (node (lf 119307280507029) (lf 13087752250) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 53332555702301) (lf 3358995)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705567) (lf 1612345848116068390) (lf 3195205))) (node (node (node (lf 9887797112474236461060) (lf 12886007872) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727112224777) (lf 1794253) (lf 8855513644349823500462)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 1540282755513507910) (lf 1153061709118554302)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 1126004373065261210) (lf 69825498701911) (lf 3391773)) (node (lf 8264866511433774596240) (lf 140200551833759) (lf 57731273498665) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 1153027620096835744) (lf 1630363545496281130)) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (lf 58827831894059) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 47830836387863) (lf 102266661453876) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 15101272279) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 17047249022) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 123710025212121) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3539313) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 125908377247941) (lf 59930162339885)) (node (node (lf 7674638256168252833928) (lf 92369446043676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90671650296583557193433100) (lf 12396716465226540220432) (lf 2056427)) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973103861798) (lf 14832853203) (lf 3227913)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 130307766132963) (lf 3522875))) (node (node (node (lf 9740061023700435124228) (lf 10470088732) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100616656707747) (lf 1044953874766020804) (lf 69826572574827)) (node (node (lf 15944596496389) (lf 139648446742556) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 121510599237843) (lf 140754267504828)) (node (node (lf 972861642219094152) (lf 117660227125306) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953542185) (lf 14832853149) (lf 3277079)) (node (node (lf 53330676293649) (lf 139653278580836) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405487) (lf 131407277777095) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 1695751) (lf 95118293049477) (lf 95118293049477)) (lf 89464347826477860678565896) (lf 1794243) (lf 1974385)) (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 119311441748167) (lf 2105599)) (node (node (lf 981886983952621714) (lf 139650862661696) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 140202833862875) (lf 3227943)) (node (lf 8265006124671490523280) (lf 9371806279240076607646) (lf 15638257893) (lf 3539287)))) (node (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 1614019) (lf 16846282987)) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 663631) (lf 16779067602)) (node (node (lf 84022336846697872777953286) (lf 12080242740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8855301943827497287824) (lf 15101272277) (lf 3252619)) (node (node (lf 6375596059) (lf 14362992726) (lf 6375596059) (lf 6375596059)) (lf 12685107357) (lf 9445746397716005126304) (lf 3391797))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 12027664488512300269574) (lf 130307900350637)) (node (node (lf 1812127763) (lf 102265050841116) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 16175079633) (lf 17114816731)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973036613654) (lf 14967070875) (lf 3162383)) (node (node (lf 35736342749213) (lf 139652204838996) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211743) (lf 130307766132901) (lf 3375425))) (node (node (node (lf 10268844169) (lf 11543830572) (lf 10268844169) (lf 10268844169)) (lf 100617059360931) (lf 1044953874766020744) (lf 69826438324327)) (node (node (lf 46730922074117) (lf 102265856147496) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 119311307415701) (lf 2089087)) (node (node (lf 32437673631771) (lf 131953878499386) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 14832804045) (lf 3473689)) (node (lf 88521223381137) (lf 140200686117047) (lf 127008828350631) (lf 3260747))) (node (node (node (lf 385041) (lf 14362402902) (lf 385041) (lf 385041)) (lf 128104984289445) (lf 1679437) (lf 62129454063665)) (node (node (lf 99516339626117) (lf 105564659515436) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446953) (lf 999917878962176198) (lf 17249067249)) (node (node (lf 85837127663781805736230924) (lf 14228676692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064504349) (lf 122610245099679) (lf 3408169)) (node (lf 1306066984232058915) (lf 35738356228145) (lf 132506789404841) (lf 3293535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x277e1a583531131 0x16424f0c43109c1 0x16522b5c5490ad6 0x13c22a7c4b10a9e) (w 0x173208ec11d0ae2 0x11e400e4571849e 0x17fc12e828688f3 0x1cfc41e87988bff)) (q (w 0x1e7e420879e8f33 0x1f724f1c16f06e1 0x24234871d1072 0x1fae42087ea93cb) (w 0x279e2aa855f08f9 0x1c724f4c72f0f91 0x1c7e004871d8e3e 0x20438d883f0e81))) (q (q (w 0x5840af89eb8012 0x27b60bf817d00d6 0x1aaa4f7c83b0f85 0x8142d8460f8c1e) (w 0x3400b824293e3 0x99c061834693e7 0x21143d249f5803a 0xcdc4fcc7bf13ef)) (q (w 0xbcc127840313f7 0x211440949fd86a2 0x1336266869e9027 0x1f024ffc5250d59) (w 0x80c1574a019082 0xcaa157c2cf0596 0x1c9c3a44a0381a2 0x28163eb87498102)))) (q (q (q (w 0x15c39f883d0e65 0x130c27f4a078102 0x1e8e39787a29413 0x1a7a505c8450f7d) (w 0x20ec3f94a0d898a 0x13c4508c849141f 0x16ac17586709427 0x9741a185e50bce)) (q (w 0x1ea641d87a8942b 0x158c36d4a179092 0x286e2d285e29433 0x103250ec72f109d) (w 0x15bc2c84a1f8392 0x1cc43f884f09443 0x6bc06481348e63 0x16942fd85e29447))) (q (q (w 0x289e35d869e944b 0x28a640a883b1091 0x210a515c35d0815 0x73c2044a2d908a) (w 0x15340e78590945f 0x28ce30585c29463 0x20523d7c72f0f5d 0x287437248159076)) (q (w 0x282c42147c98f92 0xcaa505c6e31087 0x28b44154a1d81e2 0x28de34086e1146b) (w 0x1aba51cc4c30a05 0x20344054a3b8a4a 0x164451ec7c71017 0x27ee4fd8404947f))))) (q (q (q (q (w 0x17dc3554a418782 0x291635a86d69487 0x1aa2523c5630db1 0x6d409b4a498c0e) (w 0x1f6a525c343068e 0x2042348741107e 0x1e944228758949b 0x293e28a86ac8f4b)) (q (w 0x1df2528c1b302e9 0x28b44014a5393ee 0x295e24885c094ab 0x102252cc3b513f9) (w 0x17dc3544a5b9086 0x282e505840494bb 0x1aca3bcc8270ef1 0x3f40ab4a5f8a5a))) (q (q (w 0x298e384891894c3 0x23c2530c52d14c1 0x7a40ac4a658c12 0x209c3c641e98a52) (w 0x182435945298ed6 0x253c435801c8f1b 0x299e075801c929f 0x252534c4bf0b45)) (q (w 0x1aca535c87d1336 0x1c1c3594a6d8e12 0x72538c52714df 0x1c14359497f92fe) (w 0x29ce29086b38c22 0x1e2a53aca010edd 0x1f023c5c753107e 0x1aba53bc3250f3e)))) (q (q (q (w 0x192c36b4a798c12 0x2806500881094f7 0x56253ec0e90655 0xe941954a7f8a5a) (w 0x2a0e28486ae9503 0x1f043c9c8410f25 0x1d9e41f8766950b 0x14b453c4a878ea6)) (q (w 0x16a453384e49513 0x14b43574a678d3a 0x1ca639488069517 0x117c22e848b0875) (w 0x2a3632386d68917 0x14b4547c6110d5d 0x2a4e11283289523 0x1e52408c8411021))) (q (q (w 0x1cbc3b947959066 0x2a562968a6c8ee7 0x2a5e25384a908bd 0xb7454cc1ab0129) (w 0x2a761ec80949537 0x2a7e20f842108b9 0x117c22e842d0981 0x2a8e21885c49543)) (q (w 0x1aba552c7090d55 0x2aa63088aa78a42 0x140a550caa10915 0x1b041b94aab8886) (w 0x1f5641387d4955b 0x2abe35186a51371 0x117422f842f0981 0x19a43774ab1952e)))))) (q (q (q (q (q (w 0x2ad635a86d49567 0x1b5255bc3ad0651 0xd1255cc4930922 0x6b40f64abb87de) (w 0x1dba0f6c59b0b46 0x8a455b459b9082 0x2af632585c28edf 0x8a41974abf8476)) (q (w 0x16942e04ac1875a 0x2b1638486ac9587 0x2abc49186a11251 0x2b2637b86a8958f) (w 0x2b2e14382010511 0x2b361c1837711f9 0x2b3e2b183a90db1 0x1adc568c6b908f9))) (q (q (w 0x2b563088a7095a7 0xd1256bc60d0d51 0xe7c36c4ad987ce 0x2b762b786e495b7) (w 0x1f8254ec3d71539 0x130c27147278e4e 0x2b8607b8adf8ac6 0x25da571c2a106e1)) (q (w 0x15e43784ae58796 0xfac04a4ae78df6 0x8d41964ae987d2 0x2bb653b840c95d7) (w 0xdb2577c6f70db1 0x1f6c2344af187c6 0x2bce21885c08fb7 0xdba578c29f15e1)))) (q (q (q (w 0x25457ac16b07ca 0xf2c19c4af795e2 0xe141a58aec95f3 0x1fb641d87ec95f7) (w 0x2bf617482df050d 0x2bfe0d9853f0b05 0x2c0604f809d0815 0x7c60f8808503ed)) (q (w 0x7de32d85f10ae1 0x110c555869d0bc9 0x18ec3228ad09607 0xdb2568c6dd0db2) (w 0x186433882eb05ca 0xc0c2598686960b 0x2c2641f871a960f 0x2c2e32d856f0dcd))) (q (q (w 0x1c6638c87d908d1 0x1f6605882df0129 0x1bba559c6b51565 0x3ec2724b0d8d32) (w 0x18e42d385c0961f 0xc2e18580948c73 0x1012588c61f0d3d 0x17e42e24b138782)) (q (w 0x1b6258ac5a50862 0x13142734b17874a 0x1c5c41e87509633 0xca2072c00901ca) (w 0x14ec0ba4751871a 0x11f258ec0c51637 0x1fc258fc4970c3a 0x155458c47f1908a))))) (q (q (q (q (w 0x1b5c2488ad29633 0xe0c520449195a2 0x17bc12782729483 0x10c022833a95a3) (w 0x2c8e12783369643 0x1792592c6011605 0x2c9e2d284430bf2 0x2ca61ce82a50599)) (q (w 0x100c595c9ef0eb9 0xd0c08683b3028a 0x10d42e24b2d868e 0x1d864068760965f) (w 0x1382598c1af02ed 0x2cce34d842d0a26 0x2cd612583c7066d 0x1f7a59bc079059d))) (q (q (w 0x1012390c4690e42 0x86413b47df86f2 0x2cee12b83429673 0x167a59ec64f0db9) (w 0x15344e84b3f8ad2 0x17ee2fd85c29683 0x28ca5a1c2e90ce1 0x1c2436e4b458d32)) (q (w 0x14ac3564b47874e 0x2d2e30485c29693 0x1c1c5a6c5270f19 0x2d461d98342969f) (w 0x2d225a9c60b0d55 0x14b43564b558e0e 0x2d6628d86ac96af 0x3245984b5b9392)))) (q (q (q (w 0x14440ea81449663 0x2d7e352892e96bb 0x17842f287051685 0x1adc35a86990d56) (w 0x2d861d788d69687 0x2d8e3c188330ebd 0x11a25b2c1c9080d 0xdec5b247dd8fba)) (q (w 0x2d9e098834696cb 0x102c4f7c9ef0f01 0x1c1c4e84b6984ee 0x2db6382860e96d7) (w 0xca25b7ca3d0b29 0x20ec3c04b71846a 0x2dce4f782768f03 0x17025bac0c30655))) (q (q (w 0x19242178b778c12 0x26cc5698b798d32 0x275a5bdc6b5132e 0x1ad45bd8b7d8d42) (w 0x123c24686dc96f7 0xd1c173834496ff 0x27d600b80c313ea 0x1e0a5c0c7070d59)) (q (w 0x18245be472b8e56 0x2e0e29386ac8f07 0x18043544b8593a2 0x1f0c3d48b22970f) (w 0x2e2e07e832a9713 0x2e362f585210d51 0x1a6c5c7c52109c1 0x2dec4df86b713ce))))))) (q (q (q (q (q (q (w 0x10b435a89971366 0x26fc4cb89b315a6 0x2024f3c6b516f6 0xd644bb47418e82) (w 0x2e4628f86ac95a7 0x1382397c72f0ec5 0x20ec3ae47638a3e 0x20ee30385c28ebb)) (q (w 0x1ab25c9c3a10651 0x2025cac51f0e2a 0xc1c04a47998f32 0x46419c43078622) (w 0x2e661238274972f 0x27aa5cdc5170d59 0x2e625cec1150222 0x2e6622f85e700a2))) (q (q (w 0x2e7e30685270d61 0x100c5d0c9f9172d 0x16525d1c353076a 0xb9c54c4ba5900e) (w 0x150a54cc347068a 0x158c2714ba78aaa 0x2eae1ca832e9753 0x11a25d6c9f9080d)) (q (w 0x13242c147e18fc2 0x2c7a5d7c5030a0a 0x108c36c86d70a6e 0x1ca43f94b1f8d36) (w 0x4640e584f10b22 0x1fce33485e08e53 0x14b4308806308c1 0x1cde41c87369763)))) (q (q (q (w 0x2ece086843d09e5 0x223e8c8390fa1 0x170a38bc83d0e2e 0x18841564bb5846e) (w 0x4342b48500976f 0x2eee43580949773 0x2525dec5a50bc1 0x19ba5dfc3ed07de)) (q (w 0x12b430f834304ba 0x23c230fc6f30de2 0x2525e0c223042e 0x179a5e1c3dd07b6) (w 0x14025e2c4ad0952 0x107c21d41298252 0x25842b789568877 0x14ec1b74bc792b2))) (q (q (w 0x87c4864bc98a72 0x19a458687f29797 0x1d164138744961b 0x14125e6c7190f99) (w 0x91c19b4bcf8886 0x21c04283f697a3 0x2f5611885c697a7 0x2f5e36186190ddd)) (q (w 0x1a5624684970d29 0x1b0c5ecc2a506d9 0x2eea5eec39b17b7 0x1341a04bbb92a6) (w 0x126416543418096 0x14d43784bdf892e 0x4cc1a24be18a72 0x59c001829a97c7))))) (q (q (q (q (w 0x2f962b484fe8007 0xa6c23487270f21 0x2438e876888d3 0x1b0c1b6471d82ce) (w 0x1e46150836c8e4f 0x2a6a5f3c30f0129 0x21143d84a9b8162 0x1ede3e587b68f63)) (q (w 0xcea38dc71b0011 0x2c243a94be98232 0x202584c1210012 0x46427847458e8a) (w 0x2fb622185e097d7 0x17325f7c507133d 0x12c5114bf18cb6 0x2bfe2558afe9447))) (q (q (w 0x2eda58ec1851639 0x12b433a4bb785ca 0x111621084448ceb 0x16122c0c4ab0b01) (w 0x10942d845858956 0x27c621289f08b63 0x19c2339c4ad0ce5 0x108c2674671895a)) (q (w 0x160e2558582899f 0x19ba132c04d04c9 0x134133466f895a 0x4d6025813484cf) (w 0x130209bc04b026d 0x12403244c1894e 0x1f6625687d880cb 0x4825cfc711173d)))) (q (q (q (w 0x10c09141218086 0x12d624f84b48247 0x110221fc047087d 0x10402b4441808e) (w 0x10a620d842880af 0x19922bac4a30ae9 0x106c2154665894a 0x12de24f84b68857)) (q (w 0x47a12ac04504a9 0x114129411f8086 0x2ca63208b2884a7 0x2e9a592c51b1649) (w 0x14345f54ba7898a 0x281e0208a0697e7 0x2962245ca9f0915 0x10945334a5986f2))) (q (q (w 0x2c162568b0494cf 0x2e72248c41f0921 0x644fa4b9d8086 0x2a7e54f8aa093eb) (w 0x19c24f6c38113d9 0x1a2e37586190d16 0x22392c7250011 0x1cb401640098e46)) (q (w 0x1c8e3a18080805b 0x202396c73f0101 0x1d3405240818e8e 0x2963a580a48e7f) (w 0x7fa060c74f0181 0x1e5c16c41ff8eea 0x14ce3fc853285b3 0x185a3a1c8210c2d)))))) (q (q (q (q (q (w 0x207c30b47479046 0x30642280c08c2f 0x14ca16cc84505b1 0x211430b4533908a) (w 0x1d2e41988168c2f 0x2923a6c8331061 0x20cc3a340a59066 0x1d3e40687f48e8f)) (q (w 0x1eca39fc80d0e7d 0x21043a147759082 0x1e1e3e587868e87 0x1d92016c7cb0059) (w 0x20f43c44765907a 0x1cb641e872c8f13 0x1ee239ec83f0e79 0x20fc3e74797907e))) (q (q (w 0x1c6e41f871a8f67 0x1f4a3dcc83f0fb5 0x20e43aa47cb9072 0x1dde41c87768eab) (w 0x1ffa3e7c8271049 0x200400447d39002 0x20640080808013 0x1db239cc7bd0e71)) (q (w 0x1ef4392476d8f7a 0x1096212801c8e4b 0x7220fc41f0039 0x108c00e446d88da) (w 0x106620c801c8847 0x72210c4210039 0x21c400e447788ee 0x1f6e4bd801c8f7b)))) (q (q (q (w 0x723fac9030039 0x265c00e47f991ca 0x20064c5801c8fff 0x72406c8c50039) (w 0x260c00e4817931e 0x208648e801c903f 0x72411c9650039 0x228c00e4825926e)) (q (w 0x20c64c3801c904f 0x11f200ec9930039 0x4423e40198032 0x6e00d847c8023) (w 0x10fa23ec87508f9 0x1074220443f883a 0x10fe250843e883b 0x1f6a20ec4a10839))) (q (q (w 0x12a4222444190f2 0x1a2e175868a888b 0x108220cc8730831 0xfc3de4421809e) (w 0x11f643c847c807f 0x1fd23dec6b9174d 0x216c3fc47db90be 0x1fe644887fe8feb)) (q (w 0x20323ffc8871001 0x222440b480190ae 0x205e43f881e901b 0x208240fc87d12fd) (w 0x21bc411482190c6 0x209643388249047 0x20c2413c853104d 0x223400e48319106))))) (q (q (q (q (w 0x20ce1cd8af6803b 0x27d241cc34b1481 0x2ac454f483d8026 0x210600c8822907f) (w 0x44422c019103d 0x21c64cd82a1054a 0xdc223bc17308ed 0xdaa439c53b0d8a)) (q (w 0x21d654e809502d6 0x131c0928171019d 0x1b1423b836e824b 0x11de1f38aac82e3) (w 0x150a43cc5a70d3d 0x2f6c00c487d8d8a 0xa84393801a9147 0x268444089ea918b))) (q (q (w 0x1a6c27148e5930a 0x239c47189ea9207 0x24de1258336923b 0x18042218bd10bc9) (w 0x27dc4dd89b50b5a 0xbcc3df89fd1746 0x25ac1da8b650392 0xd54083881f1502)) (q (w 0x259646583811152 0x43437b8af9137d 0x132c3008aab0d52 0x2e8c4fb89bb136a) (w 0x72417987bf13fa 0xe041aa83b516ca 0x25fe2df824292f7 0x29b438483290dba)))) (q (q (q (w 0x5c4bd896b074a 0x232c47588a912ca 0x91c5924965920e 0xcdc4c1c10d12f7) (w 0x1bdc4df898795f2 0x263e28d89b49317 0xe040e482f31746 0x265e042831a9327)) (q (w 0x1ad434882dd07ee 0x1b645528415082e 0xe9438486918dba 0x25944c9896b13eb) (w 0x23ac49e88cb120e 0x25964aa89231152 0x22cc520c6330d0d 0x12bc2f585fd115e))) (q (q (w 0x1c1c2d186a914ba 0x1c142fe86a894db 0x2a861248336953f 0x2ab65ce828d06c5) (w 0x2ac61bd838711f9 0x135424f841b1739 0x2bde06d854d0b2a 0x18044d4898d1739)) (q (w 0x2bdc47287070d52 0x24dc55081150222 0x1fac3df89f714b2 0x5143e3880b0f82) (w 0x1d740a5805500a6 0x36c179840d0f86 0x24dc5ce48e58392 0x23945508951129a)))))))) (q (q (q (q (q (q (q (w 0x15402987bf13ee 0x1f0c3ae81450296 0x36c0e482f3081a 0x1aa42f582729353) (w 0x25845ce86f70422 0xef419a894d12a2 0x1e044d483b50782 0x5140a5805500a6)) (q (w 0xbcc20687c30eba 0x19c219ac0db0392 0x1bdc2f085c30c32 0x108c245820104c2) (w 0x2c94354869d0996 0x180454f8aab0886 0x24244878051021a 0x2e5c591814b028a))) (q (q (w 0x1efc3e189f70eba 0xcd447e83b516ca 0x2932130c0db0392 0x15b437184b30c2a) (w 0x16542c883630ae6 0x15340e7854f116a 0x1aa445688b30dee 0x22c43008a6d153e)) (q (w 0x1d344058b23126e 0x1f1c4fb87b1145a 0xed420287bf0f8a 0x228442888a505e6) (w 0x9861308897113a 0x17ac4788a4111e9 0x168c354878d097e 0x5fc2a688ef0e0e)))) (q (q (q (w 0xbe617c80690142 0x1e3425fc6a111e1 0x5fc2a688ef0e0e 0x94419b49a980d6) (w 0xbe44d48aad140e 0x1d340a2814b022a 0x27dc3d8859b0eba 0x1efc3e087c30f8a)) (q (w 0xed45b280db0392 0x237c47388e3112a 0x235a128c26111b2 0x180435486f7130e) (w 0x2e5c59188cd11a6 0xed420287bf13ee 0x22fc44988b705e6 0x22fa128c2511172))) (q (q (w 0x98655888b906f2 0xbe61a883531129 0x182413b821b13a5 0x2c0a4d4c5eb0c02) (w 0x1c1c4e089cd17a2 0x43409e89a90d52 0x296428685110672 0x1e043df89f7076a)) (q (w 0xbcc0e4840d0f86 0x257410d8ad09483 0x1aa43c6860112b6 0x1e0452089590e0e) (w 0x724288840d0f86 0x261c45a4aa185e6 0x22ac30086a90dee 0x22c453688ad0a16))))) (q (q (q (q (w 0x1f144fb874d1646 0x22741da84050f7e 0x243a550c2f31542 0x2ab659186a90c02) (w 0x1efc48589f70e0e 0x225c1da8b650a22 0x1a1a550caa111fa 0x12bc47a863305f6)) (q (w 0x168c2f5860d11e2 0x1d3438386a90f1a 0x2d9428887c511de 0x236446f8895076a) (w 0x234a558c2f91542 0x27dc3548b230c02 0x101446787bf0e0e 0x22dc17983b50a22))) (q (q (w 0x2ac445c88bf1126 0x94613082f904a2 0x1e34558c6a11285 0x1d4c0fc871a95ef) (w 0x140409184cb0846 0x5f42b48573017e 0x25044a4854d0b22 0x24fc57b87070dee)) (q (w 0x1d4e0868865126a 0x25044a4854d1441 0x2bdc581c7070dee 0x5140a580530ea6) (w 0x1d743e0859b01b6 0x10343e3880b0f86 0x1d4e1ae82f30392 0x14444a0870715ed)))) (q (q (q (w 0x237444d88bd0ea6 0x2594130825111f6 0x1d4e3ae8ba484a3 0x2be25d2cac51295) (w 0x26a25d3c1470f4a 0x26a62f58275049e 0x1b744b883a51251 0x25c25e8c6290c66)) (q (w 0x25ec4b94bf58d42 0x1d644fb8b23066e 0xf2c5d3814b021a 0x2fde1248b9c92f7) (w 0x27dc5fcc337126e 0x11825fdc05500a6 0x13542ca8427095e 0x2ffe3f4880317fb))) (q (q (w 0x2ffc4fb8bfb15f1 0x25b2600c3cb00a2 0x25ee5d3897b0232 0x30045d3c60917e9) (w 0x36c2a681cb12f6 0x259c460897712de 0x1c2438386f712c6 0x27b25d2cba50d5a)) (q (w 0x24dc0bf824900d2 0x1d6c4fb859b066e 0x2b1444f4c018eb2 0x301656288e09807) (w 0x301e384870712dd 0xd545d285110d5a 0x2e945628932974b 0x25941288c03180a)))))) (q (q (q (q (q (w 0xa44298871c84a3 0x1c761b183650dca 0x26044ce83b517f5 0x52c0a2811912ae) (w 0x10343df87c30eba 0xbcc1aa80db0392 0x23340ea8ba2974b 0x146c5d288bf119e)) (q (w 0xbcc13085090a4e 0x1a461d28690974b 0x249a601c96d124a 0x245a602c96f0d22) (w 0x2302604c94b13ea 0x1bc2348c8bb0d22 0x30045bd89770766 0x1ca40a285690ade))) (q (q (w 0x259c4b7854d0396 0x36c1aa886d12c6 0x1bc44974c018232 0x1b645cb83a50766) (w 0x15bc3ac8b7b13ee 0x72c39481450ad2 0x46406d8c050a9a 0x302e2b78728980b)) (q (w 0x146c6018c051801 0xd5428486910a4e 0x302c4b64c019812 0x15344bb8c058a36) (w 0x1c2460386f71182 0x1a42600c5091802 0x30041c088c10e12 0x15a42c846919812)))) (q (q (q (w 0x2fde1258bf69803 0x302e4b28ba50d21 0x1c8c4f680e30e3d 0x1bb433488b30966) (w 0x46c12488b516f6 0xce419b85690ade 0x73c08e85950b22 0x146c45688ab0a9a)) (q (w 0x214445085090a4e 0x1f042cd87f1114a 0x22c449b87c71016 0x10143df89f71646) (w 0x38e1da838105e6 0x12cc0d1856d1499 0x153c2ca85910526 0x15340e78af906c6))) (q (q (w 0x1c1445688b51166 0x24dc07187070dee 0x1f1c4fb87b11016 0xbe41da84050f7e) (w 0x2144450850905e6 0x227a071c381114a 0x226444980e313ea 0x9444b28c0b113a)) (q (w 0x1c5c14a83628237 0x1bc43e683b30e5a 0x1a845bd89490856 0x13542b4856f090e) (w 0x45c2ca859102fe 0x24fc2a68b030226 0x154293851b1282 0x202c0a5814500a6))))) (q (q (q (q (w 0x1ec42cd87eb0eba 0x1efc3e087c30f8e 0xd7417981c9081a 0x24e443289350a12) (w 0x24ca08ec38101b6 0x24c445e811d13ea 0x259408d89151136 0x4645ae411b84a2)) (q (w 0x1f0c48589090eba 0xed45b285270a36 0xd5445c80db11fa 0xa544fa88fe852b) (w 0x46c47c889711f6 0x23b208dc25112ca 0x1efc4fb8b970a36 0x225417c83b516ca))) (q (q (w 0x21944fa88e090cb 0x236c46f88dd116e 0x211208dc2510236 0x1ae432782518036) (w 0x211636c86dd0d6e 0x2c8c4da89bb1316 0x2d943df89f7172e 0x22a446583b5075a)) (q (w 0x2fe24c5c9551246 0x2fe2581c9851342 0x165426a849f0836 0x14c02a8b030a9a) (w 0x2c0e06d814b028a 0x27044e6898713a1 0x1c1c37b8b030a22 0x1f1c40587c10fd6)))) (q (q (q (w 0x1efc4fb8b971646 0xed45b287c30eba 0x1545fc49878392 0x302e0a5814500a6) (w 0x303617c89870d59 0x303e00d80191001 0x1b7435b86b90c9e 0x260c4694c118db2)) (q (w 0x2c8c57c8337119a 0x102c3df89f7172e 0x235c46a81d505fe 0x1bdc3828c13919e) (w 0x22ec1d68c110e0e 0x303617c83b5181a 0x305600d8019129d 0x1b7435b86b90c9e))) (q (q (w 0x110c22c4c178db2 0x109c02884af178e 0x52c2ca859112ba 0x1d7440581f709aa) (w 0x1f0c3e388130fd6 0xbfc20587bf0f82 0x257c288854d0782 0x1bdc382895912c2)) (q (w 0x7241d68c170e0e 0x303445f891701b6 0x644134c0d85f2 0x1adc35c864f0036) (w 0x48260cc6d90dba 0x185414d856f0f16 0x92c124816102be 0xd941b186e30dca))))))) (q (q (q (q (q (q (w 0x1ec45168af9066e 0xbfc58987bf13ee 0x1c1445688b51166 0xdec60c87070dee) (w 0x226444983b5075a 0xbe41588c0d113a 0x11a23c5c2f91316 0xb5430a824902c6)) (q (w 0xd8c19b83650dc6 0x26dc4df89bd0a9e 0x27dc3d88a2d1016 0x1f1c38386f70e0a) (w 0x7245b288450f7e 0x232c1da83ad06f6 0x2554491897d1332 0x149c58144698562))) (q (q (w 0x146c492498b8a12 0x1d74405898a981b 0x1f0c3e389f70fd6 0x7245b287bf0f82) (w 0xeb4608498b876a 0x2c0a4c5c98b1176 0x27dc3f5875d1016 0x1efc3e087c30f8e)) (q (w 0xed40e48b651607 0x2e5c28d88cc9823 0xbfc20587bf13ee 0x304446788d503aa) (w 0xed44c587070e0a 0x146c5e3498b8a12 0x102c3e3880b0b22 0x257c2a683c105fe)))) (q (q (q (w 0x1bdc382895912c2 0x7241d68c170e0e 0x14244c588bf122e 0x27aa234c50908d2) (w 0x9240af809b0052 0x5fc26a85950496 0x202c068833706ca 0x27dc3d8859b0fd6)) (q (w 0x1efc3e087c70656 0x73c17f8b130172 0x22d445988270a9a 0x1bdc382876f115a) (w 0xeb41bd8c190e0e 0x21444528893076a 0x227444c88a91142 0xbe43c5850908d2))) (q (q (w 0xd545fc8af888d3 0x294c139478b8796 0x1424602498b9646 0x1bdc4bb8c070a9a) (w 0x29044724a538e12 0x215c42983b5174a 0x46c130885f10d6 0x46e17c833312ca)) (q (w 0x2c8a3efc2f30fbd 0x1dd43e0485793ee 0xbcc1bc840506ca 0x1e4c03382bc90bf) (w 0x10140ae87c10326 0x21ae179837910be 0x25960ea82ff0815 0x29063ef890b1222))))) (q (q (q (q (w 0x74405284b30ae9 0x1d143fd866500aa 0x19c3b587670f9e 0x14c4149819302ce) (w 0xde442f836302ba 0x296252817905e6 0x2944848b25121d 0x44408a82470496)) (q (w 0xcdc37186e5021a 0x2c8c5cb8af91642 0x2bfc28247cf876a 0x302c06881911446) (w 0x26540ea85110886 0x27244e889b113b6 0x2e5c59187cf137e 0x27dc3d88a2d0eba))) (q (q (w 0x29043df87c30f8a 0x2fe61d78333076a 0xcdc19c898312ad 0x1a7427f4c05972e) (w 0x257260dc5e11817 0x27dc40981f7180a 0xf04602c40b0f7e 0x25844af82f303aa)) (q (w 0x24aa60ec8fd12b2 0xcdc4928c1f9306 0x27dc5d189fd15f2 0x1efc179837903aa) (w 0x290447c8927125e 0x1c1460e83b517f2 0xbe435687070dee 0x22bc10d886a93fb)))) (q (q (q (w 0x2fe636e8a5d0c52 0x2fc0b38a870241 0x217c0d1856f0ada 0x48645a8af90dca) (w 0x29b44568bf90dee 0x28b43a68b231162 0x10143df87c513ee 0xbcc1bc83b5075e)) (q (w 0x5e444b889d1132 0x1b924fec2f913fa 0x1ec451686e3014a 0x29b63ef87bf0f8a) (w 0x179400c801b0841 0x24225fcc5fd0c8a 0x4541258a6d0a36 0x2be459083370222))) (q (q (w 0x29b61da8b971646 0x307600c801b0fb5 0x1914247859f1481 0x1f7c3728569183a) (w 0x27dc3d487bf1092 0x1adc35c89e714da 0x29b61da86d90dba 0x1b9408881150149)) (q (w 0x2e5c57c8b210dc6 0x2961da89371646 0x1f3c610c51b1391 0x27dc3d88a2d172e) (w 0x1c1452087bf0f8a 0xed453687070dee 0x29b62fe86aa8f9f 0x2e5c6064c238e0a)))))) (q (q (q (q (q (w 0x1f7c606c7bf13ee 0xbe43e783af11f2 0x1c723e7c3b513fa 0x21ac05f819b0432) (w 0x279c314885f15f2 0xde40bc86d90dba 0x1efc51687b113ee 0x22b2435c3b50fbe)) (q (w 0x21ac38386f70242 0xebc3df89f7145a 0x226445088510fbe 0xbe41da87cf112e) (w 0x2f1c372412182f2 0x102c3df851b145a 0x6cc2cf895903aa 0x65c0c980ed02ee))) (q (q (w 0x279c60a848f0936 0x1b7435a86b70d72 0x1f3e1d782f30db2 0x25844af81d51809) (w 0x1c1c37b870512b2 0x2bba3e7c2f30f9e 0x1f3c1e0896116f6 0x255444e8917075e)) (q (w 0xbe44fe812111fa 0x64c07681768243 0x248403d83af032e 0x11ac044809108e6) (w 0x1c7208dc11b0242 0x26345fd41219186 0xbcc35486011352 0x27dc59187c30f02)))) (q (q (q (w 0x5de1da87df0f7e 0x4840bb8ba51325 0x1b8c0888115094a 0x27dc1308af91642) (w 0x1f7c3df8a2d0f62 0x15e44e34177876a 0x12bc347868713ba 0x17ac31485a30b3a)) (q (w 0x273428888e48d1f 0x1a3c30089bb11a6 0x1d3417982610d52 0x27dc5918b970f8a) (w 0x1b541da87df0f7e 0x232a0bbc17713ce 0x5de0bb8ba51326 0xa543df89f71559))) (q (q (w 0x5dc45c890716ca 0x2e1c4584177876a 0x1f7c3df89f71646 0x225c454889301c6) (w 0x46c00f82f902ee 0x2c944dd4177876a 0x91c0908987136a 0xcdc0868111022a)) (q (w 0x1ec41308af91642 0x27dc5918b97145a 0x1c143838a410f7e 0x261c4df4121876a) (w 0x48637b812111ae 0x241c60882951541 0x1c1c13081211172 0x92414989e48243))))) (q (q (q (q (w 0x58c19b83630a9e 0x27dc3d8880b02c2 0x73c3df87c710be 0x22cc07187df1542) (w 0x21444528893115a 0x48444b88a91142 0xed40bb87070e0a 0x98408d801f05f2)) (q (w 0x2e94550833481c7 0x22fc47e8955113a 0x38e17c826101c6 0x1f1436c80a513cd) (w 0x1efc51687b113ee 0x2492090c3b50fbe 0x2e5c09083af16b2 0xed43ef87bf13ee))) (q (q (w 0x246c38e412185f2 0x2c841d78111022a 0xde40bc80a515f2 0x28b43d889f70f8a) (w 0x2961da87df0f7e 0x2bfc2218c210a09 0xebc07f81911446 0x29449789c913b6)) (q (w 0x2c8c09087070dee 0x1f7c3df89f7172e 0xed400f82f90666 0x65c01b8330814b) (w 0x23e4090c3af01fe 0x48444c40a5814a 0x48448b40a5814a 0x29608d80e3014a)))) (q (q (q (w 0x1adc35c864f0021 0x3042071c6d90dba 0x129c4cd88c90b3e 0x30345b2411b8956) (w 0x11a407183ad1176 0xbe435685090236 0x232208dc3b5014a 0xa6a090c99b130e)) (q (w 0x92430a80090f1e 0xd8c371811100fe 0x28b457c878b066e 0x2d943df89f70f62) (w 0x266446589bf06f6 0x261da887b12fa 0x7c00489871825 0xac417c812108d2))) (q (q (w 0x1c1437b8707076a 0x2c2203fc0a50236 0x68c05f82490ade 0x2be419b83650dca) (w 0x1efc4fb87b1145a 0x22d445982ff1626 0x1c1c37b8705115a 0x11a41bd801f01c6)) (q (w 0x21444538893075a 0xed403f88991142 0x102a03fc0a505f2 0x14441e082ff1606) (w 0x1c144ac896112be 0xeb407187070dee 0x227448b81c908d2 0x1fc45f895312aa))))))))) (q (q (q (q (q (q (q (q (w 0x20c203fc0a505f2 0x12bc0ea85690b3e 0x2124343840b0dca 0x27dc3d4874d0f7e) (w 0x23c338411b8f56 0x145c28385e90b06 0x43440b880d048e 0x2be45cb8b23066e)) (q (w 0xbfc2f9811b0842 0x6400d801d0ffe 0x4345f7411b876a 0x1efc4fb8af9172e) (w 0xbfc4d181d50816 0x129c25489af0b3e 0x1ab2090c3b50956 0x192c09080e30236))) (q (q (w 0x279c314864f0c8e 0x1a6c35a86b70d72 0xbe436c86dd0d32 0x132c3b784228237) (w 0x220c49389c10a02 0x2c944ec41218e0e 0x6c2114161938e 0x140402784c90996)) (q (w 0x12c452641778a0a 0x17cc3438b07052b 0x195c0bb89811386 0x193c325816105fe) (w 0x5de25286290c82 0x271419ac6010bc5 0x1b6c34c869b0a02 0x15a4090856d02ee)))) (q (q (q (w 0x1d3437186e50ca6 0x1c143df87c5145a 0x5de59289cc8243 0x2c8c5cb84699382) (w 0xcdc1238af9021a 0xbfc0b045e9876a 0x4842f481d50816 0x43408a82470496)) (q (w 0x1c1c57c83371642 0xed45918b970e0a 0x110c3008b988243 0x1a043438653095e) (w 0x275c3c0874d0be6 0x18a432587c30f8a 0x75417f86db0816 0x27444ed89dd16f6))) (q (q (w 0x2c8c09089bf1392 0x1bdc38383b5172e 0x25944de41218e0a 0x10ac26a4161936e) (w 0x9cc0a0813f0be6 0x412481fb04e2 0x14bc29883670536 0x1074279400188ca)) (q (w 0x42ba850d0232 0x1f343c787fd0fae 0x1cb404087450e92 0x195c20581c103a2) (w 0x273c17f865d0cb6 0x625283b51102 0x59c05e81110289 0x6445118500817b))))) (q (q (q (q (w 0x7e400e80ed0996 0x2f41b386150536 0x2043a2878f0ed6 0xbfc49689c71116) (w 0x15b420582fd05de 0x754288856f0ae6 0x1b9425285690002 0xed40bc83330dc6)) (q (w 0x27444b289dc8003 0x1efc42481610002 0x1fac39587610e9e 0x1eb44fb87a90eea) (w 0x61da87a70f56 0x141409fc10d15f1 0x267c25584a91366 0xac40008b970242))) (q (q (w 0x1bdc38383b50762 0x3b419540018e0a 0x249c3b788310243 0x48440b41418762) (w 0xec428d89250ede 0x1dbc090801c88cb 0x1192279c3b1125a 0x1efc4fb83b5172e)) (q (w 0x75427982ff0816 0x1c1c1da80010282 0x1540a540018e0a 0x1f0c4fb875d0f16) (w 0x144417f840b0f7e 0x249c497892d03aa 0x3fc48d891f1246 0x7c03b819701a2)))) (q (q (q (w 0x1c1c37b87050002 0xed41d882f90236 0x11960718c188003 0xec43b78121104d) (w 0x1dc07f81968a5f 0xec400088990a5e 0xf0417f8c048003 0x25644b0895f03aa)) (q (w 0x14be38386f70e0a 0x14bc2f4c0e3182d 0xec40008953113a 0x617c80a500fe) (w 0x199203fc2290651 0xb5430a80811052 0x1aa2052c6e306ce 0x14be30082d58a36))) (q (q (w 0x44438e807d0f15 0x1a94454407d95f2 0x59c294829a8ccb 0x92c12486150a62) (w 0x1b943718111022a 0x2be419b836306ca 0x1efc4fb87b1145a 0x1c1435289bf02c2)) (q (w 0xec408d87070dee 0xac41da837702f2 0x2a7a08dc2f90cca 0x233c46a81618a2e) (w 0x233446981d505fe 0x2c8c5b28407080a 0x1e7c4fb87c1172e 0x26ea294c3b50f3a)))))) (q (q (q (q (q (w 0x2459186f71486 0x1efc557821d13ee 0x232c06c8b65064a 0x199408d85290d4a) (w 0xed41bb82f90562 0x242c0b089108013 0x242448781d505fe 0x2c8c3ef8407080a)) (q (w 0x1e7c4fb87c1172e 0x290a08dc3b50f3a 0x1f44dd89bf0dee 0x28b406c80dd1646) (w 0xc9455789f70f62 0x241c3ef82170f7e 0x1a9443d897d1332 0xed400486650236))) (q (q (w 0x17a2004c2f906ee 0x1a944aa407d92a6 0x145c35840098012 0x600480008237) (w 0x2645383a708c9 0xd424d80190211 0xd940ae81910326 0x1b7436c86b70d72)) (q (w 0x199444c40358752 0x227c384800913ea 0x285c37140098666 0x586125865d066e) (w 0x74c1c587970e81 0x165210ec1cb0386 0x1d1439084b30a96 0x1b8c2b9856d0cae)))) (q (q (q (w 0x1ea440588490dca 0x260c4b944658f5a 0x2c8c57c833712da 0x1eec2328529972e) (w 0x14444b3896310da 0x25ca2f4c35502c2 0x212430086e30cb6 0x1e2c4fb87a917fe)) (q (w 0x25ec028805300aa 0x1a3e06d8a530a9a 0x21b410e85e90716 0x301c288896712c6) (w 0x25dc382897502c2 0x8761aa87090dee 0x1b8c29886150005 0x21241b283630dca))) (q (q (w 0x14a43d387a90eea 0x1d14040876b0f1e 0x21b40e581c303a6 0xe1aa816112ce) (w 0x1b940cf85310179 0x1d84424876b06ca 0x1eb43d484650eea 0x21b429485110f4e)) (q (w 0xd540b0896712c6 0x25d410e80030d1e 0x258c4b3851112ee 0x1c2460386f70e0a) (w 0x6c420400386aa 0x193c320896901c6 0x2f636c86b90dba 0x2f420b82c5156d))))) (q (q (q (q (w 0x25aa05ec3ad0dba 0xac405e87090006 0x6c00c88208007 0x190432786b90387) (w 0xe9c5a386d901c6 0x87648c8a631242 0xc38486f715c9 0x306a001c21d017a)) (q (w 0x25cc28d84430c02 0x15bc329865b12da 0x212437286e30ad2 0x25dc10ec5290f52) (w 0x301c37b870512ea 0x208a1c5c3550e12 0x119600d80190022 0x25b210ec3550439))) (q (q (w 0x1b942b7852996b2 0x2fe22f4c7a91092 0x191434c86b90022 0xebc36e86d90c76) (w 0x25cc1238a9f0d22 0x25d42f48b23066e 0x25a41aa8333043a 0xe2c47f891912d6)) (q (w 0x17a634886ac843b 0x2dec36c868f875e 0xe2c199821d0e3b 0x87648c88ff12d6) (w 0x1c862b485270b39 0x1f3e3d488490dca 0x1f5e3438a350dc9 0xd543e78b970a51)))) (q (q (q (w 0x1c7410e896f0716 0xccc4b588ff1232 0x208210ec0030716 0x14a600d80190022) (w 0x2d64601471d8d72 0x1ea442486e50ade 0x307c60147fd8666 0x2e5c5918af9066e)) (q (w 0x27d41c583550ffa 0x191438e47fd8666 0x248436e86d90c76 0x15a42f587d68e3b) (w 0x16743548bd1095e 0x24ac28b8a5d0b46 0x1f3c5cb8b231806 0x27d447c835505ee))) (q (q (w 0x1a4453447cf8666 0x1f3c496871d0752 0x248c1c587fd124e 0x1a4619989f511f2) (w 0x2dec36c83a90bd1 0x27d449188f90d22 0xc199838b043a 0x1c2437b8976843b)) (q (w 0x23fc34789188d23 0x279c36c833312d6 0x17a447c468f8d22 0x1a3c4fa83a91246) (w 0xf2c34889e70db2 0xe1998003043a 0x1ffa10ec6a512d5 0x4460e45e98032))))))) (q (q (q (q (q (q (w 0x241448886450d1f 0x1f5e07188448f9f 0x232a3fec99b074e 0x1dd4192803501b2) (w 0xdf44cd83230f3e 0x26ea01ac7fd120e 0x2be419b89b51306 0xd43d38b971646)) (q (w 0x1a943fe8907042e 0x1a415e437d86aa 0x2e7419c482985ea 0xae4034806b0522) (w 0xc943d08795057a 0x29b44de484181b2 0x26ec49b884105ee 0x85c01a87a71646))) (q (q (w 0x25f44cc89071196 0xe9c1d486290d4a 0x279c36c86d506ea 0xd541c5821d06fa) (w 0x1c7c5ce80c0806b 0xae403583610522 0xf241e38723057a 0x26f43218ac68183)) (q (w 0x1e5441480c105ee 0x364192879d0f42 0x241c1d482171196 0x25f44cc896b0ffa) (w 0xdd431486a510f6 0x1a444f386d90daa 0xc19180350796 0xe000800906aa)))) (q (q (q (w 0x2602a81d30295 0xd62b685731499 0x1dac14d816706cd 0xa6e04087450f1e) (w 0x1f21bec6470db9 0x4460a438b874e 0xe2c3528c08874f 0xc4a589550e12)) (q (w 0x1aba000c0010666 0xe2e2f580038a36 0x1aaa01bc037032d 0x146c3c643c78c1a) (w 0xb5630682d48f1f 0x1e5639187cb0839 0x1aba3d0c65b0dc5 0x210628d87fd8c02))) (q (q (w 0x22c2422c6570f71 0x20f4413485f9082 0x2adc114832b0472 0x22bc3198897075a) (w 0x1a0428d86af0c12 0x17c43d0884b0e9a 0xbfc45a85c90cb6 0x1bdc42f889f1166)) (q (w 0x225a41ec7090e0a 0xdd41bc83290472 0x2e405f882706ca 0x1d5c3ea841c90d7) (w 0x22c4131886b023e 0x41a08fc3bb1136 0x804194832d075e 0x10761338017001e))))) (q (q (q (q (w 0xfcc0cc811f0b92 0x4341a2834705ce 0x1edc3a784f109de 0x15bc372884f109a) (w 0xeec41e88ab0a16 0x1bdc44f88ad116a 0x226c44e87090e0e 0x1f5635088ae823f)) (q (w 0x226408f86ab0c12 0x16942fb8abc823f 0x21ae42187a0907b 0x23961dd8883880a) (w 0x24de2a3854b0fc1 0x25963708a1109dd 0x1aaa4bdc6090d55 0x1a9408f49878c0e))) (q (q (w 0x186410085c2823f 0x1784174867104ca 0x264e22185a5164e 0x17842f282e90ce1) (w 0x1bdc4c98ab09353 0x24fa4f2c6010e0a 0x25144f289fd95ba 0x102c3df8a2d0f42)) (q (w 0x25044a481d50776 0xd7417f86f70e0e 0x294e11d8ab693cb 0xcaa534c4350b81) (w 0x249c467814101fe 0x102c5b2837503aa 0x1c143838a41080a 0x153426a4aa186ba)))) (q (q (q (w 0x2adc4854aad81b6 0x83c49389cb0436 0xdd4194892e95cb 0x1bdc550840d0776) (w 0x210c5504b0386ba 0x24ac32d83bb0dc6 0x2c2617f86f7125e 0x234a590c6090005)) (q (w 0x34406d832b075e 0xcaa593c9cd16ba 0x2d7406880db16c2 0x43459387a113a2) (w 0x1e041398247068e 0x1efc3e18a2d0eba 0xbfc37b87071542 0x2df2593cb0906ba))) (q (q (w 0x17ac37b8b270776 0x5c0078106968f 0xd14173826716c3 0x1f0c3ae8b5d021a) (w 0xebc0688b03165a 0xcb40ea851106ea 0x2d1c1078ae50652 0x2c2428d8b210d5e)) (q (w 0xd7417f87071082 0x15bc3e48aa09613 0x249c49789250776 0x1ea5a3c6f70e0e) (w 0x2e66076819308da 0x1b1c5a184470b81 0x41c5cec0c70d3e 0x24404281b11732)))))) (q (q (q (q (q (w 0xd1c173804d07e6 0x3445ae810d068a 0xcac116823b047e 0x17dc35785a50652) (w 0x282a5ccc6f70e12 0x170422385e10ca6 0x2e962d283750d9e 0x8fc4d18b9d1061)) (q (w 0xca41958b99045a 0x1c1c2fb86af0b4a 0x36c5a084d49733 0x17042138ba511ae) (w 0x1d745cc86cf075e 0x2a843e087c30fd6 0x1abc28485a506ba 0x2d1c37b87070bee))) (q (q (w 0x108c11f8b2e9683 0x2244131869f0196 0xeec1a2834316f6 0x16942fb8b410766) (w 0x90a597cb470dee 0x30c196832b075a 0x292c1a3800d002e 0x2d062f98273048e)) (q (w 0x179a5cec87f1386 0x9cc12383471766 0x1b8c4e586530be6 0x2d044eb4ba595ba) (w 0x1e045ce8ba51122 0x1efc3e187f1145a 0x1abc284835d1542 0x2d1c37b87070c02)))) (q (q (q (w 0xdd41954b4185fe 0x1f145ae840d01a2 0x9cc3c2872b0ec2 0x91c0ea85f30e57) (w 0xd0c4e889d7021a 0x2d041d983bb068a 0xd7437b8707165e 0x1e1617f8b09168e)) (q (w 0x2cbe2d285f70b85 0x2d064e1821b1211 0x2b744eb821b1225 0x4341a283b31682) (w 0x1f0c516875d16ba 0x2b940ea8b030f7e 0x1b3c0688b2f15cb 0x83c1948ab7065a))) (q (q (w 0xd7437b87070f0a 0x1e1617f8b09168e 0x27344e28add13b5 0x2c9c3df85f1145a) (w 0xbfc37b87071542 0x7542f8872a9543 0x27444ed810d048e 0xecc1dd83450686)) (q (w 0xd7437b87071542 0x99a395c2ff168e 0xd141a38aa185ce 0x10d408380c31607) (w 0x18242e185c70b52 0x1b3c1d780d115ca 0x83c1948ab7065a 0x2c245a387850e56))))) (q (q (q (q (w 0xbfc37b870713ca 0x2302395c11f06ba 0x17041d78427155a 0x17841a2868b0db6) (w 0x13c421e810d1686 0x21343f5874f09de 0x14443848969108e 0x16943488c070ade)) (q (w 0x32c34f468b8bee 0x170411f86c71046 0x178413184470b8a 0xecc32983450686) (w 0x1abc3458add0dc2 0x25b42b785a50bee 0x111e3488c070e12 0x2fd2345c0ed1045))) (q (q (w 0x111e3848841088e 0x8fc41181311605 0x160c27f46c7845a 0x2c845fa41338266) (w 0x10724f2c7090f0b 0x4341a2834705ce 0x1b84426874f09e2 0x196c4f2896d0ade)) (q (w 0x298c288844712e6 0x1cac4998c070d22 0x10763848001023e 0xb9c223c20104cd) (w 0x1a844ad472b868e 0x1032556cb2113cb 0x253c3e380ed04c2 0x8b411d823f0ec2)))) (q (q (q (w 0x754194832b1732 0x1c244a5870712b2 0x15343f584d495cb 0x22fc3e0842701b6) (w 0x1b3c1d7840d0b82 0x16942fb8ae506ea 0x1444384894b03aa 0x1d62572c70712b2)) (q (w 0x2d742788b098fe2 0x27bc1394b278a22 0xecc12389ef8816 0x2c9c0868345068e) (w 0xca4195820f01a2 0x16425a0c1d506ba 0x1f1c2a68b439016 0xdd41d7840d117e))) (q (q (w 0x2b944ae85f11682 0x255c5e386a112b6 0xd740ea8511155a 0x252c48b895905fe) (w 0x408f841d1262 0x107637b87070e12 0x2d9452084f311a9 0x1a844ea44f386ba)) (q (w 0x2ada572cb21155b 0x29042798b418472 0x271c56e884f13d2 0x273c1ae83bb15ca) (w 0x257c4ba892d13ba 0x1c1c37b8705083a 0x1076000811f0e12 0x6c00880191049)))))))) (q (q (q (q (q (q (q (w 0x14bc4a244f39276 0x193c47d837911ca 0x1adc35c89e709e6 0x2b9617f86dd0db2) (w 0x23ec45e811d15ed 0x2b9408ec3ad075e 0x2cfc4a04ae586ba 0x1efc5168add0dca)) (q (w 0x193c5bf88fb0fbe 0x1ae44f384f30776 0x47436e86d90d6e 0xd7448a8ae5127e) (w 0x7540a088ce823b 0xd742058b651482 0x38c32781c28283 0x1b6435c86b70dba))) (q (q (w 0x72446740e39242 0x149c0a041c383aa 0x279c1dd82ff0cee 0x30c09b41418db2) (w 0xd0c1a381b51483 0x1e04139824715cb 0x17ac01c81410f86 0x1ab4355832b041e)) (q (w 0x5061ae82ff0652 0x2b743728721124d 0x23e43ef87bf145a 0xeec0a0892501c6) (w 0x38e1ae86d913ce 0xba40a0c6190cdd 0x235c36a86ef0bb2 0xeec0e4834316f6)))) (q (q (q (w 0x1c86202840d0766 0xd1c068810d028d 0x9d41078247065a 0x1a84468414784ee) (w 0x99c5b0832c84eb 0xd1413982e7041e 0x514596810d048e 0x1804304827501b6)) (q (w 0x17ac284835d0386 0x1f0c3ae87810a4e 0xebc35686ab0e42 0xdd41ae82ff0cee) (w 0x14a2071cb5901c6 0xeec56e45299242 0x2bde4bd8ac68e43 0x14a259fc6310d0d))) (q (q (w 0x2bda5a3c6490c7a 0x38e08f811d01c6 0x1aac08ec60913c9 0x27d2071c0e3023f) (w 0x245449989e5817a 0xd1c598819293eb 0x126c00b8201020e 0x16fc01c86510486)) (q (w 0xca419586b70d72 0x2cc635586dd0db2 0xe945b0cba70d55 0x27d433b80bd1662) (w 0x182456340bd81c6 0x405e8af681c7 0x182455640bd883a 0x25d24fac6ab0c1a))))) (q (q (q (q (w 0x2f44fa4b998c1a 0xf14391441d883a 0x85c57649f58786 0x1efc51686e6973b) (w 0x2e9e4208972974b 0x2ece21e86530bc1 0x2f2a099c1330a05 0x446074bcb842e)) (q (w 0x2fbe30089d897a3 0xc1a232c96908c9 0xf7620b841507ba 0x1bc14987190e75) (w 0x10725fcc2bd0572 0x21044dd441d8d4a 0x1c843d08bfb936a 0xbfc20587bf145a))) (q (q (w 0x26f41ae81d50776 0x1c144b589b7137e 0x2ffe38487070dee 0x1f5e4cd83ad0fad) (w 0xa4c5e6cbcd0851 0x15ac2a782b90b6a 0x26d44db86330436 0x182428d85271372)) (q (w 0x1e04405814700a6 0x1f1c3c988110eba 0x72420687c10f86 0xbdc4b588cb06ba) (w 0x2cc41ba83a5075e 0x17ac4cc897d0cee 0x241c35685090d56 0x25544548bff0fae)))) (q (q (q (w 0x1f5e1d786d8828f 0x1aac0a3860d1379 0x51e454895517fe 0x1c84598c8411369) (w 0x10344dd87bf145a 0xddc17f81d511ca 0x25ac4db89bf137a 0x1c2438386f70e0a)) (q (w 0xeec5b24bff86b6 0x94600882509807 0x51c4918bff15ed 0x10744aa88a9127a) (w 0x18f436d40018002 0x28d434041478d6e 0x23c042831e883b 0x1d603a82ae946b))) (q (q (w 0x28de2f8865b146d 0x2ffe21785f90b81 0x1a021e7c3cf0dc9 0x1b9a315c6570c56) (w 0x1b9a602c6850b1a 0x1b82604c5930cf6 0x103c5ba4c0d8cb6 0x103e1a183471496)) (q (w 0xf1a5bac3b30689 0xeec3d04c0f8e26 0x6c00c87f49823 0x1a944754c138022) (w 0x305e07687f4982b 0xca419582010072 0x15341a388b7075e 0x202c2788591021a)))))) (q (q (q (q (q (w 0x1c842b7884d0e9e 0x306e59084be9833 0x1dbc3fa4c1d91da 0x236445b803901da) (w 0xdec60fc3290656 0x3072610c37506f2 0x23dc0ea85111832 0x1c1c37b88e111de)) (q (w 0x299260cc8df0e12 0x225460c86ab0d42 0x299660a88db11d6 0x1daa60cc705078d) (w 0x14c40b382550ef2 0x44408a82d703fa 0xd9460886e50dc6 0x28b457c833706c6))) (q (q (w 0x101c3df89f70f62 0x15bc5934779876a 0x8e460b4c258232 0xcc260bc3290656) (w 0x30a607f8c278472 0xde446c876f182d 0x305e45b83af0ef2 0xb5c30a809b0069)) (q (w 0x1b8c0bf854f0b2a 0x202c19b83630dca 0x27dc3d88a2d0b36 0x2d943df87c10f8e) (w 0xed41bd80db0a9a 0x2d7204dc1d50a22 0xca2615caf90f4a 0x194c2f14c2d8476)))) (q (q (q (w 0x236c04d8c16985f 0x23d417c81d50d4a 0x1c1447088ef11ee 0x239c38487070dee) (w 0x305e44a88e310b2 0x23ac618c6a511b5 0x23844f28c309867 0x23ac53288dd182e)) (q (w 0x23a460949e591be 0x145c0d985849827 0x126c2d1859f0326 0x1adc35c8c1316fe) (w 0x22dc1d786dd0db2 0x6ce0ea81c911de 0x23d446c83790ef1 0x1ae460986450c9e))) (q (q (w 0xebc36e86d90d6e 0x181c4784585916e 0x23bc04d88f50d42 0x1b942b4859d0d62) (w 0x21945b287bf145a 0x1b7c61881b30b0a 0x2254471885911ce 0x23741da82f9182e)) (q (w 0x22dc43286ac8137 0x2dec36c8c33075e 0x237460b89e50136 0x446f88eb14ca) (w 0x26e32e86e28003 0x12c442241b3879a 0xf3a17cc6870d02 0x12cc39f43cd8ae6))))) (q (q (q (q (w 0x1b821e7c0550602 0x14ca2c2c4a50946 0xf3a299c5470ada 0x68c0a243cf83a6) (w 0x192c36d41a38382 0x16762fc89928383 0x2922cfc0ed0039 0xac13b45a39646)) (q (w 0x128c2c9402b80a6 0x109434f473f893e 0x192c4ea48458846 0xeb41d788b890cb) (w 0x120c24084d49327 0x127c252868493cb 0xe941d788c094cb 0x10c020814896ff))) (q (q (w 0x30c62a38590982f 0x272a619c3bb0fbd 0x209a61ac90b0476 0x6a61bc0ed01fe) (w 0x101a59bc229166e 0x30ee1bd8c39839e 0x1a1c17c84b30e81 0x1540e8814a85f3)) (q (w 0x3b407f894e987b 0xf4c1e88740987f 0xbdc17f88fe87a3 0x193c320852887a7) (w 0x1adc35c85289883 0x2444321890c9887 0x21963238864988b 0x191400d80110bd1)))) (q (q (q (w 0x722f4c9d5134e 0x26bc00d80110032 0x31263218649188f 0x311e323864f188d) (w 0x71e02a81c70295 0x312e232864512e9 0x1b522f4cc490bd1 0x266c1284c4d8c86)) (q (w 0xbfc1bb840484a3 0x7542034c4f8776 0x314e3298bec98a3 0x9da1e4c3c90671) (w 0x1092110c0530442 0x2fdc19c4c558b52 0x59c1b24bf7866e 0x2ce60298b3898af))) (q (q (w 0x293262cc2fb11b1 0x22164d28989110a 0x52c26a80530855 0xae015842a9313) (w 0x8b43ed80ed1171 0xcac194823f0476 0x3b407f883098b7 0x7442064c5d919e)) (q (w 0x265452641d185fa 0x19843714c5f911e 0x318611d8b928cc3 0x318e2d682630bc5) (w 0x319617783c30809 0x1ee41e8809b1499 0x199c35e86ec8137 0xf2608a83c887a3))))))) (q (q (q (q (w 0x1af607f80ed103d 0x319e46980ed1019 0x1e82634c1630a65 0x31b65918c6b942e) (w 0x8a42cf4c6f8796 0x167e194832b0472 0x1aaa638c6011255 0x285c5cb4c738e06)) (q (w 0x31de1e58c7595ba 0x57e0af81bd02f9 0x6f61aa835d1265 0xcba50fc2ff143d) (w 0x2d3263cc3ab01da 0x3fc4124c7b8e02 0x3fc6334c7d917a 0x4843ed4c7f91a6))) (q (q (w 0x8fc1168c819172 0x1c545a64c838476 0x321e3a787ac990b 0x17942f082e904c9) (w 0x91c10782709913 0x4340688347065a 0x31da645c1490296 0x2ecc3704c8d86aa)) (q (w 0x2ece3f88a2d09de 0x1af2647c56f0dc1 0xeac19583290452 0x324e3ae88069923) (w 0x171464ac69d09c9 0x215c3be4c978862 0x27aa64cc21b15a2 0x52a089c1170226)))) (q (q (w 0x4d206bc05301ae 0x1cac1a24c9b8352 0x2816502843e8e57 0x202c0a28bb90b21) (w 0x9345024c9d8ec2 0x2d42502c5cd0b96 0x1cf43a04b51848e 0x5f40bf819d00e2)) (w 0x33b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257819062239384),(1,1900759),(4,693275741697817789794676277265),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1080952980809744496),(21,53839737680053527868115015603807658009),(22,130868728892618215167950853),(26,21103644608692609047026881621257224198),(27,66497856797758229383905413),(31,89070240825351),(43,1188972292932182020),(50,756688309946753156),(58,4787228084364564846807963481251985),(62,9445723861023888613434),(63,103366241132707),(64,14942214005766452543494),(77,4259615215139240455505469295260927289580453894),(82,4259869748675968034267925013380245883357102086),(94,36558070215485636061212560521322463273),(96,169913411249675898099183016884709921489966390791566034349896892422),(107,693273020434064477219677478917),(113,15638102196),(114,1703885825068828578298268649308164),(137,14456936645532034035208933836733857796),(141,140753059455191),(142,128105587580986),(143,140749971300410),(144,103366241001619),(145,10256777044239291965458),(146,7859155235952030548115),(148,8191327264458147045523),(153,628941247846624910751009652919),(154,819742003801809042),(155,963857191877664914),(159,11437661439066603192375),(160,1080995318115123374),(163,129207985995964),(175,703177749821822150881258446868),(176,38387564016179101569507369),(184,66195699233428502100361348),(187,8265109710211296051296),(206,212522434585259103273066868442397856799337966311882756),(209,693275137234948523123475161108),(217,1720444884227678255),(222,864791187838803993),(224,1126025815689494701),(225,1008892082800304153),(227,693273020434064475570141560849),(232,96716463916146682937679889),(244,1013416029299327112),(246,5192853998051396058752934149816464),(248,1008911880453062808),(251,13208440776058034642985),(255,1927563732809187363),(270,116561117970485),(272,732891939054749633958316810245),(296,1053962173800874068),(297,10846928735012546469922),(298,10847144907794660253730),(304,837764099160416317),(306,819750800968704162),(307,1035923583082487970),(314,125354795245596),(330,153825244086824920865670534109678828388358),(333,234972378682401629920674220171352545369729375154601990),(343,584378427639960483573290868876),(362,17181843671),(364,124825649438156246720266278),(380,33615953909756450349072306871418365109981552033798),(387,7600927850414807957638),(389,72845381487569829492818054),(410,130857387704486),(416,12752183431),(446,1153054010523484333),(453,1761385),(467,8634058124478226317370),(483,2097393),(484,11437247068867953680409),(486,1720444883153936415),(487,129661463554701342867070988),(488,1153061708514549982),(489,864785694038827049),(494,633887566915114843949606633606),(519,636365864845302314659635986566),(524,89070240825411),(526,14130714927699797540912),(527,887298196832829572),(528,109412279795844),(529,950348591616016516),(530,1022406185653944452),(532,1459212463857246212),(533,1459221259950268420),(541,1026937276964839556),(543,21878194247),(544,113810326306948),(546,126458200121478),(547,1035923583082487973),(562,1053962173263904832),(564,8264889025030240600150),(566,923326993851793540),(571,1148520721598988442),(572,1058434982672908420),(574,128657491853447),(581,70126110225840184721735812),(584,9445818463005684834492),(602,1513262256791060496),(603,1513271052884082704),(607,125355600551976),(608,1080987069898653840),(614,137454121869459),(615,981902380739747986),(633,1053962173263822902),(660,1053962173263806516),(663,17181761751),(665,15237582615369187237914),(679,106389641527145573267013661),(693,106389051204313617468227613),(696,13208364209916567019561),(698,12913153249393756520478),(704,1008928926708973726),(705,1144037465621479582),(706,25636626511),(717,3416349),(718,76775645023141755612479656),(719,8855283931627943862384),(721,2341888177456319063237720373449563555328912622882142683142),(728,1053968771944571042),(756,1067481769177907300),(765,8707903660214080315556),(767,8892371075659052949640),(775,17181843625),(779,1860047126492176426),(783,633902377990552192321987133609),(789,111225861386506195044180016),(796,1085496718383685828),(816,1720444883825049647),(818,116558433525784),(823,1080995317913796782),(824,1144046262788374702),(825,1144046262788341934),(826,1144045712696983726),(837,58035117792526344540684352),(839,8634058124478226202668),(840,17248010304),(842,9445818464106203160752),(857,16175005865),(862,7822234727856383107156),(867,4665521250364724079942643089711168),(907,14351864145614343290884),(908,14352044320389790793794),(909,14499438098204019703812),(910,9445818454208383713332),(911,14647012050793696116740),(912,14093884482798926438459),(913,14610172612439680614406),(914,15089733908562725355524),(915,1058450378654703786),(916,240188780772721991278248828953),(917,1035928530884796566),(918,14351918195407746891782),(919,3547417),(920,1860038329056813078),(923,3252489),(924,3350793),(926,3219725),(927,1585320401054588960),(928,14462598659850004201478),(929,1878061525001658410),(930,14794640053176776130566),(931,1914090322020622378),(932,15089787958356128956422),(933,3481959),(934,3481969),(935,3514711),(936,106115422920868),(937,10367507069172064059424),(938,3252503),(942,3449113),(944,3514649),(945,1013430876733325508),(946,3186971),(947,3219739),(950,3350811),(951,12148121763),(953,3547421),(954,3416379),(955,3252519),(956,172882219059782396251894012411631622127641),(960,3449129),(961,139653614125141),(962,118210385584192),(963,3547433),(964,3186987),(965,51510160895823749418672850371321397252),(966,17181745368),(967,17181745367),(968,9224227824150619988131),(969,3416365),(970,30830486412029406969200646),(971,3219773),(972,11252865191024542220294),(975,3416373),(976,1720444884228038718),(977,3547445),(978,2547993),(980,3449143),(983,3547447),(984,3383611),(985,3219781),(987,3547451),(988,14499618272979467206722),(990,122060489269402),(996,176480139853886),(997,3252551),(999,8744810653109443231788),(1000,3252549),(1001,3318111),(1002,125354526810136),(1003,1153058958325751965),(1004,1076457628526428294),(1005,774708206148550700),(1006,14610298737421724516418),(1007,96716463925155532466659369),(1008,15053020595190753755202),(1013,3416405),(1014,3449173),(1016,3383639),(1017,9408924972660920434886),(1018,756693807639068712),(1020,1144003375592931454),(1022,1892568),(1023,1026909785281298532),(1024,729668911339962396),(1029,3514721),(1030,1035916984536039526),(1032,3416421),(1033,3383655),(1034,3449191),(1035,963859390498111574),(1039,954852191243370580),(1040,810737003167514676),(1041,864780198695960640),(1042,819744202422255670),(1043,729666712316706840),(1044,742796666782169733297973993489),(1048,1008895386771816544),(1049,619032286222306828269533659270),(1052,38385793097221178323738662),(1053,1085497267938148516),(1054,127008962355364),(1055,4868352776762445137904354366390404),(1056,1892567),(1057,3137857),(1058,1125988977083465860),(1067,15237474509734327803945),(1071,118207701368856),(1074,130303738642532),(1077,1445725306958438462),(1080,65894279507321682803384404),(1081,995415926790119594),(1082,4178654280033821652010187598463110),(1084,137454725931218),(1086,8191345281055680061594),(1089,314470925933212750347397169200),(1090,564532698138107373520033136656),(1105,539804124335263322627856769171),(1122,539804124335263322627856769187),(1138,314470925933212749247818432560),(1153,1130524467246309524),(1166,3407558715987607596069618431606788),(1179,123314344747336099095494722),(1191,837758600931737658),(1202,4685968442364189663302),(1213,2097381),(1215,71637451769616633211142276),(1217,127008021733399),(1219,17181843685),(1220,31060522895136717140375208684317771179810883837972),(1221,2109625633168282999514521567281188),(1223,119311239397460),(1225,103915995889692),(1227,8855234388183685071007),(1236,76775645036654204836135110),(1263,810731500172943415),(1264,1031445275444158674),(1265,9224358428539813707933),(1266,12544182333624384331796),(1267,2056318),(1268,3547457),(1269,1582191371073917402547305542893572),(1270,25942680003081725013854013281011702741382419578886),(1271,2109531549725297279084583350206496),(1272,1053968771944571045),(1273,1026915284316102803),(1274,119688341966159519812812806),(1275,3383607),(1276,2629943),(1277,19647332235249631732564006),(1278,115460311799385591552393270),(1279,17181614233),(1280,2924865),(1281,12617949205),(1282,59485184133954048180597458016432947206),(1283,23575750763100529028571140),(1284,999917878962200774),(1285,38387453349228757064810544),(1286,137454121869525),(1287,3449175),(1288,3137879),(1289,1724930340235698198),(1290,628946084066479752377378726057),(1291,3137847),(1292,1126029663510429853),(1293,1071984270167023782),(1294,117110606307475),(1295,792315779695394465558586171417),(1296,106390158035981836896362528),(1297,100065961246871),(1298,1071983720276500646),(1299,15168323771),(1300,3137895),(1301,96716463925149484145967129),(1302,3383679),(1303,96717644530288698295975965),(1304,106389051217824416216391709),(1305,1062975421308805284),(1306,1080969475564830879),(1307,38387564223370525569056809),(1308,972895731307823254),(1309,15571001497),(1310,2892097),(1311,11843246596168608317472),(1312,963857191877664917),(1313,17181761765),(1314,140754603049148),(1315,1153058957856047261),(1316,140753663467736),(1317,7896030713549163741318),(1318,2150158270771006118235229424582662),(1319,17181630677),(1320,1004422574141300882),(1321,15369412781),(1322,3137889),(1323,8707908163813708112077),(1324,31132238197548901095252000),(1325,14130498728526183006240),(1326,140752992379096),(1327,17181769881),(1328,959366236701114504),(1329,141299324289076),(1330,1657386792259280944),(1331,567045152502920110435027959940),(1332,1062977070778040453),(1333,954858789118541908),(1334,17181843687),(1335,15571099864),(1336,1900769),(1337,16174981289),(1338,2629917),(1339,11843079942089057009684),(1340,1876184),(1341,1153058958929789101),(1342,103366240968851),(1343,87971199107208),(1344,12953493652),(1345,1900633),(1346,2629933),(1347,2318615),(1348,1876121),(1349,1900697),(1350,1153058959735095469),(1351,1769641),(1352,1384601),(1353,103366241099939),(1354,15570837657),(1355,127557846032520),(1356,7600882805620897611910),(1357,927846538478362758),(1358,7600927858112328761478),(1359,16175128792),(1360,1035932928931324066),(1361,1044961022799683748),(1362,1900737),(1363,1900757),(1364,1745065),(1365,1040450275608510614),(1366,131956697071701),(1367,15302557749),(1368,125356540076086),(1369,1153061708514517182),(1370,140754603049180),(1371,12148121764),(1372,140754267250885),(1373,140200014766230),(1374,1044961022799356068),(1375,1044961022799421613),(1376,99517413482644),(1377,1062977070912282820),(1378,1769665),(1379,15302557876),(1380,17114661080),(1381,1044931881915932808),(1382,837764093053476917),(1383,1153058957856088221),(1384,732891636823294734149783724068),(1385,9371810749845965545497),(1386,1843369),(1387,17181843672),(1388,140200283398294),(1389,1153058958325801117),(1390,1720444883154165822),(1391,972895731307487380),(1392,972895731307487385),(1393,9224218816400669827226),(1394,963870936712544405),(1395,1148555359034204350),(1396,9408767324131020636294),(1397,125906229469332),(1398,160950341060667708600922406932),(1399,140204511559868),(1400,9224218816401341014189),(1401,1062977070778040533),(1402,9224218816401340883101),(1403,17181606068),(1404,11437553315291949621270),(1405,160948829792690201276721635348),(1406,1076487866035806344),(1407,139653010940059),(1408,11806208975238510813193),(1409,1035928530884771990),(1410,76776013998561125484429499),(1411,111225344855152483302383633),(1412,2810137),(1413,115457101755155197662519358),(1414,77380661380308928101400766),(1415,7969952822025031721093),(1416,131407411953874),(1417,96718751334932021089067056),(1418,127008962683044),(1419,1153058958325850293),(1420,120410819035284),(1421,995382389537726610),(1422,121506639339669),(1423,1153037516909543595),(1424,1876183),(1425,11437445230550160171049),(1426,127008022773910),(1427,1967626490578870498490043366293524),(1428,1058448728380440716),(1429,2629913),(1430,30409457501471250942622144668666896404),(1431,129757876101284),(1432,127007820791892),(1433,1130524467179200717),(1434,11437247068867953811497),(1435,39216972499306396486468485209566503069),(1436,732891937394506636878170759173),(1437,104465886945443),(1438,1153042464644759725),(1439,111225344837136434384707632),(1440,12148121733),(1441,15827743316089871466528),(1442,1130533264211386532),(1443,1067479020399394868),(1444,17181712537),(1445,129757741858980),(1446,17181745377),(1447,1876193),(1448,12281438247),(1449,17181745321),(1450,1843353),(1451,2097305),(1452,2097367),(1453,140754535039062),(1454,693275741587177865995402526740),(1455,139650057355349),(1456,140750373953600),(1457,2433305),(1458,96716463925155532466528281),(1459,118209782268051),(1460,2109531549725297279084583215955976),(1461,141304290852960),(1462,1974441),(1463,11843246595068828188704),(1464,125906699329705),(1465,97020134199069293020479496),(1466,12282150975),(1467,129757741859012),(1468,16846201037),(1469,16845357141),(1470,139653278580821),(1471,103915996053532),(1472,1843416),(1473,2097377),(1474,140754535039072),(1475,17181761752),(1476,11843273600171770306601),(1477,117110606307481),(1478,17181614185),(1479,120960574963908),(1480,17181712597),(1481,106115020202148),(1482,15101239489),(1483,11437373172956122243097),(1484,128105990455360),(1485,17181712599),(1486,1318505193968989868863704763990036),(1487,1974497),(1488,11843201542577732378649),(1489,215421214094099937019488895001),(1490,1445725306757038142),(1491,118210385723456),(1492,972894631594533012),(1493,842272647731773588),(1494,11474167581912007639072),(1495,628941247772833425907936116886),(1496,114362364010649),(1497,1022608598670675400953705463895),(1498,8707908163813707686021),(1499,131403183644834),(1500,972895731105652759),(1501,837765198806908986),(1502,1071984270167023814),(1503,9408767324130752200838),(1504,1026913077574344741),(1505,7600927858112060326022),(1506,127558852665510),(1507,9371954913421210411066),(1508,995415926924345531),(1509,1026915276597567525),(1510,262470492258846274375257702404),(1511,1040453574210543766),(1512,8634058124478226071580),(1513,1144019321196298385),(1514,8707908163811694452905),(1515,9445881513952169935035),(1516,9224430487233430511789),(1517,1058450378654703789),(1518,1058450378587480221),(1519,8154384221869138354346),(1520,1153061707172241598),(1521,118210252169375),(1522,972895731106496607),(1523,62266210641276949939601542),(1524,11437373169657520111641),(1525,12617996333166656675865),(1526,1071984270166999255),(1527,131957032616038),(1528,13208440776058102145062),(1529,12617996332616766644249),(1530,125357211164736),(1531,51509167028041400507472871286997385220),(1532,224496517633718386492145986908729745885438107503951876),(1533,116555078352980),(1534,479174069520556074732245631325751803641876),(1535,1062976521022226637),(1536,12987512183940916641824),(1537,96718751334931471333040153),(1538,63478101039934802937515626723245686817),(1539,17247764544),(1540,63477776521381144031128456706700746784),(1541,1022439175701061830),(1542,1720444884228038750),(1543,1974465),(1544,14093884491596093202491),(1545,1053962173263708200),(1546,116559507267624),(1547,10330573028833030774791),(1548,241),(1549,118208774971432),(1550,92364748791848),(1551,6936791015609275318300),(1552,6678477995158477955112),(1553,1974503),(1554,2576106206328656323490112312909844),(1555,846776247359012997),(1556,846776247359086725),(1557,21103462037286547594430476937372811284),(1558,125906699329709),(1559,1044962122310926447),(1560,106389051217826065685323808),(1561,96718751334931471333171241),(1562,8264956587270854148140),(1563,6678451024144356253720),(1564,96717644530288698296041501),(1565,96717644530288698228932637),(1566,693273020766173429488393814033),(1567,6863004036023486423098),(1568,1067472970535247924),(1569,138002400968756),(1570,1067447677203808300),(1571,1067481769178407024),(1572,1067481769916973168),(1573,8744810653110785409088),(1574,1153058959735431388),(1575,792320012706673067485225721897),(1576,96717644530288698296041497),(1577,1044962122311327855),(1578,1031449119036588164),(1579,6369374840931900075437191673905170),(1580,6346436628220253446184),(1581,1031427680907919388),(1582,8264956585624875040796),(1583,5152044032257279188555372718964752),(1584,125907034874029),(1585,1071984270166646947),(1586,96718751334932021089001513),(1587,69519913078860922512785436),(1588,124826276785104381853261853),(1589,1400689310684733502),(1590,38387564200829984893755433),(1591,38387564200828335626313769),(1592,128105185067060),(1593,17114661057),(1594,38386973832962032150175769),(1595,38386973832960382882734105),(1596,815246651317002387),(1597,17114636513),(1598,55012803243485373355442204),(1599,8486317514509389709340),(1600,56826192017950459277180956),(1601,8449455562005795930140),(1602,15369773249),(1603,2810167),(1604,70126220951332925597876386),(1605,402940849126372731157098446741605405892616),(1606,38386973832960382815510553),(1607,1720444884026662999),(1608,954862638415978580),(1609,2892057),(1610,1022435876964696212),(1611,8560320693277451124884),(1612,255046175757382102974789427241),(1613,819743653069250706),(1614,583960435153454624953173952919534204821524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102c2e6874b0f89 0xd1c1d98247193f 0xf0464f4ca1868a 0xe541944c9f849e) (w 0xf0419c4ca3845e 0xc2e18a830a994b 0x2fca18ac2070559 0xdba643cb97190e)) (q (w 0xb8418a4ca782da 0xb9c17486ee862b 0x32a628a8a0885d3 0x42a655c74d0f89) (w 0x42e0ac815703be 0x2fae4ab8bc717d5 0x3132656c55f074d 0x10c42724caf93ce))) (q (q (w 0x2dce5b9840c9963 0x254c31e8649074d 0x169c65684e69967 0x2ddc58c89530d3a) (w 0x139e2188b191966 0x1ab258cc6f70d59 0x32d61958b778da2 0x1a8c48b852109c6)) (q (w 0x253a65bc4e712b6 0x2dda65cc233044a 0x148435644d789ae 0x32f620e8c8e9977) (w 0x189c2f986330ca6 0x1b3c4b0895912be 0x32ec37b87070e0a 0xeb447e89570406)))) (q (q (q (w 0x237c4ad86a3122e 0x33061a28930997f 0xe9a661c52109d1 0xf44a78cbf085a) (w 0x237c17984d71986 0xcac1d688fd1972 0x1a6c34e8953065a 0x252c26184c7098a)) (q (w 0x1a8c48b8cb71502 0x522273c4e712b6 0x256a5b1c27716c6 0x139c4aa86a1169e) (w 0x2a865508344996f 0x255265cc6f70ddd 0x330e2738cbf823a 0x2662c6f70d55))) (q (q (w 0x1b441d78cc783e2 0x332613486ab0656 0x17c417f865b193d 0x2c8c4fc840a993f) (w 0x2a0465b8cc89997 0x139c4aa86a5122e 0x1c143554cb79986 0x124434c85c09993)) (q (w 0x32da248c6430dae 0x237a65bccc31516 0x245c4ad8cb715d6 0x139c4aa86a50d42) (w 0xecc1e08cc089cf 0x13543f48a2d0dc6 0x137c06189550a9a 0x1abc4a7865b0a12))))) (q (q (q (q (w 0x16a44ae84270076 0x22fc2e18b2f0b8e 0x139c06883af0d9e 0x1bdc4b087091296) (w 0x1c144af870712b2 0x330611a8329196f 0x137e2e384df0d5d 0x22741ac81d515d9)) (q (w 0x2b344a782fb01d6 0xe4118822711fa 0x2e3a661c0d1041e 0x32cc2628b8f8862) (w 0x257c66184df0d9a 0x1c1c382894b12b2 0x245c35289550e12 0x51226fc4e71982))) (q (q (w 0x137c3554cc18396 0x330e35a869e89bf 0x32b64a985551959 0x169c656869d13c1) (w 0x1a84553895493c3 0x137e30884df12b6 0x2fae3a78a7117d5 0xf04656caa51295)) (q (w 0x25845f587ad0672 0x33144ab81191506 0x13c4584814497d7 0x196c631895c9613) (w 0x14c0894c638ca6 0x102c0a58c3d0786 0x1b8442789e90e5e 0x75417f8b0918c6)))) (q (q (q (w 0x1c244ac8bc71296 0x33144b086ab0e0e 0x25344a88beb1262 0x237c27380d110d2) (w 0x257c54181f909be 0x252a0fcc9571992 0xd7465648698e12 0x7e24a6c4df11be)) (q (w 0x297a0fcc94d0006 0x256c1168329196e 0x255435286a1122e 0x227451d81f9113a) (w 0x32ec65f41f983f2 0x4740fc494d83f2 0x25466558680823b 0x23f41ae8633143e))) (q (q (w 0x1dbc45f8261113a 0x196c48b810101fa 0x18044ad895d0d46 0xbfc08e89550c12) (w 0x1bdc4af894b12c2 0x139c4a687050e12 0x7e42f584df11be 0x3c4081894e823b)) (q (w 0x171a0fcc11d09ce 0x253a4a6c4390072 0x47427380f901d2 0x3ec075894e9477) (w 0x28ec48b86a512aa 0xe9a51dc11d09ce 0x1a7c21b86b90d6e 0x253c06389530b82)))))) (q (q (q (q (q (w 0x2554351895b129a 0xe9e273811d0d4a 0xe9c4a6c52113c1 0x1a8c4ad86a512aa) (w 0x25344aa43a7922e 0x1a7c351895b0d4a 0xe9c65984c50d72 0x1a8c4ad86a512aa)) (q (w 0x1a8c4ad8609122e 0x30c4a743a7922e 0x171c49880391942 0xd7432d8609193e) (w 0x252c4b081cf05fe 0x1c1c38486f712b2 0x30fc45f8a3b113a 0x1a844ad84e7023a))) (q (q (w 0x17c41d381f912aa 0x137c46f8c1912be 0x7e408f8954929b 0x1b44194411f874e) (w 0x25340f885bd017a 0x237c08f87070e12 0x30644af8a3b09be 0x139c08e8c3f0646)) (q (w 0x1a844ad85a512ba 0x16f61d381f912aa 0x253638486cd198d 0x137c273811d187e) (w 0x256c2de85b714e2 0x7e44aa8a3b0d42 0x16f42db86ab074e 0x7e44aa86a112b6)))) (q (q (q (w 0x14dc34f45bd874e 0x30644af81f1017a 0x139c08e8c3f0646 0x7e44aa86b90b7a) (w 0x137c46f83f9074e 0x1c1c4a6494f9476 0x30fc51d84df023e 0xe9c0fc84e7023a)) (q (w 0x47c4a78868929b 0x182452b8566823f 0x237c38481f1017a 0xc8c60c895f09be) (w 0x7e44aa86a112b6 0xe9c61f894d0b7a 0x47c51d84e7023a 0x2554350895b12f6))) (q (q (w 0x256c5a783a703f2 0xe9c0fc89550d42 0xf045c48b12817b 0x1c1c5c1411d85fe) (w 0x7e63838b90823f 0x19ba1d3c2f31931 0x1c245ac44df85d6 0x784189841689cf)) (q (w 0xf861f0866e8b7b 0x28aa434c5211589 0x17ac355494d83aa 0x1f603e88fc929f) (w 0x1a024f0c521170d 0x27e419c4a2b8c66 0x180c3554a3b8816 0x2a0e30886aa94af))))) (q (q (q (q (w 0x297a589c2011911 0x1cc43df4a5f8c1a 0x2d3e2878c510e63 0x1a5c34982df0ce9) (w 0xa56259829485bf 0x138233ac433161d 0x212437046938866 0x2e1e2aa84e28d2f)) (q (w 0x3ec272803302ad 0x2f1e2d5869e82af 0x206c5f5c7af1645 0x318e07a832a987f) (w 0x1e5e3a087970711 0x102a656c4c309c1 0x2cba659c3c305e2 0xf0419b4cb78462))) (q (q (w 0x331e27e85e4997f 0x33362058cab0d05 0xcaa65bc64b196d 0xfcc1a24ccf875e) (w 0x1cb439d806e99a3 0x1cee28d844480df 0xecc0868a130dcd 0x2ada509c343068e)) (q (w 0x6e45f14cd3845e 0x13c25d7c505175e 0x1eb63d68be38e9e 0x283c40188491811) (w 0x19ec3714cd58fe2 0x6dc061813499af 0x170a66cc50309fe 0x1ab266dc6db0d32)))) (q (q (q (w 0x17b45f84cdd8e06 0x17b432d85ca97e3 0xb9c0dc83f299bf 0x2eca670c501068e) (w 0x146c5474bb38b4a 0x1bac17583f299c7 0x339e30185e699cb 0x2932674c60d154d)) (q (w 0x2932675c65d0cae 0x115a676c3c3078a 0x1d4c0a54cef895e 0x33ce2908ad699e3) (w 0x1aba08ec3510239 0x182c3574cf58bee 0x2d263808b4899ef 0x1aaa67cc6ff0c1d))) (q (q (w 0x28b43d04cfb8dfe 0x196c5168c8e99fb 0x340607b84e899ff 0x340e3d0865b0839) (w 0x1c6e06a80df0e35 0x1b8a682c7010d61 0x14d42c1441d883a 0x33640db84e31a0f)) (q (w 0x130c28a8ca91472 0x1b9452a85909a13 0x16b417382649a17 0x19a458687f30bce) (w 0x1fce2938d048cd3 0x132c09a81b50de1 0x15e427f85050d36 0x17f62fe8668961b))))))) (q (q (q (q (q (q (w 0x19a6125824913d5 0x524343874d0ebd 0x1ac2180c1d30602 0x1c0435649eb8e2a) (w 0x34364218c509a0b 0x343e308852713d5 0x138a688c1d50819 0xa22689c4c30a2a)) (q (w 0x1efc6284d158c22 0x34660128a069a2f 0x276050809d0b25 0x14d45f083e10dd9) (w 0x7840ec809487c3 0x159432286da9a37 0x2ace37c8ab29a3b 0x1c5e38b87cd0851))) (q (q (w 0x64008847d1089 0x6400881049a3f 0x348e00d8d1e9a43 0x141c27f85190269) (w 0x108c21088170af2 0x4d623e80190036 0xca228cc38106c9 0xb9c1064d25845a)) (q (w 0xd5c2024d2785c6 0x180c3574d2985fe 0x23264648bd09a57 0x30c195839907e5) (w 0xd0c1a381b505ba 0x18404a4bd184ba 0x2f4414381b507c6 0x4c420783430dee)))) (q (q (q (w 0x12c5e28a57024e 0x3394301825d068e 0x2f44143844f19ce 0x4c4093840f0dee) (w 0x12c30186af14ae 0x9741a18347036a 0x180c5458a4a881f 0x974672c3470096)) (q (w 0xc2c02c85fe9a5b 0x16b450a8095108a 0x179437582eb0d32 0x103c69684fd19ce) (w 0xd1c1a1804b036a 0x1abc52b825d178a 0x16404a430b8c06 0xd0c42281b505d6))) (q (q (w 0x179434c85ad068e 0x9743018bc519ce 0x13f41a340598092 0x19c2207c25d19ce) (w 0x13f62d583430dd6 0x32c27e8b110ce1 0xd0c17586eb068e 0x97452b87050197)) (q (w 0x91416e8be68b57 0x113c2d28285050e 0x6d42d58ce70bc6 0x4c00b83470686) (w 0x1abc12e8bc5001a 0xa1a0dac30b0c06 0x177427e80590d1a 0x91652b825d0c06))))) (q (q (q (q (w 0x97442081b519c9 0xa040568284836b 0x23bc28588ec815b 0xd34499428591d6) (w 0xd2c46e430b86ae 0x227a27ec30b11c2 0x22522d5c35706b6 0x16ae2d588e106b2)) (q (w 0x1bc22ffc263068d 0x1c8a346c5770d7e 0x4da375c7dd052e 0x1dac62b41af835e) (w 0x18440308288942b 0x2c462848a8e80c3 0x2f9e47d82fb128d 0x24f262bc9df1229))) (q (q (w 0xd3c44f4ce59552 0x142c455434f9232 0x2702697c8a9115a 0x26d2698c5110a1a) (w 0x34bc69889b70a1e 0x227c286896c9a5f 0x142469789eb12d6 0x34ce2f685cc93d7)) (q (w 0xf2c19f4d359452 0x34cc5f18818867f 0x1ca25f1c56f0cb6 0x12ac37647298a9a) (w 0xd644114d37895a 0xd6462b4d399042 0x315c1a7893298af 0x24841ac8968869f)))) (q (q (q (w 0x24bc55b891298af 0x1c244bb835905f6 0x2b7269dca830dee 0x4641e5833f142e) (w 0x34fe3088aa49a7b 0x35064b683591249 0x17326a1c3590439 0x202c3a585930cfe)) (q (w 0x100432d884d1096 0x2464495856f15ba 0x338c6a08d43124e 0x34e409783450766) (w 0x95c12d825d012a 0x134123834f18ae 0x149c5548b1100ba 0xa041448d3b0d5e))) (q (q (w 0x184469f82ed00c2 0x35162a68d0a9a73 0x242448588b90ade 0xffc20082fb120e) (w 0x2dd65ba8d0a9a8f 0x34f40e5854d1266 0x25b46038b7f0ade 0x41c0618d4712d6)) (q (w 0x2adc1cc83af017a 0x34e46718329065a 0x34fc35786ab0a4e 0x17414082471a76) (w 0x2c4430882ed0512 0x351446a4d399552 0x95c196801d01da 0xd4c2b7892d128e)))))) (q (q (q (q (q (w 0x273c1ff840106b2 0x1c144ba89c7137a 0x2c4402e82810e12 0x149c6718d391552) (w 0x1aac17682890d5e 0x1c4c4ee4b118c22 0x4bc04a4d3b8e06 0x96c5df8345003a)) (q (w 0x27741a9894704ae 0x1c140268975135e 0x1843558b111a76 0xbb4144805d0502) (w 0x24ba030cd390c22 0x338c455412f95a6 0x2c4632585c695a7 0x212c3a58d33115e))) (q (q (w 0x22cc45a865b1616 0x227c17d88970dee 0x2adc4ef4d399166 0x34e4458825d1136) (w 0x227c1ff82fb112e 0x2db44598281048e 0xa242298ce31156 0x149c456861105da)) (q (w 0x1aac3848061151e 0x8d444c40618c22 0x22a435086a5115e 0x2c2a4efc0611552) (w 0xcaa69ac65b1a6a 0x89411983af0d16 0xd644b5468b869e 0x34ee17182ac9a73)))) (q (q (q (w 0xd4c4a44d3d8c46 0xd4c5f34d4792ee 0x1a2c39488c097cf 0x1c2434889330ade) (w 0x1a2e603870912da 0x146c345870517cd 0x8bc54189df0a12 0x2f9e30886af00c2)) (q (w 0x352641187130039 0x2aa46a5c70912d5 0x33926a6cbe71506 0x277c5f38d4d06a6) (w 0x2a0c384834e97cf 0x2f9e4ef8be7069f 0x24aa672cce31249 0xd1c123825d1a6a))) (q (q (w 0x24a466a84f1021a 0x142449282310ade 0x338c497892711f2 0xffc20082fb0d5e) (w 0x184453186f70e0e 0x10066718d4087ff 0xffe1ff87051259 0x3356384870512e9)) (q (w 0x113c2f380cb00b1 0x1844357825d050e 0xd141d98b0a80b3 0x2f8c40a810d1092) (w 0x352a065c65b1a66 0x34d61ac8aa90d4a 0x2a0c4ef806107fe 0xbec48643ff97ce))))) (q (q (q (q (w 0xbec48749df92e2 0xbec4834d4d92e6 0x91c5094d4f92d6 0x32e2b780cb0cb6) (w 0x1a426a8c6f71225 0x24226a9cd5105f6 0x242a6aac96d05f6 0x35540658c0705f6)) (q (w 0x1c244ef8d4d1aa6 0x2a0c176867700b2 0x338c030822f046a 0x2f9c35785270a12) (w 0x26f24efc61107fe 0x2aa43508be78e0a 0x355637b89dc9a9b 0x1c144ea4d578e0a))) (q (q (w 0x270a6a6c2351a9a 0x277c6a64d598d42 0x1860308a8307fe 0xffe1a98ce3127d) (w 0x271a4efc0a1140d 0x273a6a6cce30e0a 0xeec6a24d5b8e0a 0xe641d780bd11aa)) (q (w 0xca411a8aac9a8b 0x14845f387051a8a 0x7546a6856f0a12 0x1abc3088a711ab6) (w 0x1c144594aad8c22 0x2ab666a8d57155a 0x22f26a2c5450db1 0x35362a2854d0fae)))) (q (q (q (w 0x2ab63088aad0d55 0xca4195822518f9 0xcc26abc8bd0242 0xebc6ab4d5d8466) (w 0xe641b74d57917a 0x2f40ae8d5f8d76 0xecc1fd83bb02fa 0x16444078d0b0ee6)) (q (w 0xd4c6ab80db0a9a 0x35862b781d50a1a 0x153408380c316e9 0x15bc28684d102f2) (w 0x1ffc07688d096eb 0x32c0da8c669ac7 0x8cc11a8b751ac6 0x1434194832b044a))) (q (q (w 0x1c841dd8a5a96eb 0x319e1ba8399017a 0x7540308d6116ea 0x1f443754d61955a) (w 0x1ac350842b06c6 0x13542a7856b00d2 0x1fac405815f02fe 0x1f043e387b10b36)) (q (w 0x75428684090f7e 0x50a375c54d01b6 0x195431687470ebe 0x1b40358c5f140e) (w 0x5fc0b1836100d2 0x277a316c9b102fa 0x50c26a8595004a 0x166c3ae87ed100a)))))))) (q (q (q (q (q (q (q (w 0xd14086862d0ee2 0x1bac1d983b9076e 0x244c06d854d13b6 0xeb405e88d7036a) (w 0x9a41ba8399075e 0x26544d881d50a1a 0x8d45be43b9911e 0x35846a383b90652)) (q (w 0xee61fc8aad00c2 0x272a316cad513a1 0xca411a86558d42 0x1022375ca8f0a4e) (w 0xeec4e6875f90d6 0x250405e81b50386 0x2a3c2938399075e 0xee431686eb06ea))) (q (q (w 0xee61a98aad00c2 0x3202316c3970655 0xcac1948039044a 0x33141dc46eb9946) (w 0x1d7c4e243b98c22 0xe6405e81b50776 0x8d46ac49df86ea 0x277c4e44c5f8652)) (q (w 0x27040ea8c5f0dee 0xffc3558a8f0a4e 0x338c03086110772 0x2aa44da43b9955a) (w 0x34b437b8bd087ff 0xfe433b8ce300b2 0x26e24efc6110d56 0x319c19482350196)))) (q (q (q (w 0x277c4dd86f7137e 0x142429389b703aa 0x2aa43558a8f127a 0xd4c1dc83ff0c22) (w 0xee65568ce300c2 0xffe3088aa51265 0x15bc3948b7f0651 0x301c3458aa512da)) (q (w 0x2aa435589eb1a96 0xee4671861107fe 0x1a2e07f8d5c87ff 0x277e11282330ff1) (w 0xffc5528cc512ed 0x200a1ffc3b90c22 0x6d42c8897319fe 0x15bc5bf854d0396))) (q (q (w 0x208c09088c093d7 0x2dd411282330396 0x25ac4b789eb0652 0x2ab46718d3f12da) (w 0x149c2848aa90772 0x1a4430883ff0d5e 0xee630883b90d56 0x224a1ffc6111989)) (q (w 0x27ae1d78c67039e 0x22a2556c3a5113e 0x22bc5548b758d42 0x29c44568aad16e2) (w 0x18430883ff116a 0xee667183b91156 0xa22556c48f0981 0x199211bc05d046e))))) (q (q (q (q (w 0x19961dc88991552 0x51c1b8864b0559 0x2f461cf816d0db6 0x16e418e80b508b5) (w 0x198c37140b58c96 0x7f412945b98786 0x198e35188ae84a7 0x301e2f6865b1979)) (q (w 0x317e494835912e1 0x249c55486a5136d 0x24ac1ac8972997b 0x18445388cbc99ff) (w 0x34e44914cbd8772 0x6be06481ae9a5b 0x34e61dd81d50811 0x24a26a1caa91a85))) (q (q (w 0x91c2298d331622 0x317a144c2810512 0x23e414482310196 0x34e467f83790cb6) (w 0x27a402c892d0e96 0x1c84382884f1096 0x1abc6a08d431232 0xa26288861119c6)) (q (w 0x15142a68bd11175 0x8dc40588210b22 0x24a4426825b04ae 0x196c0658c8f1426) (w 0x1aec02c892d19fe 0x184448c81d50e0a 0x338c6a0856f0a22 0x16614480bd1a6a)))) (q (q (q (w 0x284a11bc25d068d 0xa2612e85a5185e 0x34fc55486a51a59 0x34b2229c3b90cca) (w 0x19945548d3f0d42 0x10d422d4b118772 0x2d4266405d80ba 0xdd40a38cdb0032)) (q (w 0x9e41d988210812 0xd14621825b04ae 0x246422d842f068e 0x9f4509405d80ba) (w 0x4342a284af00ba 0x202c27885910b26 0x213c42689e90e9e 0x33fc222865b191e))) (q (q (w 0x24b458889290512 0x1844275856f0e0a 0x34b402c851118ae 0x218c0308a831552) (w 0x34fc229891903aa 0x10043328cbd0772 0xd3c33283b91a7e 0x4ba02cc6650772)) (q (w 0x16455286ab0dee 0x16630883b90cca 0x17614080ad0639 0x186025804d068d) (w 0x1bb4056c1b90b01 0x133c34f40b58dde 0x1b5c1d7856684f3 0x11c423d86190daa)))))) (q (q (q (q (q (w 0x1bc437682eb0cde 0xd4c4b7427d8d6a 0x3fc6b142899282 0x103c357431d91a2) (w 0x132c0988506869f 0x22f41a988c08773 0x10541848d1a8803 0x4e402c440f8826)) (q (w 0x13363048aa488a7 0x4e42d586a311e2 0x38c357435b86b6 0xd7453186ac81c7) (w 0x16ae229835b11b6 0x16ac2908a6315ed 0x114c1ad88db06ba 0xec061842486b7))) (q (q (w 0xd0a01dc4e109c6 0x292a12dc25b07c6 0x21243d045ab80c2 0x34ec1b84665902a) (w 0x5c006847b02e2 0x15bc643417182e6 0xdc410182ac82e7 0x14f42c143d787ae)) (q (w 0xd7450f4a138372 0x2a4c34587f8943f 0x1f0c2054a4b8242 0x6c00c87f895ef) (w 0x90c1974b119366 0x30be595814497a3 0x33025d6cbad066d 0x1b6262bc1190a1e)))) (q (q (q (w 0x1a8c4974c5f8d22 0xdc265ec9d7190f 0x1c145464cc1854a 0x33fe1d28490951b) (w 0x2c4268dc20704cd 0x1112588c9b30022 0x13c39d4445809e 0x49607581248e77)) (q (w 0x3112347c9050d1d 0x18f4624486590ca 0x311e3208c46988b 0x1af261bc0f5186d) (w 0x311c3e746bd8202 0x2ffe2d28bfe8f9f 0x30f20b8c6c502e1 0xd740e84c3d86ba))) (q (q (w 0x31263808b9a83a3 0x17f22cfc3ab0b3d 0x18454c4d358dfe 0x247642c891c9533) (w 0x309243ac39110e9 0x9a40004c2586a6 0x1c5e20d87169a73 0x20fa01dc69d0075)) (q (w 0x128c01a483f952e 0x30ae1a98c2a806b 0x332a59bc3ab166d 0x10c0894ccb86a2) (w 0x28ee1a58a3a8227 0xa52334c0450cd1 0x12946754295893e 0xf8623d83e099d7))))) (q (q (q (q (w 0x2d3a394c5110e51 0xd545fb4b4f8ade 0xc06259830097ef 0x30204dc5850135) (w 0x21c19040c18702 0x4c0b843198632 0xc86301834e82e3 0x327a1a7c357189d)) (q (w 0x1afc1f0458586a2 0x1afe11a86c687c3 0xc02363c3530ef1 0x142c065430180aa) (w 0x279c2aa86d48197 0x10c42918c948ef3 0x32542e0452395e6 0x325634e85c0989f))) (q (q (w 0xa0a64fc16f10f9 0x1e9419e42838156 0x30fc2e74d3b8292 0xce261fc24f0bde) (w 0x3d431647a58f4a 0x26f45f38ad69a7f 0x350e3e48c509a83 0x35664eb83c11285)) (q (w 0x1d5e3a287570245 0x13ca094c4cb0251 0x1b5c68e85570c76 0x1c9e30e87269abb) (w 0x3586362816f06dd 0x5226b2c6c306e1 0x64a0a4c1d300aa 0x1914279419382de)))) (q (q (q (w 0x359e1558d6483a7 0x35a62ae8b7b0db1 0x178c18486210ce1 0x964302820d0502) (w 0x1b6c32484f2841b 0x2b8a140c6bb028e 0xc261cd816f0d8a 0x18162aa855f09e5)) (q (w 0x1ea19bc3cb066d 0x35ae0c881950152 0x35b64bb870112dd 0x35be36b84970db1) (w 0x2bb26b8c6f70d6a 0x13826b9c0d90392 0x23ca2b0c42d0ac2 0x35d647888f50bda))) (q (q (w 0x35de2f785f313b1 0x35dc4e985f113a9 0x27f44a04d759aea 0x24b43d0892a93fb) (w 0x16bc361869e9aef 0x1936326801a9af3 0x35ee32786410035 0xe6c35d85630db6)) (q (w 0xb1c3134d7d8612 0x20cc1fa8d2705d6 0x16bc6b286c30362 0x1cc00d8a9d15d2) (w 0x54184839b00f2 0xbfc66642c78542 0x272c35189269067 0x18fe31f864c9a4f))))))) (q (q (q (q (q (q (w 0x2494326c6a31385 0x23bc17f89ce9aff 0x24b417f88da9b03 0x361628f8d049b07) (w 0x18fe115863f0599 0x118422c86010889 0x362635188f09b0f 0x28b456e4d8b91b6)) (q (w 0x363e35d8a469b1b 0xe6c03c82c71189 0x301420542c78612 0x1b92417c7c3105e) (w 0x28b465288c59772 0x35f45634bb993ee 0xb3411483090c7e 0xb1e1cd82c70542))) (q (q (w 0x337c606843d17c9 0xb1a1cdc813145a 0x2452163c3091af6 0xc26185891906a2) (w 0x1182185c24713f5 0x22ba230c5270c02 0x2fb231fc9b901c2 0x5ac1fa49fb8c02)) (q (w 0x3594313866d06da 0x14dc2b2801b0556 0x19b62d6869b0db6 0x2bf4101831310e9) (w 0x54227820d1596 0x9642f285e3178a 0x180c63986af0b5a 0xc4e582866c841b)))) (q (q (q (w 0x14b427b86f70b56 0xe7c357869f14ae 0x178c5e280170d76 0x16b412c86030bca) (w 0x35aa106c677041a 0x966237816f0a6e 0xc4e1cf86bb0625 0x1b6458f88730035)) (q (w 0xc4c37b8d710cd6 0x16b435d839f0d3e 0x113e1138a328627 0xe442de8a9d081d) (w 0x89c305805c8723 0x2a4a185c30b00bb 0x13d4356440f872e 0x1a7c37684cf09ef))) (q (q (w 0x24ba2dec5af0c32 0x19ae351840f07fe 0x12ac4d986f70dd9 0x16f400d466d895a) (w 0x363c36b86d90aae 0xe7c00b86f71ae2 0x4222dec6bb0cda 0x6c50682591516)) (q (w 0x1a7c2e186490c7a 0x275c2d482270c16 0x19b4163866b0b7a 0x1aec207800f002e) (w 0x1743284227873e 0x1b6c10382a700bb 0x6c0b7855706e2 0x966163839f0d76))))) (q (q (q (q (w 0x5c5548ce3099d 0x7d454d8282854f 0x18445d88109032e 0xfe400a800f002e) (w 0x13843538aa68213 0xdb41b8816b0212 0x1a7c10482050416 0x126c249848f054e)) (q (w 0x35bc2b287070db6 0xe7c35d840f08de 0x1a7c23d82a68213 0x42412c86bb0b5e) (w 0x19ca084c67707f2 0x157436c428385d6 0x95c02e42a78e0e 0x32c554899a80bb))) (q (q (w 0x192c4d38ce3133e 0x11ac23a809300ba 0xe0c185405d8cee 0x1e44482865105f6) (w 0x13cc1fa83c10696 0x1b7c1fc867700ba 0x24c048847508d6 0x268c207892108e6)) (q (w 0x26ac35d839f054e 0x16a4227405d8212 0x95e35189a68213 0xa0c1b6430b9242) (w 0x9642d782ab0c4e 0x1b6c2b281090616 0xe7c207867700ba 0x89c36f83f90d76)))) (q (q (q (w 0x1c241c8405d841a 0x83635189708213 0x89e2b286db0c92 0x16bc34f8aa9099d) (w 0x5c113825908f6 0x246435d839f0cee 0xa0e00a8109081e 0x16bc34f84c30439)) (q (w 0x89c12c42ab8d76 0x246433b82830556 0x42435d839f081e 0x60c20b4109802a) (w 0x1944150830d06e2 0x1c2436b86d916a6 0x424235847512d2 0x19dc35d839f00ba))) (q (q (w 0x15942ab801a80bb 0xbcc10b82b88213 0xd1c06184408307 0x9660e48ba2844f) (w 0x2ef2141c34b197d 0x2a5a150c4a9095a 0xf7c379406380c6 0xc2e213845a8557)) (q (w 0x9921a5c34d1645 0x12b42f08bc50b5a 0xd22132c4a90126 0x5d4064801704ce) (w 0x2441b68373073e 0x32635d84730126 0x266a1b9cc19135d 0x12b41554391954e)))))) (q (q (q (q (q (w 0x8e422042ab8956 0x93c19e43df8452 0x11061cc832a881f 0xab458e8203065d) (w 0x24423a836d06de 0xe1461c444f8126 0x248469f88c88b5f 0x11ac4828383070e)) (q (w 0x16f64b4847308ea 0x1bcc69b86c107e1 0x24c04884ab095a 0x20bc4d146279366) (w 0x1ea446482a71092 0xdd41c280bd0d76 0x474637865b0696 0x11cc23a846b0be2))) (q (q (w 0xf041b9835705fe 0x26ac30082648697 0xccc313834b04cb 0x1aaa1a5c3f904d2) (w 0x18c43f0466b8c02 0xa862fb82a08c63 0x1a12339c66b1355 0x18d40c146a79956)) (q (w 0x192c12b46358706 0xd0a379c39d0dae 0xeec05e80c91a36 0x24ec13480930766) (w 0x32633985c90696 0xd2e1ab83831415 0x1bce05e86bb0de5 0xd2c482835711ca)))) (q (q (q (w 0x21d61b982ff0cb6 0x241443a83770de5 0x19cc32d80c90696 0x34da064c37305fe) (w 0x324339c9b30d6a 0x1bce5c189a28193 0x1ab43048521158d 0x3244b48323154a)) (q (w 0x269c06589aa8193 0x26be5ab88a690eb 0x115c54b843500c9 0x2a5e28d899e9467) (w 0x2b2e29086a51335 0x182430088751335 0x1ab435583730a42 0xd7429688a690eb))) (q (q (w 0x21d44d982ab12d2 0x21d63568a970d5a 0x21d449d8355135d 0x146c2d546f38de6) (w 0x18244d348758402 0x267c4cd89ab0196 0xdcc28d85210c02 0x1aac5c189a3135f)) (q (w 0xaae15589b30d5a 0xc6c58b8189082d 0x48419583df0d76 0x2f4464838d0ea2) (w 0x11ac2b78c8d0e52 0x11cc049808908ea 0x19cc13483730cee 0x148428d899b133e))))) (q (q (q (q (w 0x24ec06489210d5a 0x268c5ab88a70556 0x269a1c6cb910557 0x266c1558b4d0d42) (w 0x9f44d942ab871a 0x12ac29089af0c02 0x2e0c4d183730cee 0x32606489210d56)) (q (w 0x229c1c6cba11299 0x24ec31383c10a5a 0x25a417f86f30192 0x2d644cf83730556) (w 0x3263568b831346 0x322155c601088d 0x3e419844478e12 0x89e13382268957))) (q (q (w 0x266a313c849105d 0x8ec07889a70d42 0xf7e194832b07be 0x1aec1b88b1d0db5) (w 0x80c100834307e6 0xca419580390486 0x19dc32880930122 0x19ce23a846b06e6)) (q (w 0xd441e08c9904c9 0x9a44d386731276 0xdcc223896905fe 0x1bdc4d983df120a) (w 0x7542c242658192 0x47405e85bd114e 0x25a449d835118de 0x1c1c4d183df088e)))) (q (q (q (w 0x26ac06486f71366 0x4761b982650542 0x3494195823f044d 0x994150811d0652) (w 0x267a08ec2690126 0x26cc0e78c671082 0x1c1c37b88c91346 0x11cc23a846b075e)) (q (w 0x111c4b482ff0192 0x1d7a113c11d06e6 0x26cc4a981cf0776 0x1bdc1cc88c91346) (w 0x89c4d583af0e0e 0x25a417f811d06ea 0x11cc23a846b088e 0x95a064c0c906e6))) (q (q (w 0x32449086af0c12 0x2b2c490411d8a5a 0x182451942278192 0x12a404484a7044e) (w 0x248412b811d04d2 0x15bc27840898192 0x47631482ba8193 0xdba113c24f17e1)) (q (w 0x180c5e2425787ae 0x99604488e904ba 0xa860448aeb11d1 0x338c1ebc08911d1) (w 0x111e0118a0687bf 0x11ce0eb83030819 0x1942253c3af18c5 0x11ac6518329046a))))))))) (q (q (q (q (q (q (q (q (w 0xdcc33b83d708ea 0x1ad4336446b8732 0x18441eb44759366 0x1c241c986d68b0b) (w 0x11ac22786da8b7b 0xa0c4908ca30732 0x24c048896907ea 0x1aec23a86df07ae)) (q (w 0x1614552444f9276 0x19b6353840a88d7 0x18a1efc3df133d 0x18e1eb86110a5a) (w 0xf045f98a111615 0x1aec66846738ade 0xdd408685450db6 0x202c20384f10b22))) (q (q (w 0x213c42689e90e9e 0x1b7c04980911616 0x142c0ea80590ade 0x229c339893b07ae) (w 0x11ac4b483df00c6 0x2482049c37308ea 0x290458482a101c2 0x32c1a289a7021a)) (q (w 0x15bc27580910766 0xf5c28581d500b2 0x18c45386731276 0x11d4235896907be) (w 0x94c2e6409186e6 0x1c8c14a87770e8e 0x28c33f81170a8e 0x32cc27885930b22)))) (q (q (q (w 0x1d3c405874b0816 0x2134425862913d2 0x2445858093109e 0x21dc24e850b0ce6) (w 0x196c2b7808912f2 0x229c0ea83d700b2 0xdcc23a83df00c6 0x18441c8846b12d2)) (q (w 0x15bc3d6408987ae 0x113c19f89528123 0x339c12383df0122 0x24ec1eb84a9095a) (w 0x11d404489ab04ca 0xf7c287811908d6 0x2244d582651276 0x22403188a68113))) (q (q (w 0x268c2c28a7080c7 0xddc203406380c6 0x12c29a803a8113 0x144c5558a090266) (w 0xee2d6869d0886 0x2322044c3bb0111 0x24e2b185550abe 0x1b6a070c7550245)) (q (w 0x146c5e741338d76 0x1644241859284a7 0x241c0e089b884cb 0x148421884e88543) (w 0xe463008aa686e7 0xf5e49e85631179 0x2e3a1efc70511a9 0x1c1436a444f8986))))) (q (q (q (q (w 0x11d63fe89ba88d7 0x48a241c65312a1 0x127605f8167150e 0x327a254ccc7068d) (w 0xe444e244ad8992 0x16940a389a88b0b 0x96c12284a88ce7 0x9745b383210c06)) (q (w 0x24c15288b8848b 0x4442244a98ac6 0x180e0318bdb1146 0xdfe460837f0179) (w 0x154c46486411171 0x1b646b786d7054e 0x18c5e48d1e8cff 0x1bce57f85008d4f))) (q (q (w 0x1ca62ab86411621 0x2a7204ac0630129 0x18c54c474780c6 0x1dde0318ae88ea3) (w 0x2a6a3d6c063177d 0x18c5e1482f80c6 0x6e031801a90ef 0x62183c063060d)) (q (w 0x18c008401980c6 0x228e0318b368023 0xf72248c0630921 0x18c5d743dd80c6) (w 0x23a60318d22914f 0x348209ac0630269 0x18c6be490580c6 0xb1e03182c69243)))) (q (q (q (w 0x33fa49dc0631af5 0x18c189495180c6 0x18e03181088627 0x4262188c95171d) (w 0x254e5e08bcb11b1 0x6423e80111089 0x171c2e082050b4e 0x157c232496989ba)) (q (w 0x266e324846492f3 0x26fa4cfc2fb1a21 0x1bdc5b549a38dee 0x1c5438189d0934f) (w 0x190460949ab9ada 0x155c12849af8aae 0x235a4d9c6d90c82 0x232a508c9d10aba))) (q (q (w 0x291a519c9b70aba 0x184447b4a4793ce 0x1fce30087f294e3 0x2a1e025804f0a05) (w 0x312a54bc6f91899 0x237a54cc9750c76 0x98c2d54a9b86ee 0x2a762d4869e84c7)) (q (w 0x2b2e2af86491569 0x6400d80111019 0x6400d841e95d3 0x10de21c843708fa) (w 0x20c257ec0110481 0x2c7e00c80110036 0x4400c801b102d 0x2d362648542966f)))))) (q (q (q (q (q (w 0x2c425b5c4cb0d3d 0x15825c8c55f0aaa 0xdba2b0c4c30a26 0x2a40fa4ba3873e) (w 0x2ebe0c881950352 0x13ca5d8c6f90db1 0x22fa5dec5570aca 0xdfe1bf838506ee)) (q (w 0x2efe35a86fb0dd9 0x1ff2309c6131499 0x1ca44894bc18a5a 0x1b646b786d711ae) (w 0x2f0e2ab8b108e53 0x2520efc1df02b5 0x17c0ef4bc580be 0x77e2968b1880bf))) (q (q (w 0x34025e5c08703e5 0x1ad465c4bdb8ac6 0x242c3208b1e97cb 0x22dc4d788d8963f) (w 0x4d60088134935f 0x23a2602c39d0dad 0x6c3ff4c398c82 0x209a625c0110032)) (q (w 0x8c455e4c4d8032 0x7940ed8094957b 0x32563608ca6991b 0x2c3a55dc12b1575) (w 0x11f430144398872 0x192c1e986868c07 0x6c6264b0f8c52 0xd744764c4d8022)))) (q (q (q (w 0x40c4224c9f92da 0x5c1314cb981e2 0x2b7e0808ade84c7 0x33a5e3c6b7178d) (w 0x33e26581310de6 0x2e72379c7bf1875 0x210c3904b9d85e6 0x1aec36b4cbf9876)) (q (w 0x2a6e54d88da998f 0x23e2668c1c50b21 0x2b36566891706f2 0x23f6484872111f9) (w 0x102a673c077103d 0x33fe39189f505de 0x22fe4668721117d 0x13ba3cac4a10f29))) (q (q (w 0x1e563ca8d018ade 0x347e0df81cd0e45 0x2112690c2fd13e9 0x1aec19580e901f2) (w 0x34de0308d238732 0x101c17981cf1171 0xbcc2064d65880a 0xdb417082669ad7)) (q (w 0xbcc2024d6d8692 0x155c0c84d7b8706 0x35ec1c288b89afb 0x36461c388ba9b1f) (w 0x35966b28d8f11f2 0x30ec203837f122d 0x81c1b64d8f839e 0x190c41d4d938692))))) (q (q (q (q (w 0x2f160248bc49077 0x35b20c1c3830305 0x27413b4d6d9b26 0xd0c1708d1a9b27) (w 0x210c04442e186da 0x301635d8c049a37 0x23925e1c63b1785 0xd26cac9cf1b02)) (q (w 0xd637185b90cbe 0x16e61128233103d 0x197e11282331045 0x365e11282331061) (w 0x36661bd83771175 0xfce0d58bcb07e5 0x1b9a5e5c3831ad5 0x15b46184d6b9452))) (q (q (w 0x366e04988ca9863 0x112c2c181ad02a5 0x140427184e50a6a 0x112e0968a390986) (w 0x158c1d889030db5 0x367e1cc83289b3b 0xf9404a8bc50216 0x5c007825f0402)) (q (w 0x1845818347068a 0x824513410b825a 0x130c1a38061108a 0x242212fc6bb025a) (w 0x33841a24da19866 0x364a670c12d0986 0x348420642f585ea 0x347e6328d1f080e)))) (q (q (q (w 0x138a690ca1306dd 0x364e2688bc71b36 0x366e48b87211249 0x4b445385ff0841) (w 0x85c53b8d7a8bff 0x133a53bc3570706 0x1a7c1b88da38a82 0x16b410185ff1b4b)) (q (w 0x1aec1948017001e 0x25e22ffcd370732 0x18442249798aaa 0x229a6d3c6bb058e) (w 0x1a944dd48a7825a 0x17c04a4da99256 0xe7c57a82e107c6 0x36ae17f88e480bf))) (q (q (w 0x38a6d6c0cb11a1 0x97c67040e38a5a 0x130c225815701d6 0x3dc6ce4157825a) (w 0x1aec07b805e84bf 0x1a8c468405f80c2 0x1032670c3850897 0xbfc60681cf1086)) (q (w 0x1a8c4e989d511a2 0x19342b7805f19c2 0x18241ab89ff0e0a 0x36ac4e34ce19516) (w 0x1a8c4ea4d9d938a 0x213c4f4834f1b5f 0xeec1bb8d9d15ba 0xd5c3048ce1017a))))))) (q (q (q (q (q (q (w 0x33864ff87051516 0x2c6c2198ae3083d 0xd1c36d8d87024e 0x1a141238629095e) (w 0x1d2c3a68d330d02 0xf945858bc51096 0xb8447c83b307c6 0x218c2f58375070e)) (q (w 0x24b432d8d83124a 0x1aec54586091252 0x1c14495805f1176 0x2d44585412793fe) (w 0x196c4098a2d1a66 0xf961ce88f887c7 0x1a041d9863305c2 0xf8c3df882b0812))) (q (q (w 0x17c45d81cf024e 0x360c49285eb0d76 0x1824494892d0cb6 0x2a2c4ff87051256) (w 0x22ec6cc8a2e80bf 0x18a431988f904be 0xeec4278a3713d2 0x24a402f80bd1b36)) (q (w 0x360c496856f0c12 0x2a2c670892b124a 0x55c30089ff0e0a 0x17e0718a8b0a5a) (w 0x138c2628c4704bd 0x3622071c0f70ac6 0x17c46d8a8b0c12 0x2464304820c80bf)))) (q (q (q (w 0x17c29681278d5e 0x8141018da480bf 0x1aec08580170652 0x42e2ff8d370732) (w 0xbfc0e7837b14b5 0x27144e388cd1822 0xde462d41578776 0x562170c37506f6)) (q (w 0x229c1a2845107e6 0x23b2096c6af025a 0x36b446a415782ae 0x28c20acc8cb11a6) (w 0xbfc5f344518a16 0xdec204845111d6 0x27a44058159039e 0x15bc56e884f109a))) (q (q (w 0x1804304812d02ae 0x1abc08580bd0776 0x17c3568705094e 0x11540ad41578a5a) (w 0x108c100834307e6 0x13a4271803d098e 0x3f465a8441065a 0x56625380610d5e)) (q (w 0x32e4b880cb12d9 0x1804304812d12e6 0x42c0ab8cd512d6 0x1ab435784a702b2) (w 0x272a02fc52d00be 0x1abc49386090d46 0x1cb2096c05f0a5a 0x272c3f18d33049a))))) (q (q (q (q (w 0x6fc2428609096a 0x1d342048685039a 0x213c42589e90e96 0x273432d8c111a06) (w 0xbfc2f588811342 0x2564300837b0776 0x129c0ac88cf0216 0x1ab43578d5b025a)) (q (w 0x17c4b788ef0a5a 0x42e07b8ba880bf 0x17e2968a8f00bd 0x1aba096c8130b99) (w 0x17c0abc52d0f06 0x275a0dfc05f137e 0x24bc30481cd8d46 0x14b40ac805f1516))) (q (q (w 0x29c4545405f837e 0x24c21f9c269049b 0x2092242c3c10776 0x8b43fa44b5847e) (w 0x18ec60945ff847e 0x1b646b786d70aae 0x229e1e08b228d0b 0x1792517c5bf0dad)) (q (w 0x5bc6be45e59626 0x2b8e2b28c4294b7 0x1fd2589c1ab07e9 0x8b425a4b1b8472) (w 0x10c022833c896b 0x35945468d8296a3 0x241c54689bc9753 0xbcc17f83750d76)))) (q (q (q (w 0x30ec2058407017a 0x80c4114bc5839e 0xca41b680e901f2 0x310e35d83990882) (w 0x316e17983870809 0x2afe2fc85a5157d 0xcda248c6070921 0x179441d49f993f2)) (q (w 0x110c2fc85a50b3a 0x20ee05085948b3b 0x2f3c5558aff1a41 0x348611c880c99c3) (w 0x2f3c699c10d0671 0x15bc2284d3793ee 0x335c3cd83049afb 0x12d2040c0a30102))) (q (q (w 0x3d41d783310242 0x1e6e3528914896b 0x1c1424844b5896a 0x12d602f84b48923) (w 0x335e3828d5d0db1 0x12d602f84b51561 0x22f2558c8411289 0x12d602f893d096a)) (q (w 0x196c3d488490dcd 0x8f459480109abb 0x7042ab856500ee 0x2c8a03bc6bb073e) (w 0x81c4f1423d9aba 0xc4c34f8335099e 0x5b466080189653 0x1e42ab80189983)))))) (q (q (q (q (q (w 0xa7c589818d0322 0x5b46538371054a 0x1e635d839f01ce 0x1b9c425874b03ed) (w 0x24aa073c3c10cb6 0x636073816d9082 0x1b5c2ab863b0a51 0x7de3828d1d0db2)) (q (w 0x1b3455680b3006d 0x16c5618d870b8a 0x169452e80f3086a 0x2ca441040378bee) (w 0x16e1cf86bb03ee 0x5c41208b47165d 0xdc02d8079002e 0x1aec69f81f70b4a))) (q (q (w 0x24ac0c68ac7073e 0x34fc0fb892d01ce 0x17c1cf86bb0d4a 0x24aa02dc4b50a5a) (w 0x3d40aa40b3964a 0x2494285879481e7 0x7140eb80f30166 0xbfc1a7840b0376)) (q (w 0x2d44426874f13d2 0x2be40868b23166a 0x213c3d78337048e 0x2ce1a883c10dca) (w 0x3ce1d783b111f1 0x6364958a9f1259 0x2cc35280f318c6 0x27a43d78c331646)))) (q (q (q (w 0x16c05e86e5109e 0x12d41a883c10a5a 0x17c43d4862680b7 0xd441e08b230cb6) (w 0x1dc21040b385fe 0x2a3448641c5858e 0xd44453424193aa 0x189e69f892502da)) (q (w 0x24b43138c6b02d9 0x1aec69f81f7124a 0x15bc25a83c1073e 0x24aa313c6a500b6) (w 0x4342538569179e 0x1e561a88c6f15f2 0x24a452685f3167d 0x195c63188611236))) (q (q (w 0x1b8c07981d70b1a 0x1efc4248c330816 0x1eac4fb87a90e9a 0x15b42518b210f2a) (w 0xf040b082ff0ae6 0x27122c6c0bd06a2 0xd44637858d0ffa 0x6322c6c0bd0ade)) (q (w 0x1c720c6cb23094e 0x1c14546871d95c6 0x318c07988f9125a 0x27dc3df8c3301e6) (w 0x6361a883c1031a 0x6323cac7050d59 0x1a9431380bd0b1a 0x16e25a852d00b6))))) (q (q (q (q (w 0x6364dd859d158d 0xf041a88d3f047a 0x207c03c89068b1b 0x248c32983130696) (w 0x1e40e243139a7e 0x17841238839120e 0x17dc01b83130bc6 0x248c1cf83c10b4a)) (q (w 0x26ec2c68ac71a7e 0x17c33b82ff047a 0x34fc1a883c10a5a 0x2b1a01bc4b500b6) (w 0xdc4de81c58922 0xde02d8d3f073e 0x2ce69f80b30319 0x1b5c2ab863b04a1))) (q (q (w 0x26f40c6c6d91ade 0x15bc4da80b317ce 0x17c1cf86bb006e 0x248a01bc05b096a) (w 0x2a7c4de834f094e 0x27a43d78b231376 0x1efa059c3510782 0xf041a7823d9a6e)) (q (w 0xd4463789bb06a2 0x26d425389231a82 0x213c37287210ad2 0x16c01b80bd0166) (w 0xde25a83c10a5a 0x16e19b8a170dc9 0x2352059c84111a5 0x234a189c0e70f2a)))) (q (q (q (w 0x12d429683130ffa 0x1c145244313806e 0x178607c8c268b1b 0x1c1446a8c6d0165) (w 0x23341a883c10d5a 0x12d401b83130ade 0x2e9420540378a5a 0x348a059c2ff0cb6)) (q (w 0xe1c05e88fb0ede 0x213c4f4840906f6 0x73c17f865b0dce 0x1e544a3431390ce) (w 0x2512189c313096b 0x2092189c3130ffa 0x3a407c85e38406 0xe64220836d0652))) (q (q (w 0xc4c1d984850d76 0x17c29686a5122a 0x12cc4098a048627 0x15cc205866d0f7e) (w 0x189e32d82ff0ade 0x1324426c1b102e9 0x80c34f836d06e2 0xe646918329040a)) (q (w 0x1e8455848a78d76 0x121420487bf145a 0xbfc45380bd06f6 0x24543568705128e) (w 0x219c0e781790d4a 0x15a42b7893f0252 0x14b402f893d0626 0x3e400e4313806e)))))))) (q (q (q (q (q (q (q (w 0x2444220876f01d2 0x1efc49680bd18b6 0x93c42b80e700b6 0x102a556c3510782) (w 0xf040e782ff0f92 0x1ff44ec47c986a2 0x1a943ca8aad0f92 0x1efc42b84748f93)) (q (w 0xd441e087c9178a 0x27dc37980bc88eb 0x434025840f114e 0x30ea379c35102f2) (w 0x13c45380bd13f2 0x271c09486f30a0a 0x5e41278c6d125a 0x15bc2b483510782))) (q (q (w 0x360c11e840a8de7 0x8f61e0892b124a 0x153c2ca84b30135 0x26e5a885730ada) (w 0x243c3b78d21156d 0x26c2c586870c66 0x263459089d30c56 0x17ac2b481290c02)) (q (w 0x1efc51689f70d5e 0x1f1c40587c50e9a 0xd441e082ff0816 0x18044e2409b839e) (w 0x15bc357854d0136 0x1bcc11e86af17de 0xd440e786a50f2a 0x26e23a856f0ad2)))) (q (q (q (w 0x2c8c0868bcf1375 0x2f143df89f7194a 0x26c4da83510782 0xc4c23a85690ade) (w 0xa0a01bc52d006e 0x305204dcca51306 0x129c46d423d806e 0x8f601b88b7047a)) (q (w 0x342a189cceb0dc5 0xa1223ac54d039e 0x23ac1e084751836 0x153e4358c3a850b) (w 0x23ac142856f1839 0x17c01b88dd047a 0x194c2fb8a1a806f 0x25d466a8ad6847b))) (q (q (w 0x162e0488338850b 0x318a343c0370439 0x2304343891916fe 0x5c69146f3806e) (w 0x2fac42747c9914e 0x89c4b8486b9616 0x1d2c3008b2112e6 0x229e35786e51096)) (q (w 0x17c4425874b0ae1 0x1ff44b9865b1616 0x17c49988a712da 0x229e66a86ac8ae3) (w 0x1d2c282843d0ba1 0x1e8419f884b021a 0x15a4127865b18d6 0x1f242f5894b174e))))) (q (q (q (q (w 0x15c42b7896d0d5e 0x5e43438919114e 0x17c499852d0de6 0xcfe01b886f11c2) (w 0x2462096c65b0259 0x25ac62185718d4a 0xcfc1e5894b0766 0xde01b805f1266)) (q (w 0xcfe2428c3b1261 0x14022e8cd331555 0x1aec43c413f827e 0x3ac54e88248d0f) (w 0x10e434386051a26 0x2bca302c6bb0986 0x1e8462286878c12 0x1bcc67a89448de7))) (q (q (w 0x4a43de88250b52 0xd94372815d0ad2 0xcfc3df87b1145a 0x10e430280bd090a) (w 0x22f41c286a31286 0x289a19fcae10986 0x130c6c944398b5a 0x3ac07d88008c0b)) (q (w 0x130c46984390c0a 0xe2c2e7460595c2 0x1b942b48ca9087a 0x1eac3d4874b1092) (w 0xe2e1e0824f1646 0x2352379c3c11771 0x181454f80bd069e 0x1bcc3df85af11a6)))) (q (q (q (w 0x17c19f83c10716 0xdc2968ae10986 0x102c1ce8ba8867f 0x1aec45d81cf1aca) (w 0x24aa1c5c8bb1b1e 0x1efc4fb88570ba2 0xcfc48a83c10716 0x14b457084c300be)) (q (w 0x1b44195433f806e 0x181607e86ad1a26 0x17c3028309067d 0x108a19fc0370a5a) (w 0x2f6c49080790866 0x28b44fe40798216 0x1ef66bd84338f7e 0x30e2219c4330b5d))) (q (q (w 0x97c48184c50c9e 0x22f41eb80f70216 0x13443de88fb0866 0x1c9c249865087af) (w 0x131436d8cd70502 0x2f6c2b18079073e 0xa0635d88670216 0xe74219ca8d128d)) (q (w 0x2f2c20688fb05fe 0x16344a347bd8d76 0x15bc3518c0d1286 0x1ef43df8a2d127e) (w 0x1ef624281cf070a 0x1b3427480d115d9 0x2a8c5798431041e 0x250c2fb8a5d0b4a)))))) (q (q (q (q (q (w 0x2a7c4a382ff0d46 0x73c1c287bd128a 0xecc2428281117a 0xdc296805f07ae) (w 0x190423e4281867e 0x124c08584c500f2 0x1aec1cf85630db6 0x51c486407997b6)) (q (w 0x9c07243d78d1e 0x2b7415e80bb1302 0x27dc5168793194a 0x1efc3e080450492) (w 0x35ec1c18a771072 0x1a8c1eb82f3042e 0x1b6c314849300f2 0x2f6c2b1839f098a))) (q (q (w 0x134409c81790216 0xdc2013c6bb0782 0x232205dc36d109a 0x12a415286db0c9e) (w 0x1aec26284c70176 0x2f1c04940e5873a 0x3ac400409381ca 0x10e404984e30d26)) (q (w 0x15bc07388d301ca 0xe7454688cd11aa 0x8f44e140938d76 0x2b743718247138a) (w 0x27dc51682831646 0x24a072c6a30782 0x1efc6bd8d650b5e 0xf04191802701ca)))) (q (q (q (w 0x2444432846a804f 0x1efc6bd834f01c6 0x158c34d86a301ca 0x24e05e83c10216) (w 0x2a7c02d824f11a5 0xd3c46688d50ade 0x24c07287bf0b5e 0xa041e08027017a)) (q (w 0xcfc01b852d00be 0x24e07e8440804f 0x6c41fa82e70669 0x24ac393861d06e2) (w 0x2c1424980e70ca2 0x7dc36d892d168e 0xe7c03c869d098a 0x1aec0858bdb0ac6))) (q (q (w 0x1efa03cc093122a 0x1e41c580e39b1a 0x249448a856f0782 0x129c45e40798126) (w 0x39649f8915197e 0x27dc2b787bf1b41 0x16e1278b2300b6 0x30cc47c8c4104bd)) (q (w 0x129c6cd884f13d2 0x39e05e810b098a 0x30ca11ecbc11389 0x32fc42788b913d2) (w 0x16e02d823d0e42 0xcc450e8239102d 0x249407e83ad1582 0x287411c8800847b))))) (q (q (q (q (w 0x3f41d68ac10662 0x16c11e8cbf1176 0x2f424280e501ce 0x14b402f802700f2) (w 0x12d2013c33f006e 0xdec4f4840905fe 0x1c8445e884f039e 0x24c05e8485094e)) (q (w 0x9c1a88309127e 0xdc296805f067e 0x16bc37987be804f 0x2b8430288b711b6) (w 0x362202dc3c10986 0x1b6c2498c13028e 0x1a6c2b18bdb073e 0x1ea03cc10b098a))) (q (q (w 0xcc05383b1092a 0x5740a98191031e 0x32941b281bb021a 0x27a43d787b70112) (w 0x2f454d8721109e 0x3dc5ed856300f2 0xce46e83230782 0xcc45b80e30b5d)) (q (w 0x22da019c8dd0782 0x24c05e8cbf094e 0x16c476803311b6 0x23741e080370a5a) (w 0x23d2019c05f004e 0x2c6a02dc2fb0f2a 0x1dbc1d68331143a 0xdec204805b11b2)))) (q (q (q (w 0x27a425388b7039e 0x23b405e8721109e 0x236c07e86050126 0x23741e0803309fa) (w 0xdc296805f004e 0x28b44628338804f 0x31b44ba403393ee 0x2cbc2e189730c0e)) (q (w 0x1a8c218897080b7 0x2464261807989ca 0x9c29680370c0a 0x289c2d4820c80f7) (w 0x16a072c4c3014f 0x85c2d488ff0c96 0x1a8c1928971041e 0x3941bf80330f3a))) (q (q (w 0x34407580fb1046 0x2b84261893300f6 0xdc30283091232 0x9c470805f0a5a) (w 0x4942c181288067 0x11946bc86751046 0x130c68985550abe 0x3ec053882280b7)) (q (w 0x252c02d807b81d6 0x181448c80330796 0x17c499852d0986 0x2922019c037004e) (w 0x13a202dc97519aa 0x10c429180a78d9a 0x31b44b98a5d0bee 0x13f4470893300b6))))))) (q (q (q (w 0x18f44cd40e5841a 0x2bca073c5f71586 0x1e342188609014e 0x3de10680a78d3a) (w 0x18240848cef161d 0x16c2f8812d1056 0x111412786a312e2 0x39c106405b92e6)) (q (w 0x3dc26c84db00b6 0x238402f89330a5a 0xdc26280270066 0x109c40885b480b7) (w 0x23fc27488470c66 0x135c10783cb15ba 0x33542f58971075a 0x29c195832d1296))) (q (q (w 0x3f404986ad1516 0x24cc296805b1232 0xcc4b6803700be 0x21ac142405b804e) (w 0x2c52073c96d12e6 0x1a8c1928971041e 0xdfc56e884f0f46 0x3ac07d88230872)) (q (w 0x24cc07380e501a2 0x13f4085896d11c2 0xdc02d807881cb 0x252c03d80270a5a) (w 0xcc02d80e50796 0x17c499852d006e 0x79804e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257819062239384),(1,1900759),(4,693275741697817789794676277265),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1080952980809744496),(19,628941246887178012045567860801),(21,53839737680053527868115015603807658009),(22,130868728892618215167950853),(25,628941247735836334075346411617),(26,519972560238955435970054583752681536487430),(27,628941247625155869633089101921),(29,76775312963731281552253111),(31,89070240825351),(43,1188972292932182020),(44,11342643257),(45,628941247588262381485669998689),(46,842266049990860913),(47,1144037463540818073),(48,1499271),(49,128657692844189),(50,756688309946753156),(55,1582216129874555527191914881269764),(58,4787228084364564846807963481251985),(59,1031427130616160389),(60,628941246887178012045567860789),(62,9445723861023887671340),(63,103366241132707),(64,519972559792695372993590763891185938579462),(68,96718751334931471333236768),(72,11474446824332237398038),(73,117110539198617),(74,95668115996806),(77,767592647755690459857965998133),(78,12986944728738331500553),(82,4259869748675968034267925013380245883357102086),(83,1031443076219560084),(86,1008928926708973759),(89,2576145825245948775514051157762080),(90,77380661420844622813020374),(93,75565907353110006476275858),(94,1523770),(96,20741383209188952404685426699574670144533995710796372646166534),(100,12618144956902229598230),(101,37887338790949571963044578887249600576),(103,76775054659769703767113875),(107,693273020434064477219677478917),(112,14647102133782165250066),(113,1445725305884565566),(121,103914385342508),(132,1062977070777991381),(137,1764762774112797123438590556241924),(141,140753059455191),(142,90678180443985650374705164),(143,225),(144,103366241001619),(145,10256777044239291965458),(147,118760142176320),(151,9371810779537410039833),(153,129757137567931),(154,631420150498008126055739801686),(155,963857191877664914),(159,6288096687799387845233118347198519),(160,1080995318115123374),(163,129207985995964),(164,693275741697817789794676293649),(171,139648245416021),(172,628941247772824411011093536921),(175,703177749821822150881258446868),(176,38387564016179101569507369),(182,118209580417076),(184,986391685037916307),(185,314466089639728553464271659033),(187,8265109710211296051296),(193,90673421260580225223573545),(198,77380476912857193003589716),(201,66499000599488434414002316),(206,212522434585259103273066868442397856799337966311882756),(209,693275137234948523123475161108),(215,117658147291287),(217,1720444884227678255),(218,15503646889),(222,864791187838803993),(223,9371954912322102157465),(224,1126025815689494701),(225,1008892082800304153),(226,132505379766452),(227,693273020434064475570141560849),(230,139653278580789),(232,11806208974137992618001),(233,8892398125297182359606),(239,2089113),(244,1013416029299327112),(246,5192853998051396058752934149816464),(248,1008911880453062808),(251,9224457507731145990196),(252,1843413),(255,1927563732809187363),(262,125357210992693),(270,116561117970485),(272,732891939054749633958316810245),(275,108203546837467422882455593),(283,127005875314838),(288,9224398960931426304044),(290,8523373161383003087017),(294,139648245415976),(296,1053962173800874068),(297,127008492937366),(298,10847144907794660253730),(299,619040748924427585253996273818),(300,215421214094099937019488870425),(301,102816619552937),(304,837764099160416317),(305,1040449173949014168),(306,12986944728738331992096),(307,1035923583082487970),(314,125354795245596),(316,9224389970231692001426),(318,633902377990588239813321326773),(324,8265006136212335304729),(330,2292174757820739162940200003551238),(333,234972378682401629920674220171352545369729375154601990),(336,75565981248173237428977708),(339,137454054506653),(341,1049434381964599461),(343,584378427639960483573290868876),(355,102815948365981),(362,17181843671),(364,124825649438156246720266278),(367,633902075796053851399440351440),(368,1031423824832733243),(372,1153061709118038183),(378,479166756170136186004127616116083961135121),(380,33615953909756450349072306871418365109981552033798),(384,18777536198219978954535994059783323665),(387,869292046472691846),(389,1044949476047913029),(393,63473212944551049206940270579064897542),(394,128654404575399),(396,1080969475564863656),(398,8412530538214551486492),(400,1071983719337091241),(410,130857387704486),(411,11437553315291949621286),(416,12752183431),(421,314470017836881974026100383785),(429,12080062489),(441,125908847075476),(446,1153054010523484333),(453,435593334781949794876255679053883240775721),(454,1967609152768379904525398819807257),(456,1892565),(461,1022603762377029074485538250853),(467,255046175868089589565036535849),(476,999917328065290387),(483,2097393),(484,11437247068867953680409),(486,1720444883153936415),(487,129661463554701342867070988),(488,1153061708514549982),(489,864785694038827049),(494,77378373745326065938858118),(495,141297714069532),(496,77380661375804228291485889),(497,1022593785491953434463166013527),(498,851283145990242348),(505,139649319379070),(511,2089129),(512,7084369465202381651993),(519,93695551328666912121233430),(524,89070240825411),(526,38387564232380474274070576),(527,887298196832829572),(528,109412279795844),(529,950348591616016516),(530,1022406185653944452),(532,1459212463857246212),(533,1459221259950268420),(537,9224218813651890339894),(539,1053968221517553861),(541,1026937276964839556),(543,21878194247),(544,12550840468),(546,15436792007),(547,23575750763104378258849801),(549,125354794983452),(551,125908847091925),(552,106389051217823866460577821),(553,11341864985),(560,1040455222940958856),(564,8264889025030240600150),(566,923326993851793540),(569,96718234970215894344990737),(570,314466089897996493940075249693),(571,1148520721598988442),(572,1058434982672908420),(574,128657491853447),(577,11843886117762129264688),(578,837769594772398143),(581,70126110225840184721735812),(584,16175112380),(590,27204004024520708905459735),(595,12147990681),(597,846776246755074181),(598,8191345281056015605917),(603,1513271052884082704),(607,125355600551976),(608,1080987069898653840),(614,1876161),(615,981902380739747986),(623,1080995317913796799),(627,1761473),(633,1053962173263822902),(635,140752455393491),(652,11584834533905108541466),(657,8707908163812835139732),(660,1053962173263806516),(663,17181761751),(665,15237582615369187237914),(679,2576145825246059455978493616521245),(688,118211795853469),(693,106389051204313617468227613),(696,105565196558400),(698,12913153249393756520478),(704,1008928926708973726),(705,1144037465621479582),(706,117662039195734),(709,314466089676631048810945503254),(710,16175112408),(717,3416349),(718,9371986446866886082728),(719,1080963427982352496),(721,2341888177456319063237720373449563555328912622882142683142),(725,963870936712544402),(727,96717644530288698027581469),(728,1053968771944571042),(732,7822234731705210650708),(734,137454792745147),(744,767592647792980344487589380151),(752,846776247359053957),(753,6715385049086065410102),(754,70126220951332925597876389),(756,1067481769177907300),(765,8707903660214080315556),(766,77380661380308376130863272),(767,8449424029661579591720),(769,5071181822745287460322124974366882),(775,17181843625),(777,4766589109642071602924424840478726),(779,1860047126492176426),(783,633902377990552192321987133609),(787,11601929379992339310634340458523466152392068956166),(789,111225861386506195044180016),(790,102816485187732),(792,1010193228233142062752431980610),(794,742798178566723628680788394025),(796,1085496718383685828),(799,8412670144302153113621),(806,125358687567925),(810,125359358738517),(815,7084364968756828586048),(816,1720444883825049647),(817,125354526547992),(818,1616862092798517310),(820,1582191373794258791636246970105860),(821,2097383),(822,2292184663456304623366733671301152),(823,1080995317913796782),(824,1144046262788374702),(825,628946084066479765023238963388),(831,9445858989353808003100),(834,77380476912843997521879080),(835,129757741859029),(837,846776247090651269),(838,1153061707440677054),(840,17248010304),(841,990910679573217413),(842,9445818464106203160752),(843,230905965559902),(851,619040749957517312626110455970),(857,16175005865),(862,815240603533221972),(863,569521637007412607414873399360),(867,21103786506321093292463018965465268249),(885,6936818044362253762588),(907,25390246427773483714920452),(908,14352044320389790793794),(909,118780098020886115820675078),(910,77380513806332145746288692),(911,14647012050793696116740),(912,14093884482798926438459),(913,14610172612439680614406),(914,15089733908562725355524),(915,1067482317055295675),(916,77380624527328981025128476),(917,1035928530884796566),(918,14351918195407746891782),(919,3547417),(920,1445707163338727446),(923,3252489),(924,3350793),(925,15436816583),(926,3219725),(927,1585320401054588960),(928,14462598659850004201478),(929,1878061525001658410),(930,14794640053176776130566),(931,869299743993495686),(932,15089787958356128956422),(933,3481959),(934,3481969),(935,3514711),(936,100616119697552),(937,10367507069172064059424),(938,3252503),(939,1744480360882367976155257424183302),(942,3449113),(943,314470925933212750347397103648),(944,3514649),(945,1013430876733325508),(946,3186971),(947,3219739),(950,3350811),(951,12148121763),(953,3547421),(954,3416379),(955,1148522920890466438),(956,1153051261677510782),(960,3449129),(961,139653614125141),(962,118210385584192),(963,3547433),(964,3186987),(965,51510160895823749418672850371321397252),(966,17181745368),(967,17181745367),(968,9224227824150619988131),(969,3416365),(970,1974488),(971,12961210329505514802765711347068043270),(972,11252865191024542220294),(973,100067638419510),(975,3416373),(976,1720444884228038718),(978,1265545583910117398),(980,3449143),(982,1148522920622030982),(983,3547447),(984,3383611),(985,3219781),(988,14499618272979467206722),(997,3252551),(999,1067481769177907244),(1000,3252549),(1001,3318111),(1002,125354526810136),(1003,1153058958325751965),(1004,1076457628526428294),(1005,774708206148550700),(1006,14610298737421724516418),(1007,96716463925155532466659369),(1008,15053020595190753755202),(1013,3416405),(1014,3449173),(1016,3383639),(1017,17114652897),(1018,756693807639068712),(1020,1144003375592931454),(1022,1892568),(1023,1026909785281298532),(1024,729668911339962396),(1029,3514721),(1030,1035916984536039526),(1032,3416421),(1033,3383655),(1034,3449191),(1035,963859390498111574),(1039,954852191243370580),(1040,810737003167514676),(1041,864780198695960640),(1043,729666712316706840),(1044,742796666782169733297973993489),(1047,105015240040582),(1048,1008895386771816544),(1049,2292184664665230442981362845949984),(1053,106389051208817213404487689),(1054,127008962355364),(1055,594281344819634411846419677316),(1056,1892567),(1057,3137857),(1058,1125988977083465860),(1071,118207701368856),(1074,130299644903468),(1076,1745089),(1080,65894279507321682803384404),(1081,995415926790119594),(1082,8006711177442403483794),(1083,869299743725060230),(1084,137454725931218),(1086,8191345281055680061594),(1089,314470925933212750347397169200),(1090,564532698138107373520033136656),(1105,584378428746742609997659922589),(1107,14496432192),(1119,945850874408271339471099142172),(1124,1053962173263609884),(1138,314470925933212749247818432560),(1140,137454658732236),(1150,945850874408343397065137070124),(1154,70730204146705234585125013),(1166,415961757322706005379592093700),(1179,123314344747336099095494722),(1181,130306759041187),(1190,96717644530288697490612249),(1191,2097257),(1192,9445818460808205050037),(1193,1026915284315185189),(1202,4685968442364189663302),(1204,5071186778737607447326195296411852),(1212,1053963823135326272),(1213,2097381),(1215,71637451769616633211142276),(1219,17181843685),(1220,31060522895136717140375208684317771179810883837972),(1221,2109625633168282999514521567281188),(1223,119311239397460),(1225,103915995889692),(1227,8855234388183685071007),(1231,792315780876008606474164346905),(1233,141301472280660),(1235,17248010336),(1236,76775645036654204836135110),(1237,141295700672576),(1239,71637009191874044136587292),(1241,5192915900191147469159667030270036),(1263,9371761233896812986494),(1264,17181761749),(1265,9224358428539813707933),(1266,12544182333624384331796),(1267,2056318),(1268,3547457),(1269,3833823595328254073033171814187032),(1270,25942680003081725013854013281011702741382419578886),(1271,2109531549725297279084583350206496),(1272,1053968771944571045),(1273,1026915284316102803),(1274,119688341966159519812812806),(1275,3383607),(1277,130857387704535),(1279,17181614233),(1280,2924865),(1281,12617949205),(1282,59485184133954048180597458016432947206),(1283,23575750763100529028571140),(1284,999917878962200774),(1285,38387453349228757064810544),(1286,137454121869525),(1287,3449175),(1288,1144035809843478556),(1289,1144037465621422271),(1290,8113741295008457996234248828452882),(1291,3137847),(1292,1126029663510429853),(1294,117110606307475),(1295,96718234826097956214775833),(1296,106390158035981836896362528),(1297,100065961246871),(1298,1071983720276500646),(1299,15168323771),(1300,3137895),(1301,111225344864159682825420845),(1302,3383679),(1303,9445858993754607157413),(1304,106389051217824416216391709),(1305,995412072324562972),(1306,1080969475564830879),(1307,38387564223370525569056809),(1308,972895731307823254),(1309,19647332212729983858376726),(1310,2892097),(1311,11843246596168608317472),(1312,963857191877664917),(1313,17181761765),(1314,140754603049148),(1315,1153038615212957822),(1316,140753663467736),(1317,9371792765691542872190),(1318,2150158270771006118235229424582662),(1319,17181630677),(1320,1004422574141300882),(1321,15369412781),(1322,3137889),(1323,17181761705),(1324,31132238197548901095252000),(1325,8080520683829805162644),(1327,17181843609),(1328,959366236701114504),(1329,141299324289076),(1330,1657386792259280944),(1331,567045152502920110435027959940),(1332,1062977070778040453),(1333,954858789118541908),(1334,17181843687),(1335,15571099864),(1336,139653614125096),(1337,16174981289),(1338,2629917),(1339,2398355981899217051668),(1340,1876184),(1341,1153058958929789101),(1342,103366240968851),(1343,87971199107208),(1344,12953493652),(1345,2097321),(1346,2629933),(1347,118761685926023),(1348,1876121),(1349,1900697),(1350,137455128248493),(1351,1769641),(1352,1384601),(1353,103366241099939),(1354,15570837657),(1355,1148555360108060892),(1356,1067472971340054592),(1360,8486326525008387784854),(1361,1044961022799683748),(1362,1900737),(1363,1900757),(1364,1745065),(1365,1040450275608510614),(1367,15302557749),(1369,140203907670206),(1370,140754603049180),(1371,12148121764),(1372,140754267250885),(1373,140200014766233),(1374,1044961022799356073),(1375,127008962420909),(1376,99517413482644),(1377,1062977070912282820),(1378,1769665),(1379,15302557876),(1380,17114661080),(1381,1153061707709063373),(1382,837768498280669245),(1383,1153058957856088221),(1384,732891636823294734149783724068),(1385,92918933798936),(1386,1843369),(1388,140200283398294),(1389,1153058958325801117),(1390,1720444883154165822),(1391,972895731307683997),(1394,963870936712544405),(1395,1148555359034204350),(1396,1053968771273293926),(1397,125906229469332),(1399,140204511559868),(1400,9224218816401341014189),(1401,1062977070778040533),(1402,9224218816401340883101),(1403,15495557789980421390368),(1404,11437553315291949621270),(1405,160948829792690201276721635348),(1406,579421832369809290518511001762),(1407,139653010940059),(1408,11806208975238510813193),(1409,1035928530884771990),(1411,111225344855152483302383633),(1412,232759326963668701521337565204),(1413,115457101755155197662519358),(1414,633902377437122862257838407832),(1416,1144042962843959422),(1419,1153058958325850293),(1420,2089176),(1422,121506639339669),(1423,8744765617115316879404),(1424,1876183),(1425,11437445230550160171049),(1426,127008022773910),(1427,1967626490578870498490043366293524),(1429,2629913),(1430,30409457501471250942622144668666896404),(1431,129757876101284),(1432,127007820791892),(1433,1130524467179200717),(1435,1053962173935091798),(1436,732891937394506636878170759173),(1437,104465886945443),(1438,1153042464644759725),(1440,12148121733),(1441,15827743316089871466528),(1442,1130533264211386532),(1443,1067479020399394868),(1444,17114603673),(1445,129757741858980),(1446,9224371956933029716122),(1447,2576106206327918440218564139098134),(1449,17181745321),(1450,1843353),(1451,2097305),(1452,2097367),(1453,140754535039062),(1454,693275741587177865995402526740),(1455,139650057355349),(1456,140750373953600),(1457,17281748935912820717339926705188552712),(1458,96716463925155532466528281),(1459,118209782268051),(1460,2109531549725297279084583215955976),(1461,137454121836691),(1462,1974441),(1463,11843246595068828188704),(1464,125906699329705),(1465,2109531549120834369277268628602888),(1466,116558433919000),(1467,14832828605),(1468,16846201037),(1469,16845357141),(1470,139653278580821),(1471,103915996053532),(1472,1843416),(1473,2097377),(1474,140754535039072),(1475,986407079945846932),(1476,11843273600171770306601),(1477,117110606307481),(1478,17181614185),(1479,125908847075538),(1480,1144042963045359742),(1481,106115020202148),(1482,15101239489),(1483,11437373172956122243097),(1484,128105990455360),(1485,17181712599),(1486,160950341060667706951990509588),(1487,1974497),(1488,11843201542577732378649),(1489,1126004372997906586),(1493,842272647731773588),(1494,19647332235249631732482080),(1495,4543804502870635766708869174321300),(1496,1148555360107987132),(1497,1022608598670688911752587575383),(1498,8707908163813707686021),(1499,131403183644834),(1501,837765198806908986),(1502,1053963821054664758),(1503,140203706294494),(1504,1892505),(1505,76775681943647102010892414),(1508,995415926924345531),(1510,262470492258846274375257702404),(1512,564557484106151359113826828420),(1513,1144019321196298385),(1514,8707908163811694452905),(1515,9445881513952169935035),(1516,9224430487233430511789),(1517,972894630655008921),(1518,1058450378587480221),(1519,8154384221869138354346),(1520,1153061707172241598),(1521,2576145825246207174060566898851862),(1522,17114710206),(1523,141301472165972),(1524,11437373169657520111641),(1526,1071984270166999255),(1528,13208440776058035019814),(1529,12617996332616766644249),(1530,125357211164736),(1531,6287740115727710018373574700695556),(1532,224496517633718386492145986908729745885438107503951876),(1533,116555078352980),(1534,479174069520556074732245631325751803641876),(1535,129757876101325),(1536,12987512183940916641824),(1537,96718751334931471333040153),(1538,140753327579309),(1539,314470926117851349313292787760),(1540,63477776521381144031128456706700746784),(1541,1022439175701061830),(1543,1974465),(1544,14093884491596093202491),(1545,1053962173263708200),(1547,10330573028833030774791),(1548,241),(1551,6936791015609275318300),(1552,6678477995158477955112),(1553,1974503),(1554,314466089639728555113471746068),(1556,846776247359086725),(1557,2576106205723455516897699810164756),(1558,125906699329709),(1559,97019543903250137147949076),(1560,106390158035981287140532256),(1561,96718751334931471333171241),(1562,8264956587270854148140),(1563,815240603533221912),(1565,96717644530288698228932637),(1566,84628054292737532555853841),(1567,31133566412665653113053225),(1571,130306759041136),(1572,17114603735),(1573,1053967671761666148),(1574,1053962173263577112),(1575,71335183677956398759051412),(1576,96717644530288698296041497),(1577,1044962122311327855),(1578,1031449119036588164),(1579,693275741660924309344107044884),(1580,6346436628220253446184),(1581,96716463925153882460987421),(1582,8264956585624875040796),(1583,1126020865739178048),(1584,125907034874029),(1585,103366241001625),(1586,96718751334932021089001513),(1587,467996043429121197601223737376),(1588,124826276785104381853261853),(1590,38387564200829984893755433),(1591,38387564200828335626313769),(1592,128105185067060),(1593,17114661057),(1594,38386973832962032150175769),(1595,38386973832960382882734105),(1596,815246651317002387),(1597,17114636513),(1598,55012803243485373355442204),(1599,8486317514509389709340),(1600,56826192017950459277180956),(1601,8449455562005795930140),(1602,15369773249),(1603,139650057355365),(1604,70126220951332925597876386),(1605,402940849126372731157098446741605405892616),(1606,869290396399902854),(1607,1720444884026662999),(1608,954862638415978580),(1609,2892057),(1610,9408695264887715373203),(1611,8560320693277451124884),(1612,255046175757382102974789427241),(1613,819743653069250706),(1614,583960435153454624953173952919534204821524),(1615,7896071247040891789337),(1616,3712052372729338727740950119317536),(1617,102816485318825),(1619,9224227824150619857043),(1620,122060220833990),(1621,3023169),(1622,990910679707459780),(1623,1153054011127726206),(1624,1031443076219551892),(1625,96718751551107551981854752),(1626,121510531866772),(1627,127008962355369),(1628,9224331403092080894086),(1629,2097365),(1630,139653279023230),(1631,314466089639638481471925583901),(1632,619035913626977496358974627987),(1633,17114611922),(1634,2089192),(1635,140753327587515),(1636,1974504),(1637,31132238211059700178690080),(1638,2292184664665230442981362846007328),(1639,12147990676),(1640,106389051217826615440973855),(1641,12148121769),(1642,17247895616),(1643,9224457507731280207926),(1644,65289927305006456155340949),(1645,8707908163813305188516),(1646,17114529985),(1647,13208440776058035019846),(1648,5152351079170898174805637737177238),(1649,1761449),(1650,98967388602420),(1651,64079451742694310860136532),(1652,1974485),(1653,2576145827663652890332513010057222),(1654,21103644591356310488466182758950109190),(1656,1967621539120760303886273182072840),(1657,17181843669),(1658,15504023768),(1659,15369699497),(1660,17114734761),(1661,17114734824),(1662,1860056472676524094),(1663,539060440898657080717902982357675717820422),(1664,12618144956902229598278),(1665,38387564223371075928965168),(1666,17114603736),(1667,1144037465621504158),(1668,76775054655265005635027096),(1669,38386973864503724363726880),(1670,115758226189219107797663769),(1671,15101075625),(1672,96717644530287598515912729),(1674,96768365985928),(1675,124522938381425169314283545),(1676,23576599340355015929888777),(1677,115759332993861880834859040),(1678,1126032411752628381),(1679,65803276476886850673590164046534123526),(1682,125906699329699),(1683,125359359426656),(1684,96718234826099057001668649),(1685,15503917225),(1686,7822284277342989131801),(1687,1008923978503487577),(1688,1008923970248548377),(1690,9408924972108949668008),(1691,1022608296107134116349730029623),(1692,8117522257818525302825),(1693,1785005566613209172068741805162504),(1694,1022422130317680802),(1696,118761483796564),(1697,314466089897892898503926415385),(1698,140754267111517),(1699,9371810780636921667609),(1700,9482356117299551666240),(1701,141301471936576),(1702,633900864693270662767157354550),(1703,7822284272946888998961),(1704,141298787926060),(1705,1157519670690848817),(1706,141303351328880),(1707,819754649325584412),(1708,9371972910221762240575),(1709,141302277472352),(1711,104466155479194),(1712,986392784616775837),(1713,68915450169053607925415964),(1715,1058449279075770522),(1716,9445746379020078923861),(1717,1616862092597116990),(1718,619039539887927506183302480022),(1719,140754267250876),(1720,17114439868),(1721,160950341060667708600922382361),(1722,1080990369708310633),(1723,115461271246279345634263092),(1726,106390158035979087915786269),(1727,125358688338006),(1728,8855446054062535483441),(1729,8855247895676850700337),(1730,17114603733),(1732,125355600289832),(1733,125356406538280),(1736,6641530463815530348589),(1738,39881383549284934556411373321651183672),(1739,8264956589474239889504),(1740,810733699196231739),(1741,945850874408379425862156034100),(1743,12550840484),(1745,963886882651070610),(1747,6899906537417474195588),(1748,126458065748070),(1749,314470925933212749247818432553),(1751,131956697071669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229c5858a29044d 0x13944b9843112e2 0x24c4a583cb01fa 0x24645e0805f1266) (w 0xcc4b6805b00f2 0xdc01388e10a5a 0xd441e08c6c804f 0xde6ad86ac8067)) (q (w 0xdc01987fd1399 0x23bc02f89410a5a 0x101a013c02712de 0x16e0e78037870e) (w 0x1e62968a8f004d 0x1b9a03dc39f14b5 0x22ea049c4a50946 0x1142072c8f900b6))) (q (q (w 0x16e425540e7947a 0x3ae5498a7d103e 0x75c20580a30b29 0x1654169808081ef) (w 0x15cc668410b8816 0x2bfc5098ba2824b 0x4a635d85030a0a 0x160a096cce31199)) (q (w 0x33f44e34153835a 0x30ec65f87bf138a 0x6462628b86831f 0x6b62d3863d1769) (w 0x26fa11ec2fb11c9 0x2f6a12fc0790d4a 0x32c2140c5250862 0x73c57d80d1014e)))) (q (q (q (w 0x1a8c4eb828111ae 0xbfc2928949042e 0x3ec53340a791ee 0x18242188af30a46) (w 0x244c35189d70c96 0x14944bb8891014e 0x29c67489dc814f 0x1e44e8825f07e6)) (q (w 0x3e43fc40a780be 0x8fc19840e981d2 0x34943fc80f901f7 0x97e5e089da847f) (w 0x10343e1878115a2 0x244c10782f3070e 0x3e43fc876f0652 0x318c46b81cf0656))) (q (q (w 0x29f411f89d706a2 0x73c52c825e81f3 0xe6446b891312c2 0x93407c83af075a) (w 0x25dc4e880a7125e 0x17e02f80791292 0x171c2e1843518a9 0x190416540798c12)) (q (w 0x15942ab825110e2 0x3e608586e2814f 0xb0c0fa81ab06d5 0x5bc03d819500e6) (w 0x155c66088268217 0xb1c0e080770aca 0x2a3c44a40778d76 0x159432786da847f))))) (q (q (q (q (w 0x29346758742849b 0xa0e329832084bf 0x33aa142cb2f1161 0x15cc60442c38ae6) (w 0x1652184c40b0626 0xc12190c54b0962 0x5bc30143058f32 0x9341638bdd1746)) (q (w 0x338c0d7433f8d76 0x17cc503434f868a 0xbe4315863086ff 0x1b621bfc74906fe) (w 0xf5e2a2854d07be 0xb220c9c5570325 0x2fea1efc641054a 0x196c1f9c9b715ba))) (q (q (w 0x1efc5168d4f0696 0x241c1c189b7133e 0x26ea1a5c3231a5a 0x1e8467b89b5048a) (w 0x23ac122cac715ba 0x267c3df8a2d0696 0x34b44838383136e 0x17c35288a90646)) (q (w 0x26ec2ce863e8697 0x23ac53b8ccb0d46 0x28944dd4435927a 0x2b1c50587a10ca6) (w 0x26d412384350873 0xd2c49e8b97175a 0x28b44fb8d4f03aa 0xe0c4db899f0f7e)))) (q (q (q (w 0x22a41918d2d120e 0xfca1a5c05f0d4a 0xe0c4cf87bf145a 0x23944db83231a5a) (w 0xe0c6a7834b017a 0x22a41918d2d120e 0x9421a5c05f0d4a 0x25c2b28a6b0552)) (q (w 0x374314806f0266 0x2e740c18635056e 0x7544cc887b042e 0x267c3e0879302f2) (w 0xc8c6968383136e 0xd3c47540dd8516 0xdb40b780dd0307 0x2f435d8af506de))) (q (q (w 0xeec1e283c3127a 0x353c1a583b30782 0x1a9402f88a9120e 0xaa62f8862681bb) (w 0x1efc51687a107e5 0x17c45482ff129a 0x345215bc6a5136e 0x64c1b880ab0582)) (q (w 0x1b6c320825102de 0xadc475830f014e 0x2bc457a8a6b00e6 0x37435d824d0d4a) (w 0x26ec08c8b308157 0x23ac17f8ccb1476 0x64e49e88a903aa 0x26e4280869d1579)))))) (q (q (q (q (q (w 0x10f43738cdf0ad2 0x146c4dd81290cb6 0x204c51686110136 0x28ec3df810d13ee) (w 0x26e4db81d50816 0x8c42ab88710591 0xac44dc82a10c96 0x330467341298d76)) (q (w 0xb1c35d8557014e 0x65403981f4814f 0x337a039c16f00f6 0x110c4dd865b1ad6) (w 0x15fc0398cd9087a 0x5bc264887d0ad2 0x29c36d864104a2 0x26c176851b0252))) (q (q (w 0x93445483231a5a 0x1aec0558193127a 0x17c35289b701ba 0x26e08c858a80f7) (w 0x24f403d8d2f136a 0x22a41918d2d0156 0x1ee35289b700be 0x1efc5168c1107e5)) (q (w 0x7541918d2d0112 0x20f44dc40a7936e 0x2f2055c20f043e 0x17c454807b014e) (w 0xcfc05e407b8d4a 0x37403d83b30776 0x28b4191824480f7 0x37646585af0f7e)))) (q (q (q (w 0x24f45d682470871 0x353c5ce88eb01ba 0xe1406c81d5120e 0x232c2d787bf145a) (w 0x2ca06ec3231a5a 0x2ac4dd81298552 0x26ea055c99910f6 0x23ac56387a1196e)) (q (w 0x1e7c19280dd0156 0x16bc3df87c1145a 0x3640ea83231a5a 0xab2055c8cb070a) (w 0x96c59d8545028e 0x88c2cd89b902fa 0x2e746b987c111d6 0x34b44838d4f133e))) (q (q (w 0xe1406c81d50646 0x1aec1b7815d06da 0x5f42a282a081bb 0x1f046b9859b043e) (w 0xe1406c8a1f05fe 0x57406e82b10306 0xecc1e0893d06de 0xc8c69686bb0156)) (q (w 0x232c4db88a903aa 0x1b8c32989fa81bb 0x26ec4da8a2d0b4a 0x153c65f8ac70f7e) (w 0x37405e83bb1876 0xc8c696807b1196 0x1a944db805f1152 0x434284814480f7))))) (q (q (q (q (w 0x26e4475834519ee 0x1f0c11182170eba 0x267c6b980d9127a 0x353c46583b30782) (w 0xe741cf80ab120e 0xdd40ea83231a5a 0x2f41dd80a68157 0x17c454807b0156)) (q (w 0x63203dc6a5136e 0x23aa053c6bb073e 0x2ae4838b9d0c1e 0x36435d81d5151a) (w 0x37605388cb070a 0xe1406e839d0155 0x75405388cb01b2 0x1e3c55740a7936e))) (q (q (w 0x1efc5168add136a 0x29c05e83bb0112 0x75403d8be7137a 0x1a9445489b71a5a) (w 0x52a03dc32300be 0xb0c372408980a6 0x1aec56d40a78dc6 0x182c3258cda8157)) (q (w 0x15c39c87e681bb 0x52c05089e5096e 0x1b6a0c1c5110b2a 0x14c016418d8c92) (w 0x1ee03d821c805b 0x64e368878f1155 0x224c05e8001197e 0xcac1d7839903e2)))) (q (q (q (w 0x17c456889904d2 0x2bac44a419580f6 0x1ec02f8899032a 0x1940578456832b) (w 0x2b4a10bc48b0876 0x1f5210ec893197e 0x22aa0cac05f032a 0x11d42b782a910be)) (q (w 0x8b461b8893039e 0x17c4568851114a 0x36ac3698284848b 0xe640f880bd0002) (w 0x9141948375075e 0x9a402f807b1132 0x9160ca805f0faa 0x96e1d78a93186d))) (q (q (w 0x224c23a856f15a5 0x654122889504b6 0x1ec02f88ad1132 0x34bc59087d4832b) (w 0x65602f8195048b 0x30c1008039104d 0xd0c1cc84410652 0xeec44d80bd068a)) (q (w 0x654142c3b30782 0x65602f807b1132 0xa8661b8d250fa9 0x96e1d7825b0655) (w 0xeb420282f3112d 0x8cc41342b786ea 0x191436e42c3844a 0xc9624887d4861f))))))) (q (q (q (q (q (q (w 0x2f465f82d51155 0xc941d783991126 0xc963828285115a 0x22ca1a5c6bb0179) (w 0x1ec44c8195064a 0x146c455419580be 0xbcc65a8c67064b 0x224c44b8d39039e)) (q (w 0xcac1d783ad03e2 0x22521a7c441115a 0xd3e1a783f380b2 0x1a7c35586c91a71) (w 0x99c2ef85db144e 0xd1c45582e70a0e 0x31c2b4856f068a 0x41c23a80170186))) (q (q (w 0xe415081f11126 0xd3c14288ad0652 0x6541a8889b04d2 0xa8602f807b1132) (w 0x1b442b783250d59 0x7c44498d3908ea 0x22b415083af0732 0x17c03d8899050a)) (q (w 0x30c5508b66850b 0x17c12282848543 0x65602f819507e6 0x7da122c08703e9) (w 0x29a20fbc7050e3a 0x80c29488210c46 0x2d1c36d80790aca 0x249203cc8630c12)))) (q (q (q (w 0x342c2b782a902da 0x24b4493891f10c2 0x1e60b78078850b 0x1aec6538ba306da) (w 0xa141d983bb017a 0x249c0ea8511158e 0x1ec0fb819506ba 0x110c68089248553)) (q (w 0x16243734325887a 0x91c2f386530cda 0x19cc49485f304e6 0x4a44958c71064a) (w 0x1f0c3f88a2d0f02 0x247c430894d0f7e 0x360c1ae81d50a22 0xd3e2a2892d04d2))) (q (q (w 0xc0417c825f1059 0xd24494810d0be6 0x5bc1458315168e 0x18a43938ba306da) (w 0x2f435d833f0266 0xeec1e283c3122a 0x151c1a783b30782 0x24b415485450a96)) (q (w 0x246c43081f71b06 0x1ec4938511123e 0x97e0ca835d04d2 0x249c0ea85110509) (w 0x2ff2142c35d00f6 0x1d6c3ae87eb100e 0x4345b1814500a2 0x21044958d6d0be2))))) (q (q (q (q (w 0x9a449385110a36 0x200a154c609125a 0x15bc6be8d6d1766 0x18241548925035e) (w 0x15346c180db0a22 0x249c0ea826906ba 0x2f435d8ac706de 0xecc1e083bb122a)) (q (w 0x22ec2a681c5050a 0x1ec493805f04be 0xb546cd425f832a 0x1f7c154c7bf145a) (w 0xe7c07980bd0776 0x67217cc70506ba 0x744014848905e6 0x1354206840718ca))) (q (q (w 0x166c3f587c302fe 0x36c1ae875b0eba 0x1f44244842a833b 0x1fac68f817f09aa) (w 0x201435089e90ee6 0xb544928d7d101e 0x36c2a6819d01ae 0x218438282f91176)) (q (w 0xd740ea8511123e 0x15a460541d186ea 0x31c4329844317da 0x146c3718d770dca) (w 0x2f46cd83bb0f42 0x2fc07042f9925a 0x5f409283c113ea 0x71c6be8b5d050a)))) (q (q (q (w 0xe7c45d80db0a9a 0x166c3ae880b05f2 0x1f043e187c7145a 0x7446c1840d0f7e) (w 0x9a41ae825f06ea 0x754288891f10c2 0x3860ca807b124e 0x60a0e8c5570959)) (q (w 0xc0c1844183804a 0x2dac410425f8816 0x159429485a7035a 0x6b635d8b470db6) (w 0x102c65982fb0f2d 0x3392180c1d518a2 0xd3e2c883098ade 0x342a202c1d50a22))) (q (q (w 0xd7c18084358ae6 0x27a4205830305f2 0x1014401880f145a 0x754288891f10c2) (w 0x10160bc892d06b6 0x182c02e81d10359 0x37611880dc80bb 0x2b3417d88e502d9)) (q (w 0x17405e80dd11f2 0x15a4496835b11b6 0x176493856f124a 0x196c49583250ce5) (w 0x1efc3f88a2d0dce 0x17447c82fb0816 0xd6c0ea851101ba 0x236c3088927125a)))))) (q (q (q (q (q (w 0x7142028545158e 0x249c0ca80e111b6 0x35f467241ad80f6 0x182c3258bd483a3) (w 0x39426a8427158e 0x203c40289e90fd6 0x22ec06d854d03a2 0x236c1ad8511035a)) (q (w 0x1ec493819501c2 0x6bc2758ce481cb 0x6b635d834506de 0xf041dd8915017a) (w 0x236c02f80e50766 0x101a072c07b01c2 0x75402c87050552 0x1b8c1418d9a8463))) (q (q (w 0x1efc48a892b145a 0xbec4cf86c711ca 0x2f4118892d06b6 0x7540bc839f01e6) (w 0x101a118c37511b6 0x22ec1ad81d1147a 0xdd446d81d50462 0x2d745958d1083a3)) (q (w 0x43406d82fb06b6 0xd1445d88f9125a 0x2f41cf839d16da 0xecc1e083bb122a) (w 0x236c072837503a2 0x1ec02f892701c2 0x198439640e1832a 0x12dc3f287e30f72)))) (q (q (q (w 0x3e609280f881cb 0x5ea118c0a701c9 0x1cbc3b980d700e2 0x1b6435d807c8507) (w 0x103453a817c80fb 0xa2c08e42a9870e 0x47635d836d0db6 0x92c138813b0679)) (q (w 0x92e21988fa8277 0xcf646c8a8d11e9 0x8c21adc24b17ee 0x24c26a89e50836) (w 0x280c118c511182e 0x101628885951862 0x1c6c40e86a10be9 0x9dc138824f0492))) (q (q (w 0x284501814a8493 0x202c0928595080a 0x1f1c51687eb0eba 0x102c3df87c10f86) (w 0x92a050c1d50a22 0x9de46e812585fe 0x34ea202c1d50869 0x1060218041008a)) (q (w 0x28b43f5875d0461 0x30c43df87c10f86 0x271a118c5110b2a 0x289c61185df0772) (w 0x30c06383471606 0xe240bc8107002e 0xbbc17f87450f76 0x8ec25f438986be))))) (q (q (q (q (w 0x8c4628838911b2 0x1cfc2c885690ade 0xe450181d50a22 0x281a1dcc32b0652) (w 0x1b8c2b4838905a6 0x13540128d0b15ba 0x1fac0498c510296 0x201451689e90e5e)) (q (w 0x14441dc8803101e 0xca401c8a0303aa 0x188c18a43898656 0x31c1a38371144e) (w 0x334c42280c3018a 0x18401c83891526 0x28435d832b0652 0x124411d89108713))) (q (q (w 0xb44fb835a8773 0x120424387e90fde 0x1f9c25b846313ca 0x144417782ff0e92) (w 0x1cdc5fb8056805b 0x9437182d30e46 0x52c68c84d48867 0x213c423872f0fd6)) (q (w 0x2a3447a82f10102 0x1cfc2ca802d11b2 0x10ca016c1d50a22 0x24c0a584d50836) (w 0x27dc516872f0fd6 0xb4401880f100a 0xb60ea851104ee 0x357c1b88d3d144d)))) (q (q (q (w 0xe43ed80c5018e 0xb45498ca30652 0x280c35d83890656 0xbfc445402d8142) (w 0x21746518a8d10b2 0x324c0a540818d76 0x28c04f8cf08713 0x280c21a8081005a)) (q (w 0xb60ea85110142 0x29c003c0070535 0x128c32e83210cae 0x1b8c68585730ada) (w 0x27e38286dc8103 0x28645e8947177a 0x1f1c4058a030461 0x28e2888d0b0ae6))) (q (q (w 0x1f8442382990e85 0x1d2448e88e301f2 0xbfc190867b0cfa 0x15cc2b684a305e2) (w 0xa662ca840b1a16 0x12441dc82c91221 0x173c2f7824110ca 0x2941b3828b087e)) (q (w 0x1ea43ba874b1092 0xd6c33487a70f56 0x1f2c2b785730946 0x240454689908483) (w 0x1dac0b382408537 0x128c1778cff0e8a 0xbb460185730ada 0xa6c0ea840b04ee)))))))) (q (q (q (q (q (q (q (w 0x1a846254241867a 0x2124052803508fe 0x1e2c3d387a90eea 0x235201ac5730946) (w 0x211454680a581da 0x1ab214dc0390486 0x244434f870509f2 0x8a410285ab068e)) (q (w 0xcac14d80170402 0x18c04f429b8652 0xb5204fc2431222 0x167c40b82f18e0a) (w 0x2e4083809f0452 0xcf619583290072 0x13544f2841b01c9 0x1d643ad8a2d0fd6))) (q (q (w 0x1f3c19e812316ba 0x1d5414d86b90d6e 0x18417082ff19fe 0x15b425183331842) (w 0x1444685856f0ae6 0x28c601840b18a2 0x9426a40e583aa 0x1cbc3f582990296)) (q (w 0x30ac42788470222 0x128c17f88dd01f2 0x75420585111a16 0x1ec451685a28533) (w 0x14c0a5875913ee 0x4440b38241067b 0x15b428882771856 0xbbc3a2876b1806)))) (q (q (q (w 0x15cc25181d50816 0xd423184b68483 0xd628881d51a16 0xd213bc3b90651) (w 0x4440b38277067a 0x1adc3e780a11856 0x1f9c3b582410d72 0x128c17787490e8a)) (q (w 0x144468585730ada 0x7540518c030816 0x1b8c50b8336806b 0x237418282d305a2) (w 0x128c0728299006a 0x28c2058d0b0ae6 0x16540168a03017a 0x320201ac51103aa))) (q (q (w 0xca466980e58072 0x1412120c32b1526 0x48421088170a36 0x4b6549812d0d16) (w 0x28c60182410069 0xd601680bd03aa 0x2e410086a10ffd 0xb8409183470072)) (q (w 0x434199832b0652 0x9417f80568173 0x1adc3e780a08247 0x1e2c09282778d72) (w 0x1d5405c8123060a 0x9420d87230e6e 0x52c0a284d505a6 0x28b439787eb0dc6))))) (q (q (q (q (w 0x200c407880513ee 0x15cc2518a03006a 0x31442888d0b0ade 0x7540518c030816) (w 0xfa012c02d017a 0xcac3b7812101fe 0x300c012885d10aa 0xb405e81d50146)) (q (w 0x12cc5b7840a804b 0x1594609402d8606 0x191c36e86b90d6e 0x236447a8705151a) (w 0x9dc1254035916e 0x202c41d814a807f 0x28e3e187c70eba 0x28c580838901ed))) (q (q (w 0x75428880251406 0xb044f18c46804b 0x2e635d83d71222 0x65407084d30049) (w 0x369a07bc05f00f6 0x49645b88d901da 0x80413985f31ac5 0x5140868347048e)) (q (w 0x102c3e1875d0f02 0xe4641812505fe 0x49619583290482 0xb1c07680ff0fe9) (w 0xca2125c8b711b2 0x92c5498ca301ca 0x153419582ff01cb 0x3fc4224277817a)))) (q (q (q (w 0x219c16380ed0533 0x3382168c8fb117a 0x26344c082d38a36 0x309408a80330626) (w 0x151c2a5854d05a2 0x51419580e5021a 0x1f0c516875d182e 0x49413b840b0f7e)) (q (w 0x1aec2a681d50a22 0x3fc00e40e5817a 0x2e4163832f18f2 0x39405cc3d71222) (w 0x1f435d87050db6 0x1a072c545017a 0x305c1898657000a 0x24c1e686e30366))) (q (q (w 0x1f0c3d88a2d0eba 0x90461040078f7e 0x3b407f841884ef 0xbfc13b42d19186) (w 0x1c0ea8c510816 0x382003c1d50a22 0x1c142cf42778656 0x1adc3e786dd013e)) (q (w 0xb84030829b0d72 0xbc447e409f8652 0x2d344e3429b9222 0xb8636d8a8d188e) (w 0x228c177c7050039 0x1ae435b8c470dba 0x1b942b4829b05c2 0x52c13583368537)))))) (q (q (q (q (q (w 0xa6c427872f0f5e 0xbb404f803f18ee 0xd7c0ea8c510816 0xfe02f81f1006a) (w 0x28d418b870506f9 0xa6c05881f5011e 0xfc3df8a2d15ba 0x7c40c080ed01fe)) (q (w 0x9041af805f0002 0x3dc072800704ee 0x152c2a685450a22 0x65407080250a8e) (w 0x34da003c05f00f6 0x23cc46e88ed0a36 0x514004810d025a 0x15a42b784d3024a))) (q (q (w 0x196c3ae880b0b26 0x33343df87c30f8e 0x144418184b30816 0x1b6c314854d03aa) (w 0x1b6c05c85450d76 0x2f403e86bb0e0a 0x94c476403f8a8a 0x24086812d11e6)) (q (w 0x1b942b484d3028a 0x28b43ae8add1822 0xc0c20587bf0f86 0x27e2a681d50a22) (w 0x2417e875d15ed 0x2db448840b983aa 0x34405c803519a6 0x1c01f809f0656)))) (q (q (q (w 0x1ec02f80250a9a 0x1e0ca851101c2 0x18401c82031089 0x1e4463e40258652) (w 0xcac062802511f6 0xd635d836d1abe 0x41c47d82390651 0x5e422080c5004a)) (q (w 0x1aec6af836d006a 0xecc1e083bb017a 0x1e070805f000e 0xd64a38cd71179) (w 0x264424886a11109 0x30c45fb846308ce 0x1e0440580930276 0x1f0c3e389f7145a))) (q (q (w 0x37c179840b0f7e 0xfe288840503aa 0x23d445b87050d09 0x2604592898c813f) (w 0x464123824f0492 0x1540a48271021a 0x1e043ae8041007e 0x1444179840b0f86)) (q (w 0x24c5fb403f83aa 0x144421a823081cb 0x3de3e3880b03aa 0x18f432481710031) (w 0xe41008243108a 0x1aec194834700c2 0x45c169893e824b 0x23740948313128a))))) (q (q (q (q (w 0x24c0ea8125126a 0x1aec2a286db021a 0xd1c12e8c7e825b 0x4b45498d570f42) (w 0x305c3df8a2d01ee 0x1f1c40583211862 0x1f0c3ae8145021a 0x4b60ea851101a2)) (q (w 0x31f209dc12511b9 0x4ec5498c7f046e 0x196c1458371018a 0x1b6c3148ccd0576) (w 0x12cc05c80990a8a 0x514086812d005a 0x1f0c3c9875d0296 0x144417d840b0f82))) (q (q (w 0x34435d82b103aa 0x434092412d8882 0x1d742a281450db6 0xbcc20587c301ee) (w 0xac40ea8511013e 0x72092c0d10d76 0x2965498b6d014a 0x29404f80b90249)) (q (w 0x4b401a83290072 0x110406886bb0a22 0x5846928884824b 0xb4454986a111c6) (w 0x28b4020831308ce 0x202c1908c310f7e 0x1d740a281150f8e 0x75428880d10f86)))) (q (q (q (w 0x23b416988f28083 0xfd417382dd050e 0x196c14583710362 0x2c1c66682bb0bd6) (w 0x151408e86db0c52 0xb425980b90132 0x514028810d0082 0x1e4c3ae874d0296)) (q (w 0x102c3e087c30f8a 0x1aec0ea851105f6 0x3440928c250666 0x26445fb40418882) (w 0x52c36c80530e0a 0x28b43ae85450126 0x1efc3e180f713ee 0x75435d82f30816))) (q (q (w 0xe405240998a22 0x2e404c41158652 0x4940208115013e 0x144435d844101a2) (w 0x1bc33c82bc8083 0x37c269802d0b2a 0x1d7460b87c10f26 0x202c19082fb0f86)) (q (w 0x7541bc84070f8e 0x1450a406f8a22 0x2372002cceb0e8a 0x1405c86c71aae) (w 0x1ec40d9832100de 0x28b437183cd0126 0x1f0c3ae8c170f7e 0x101c3e3880b1862))))))) (q (q (q (q (q (q (w 0x160ea851106f2 0x1ae435b81d30141 0x260201ac035128e 0x1c7c037c8e319c6) (w 0x59c2698769007e 0x2b741e680df01aa 0x30c43e1875d182e 0xd9428887c71016)) (q (w 0x27dc19b81fd145a 0x1ec4002803506c6 0x7541bc84070f7e 0x2e40378936807f) (w 0x1dac3b687450146 0xa4c01f811102ce 0xcdc1b1836505ae 0x27dc002803515f2))) (q (q (w 0x2b741e680930f62 0x305c3df8a2d0dc6 0x202c61887c30eba 0x14441bc84070f8e) (w 0x12741b2400583aa 0xccc19580d1028a 0xf3456e8c31000a 0x1ec4516875d1016)) (q (w 0x101c3df87c30f8e 0x144402080bd06f2 0x28c07b400583aa 0x36c2a6805b006b) (w 0x160ea8511000a 0x9463e82030651 0xdb46af8441018a 0x314012403f8d76)))) (q (q (q (w 0x60c26a40258656 0x1d743f688050296 0xbec17987710b36 0x15341c382a902fa) (w 0x357c0ae803f01b6 0xecc1e083bb017a 0x14440708007000a 0x307a002c19503aa)) (q (w 0x17fc25f40078482 0x16422088b701da 0x114c46e403f8652 0x327c42088f28083) (w 0x6d463f405b86ba 0x2b74608805b1526 0xbec20487bf145a 0xd74020832b03aa))) (q (q (w 0x16e1bc83bb06a6 0x1fd4031830f0035 0x3b435c86b70e0a 0x29445b809f11ea) (w 0x1c01f80bd00b6 0xd7419583290072 0x99c4208c9e807f 0x50a02dc01700b2)) (q (w 0x106c0538a070086 0x1354190806b00d2 0x1d7440581b302fe 0x1f1c516859b0fd6) (w 0x10243df87c10f86 0x7542a6843505f6 0x16a037c37b0a22 0xecc17384750ade))))) (q (q (q (q (w 0x41c0618345068e 0xca401c803f02f2 0xd4c1ae80410656 0x1444070805f000a) (w 0x1b445ac4005832a 0x234a01fc3990002 0x2db40da88d5047a 0xdd44c983af007e)) (q (w 0x28a01fc399017a 0x1c7c3a2893701be 0x59c3b4876b0eda 0xd9416b81fd0526) (w 0x2be419b811106c6 0x1b8c618803f117a 0x28b440583cd117e 0x1efc3e389f70f62))) (q (q (w 0xdd40ea8511080e 0x264c1cc80bd0776 0xebc42a88c3118e 0x234c17d875e807f) (w 0x22dc5b681b511aa 0x264c01f835d0802 0xeec1d7837503aa 0x2d9202dc399017a)) (q (w 0xeec0ea8511006a 0x2362049c54d01b6 0x1b4416a409980b2 0x27e0008c9f11ea) (w 0x26403780590732 0x15b42b7809306ba 0x36c2a68d0b0946 0x7c405e83bb00b6)))) (q (q (q (w 0x141d783ad0732 0x65402f851103aa 0x2afc32a400581c2 0x102a050c033139a) (w 0x8b432a40a3985e 0xebc195832918ba 0x15940c640a5919e 0x4564fb83388223)) (q (w 0x9c4123824f02ed 0x1e0408a810d027a 0x38208ac7bf0f86 0x27ba052c005014a) (w 0x308c4e78d810be6 0xd1c173824704ce 0xe408380c3068a 0x2adc3b7832b186a))) (q (q (w 0x476477890b075a 0x289c34f86c90001 0xb9c13386ab0b4a 0x90c1a283470c12) (w 0x41c00b80c3018e 0x49619583290072 0x1b43068ceb139d 0x5fc355816300d2)) (q (w 0x151436882a902be 0x22044c280010dc6 0x1f042cd87bf145a 0x23bc17983870806) (w 0x4941cc89590392 0x474092c1790562 0x47606d81c902f2 0x270208ac1151a5d)))))) (q (q (q (q (q (w 0x4644e78d5b05aa 0x102c08a80a30142 0x1a5417282ae8143 0x1b742b38bdf0932) (w 0x191c35d86b90d6e 0xbb46c08705151a 0x7240bc83ad0142 0x2fda050c8ef01b6)) (q (w 0x268408a8c3d01ae 0x1d743df89f7130a 0x100c0e480db0f86 0x284485838705e6) (w 0x23bc0e4811d1282 0x357c012836c8143 0x2f4012c6bb0732 0xf041dd8941022b))) (q (q (w 0xbec441411d8766 0x242c4e689cf070e 0x4b666981b516da 0xae209dccd31215) (w 0x272c1b886330516 0xca46cb8235018a 0x1dea09ec6bb0882 0x58c12a85750fa6)) (q (w 0x6cc1b286e50522 0xf241b182591822 0x4f40a1c959066e 0x28b43d889f704d2) (w 0x101c3e087930f7e 0x50a09ec3870392 0x2db44e7813d0732 0x27dc096894104d2)))) (q (q (q (w 0x101c3df8a2d0f62 0x273a09ec3870392 0x4ec09e82fb16da 0xe1c3af40a18142) (w 0x273c48589cd05f6 0x23bc5b68cd3036a 0x474050828906ba 0x2940bc81c903e2)) (q (w 0x17c0ca80e1000a 0x2862cd875a800b 0x29626581310a01 0x3861ae805911b5) (w 0x1d5a044c0df0111 0xe54616413b8086 0xfe42688004827b 0x38444c41438dbe))) (q (q (w 0x5261078d9e81c3 0x5860a183bb017a 0x64a0b8c1490285 0x73c69c88af18ce) (w 0x225c44981f10436 0x9b41948ab7075e 0x1b7c02f84d106ba 0x5c40a1820f07f2)) (q (w 0x1b405388b282ef 0x1b440bf898700d2 0x28b4634859b115e 0x86c0e7854d1a72) (w 0x224c0f887bf0f82 0xebc15b80d1112e 0xca41968ab706ea 0x5840a1820f09a2))))) (q (q (q (q (w 0x21440bb8171017a 0xfe436f805f1142 0x34e40c381f08303 0x314405c80f70a8a) (w 0xca4196837501a2 0xfe436f805f09a2 0x14440b08143041e 0x61e10783288307)) (q (w 0xfe1d781f1007d 0x5c40bb81830301 0x1b7c02f83f282ef 0x27a0c0c17707f2) (w 0x134402d84750ade 0x1bc02c851107f2 0xcb40688ab70132 0x11d42b680bd0946))) (q (q (w 0xfe4268832900b6 0xca41d781f10a22 0xfe436f805f0302 0x5c40b08143041e) (w 0x96c10e405b82ee 0x134401f406f912a 0x1b7c02f806f0126 0x2f40bb805b07f2)) (q (w 0x83c194816102e2 0xa8c166403f8286 0x62c2ab80631276 0x1cbc223814a80b7) (w 0x32cc190825f109e 0x754288802d01ee 0x52c09184d480c7 0x203c402872f0fd6)))) (q (q (q (w 0x102c685856d00c6 0x3dc659872d0e66 0x18e28881d5005a 0x75462882b50815) (w 0x14440ea803480df 0x10ac2f9862a806b 0x7c3f7883709aa 0x1f4439e88210506)) (q (w 0x146c4fa8741014a 0x165449284b3052a 0x21846188d7d0642 0x14440ea891f1236) (w 0xf0448a83c50786 0xaa00fc0db0a9a 0x9bc1bf84890fa2 0x52c0bd84d513ea))) (q (q (w 0x1fac3a680890012 0x14cc39787730f0e 0x200c40788051012 0x360c06d854d003e) (w 0x1e4454688bb125a 0x246c43088f9067e 0xf0c28881d5123e 0xdbc0ae8269078a)) (q (w 0xecc1dd89170d76 0x36c2a682a8803f 0x329c03c402b83aa 0x86c494802b1176) (w 0x57457f801f05e6 0xecc36f836f06da 0x7e1dd89170d76 0x51405f81130275))))))))) (q (q (q (q (q (q (q (q (w 0xbcc10882a90012 0x36c2a6819d0432 0xe7c1ce88bb11f2 0x246c430801f06ea) (w 0xf0428881d5123e 0xeec48b83c50786 0x245c1d981ac8013 0xf0448a88db0776)) (q (w 0x267c5958b5c803f 0xe7445d88f901b6 0x24b400f8375073e 0x236c1a28b6d021a) (w 0xf0448b89150012 0x38444c83b30776 0xe2c05c80f68013 0xfe40bc80db0a9a))) (q (q (w 0x28a00fc2690a22 0xc4c39280d5021e 0x17cc3158b07126e 0x19cc31489290426) (w 0xc9417c80890266 0x1d342a285470a96 0xa143f88a2d0eba 0x31c43df87c30f8a)) (q (w 0x360c094894d1256 0x246c43081f7125a 0x9a428881d5123e 0x50c004801f1176) (w 0x1ec02f889901c2 0xfc36f83f909a2 0xbe4382878e8057 0x24a43df8a2d1b36)))) (q (q (q (w 0x3cc1cf821b00de 0x226400f88bb0056 0x50c01f800901c2 0x1b7c02f84d100f6) (w 0x10d4031401f87f2 0x218406d854d0057 0x14440ea891f1236 0x14a42ab807280c7)) (q (w 0xc04176819907be 0x247c43083f90816 0x22ec070889903aa 0x202c1a7407386be) (w 0x83c01680730f8e 0x1aec126851103aa 0x71449680631176 0x2400f88db03a2))) (q (q (w 0x50c02f889901c2 0xfe4268807b007e 0x42c29440738dbe 0x1cc2a281330c82) (w 0x18c45d86bb049a 0x7c0e881c5125a 0x17c44c80e10012 0xfe4268807b0286)) (q (w 0x3e2039c03f0dbe 0x1ed43ba880b108e 0x1c6c0b381fb06ce 0x35465987410ece) (w 0x342c2b68573005a 0x20203cc51103aa 0x1f1c3d88a2d1016 0x75401680790f7e))))) (q (q (q (q (w 0x2f426980d50a22 0x246c43080d100e6 0x7144968063123e 0x384004801f03a2) (w 0x23e40a1805f1132 0x1b7c1fc84d100f6 0xb41804073807e 0x14440ea8435006a)) (q (w 0x151406e8ac6806b 0x247c430835f006a 0x7440e2892d00c6 0x384004801f11b6) (w 0x23e40a1805f1132 0x1b7c1fc84d100f6 0xaa01ac073007e 0x3392015c51103aa))) (q (q (w 0x52c0118a07022e 0x29c427872f028a 0x21842058cb30606 0x236c0ea891f1236) (w 0x1efc51682f88047 0xac2a3854b0046 0x246c4308073006a 0x24b40708511123e)) (q (w 0x50c00481d1038a 0x1ec02f8899003e 0xfc36f83f909a2 0x246c43080a68047) (w 0x202c1908c31145a 0x8c03787bf0f8e 0x7c0e881c5125a 0x144407081430012)))) (q (q (q (w 0x1ec01f889903aa 0xfe436f805f09a2 0x24a410a87248057 0x164c32b805d126e) (w 0x218401584b30d06 0x18c45d891f1236 0x15143e2874d05f6 0x1bc3e3880b069e)) (q (w 0x7440e2892d0046 0x50c004801f11b6 0x3540ea851101c2 0x1ec01f889901be) (w 0xfe436f805f09a2 0x1b6c5a289288057 0x27201ac6290c66 0xac0a580a70612))) (q (q (w 0xc841a78545006a 0x28b43ae880b1862 0x1bc3df87c30f8e 0x7440e2892d0046) (w 0x83c004801f11b6 0x75448d88610286 0xfc07088990a22 0x1b7c02f84d100f6)) (q (w 0x804418400987f2 0xcac1a180390186 0x25041d98329068a 0x1ec00489270782) (w 0xe6436f83f909a2 0x1ec49383bb12b2 0xfe436f800909a2 0x249c0c38142803f)))))) (q (q (q (q (q (w 0x1b7c1fc84d100f6 0x91c23440238012 0xcdc12c8a59021a 0x27dc092894115f2) (w 0x70c06d84030f7e 0xebc05e88cf03e2 0xbcc1ba82690732 0x7c01183ad1216)) (q (w 0x134403d892706ba 0xfe436f805f115a 0x70c01b401f8012 0xe644ac402b919e) (w 0x15443dc40358776 0xa4c15987fb02fe 0x2e5c1b181630aea 0xde06d83c90a32))) (q (q (w 0x1b9401b812d1281 0x27dc3d88a2d0b36 0x268401587bf0f82 0xeb44858375130a) (w 0x7c4778059006a 0xebc0e188cf000a 0xe644ac805f115a 0xfe4268807b124e)) (q (w 0x1600480230dbe 0x236411c82290fe9 0x89411987da8013 0x22da004c009045e) (w 0x41a00fc8df072e 0x28aa011c0390186 0x10ec22c402b85f6 0xde2ad86d4806b)))) (q (q (q (w 0xfe1dd837b0ebd 0xb3c166829f063d 0x23641258baa80bb 0x1294251896480c7) (w 0x1ce4ce806f8942 0x2aa03cc5530a51 0x190403c40818aba 0x1aec602807d1ade)) (q (w 0x22c203cc8f906be 0x1f6459889b0066 0x1904049c5531191 0xe141c1867e8133) (w 0xddc1a5870706ea 0x2046c88078813b 0x156c59e407986ea 0x1b6404c86d6813f))) (q (q (w 0x23546d588d28133 0x5c0628bd0814b 0x18741b880bb001a 0xb046cf40a78ca2) (w 0x190400c80bb0173 0x47c00240a7814e 0x274c6d589d4800b 0x3761d782a681ab)) (q (w 0x37e0e480db0145 0x3de0e480db0289 0xf92014c02900e1 0x1aec2de40f98732) (w 0x42630481088217 0x102087c6b51761 0xec41264041837a 0x48e1bd8258822f))))) (q (q (q (q (w 0x32fa092c497135d 0xec403b41298776 0x16e1d8805a80ef 0x2e72096c3851ae5) (w 0x264c00341438706 0x5161dd818e800f 0xe3208ec11d13a1 0x1c344a8416186a6)) (q (w 0x4b61ac812c82cf 0xb20a1c3570285 0x3346d1402d83ae 0xe406285e2819b) (w 0xe646cf844106da 0xf042428d5f0d76 0xeec08a41718766 0x1e9407b41158766))) (q (q (w 0x314c373417786a6 0x34dc2e885690d3a 0x188c10585b08303 0x61e01c88448307) (w 0xcac54983410262 0x236a0c5c3450652 0x4ea0c6c35d06b2 0x30ca09dc19b017e)) (q (w 0x1142e7418f9712 0x33a44594045808e 0xeb4572832a808f 0xac5f88897048e) (w 0xf8c425882b0e96 0x196c08a88ab1616 0x1aec1028cb88327 0x22746cf8441144e)))) (q (q (q (w 0x2b7c44981cf007e 0x182445741958986 0x1abc0ca81930333 0x1842f882ff0a42) (w 0x11e02381f9115a 0x64e08180f1104d 0x98c0c989eb0655 0x21040fc88ad1156)) (q (w 0x22c461188b305fe 0x11e00288a9008e 0x1b7c1fc8b55004d 0x2252013c04704d2) (w 0x9c00288a91552 0x1b7c5aa81be804f 0x14940fc8158808f 0x9c36f83f9008e))) (q (q (w 0x1724674807c804f 0x1f60808cce808f 0x11e02383911161 0x367c22080f10585) (w 0x338c02c814482b3 0x224c44e8ad5115a 0x34ac359825b02b2 0x22a402388950a42)) (q (w 0x17a013c027000a 0x1b7c1fc804796aa 0x16d2013c027028b 0x86c3198c5b1402) (w 0x358462641598be6 0x1429088a88327 0x66e3888a48832b 0x31320cec6290211))))))) (q (q (q (q (q (q (w 0x16dc324863d141a 0x36ac44e86bb0daa 0x66c2fb88b31162 0x1c1c2ac86a90cc6) (w 0xd5c00288a9013a 0x6760ce8680835b 0xe7c0a381110325 0x10341d981cf1126)) (q (w 0x67441b89e91a52 0x196c6d5889d0d76 0x1445482ff0be2 0x1dc449414786ae) (w 0xe0c1c2889d112e 0x33d4458407786ee 0x22cc0d688ad028e 0x1de33180770b1a))) (q (q (w 0x51e31e85a70d0d 0x1dc2af8555189a 0x65400288a90cc6 0x9c0ca823f1132) (w 0x1de295805e804f 0x9a0c9c0051245 0x10dc2704027828a 0xf601e841e828b)) (q (w 0x65608180f10039 0x6761e08119169d 0x6b64928915124e 0x138434980ef083d) (w 0x6c61798b7281df 0x138a0d9c4271959 0xd4c02040ef81de 0x86c0d8404187f2)))) (q (q (q (w 0xbec111812c8363 0x71606c8142837f 0x26da0e8c0051379 0x27dc57c41d3800a) (w 0x237460181190f7e 0x24b20ebc8ed116e 0x1ec49141f59b5e 0x343439041f78dbe)) (q (w 0x66e28f819a83f3 0x273c094807d11a9 0xbcc0914129938e 0x2704467890b1282) (w 0x1adc35c81448247 0x27403c41458d36 0xcc49e40798e0e 0xdc204ec9bb137a))) (q (q (w 0xd6407041fb8c3a 0x210c60840e18272 0x84e4e089c518a2 0x856179821b16d1) (w 0x26a10cc091172d 0xbec01f409b8782 0x7e61dd81f8843b 0x88e1cb83951171)) (q (w 0x8c66d58c5911c9 0x8de17f812d0895 0x29211ec6a313a5 0xbfc06a821f025a) (w 0x2a9a052c67706b2 0x1447540d58c12 0x7e400289b4847f 0xdd4120c399017a))))) (q (q (q (q (w 0x47c0e9802706ba 0xfe403d81928493 0x8fc12481938dbe 0xbec47a4249823e) (w 0x75467488d918ce 0x63464f88ef075a 0x47c01383f906ba 0x7e44e6424b8492)) (q (w 0x180409482310426 0x1abc08a80bd0c1a 0xdd40138399075a 0x92c1248521023e) (w 0x84e08f8d268253 0x24b4585862b19d9 0x17ac3068c7105ea 0x15bc48d8861123e))) (q (q (w 0x16d2118c2f30436 0x17cc319862b179a 0x8c43548705125a 0x202c06b856b04ca) (w 0x20443ae87810e9a 0x1f0c3e287c7145a 0xbcc20687bf0f82 0xe7c07c88bb0436)) (q (w 0x7e4287856f017a 0x2494494891f1236 0x92c268837511b6 0x4a4109802703aa) (w 0x233206bc2490a42 0x2352118c909038a 0x254c11b8911038a 0x35fa11bc39d073e)))) (q (q (q (w 0xdd411b80bd03f2 0x3624126c02703aa 0x4a4109824b0c1a 0x6fc45b425381ae) (w 0x2f41ce839f11b2 0x23b447888f503f2 0x94c3548705049a 0x9c094821301ae)) (q (w 0x92c124852106ea 0x48e09188ee81af 0x242449f818f0b09 0x121409181f903ae) (w 0xe641d683af017a 0x92408f8375004e 0x71445e41238496 0xe7c118819d11f6))) (q (q (w 0x4a60ea8375073a 0x4a405e81f90c99 0x2372094c02706ea 0x84c09488ed033a) (w 0x9c06b8123035a 0x35e125811f06ea 0x48e36786d10211 0x148406b86090d52)) (q (w 0x9040c940d78492 0xdd4547852103a6 0x4e406b8059023e 0x36544e640d7804e) (w 0xd74357860d0c02 0x35c28d837511de 0x47c0138399017a 0x23d410e88f28253)))))) (q (q (q (q (q (w 0x350a0c7c8d9116e 0x32a42b4818f06ba 0x1b440008cad0892 0x1abc356860d0c02) (w 0xeb406b851b06ea 0x4e41d781f10386 0xeec1fc811f004e 0x4a60948399017a)) (q (w 0x1e3a04ec0050139 0x84c4db818f8246 0x35c0948005023e 0x32ac32d802a833b) (w 0x3e4495892d133e 0x23d20d6c3751252 0x236445b88f1037e 0xec6ba81ad046e))) (q (q (w 0x1b7c1ce839f144e 0x130c01381d501c2 0x2824221823c8077 0x30440b686e50ad2) (w 0x7d462887bf145a 0xdd401d80bd0776 0x33a40ce802701c2 0x47c28d800503ee)) (q (w 0xee06b812907f2 0xc36884491959 0x63c01d8d09149e 0xfe4094800503ee) (w 0x47c01381390dbe 0x345a01dc0d70a36 0x24ac49683c119fa 0x2a3c01d4129922a)))) (q (q (q (w 0xd1201dc0d70a36 0x2b9404782e71482 0xc40178c9681af 0x117422b80af00ca) (w 0x341c5d7402f8862 0x13fc66c8a23036e 0xa2018c4431556 0x38c4a640298e7a)) (q (w 0x74400282ff136a 0x35c10082671846 0xca408a832b15ca 0x241a032c23f0272) (w 0xbcc35d81d1151a 0x31dc0b080bd05fe 0x144da893d0782 0xec0e9819300ca))) (q (q (w 0x9c11f835d023e 0x2be00b82a080cb 0x196c48386330839 0x26e44dd8c9105fe) (w 0x2bc08380051a82 0x2c8442080390bd6 0xca408a832b0d5e 0x8fc01d80270272)) (q (w 0x602057c0650a36 0x25343df89f7145a 0x350430083c105fe 0x1404e89b7127a) (w 0x146c013823f06ba 0x19608f806505e2 0x194057800503ed 0xaaa032c11f07f2))))) (q (q (q (q (w 0xcac3578ae501ae 0xcc4a0409d8652 0x182401740af939a 0x2e84205402f8a42) (w 0x270408e8d811282 0x2ca071c6df0082 0x24fc4a389450ade 0x25345d089c48167)) (q (w 0x103a019c2ff0066 0x276428781190122 0x5c40598033138e 0x10408f81c301c6) (w 0x19401d8521013a 0x19403e80270272 0x26a019c06519d2 0x23bc47688dd0a1e))) (q (q (w 0x344454282b88123 0x2441c880328137 0x9c09c809d0082 0x194290811f0076) (w 0xdbc0d78d6c8067 0xecc1dd80bd0d76 0x271204ec0270272 0x1efc5168add0f42)) (q (w 0x7d401382ff129a 0x2746c580b39a4e 0xec09c8445005e 0x19467480270066) (w 0x2760328391023e 0xf046ac86a31229 0x111401780b30dbe 0x1e5408f818d0122)))) (q (q (q (w 0x9c09c8033013a 0x14843fe80650a42 0x60c1b6403380ca 0xeec05e86bb144e) (w 0xfc05e40918766 0x20c44678205144e 0x70c4e78d81139a 0x1b240d9403f804e)) (q (w 0x814487869f02b2 0x1e84469880d0ede 0xbfc4a687bf145a 0x27656f835d0986) (w 0x1ae43648b330035 0x130c102869f0d6e 0x65404e87fe8167 0x2874081803f0166))) (q (q (w 0x2b7c35683290656 0x148408f82f1004e 0x19401984c30122 0x314067403f8076) (w 0x11ec31180bb06e2 0x4140c880ba813b 0x16c400b800f0416 0x194204ec6bb013a)) (q (w 0x4cc077861b058e 0x289c04e85630ac2 0x35da04ec4c3150e 0x1efc5168c11047a) (w 0x2f40fa82ff129a 0x24401f8d27013a 0x148401d81390dbe 0xcc17880650986)))))))) (q (q (q (q (w 0x148453c8027023e 0x40c3fa403f80ca 0xca41958a1d0166 0x1e82067c5210d5a) (w 0x24404e80bd1a36 0x130c01381390dbe 0x1b2443c8c128123 0x1e3c227855f0aaa)) (q (w 0x33c0c688db0122 0x23bc47988f503aa 0xec0138841007e 0x130c1788521023e) (w 0x273a01fc0650066 0x83c02e4091815e 0x2da40338629121e 0x1541e78b07042a))) (q (q (w 0x274c11080e5012e 0x1e043a6898d128a 0x1f1c4fb8a2d19fa 0x25343df87c30f8a) (w 0x1766ba83f905fe 0x27544a38c3f13b1 0x25142b4813e813b 0x27dc5168cfd0dca)) (q (w 0x1744a680bd0f7e 0xec0b8809d05fe 0x24421e80410986 0x4e436f8d090886) (w 0x2b7c0e182f1007e 0x47c03285210066 0x2be0198b21004e 0x245445e821f0259)))) (q (q (w 0xbfc02e83c11ab2 0x27202ec1d50dbe 0x4a204ec9470782 0x17405e8d99014a) (w 0x11246568563013a 0x2440578b210006 0x10417885210076 0xfc6848443087a)) (w 0x4e408f80650dbe 0x1c033004e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257819062239384),(1,92367500091433),(2,8523522113),(3,99508755431452),(4,815242252061605928),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1080952980809744496),(15,6973684503757633945628),(17,7822162666963474768021),(18,104466155495605),(19,8523358232),(20,14499483153443491807245),(21,111225344864159682825560109),(22,279803768724218858952743911441),(23,1031441425945133208),(24,345765270793846374627075459414253722902680),(25,117659019501633),(26,564565947730748943468252430468),(27,1153058959399854285),(29,12684615745),(30,887299847174111366),(31,100616589271105),(32,100059920670745),(34,196819561537543),(35,17047224473),(43,1188972292932182020),(44,11342643257),(45,8154240093486050418837),(47,139653010686105),(48,1499271),(49,56523960545033497080037404),(50,116559507873857),(55,69824894656591),(57,117656267718735),(58,4787228084364564846807963481251985),(59,139652540924057),(60,1013412732575686717),(61,9371954912322101698613),(62,14295670941),(63,103366241132707),(64,140752589381789),(68,693273021504043192437245681669),(73,8634089657921954873372),(74,95668115996806),(76,633900866279794285930756669468),(77,17946545497778259556877707151080194073),(79,1153045213423829165),(80,2335001),(81,1785012996066870552296478654775316),(83,340322248568307653556906032883339126702236),(85,140752253837469),(86,1008928926708973759),(89,1157543316029743267),(90,77380661420844622813020374),(92,1067455928172126379),(93,75565907353110006476275858),(94,1523770),(96,20741383209188952404685426699574670144533995710796372646166534),(100,12618144956902229598230),(101,37887338790949571963044578887249600576),(102,117661972979867),(106,1876181),(107,963870937316524181),(110,137454054449309),(111,1785062514575357729184924395839510),(112,98960409042969),(115,97019876115810490356604957),(116,9371761230047717007486),(117,7822266263499940503636),(121,103914385342508),(123,693273021504083733080027897878),(124,103916398608428),(125,1031427680908771461),(132,129757741809877),(133,15839273147),(135,140203907580092),(136,1126025814682861725),(137,1764762774112797123438590556241924),(139,137452712206493),(141,140753059455191),(143,225),(144,103366241001619),(145,141302613844157),(146,8744752078817906196508),(147,118760142176320),(151,9371810779537410039833),(154,631420150498008126055739801686),(155,963857191877664914),(157,25994783057009696403808272),(158,125906632220845),(160,1080995318115123374),(161,2398315445104255696916),(162,1130529415317094613),(163,15772459221),(164,12550840357),(169,1144037465621479585),(171,139648245416021),(175,703177749821822150881258446868),(179,1085495068914622645),(185,314466089639728553464271659033),(187,217903138986249722249863176214),(195,9224115219863734206598),(197,75565796681653314102141097),(201,1008922876844171329),(204,128103306002456),(205,132506520920277),(209,693275137234948523123475161108),(215,117658147291287),(216,2109620682314967801158933888106504),(218,15503646889),(222,864791187838803993),(224,1126025815689494701),(225,1008892082800304153),(227,693273020434064475570141560849),(230,139653278580789),(232,1080980467325206593),(233,1008922873287147585),(239,2089113),(244,1013416029299327112),(246,5192853998051396058752934149816464),(248,1008911880453062808),(253,9224439519171696877722),(255,1927563732809187363),(262,125357210992693),(267,4706083593994918269281531493286020),(268,2576106206630961551859265562681366),(272,732891939054749633958316810245),(273,851283146057285660),(275,108203546837467422882455593),(290,8265006132368407511192),(296,1053962173800874068),(299,619040748924427585253996273818),(304,837764099160416317),(306,12986944728738331992096),(307,1035923583082487970),(314,125354795245596),(316,9224389970231692001426),(318,633902377990588239813321326773),(320,125908376854681),(332,75564542176938467574038662),(339,137454054506653),(343,584378427639960483573290868876),(362,17181843671),(364,124825649438156246720266278),(367,633902075796053851399440351440),(372,1153061709118038183),(375,1157514174475042928),(376,1974487),(387,869292046472691846),(389,1044949476047913029),(391,1153054010523623612),(394,128654404575399),(396,1080969475564863656),(398,8412530538214551486492),(400,106389641527145573804253216),(410,130857387704486),(411,11437553315291949621286),(416,12752183431),(441,125908847075476),(456,1892565),(461,1022603762377029074485538250853),(467,255046175868089589565036535849),(483,2097393),(487,129661463554701342867070988),(488,1153061708514549982),(489,864785694038827049),(494,77378373745326065938858118),(496,77380661375804228291485889),(511,2089129),(527,887298196832829572),(528,109412279795844),(529,950348591616016516),(530,1022406185653944452),(532,1459212463857246212),(533,1459221259950268420),(539,1053968221517553861),(544,12550840468),(552,106389051217823866460577821),(553,11341864985),(560,1040455222940958856),(566,923326993851793540),(569,96718234970215894344990737),(571,1148520721598988442),(572,1058434982672908420),(574,128657491853447),(577,11843886117762129264688),(581,70126110225840184721735812),(595,12147990681),(607,125355600551976),(608,1080987069898653840),(614,1876161),(615,981902380739747986),(623,1080995317913796799),(627,1761473),(633,1053962173263822902),(635,140752455393491),(660,1053962173263806516),(663,17181761751),(693,106389051204313617468227613),(696,105565196558400),(704,1008928926708973726),(705,1144037465621479582),(710,16175112408),(717,3416349),(718,9371986446866886082728),(725,963870936712544402),(728,1053968771944571042),(732,7822234731705210650708),(752,846776247359053957),(754,70126220951332925597876389),(756,1067481769177907300),(765,8707903660214080315556),(766,77380661380308376130863272),(777,4766589109642071602924424840478726),(779,1860047126492176426),(783,633902377990552192321987133609),(790,102816485187732),(796,1085496718383685828),(810,125359358738517),(815,7084364968756828586048),(818,1616862092798517310),(821,2097383),(823,1080995317913796782),(824,1144046262788374702),(838,1153061707440677054),(840,17248010304),(843,230905965559902),(851,619040749957517312626110455970),(862,815240603533221972),(863,569521637007412607414873399360),(885,6936818044362253762588),(907,25390246427773483714920452),(908,14352044320389790793794),(915,1067482317055295675),(916,77380624527328981025128476),(917,1035928530884796566),(918,14351918195407746891782),(919,3547417),(920,1445707163338727446),(925,15436816583),(926,3219725),(927,1585320401054588960),(928,14462598659850004201478),(931,869299743993495686),(933,3481959),(934,3481969),(935,3514711),(936,100616119697552),(937,10367507069172064059424),(942,3449113),(944,3514649),(945,1013430876733325508),(946,3186971),(951,12148121763),(953,3547421),(955,1148522920890466438),(956,1153051261677510782),(960,3449129),(961,139653614125141),(962,118210385584192),(964,3186987),(966,17181745368),(967,17181745367),(968,9224227824150619988131),(969,3416365),(973,100067638419510),(982,1148522920622030982),(983,3547447),(984,3383611),(985,3219781),(988,14499618272979467206722),(999,1067481769177907244),(1000,3252549),(1003,1153058958325751965),(1004,1076457628526428294),(1006,14610298737421724516418),(1013,3416405),(1014,3449173),(1017,17114652897),(1018,756693807639068712),(1020,1144003375592931454),(1023,1026909785281298532),(1024,729668911339962396),(1029,3514721),(1030,1035916984536039526),(1032,3416421),(1033,3383655),(1034,3449191),(1035,963859390498111574),(1039,954852191243370580),(1040,810737003167514676),(1041,864780198695960640),(1043,729666712316706840),(1044,742796666782169733297973993489),(1047,105015240040582),(1048,1008895386771816544),(1049,2292184664665230442981362845949984),(1055,594281344819634411846419677316),(1056,1892567),(1058,1125988977083465860),(1076,1745089),(1081,995415926790119594),(1082,8006711177442403483794),(1083,869299743725060230),(1124,1053962173263609884),(1140,137454658732236),(1154,70730204146705234585125013),(1181,130306759041187),(1191,2097257),(1204,5071186778737607447326195296411852),(1212,1053963823135326272),(1213,2097381),(1215,71637451769616633211142276),(1219,17181843685),(1220,31060522895136717140375208684317771179810883837972),(1221,2109625633168282999514521567281188),(1223,119311239397460),(1225,103915995889692),(1227,8855234388183685071007),(1231,792315780876008606474164346905),(1233,141301472280660),(1235,17248010336),(1236,76775645036654204836135110),(1237,141295700672576),(1241,5192915900191147469159667030270036),(1263,9371761233896812986494),(1264,17181761749),(1267,2056318),(1268,3547457),(1270,25942680003081725013854013281011702741382419578886),(1272,1053968771944571045),(1273,1026915284316102803),(1275,3383607),(1277,130857387704535),(1279,17181614233),(1282,59485184133954048180597458016432947206),(1283,23575750763100529028571140),(1287,3449175),(1288,1144035809843478556),(1292,1126029663510429853),(1294,117110606307475),(1295,96718234826097956214775833),(1296,106390158035981836896362528),(1297,100065961246871),(1299,15168323771),(1301,111225344864159682825420845),(1303,9445858993754607157413),(1304,106389051217824416216391709),(1305,995412072324562972),(1306,1080969475564830879),(1307,38387564223370525569056809),(1308,972895731307823254),(1310,2892097),(1311,11843246596168608317472),(1312,963857191877664917),(1313,17181761765),(1314,140754603049148),(1315,1153038615212957822),(1316,140753663467736),(1317,9371792765691542872190),(1319,17181630677),(1320,1004422574141300882),(1321,15369412781),(1322,3137889),(1323,17181761705),(1327,17181843609),(1328,959366236701114504),(1329,141299324289076),(1330,1657386792259280944),(1333,954858789118541908),(1334,17181843687),(1335,15571099864),(1336,139653614125096),(1337,16174981289),(1341,1153058958929789101),(1342,103366240968851),(1343,87971199107208),(1344,12953493652),(1345,2097321),(1348,1876121),(1349,1900697),(1350,137455128248493),(1351,1769641),(1352,1384601),(1353,103366241099939),(1354,15570837657),(1355,1148555360108060892),(1356,1067472971340054592),(1361,1044961022799683748),(1362,1900737),(1364,1745065),(1369,140203907670206),(1370,140754603049180),(1371,12148121764),(1372,140754267250885),(1373,140200014766233),(1376,99517413482644),(1377,1062977070912282820),(1378,1769665),(1379,15302557876),(1380,17114661080),(1381,1153061707709063373),(1383,1153058957856088221),(1384,732891636823294734149783724068),(1386,1843369),(1388,140200283398294),(1394,963870936712544405),(1395,1148555359034204350),(1396,1053968771273293926),(1399,140204511559868),(1401,1062977070778040533),(1406,579421832369809290518511001762),(1407,139653010940059),(1412,232759326963668701521337565204),(1414,633902377437122862257838407832),(1416,1144042962843959422),(1419,1153058958325850293),(1420,2089176),(1422,121506639339669),(1423,8744765617115316879404),(1424,1876183),(1425,11437445230550160171049),(1427,1967626490578870498490043366293524),(1430,30409457501471250942622144668666896404),(1435,1053962173935091798),(1436,732891937394506636878170759173),(1437,104465886945443),(1440,12148121733),(1441,15827743316089871466528),(1444,17114603673),(1445,129757741858980),(1449,17181745321),(1450,1843353),(1451,2097305),(1452,2097367),(1453,140754535039062),(1455,139650057355349),(1456,140750373953600),(1464,125906699329705),(1466,116558433919000),(1467,14832828605),(1468,16846201037),(1469,16845357141),(1470,139653278580821),(1471,103915996053532),(1472,1843416),(1473,2097377),(1474,140754535039072),(1477,117110606307481),(1478,17181614185),(1479,125908847075538),(1480,1144042963045359742),(1481,106115020202148),(1482,15101239489),(1483,11437373172956122243097),(1484,128105990455360),(1485,17181712599),(1487,1974497),(1493,842272647731773588),(1499,131403183644834),(1501,837765198806908986),(1502,1053963821054664758),(1503,140203706294494),(1504,1892505),(1505,76775681943647102010892414),(1508,995415926924345531),(1513,1144019321196298385),(1515,9445881513952169935035),(1516,9224430487233430511789),(1520,1153061707172241598),(1521,2576145825246207174060566898851862),(1522,17114710206),(1524,11437373169657520111641),(1528,13208440776058035019814),(1529,12617996332616766644249),(1530,125357211164736),(1531,6287740115727710018373574700695556),(1532,224496517633718386492145986908729745885438107503951876),(1535,129757876101325),(1536,12987512183940916641824),(1538,140753327579309),(1539,314470926117851349313292787760),(1543,1974465),(1545,1053962173263708200),(1548,241),(1556,846776247359086725),(1571,130306759041136),(1572,17114603735),(1573,1053967671761666148),(1575,71335183677956398759051412),(1579,693275741660924309344107044884),(1583,1126020865739178048),(1584,125907034874029),(1585,103366241001625),(1591,38387564200828335626313769),(1592,128105185067060),(1593,17114661057),(1594,38386973832962032150175769),(1595,38386973832960382882734105),(1597,17114636513),(1598,55012803243485373355442204),(1599,8486317514509389709340),(1602,15369773249),(1603,139650057355365),(1604,70126220951332925597876386),(1605,402940849126372731157098446741605405892616),(1606,869290396399902854),(1607,1720444884026662999),(1609,2892057),(1610,9408695264887715373203),(1612,255046175757382102974789427241),(1613,819743653069250706),(1614,583960435153454624953173952919534204821524),(1616,3712052372729338727740950119317536),(1617,102816485318825),(1619,9224227824150619857043),(1620,122060220833990),(1623,1153054011127726206),(1626,121510531866772),(1629,2097365),(1630,139653279023230),(1633,17114611922),(1634,2089192),(1635,140753327587515),(1636,1974504),(1637,31132238211059700178690080),(1641,12148121769),(1642,17247895616),(1643,9224457507731280207926),(1646,17114529985),(1647,13208440776058035019846),(1648,5152351079170898174805637737177238),(1649,1761449),(1650,98967388602420),(1657,17181843669),(1660,17114734761),(1661,17114734824),(1665,38387564223371075928965168),(1666,17114603736),(1668,76775054655265005635027096),(1669,38386973864503724363726880),(1671,15101075625),(1672,96717644530287598515912729),(1676,23576599340355015929888777),(1678,1126032411752628381),(1682,125906699329699),(1687,1008923978503487577),(1688,1008923970248548377),(1690,9408924972108949668008),(1692,8117522257818525302825),(1698,140754267111517),(1699,9371810780636921667609),(1700,9482356117299551666240),(1701,141301471936576),(1702,633900864693270662767157354550),(1703,7822284272946888998961),(1704,141298787926060),(1705,1157519670690848817),(1706,141303351328880),(1711,104466155479194),(1712,986392784616775837),(1715,1058449279075770522),(1716,9445746379020078923861),(1719,140754267250876),(1720,17114439868),(1722,1080990369708310633),(1729,8855247895676850700337),(1730,17114603733),(1740,810733699196231739),(1743,12550840484),(1748,126458065748070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc478866519bd 0x23741e08b2111ea 0x342421e84430006 0x19401982f1007e) (w 0x9c09c86df023e 0x30c2f68ca08007 0x334c2dc89b91a9e 0x754194832b16e2)) (q (w 0x7440e981930cb6 0x144dd8cc915aa 0x164308803b07f2 0xc55480270272) (w 0xee09085aa8067 0xce00181b50065 0x86201fcad50005 0x46401f81d31a5e))) (q (q (w 0x16449e89b50782 0x1401381390006 0x2aa400140278066 0xe0018ce3004e) (w 0x1b6a013c13b02f9 0x2882019c6bb0732 0x804572403f8a1e 0x4c005882680bb)) (q (w 0x24631d809280cb 0x242049c6c303f5 0x1b5c36c8d6f0102 0x18a040c70b0d76) (w 0x22dc47b8c950012 0x1bfc16a40098446 0x2411186ea80c7 0x1b0431688d68013)))) (q (q (q (w 0x2761a289348123 0x3b459d80ff08d9 0x22444a488d71622 0x1b0c362809111ee) (w 0x16400f40918d82 0xe4194401f86be 0x314103831508f2 0xdbc1b6832b0686)) (q (w 0x7e1a08091003e 0x1a7a048c05911ed 0xdb42678bb70416 0x1b046b08ca70dde) (w 0xe410087f8814b 0x31607f80fa815f 0x3fc63e83411089 0x38e29f8a50819f))) (q (q (w 0xd1437884fb0d59 0x183423d866e81cb 0xba40db85d90b02 0xd1437886ef0d56) (w 0x290419640ef8686 0x1aac30f827b0af6 0x1c045c140fb8e02 0x4563068cfa820b)) (q (w 0x2cda08ec5171619 0x18ec59b41298aa6 0x43c6b786d71792 0x24944ab86f90732) (w 0x6c353412d8d6a 0xecc031812c8267 0x15f43108132825b 0x1bc43778d6f0db2))))) (q (q (q (q (w 0x15340be413386da 0xe6437b81328277 0x24b44e3895f0267 0x4b61d986b5025a) (w 0x1b641b6861d0251 0x1bec1cc8d6f0dae 0x1ad41d981328253 0x18845e48b36827f)) (q (w 0x1bdc5f28d710db2 0xecc09f839906da 0x14a209fc0bd0d6a 0x1bdc6b886d717ae) (w 0x267c51e8a3082b3 0x5641cf80f91176 0x1bdc37885690afa 0x245c1d98ae7124e))) (q (q (w 0x4b435a813f124a 0x4cc0948d2e81f3 0x249457389268253 0x3e428880bd0252) (w 0xecc26881390d6a 0x4a6178894681f3 0x4a4072c6f701c9 0x13ca094c00316f6)) (q (w 0x35c4096c6d70c32 0x27a44cf88fb075a 0x15a42be8591101e 0x1bdc5f286f11a9a) (w 0x2dec573894103aa 0x86c13941338006 0x394099413f8be6 0x4a60018b7b0252)))) (q (q (q (w 0x4a2013c02701ed 0x24b2094c3b3076a 0x3cc6a2413385e2 0x24a46ba802b0b22) (w 0x1e3c297874d1016 0x360c68887c50f8e 0x7540018b7b19ca 0x11cc01341618cee)) (q (w 0x203c4f4872f0ee6 0x22ec06d854d1462 0x1bc4329856902c2 0x247c1db86f717ca) (w 0x249c09981d5076a 0x2dec57380f90252 0x1b52013c3b30006 0x1ab435585970d12))) (q (q (w 0x1be437786f101de 0x4ce0018b7b0253 0x1b5407d83ad12fd 0xcac196800d002e) (w 0x290409b859705d2 0x1aac3788343036e 0x1bdc1a280ef0d5a 0x249449f8133001b)) (q (w 0xc09c8b7b004e 0x9e07c83b50766 0x3be57380e51281 0x2dec0778b811a5d) (w 0xed401385090a22 0xc268813901f2 0x5c13c40278766 0x261c4a140ef8412)))))) (q (q (q (q (q (w 0x4644a386f70d42 0x3ee1d78d6881f3 0xed405e83990101 0x2c22040c8bd11aa) (w 0x204099c1c901b6 0x1bec37880fb0ad2 0xecc0018b7b0a1a 0x199c35085e88103)) (q (w 0x43c37786d70aae 0x2920b0c3af0df2 0x1b5c05e8557188e 0x251c6aa83b50fae) (w 0xecc26883af02c2 0x93c19d40a596f6 0x22f44698cf9116e 0x2c243fb80db0f5e))) (q (q (w 0x2acc378856909e2 0x2dec28683b30df2 0x15a459341618006 0x355446a86f101b6) (w 0x2940e18161139e 0x13ac0018b7b0102 0x133a040c0f90766 0x5c104869f0a7a)) (q (w 0x4a2052c2e904ce 0x340018b7b09d6 0x13ac1d981390102 0x2ef2040c00316f6) (w 0xebc3eb86d70c32 0x4b66b7812c81f3 0x19bc043852703d9 0x11840b0c6770272)))) (q (q (q (w 0x2ae42ad86d5091e 0x1bdc07c83f909e6 0x2c620b6c00316f6 0x5b430c8ab50b2e) (w 0x724286814b00a2 0x1bdc07c88bd01b6 0x5820b6c00316f6 0x1864279848f0fe6)) (q (w 0x58637b80f90daa 0x1a403681630c25 0x156c0bf817d09e6 0x24e42cd81610a8a) (w 0x23ec07c88bd01b6 0x1b637b812d075a 0xedc036875b02d9 0x1a340968399017a))) (q (q (w 0x684021808107f2 0x724378810d013a 0xecc5f280f9117a 0x4640018b7b0dee) (w 0x23ec1d68a7a8087 0x203c4a189e9133e 0x10c4a084510d42 0x1bc42b480f9117a)) (q (w 0xecc08c86f717ca 0x10e040800316f6 0x14fc6b7862111d1 0x1b66af839906da) (w 0xed407c81331179 0x1bbc2b4806d017a 0x2dec28683b30de2 0x4ea021c0430006))))) (q (q (q (q (w 0x75406d80f70142 0x3437b804280db 0xecc09c80810cee 0x10e0018b7b09d6) (w 0x155c040c61911d1 0x1bbc3eb8d6f0dae 0x20436b409d875e 0x1b645f080819ade)) (q (w 0xe7c15340a18dde 0x1fdc39780f71176 0x1bec378856917e6 0x4640018b7b0a1a) (w 0x2ac2ab815881f3 0x2c9c06d88bb073e 0x2dec37b86f10ad2 0x3e449381190006))) (q (q (w 0x10c1d983b5122e 0x2941a440f9804e 0x31ec56340a58de2 0x4b6013804309a2) (w 0x4ce32285651569 0x24b4052cab30149 0x4341d986f709d6 0x2fe4108811282b3)) (q (w 0x245c0798629076e 0x12cc05586d90daa 0x16442c985450a8e 0x1d74405808904ca) (w 0x1f043e187c70f26 0x14340ac82ff081a 0x1bc42b4891b123e 0xecc0018b7b0dee)))) (q (q (q (w 0xffc46d892703aa 0x134407c8915025a 0x2260bc80270086 0x14a42ab8caf158d) (w 0x134449686670266 0x1032055cbe50dee 0x22405582ff0e62 0x1bdc37885690a1a)) (q (w 0x7541d9800316f6 0x4b41ff88db124e 0x292044c0270086 0xecc0018b7b0dee) (w 0x13ac07c891507fe 0x296013804309a2 0x2ae6c180e71a21 0x2ac052810d1611))) (q (q (w 0xffc04488bb01b6 0x15a4096892703aa 0x14341d986f70de2 0x9c021800316f6) (w 0xab41228196804f 0x71c25987528087 0x29637b80a08113 0xecc0018b7b06ea)) (q (w 0x4a40064027804e 0x1041d980e5001b 0xc09c802716f6 0x2eda013c02701c2) (w 0xe7423b8137002e 0x2b6405081af036e 0x39637b86f117ca 0x2c42013c6a5004d))))))) (q (q (q (q (q (q (w 0x35bc36b85530e4e 0x1ca2073c3990db2 0x3ce1ba837906f6 0x3e6013800316b5) (w 0x5f2089ca710d55 0x1b6a094c1c901b6 0x4b646b8a11075e 0x31404d863313ad)) (q (w 0xa943fc89131aa6 0xcbc588820f0406 0x269c65381850aca 0x2f246af87051aaa) (w 0x3161cc836d0516 0x13542398a1f1a31 0x1d743f687c10296 0x56609487710b36))) (q (q (w 0x151406288d701b6 0x2f46af803302ba 0x25241da83bd077e 0x26c41d983f91a8e) (w 0x9c3828d5516f6 0x3e44d3851103aa 0x338c00041618006 0x4e436d83af03e2)) (q (w 0x58e0128b7b09a2 0x1b4419480af0655 0xd141a1813102c6 0xecc1fc870702c2) (w 0x3e401380031392 0x25845ec891282c3 0x156c1bd83871622 0x1b6c4e8812d0aa6)))) (q (q (q (w 0x614195412d86ea 0x28d416741639abe 0x132c21181750472 0x328c3c8851b0a02) (w 0x159c1c384991226 0x288c57f816311ae 0xed44b08d5f1792 0x13441fc81391292)) (q (w 0xdd436d89c91122 0x2dec0b0812d0b0e 0xc01387050766 0x4c4057416d81f2) (w 0xd14194832b0686 0xecc0b0837502da 0x2d7c01380031392 0x26a057c0270006))) (q (q (w 0x193c4898d530292 0xdb43938b110516 0x25241da80bd1ac2 0x2dec1d983f91a8e) (w 0x1c146aa86cf0c52 0xc07c89a7004e 0x48410080ce8263 0xca41958343019f)) (q (w 0x235c09881498666 0x2bc3678b7b0766 0x4c600180f9004e 0x2f46af815d02b1) (w 0x25241da83bd077e 0x26c41d983f91a8e 0x14440ea8003004e 0x20acc54d01b6))))) (q (q (q (q (w 0x7c40ac80250316 0x1c146aa813102f2 0xfe409c89a70e0e 0x27245bd83b309a2) (w 0x3e405786cd0d9e 0x367a098c003004e 0x4445be415993be 0x25846b087271622)) (q (w 0x2dec1d98949076a 0x235c0a48003004e 0xc0138b7b0766 0x244c05c836c82c3) (w 0x5841bd838712c2 0x1b3c5bd83b30262 0x3e40018027015e 0x2be013800316be))) (q (q (w 0x2d7a07cc0510615 0x4c65bd86d7075e 0x48401c80ef08f1 0x2524194832b0076) (w 0x155c4b08b11076a 0xebc36d8565018a 0x22441d984d10272 0x2bc09884eb16f6)) (q (w 0x9c5af8003004e 0x48426740c58006 0x155c588861b0d3e 0x2d7c1d787d71ade) (w 0x2bc2758b7b09a2 0x9c00188d7018a 0x244c10d809a81df 0x44432782ff13ae)))) (q (q (q (w 0xa2c0ac8b1111ee 0xdb43938ca702de 0xea04dc6291abe 0x2524194832b019e) (w 0x4e404d8961076a 0x35545af88d70766 0x3bc36789a70e0a 0x2bc2758b7b018a)) (q (w 0x26e013800311ae 0x23dc062c3af1495 0x235c04d835d025e 0x26e001802707f2) (w 0x7fc5a9821111ed 0x1a435089ed13ae 0x166c094817f06c2 0x91c07b875b0ec2))) (q (q (w 0x25241a28343021a 0x258448983b7076a 0x223c1d98399075a 0x143401389951362) (w 0x36c0e48003015e 0x46403640cf8136 0x357c012815d1292 0x143400180270766)) (q (w 0xcaa036c09b015e 0x25241a283290046 0x1b4011c961076a 0xecc00184d10272) (w 0x3be04d8179004e 0x446001802716bd 0x1f0c086875d01ed 0x244c4a4899f068a)))))) (q (q (q (q (q (w 0x3bc4b083ad076a 0x1c146aa811100da 0xc01383b3134e 0x1b604d80af0a1a) (w 0x3bc4e880e70045 0x2dec1d984d10272 0x26c0bc8003004e 0x15345c2402380da)) (q (w 0xc0138023019e 0x9c5af806d0136 0xd7404840238006 0x9c09c802300db) (w 0x126c02140238006 0x1b6c58880ff1852 0x58c311820b084a 0x5bc0b5836d144e))) (q (q (w 0x25846538d5f019a 0x13441fc8949076a 0x2dec15388910766 0x235c5bd83b30292) (w 0xc013813916be 0x8c1ba80af09d6 0x5ec01487408087 0x151419084d50112)) (q (w 0x26c444786db025a 0x357c0ae80db07fa 0x2a344ee8ca311ee 0xdd45bd83871226) (w 0x1fac2cd83bf077a 0x3dc3ae88070eb6 0x258401289490232 0xecc1c2892f06f6)))) (q (q (q (w 0x14340218003004e 0x2e401183fb015e 0x2584497891306da 0x10c1bd8385070e) (w 0xc0138b7b0766 0x22011c02306ea 0x35c13340098562 0xcac1018298804b)) (q (w 0xe5c1b68ca70652 0x9e03086c107ce 0x249a014c0231645 0x35c404c40438d4a) (w 0x22637d89931172 0xe9c40684210bf9 0x17a400c801b0f9e 0x155c31d8c130022))) (q (q (w 0x4cc08786d719f2 0xebc33b86f919ae 0x1b5c31e88e88123 0x1f5c2ab83af1ade) (w 0x2d0a04cc00316f6 0x26e37687c70ad2 0x7542888619080e 0x8c04c89cb1896)) (q (w 0x15141d78d6f0dae 0xc5bd87d70aae 0x1bb44fd80ac8133 0x186430d89d917ca) (w 0x311c4888651074e 0x2b62d9894711ea 0x144430c809b133d 0x23bc609812503aa))))) (q (q (q (q (w 0x26e2a2800316f6 0x2be4a083a71399 0x1f1c40585110b21 0x14bc05781d51a22) (w 0x1bb40dc85690b02 0xac4328861917ca 0x16cc0018b7b0046 0x144460040af85fe)) (q (w 0x202c34086530dda 0x34443e287c70e9a 0x17cc0578b1f03aa 0x2a0c056809b05fe) (w 0x15142ab86290132 0xebc3eb86d71ade 0x8c0018b7b0122 0x2660d583f08123))) (q (q (w 0x24608f86f70121 0x1bb434f84f70b01 0xfbc47480810c36 0x1b5c6b780a10aae) (w 0xebc0018b7b0fae 0x24608f80910dee 0x159c29a860104f9 0x9f204dc6d91ade)) (q (w 0x15142c886010ad2 0x26c1cc83ff0002 0x1aac20387c71016 0x7c45bd84d1022a) (w 0x70c28883f90272 0x1bdc0018023119e 0x3312048c11f0122 0x244563809b8c12)))) (q (q (q (w 0xf9c072409189a2 0x1a7c27a8580815b 0x23a4040861b0dda 0x15942ab83ef0dae) (w 0x3ec3eb809d075e 0x1640708b19116e 0xd74001813916f6 0x24637b80910082)) (q (w 0x1b6201bc645006d 0x154c264854306d2 0x2b9c27583eb026a 0xde01b857907a2) (w 0x1b5c2d083990131 0x2efc1758141089a 0x145c08e811b15ce 0x2efa04cc7010af2))) (q (q (w 0x15e408e811b0bae 0x4640bb409d8e02 0xcb205cc023015f 0x5c0078201020e) (w 0xd141a383ed04ce 0x2bc3528924801f 0x101a057cd310046 0xbfc66540cd947e)) (q (w 0x9f42b480cc819f 0x2d62066c54d0dee 0x2e44e040d78dee 0x271a072cd311282) (w 0x392073c9470172 0x35c69884d1019a 0x2440e48105022a 0x2bc3cd40cd8046)))))))) (q (q (q (q (q (q (q (w 0x41404880d7019a 0x33637b866a815f 0x13ec13e40af815e 0x16c466140ef8d5a) (w 0x4dc23d853d002e 0xfbc00786090b02 0x341ff8cc504fa 0x134409c8b7b0dee)) (q (w 0x414001809102f2 0x334057811501ae 0x194c40985ca81f7 0x37c37687bf09da) (w 0x360c2f885690806 0x24ac49688db0156 0x2dec02186f7124a 0x8c69883ff0006))) (q (q (w 0x41408a80fb01ae 0xc6206fc0910392 0x12bc05b8ac30c96 0x19c2138ac700a2) (w 0x5fc26a814b0b2a 0x166c3f5875d1016 0x1f043e187c70f5a 0x15a420186010de2)) (q (w 0x24940558d8301be 0x10c2a686a510c6 0x3ec5bd86f707fe 0x2bc06b8d31022a) (w 0xfe409c810503e2 0x7240bc802309a2 0x10e001809101b6 0x134400786f701dd)))) (q (q (q (w 0x3840318c4902f2 0x10c02c80910082 0x2007c8410272 0x2b41f785810a6a) (w 0x2dec37b800d04fa 0x13441fc810503e2 0x104070800f022a 0x16404881790006)) (q (w 0x3606681390086 0x3e280873b0a0d 0x18bc14786590c2d 0x1ecc3dc80710856) (w 0x15c50387350e7a 0xb426a85310042 0x5fc518814b0346 0x26c406d854d0276))) (q (q (w 0x1efc001800d132a 0x1d743e087eb0b36 0x1f1c40583210f86 0x14440ea8023080e) (w 0x235c0628b5e8043 0x30644ee82690042 0xc006811f13a2 0xb602d86da8043)) (q (w 0x276c4e4859d16f9 0x27dc4a48029172e 0x75401184070f7e 0x47c4e8802111ee) (w 0x2df2014c003001a 0x8040c340439642 0x484194832b0076 0x196416c4051875e))))) (q (q (q (q (w 0x1cb438c8169052e 0x91c4c487cd0eca 0x2cb40cf80bf0d42 0x4ec22880f70ad6) (w 0x14446b80db0a9a 0x322c02a80431392 0x223c09c8b7b0052 0x1efc4ca88911362)) (q (w 0x1d743e087eb0b36 0x202c19087c30f02 0x75401184070f8e 0x8447b82ff0a22) (w 0x47c4e88c1913ba 0xc5af800d0006 0x4e4006806d001a 0x8c051400d8006))) (q (q (w 0x1bb2010c11903aa 0x35c2c080298102 0x155c15380a507d6 0x341ba86f70db2) (w 0x244202bc00316f6 0x16e62387cf0c76 0x202c2c885690051 0x16c17f840b0f8e)) (q (w 0x49458f81d50a22 0x8c02b80bd06f2 0x1b5c2a28d7107fe 0x1b642ab82a702f2) (w 0x2dec00683750dee 0x27404c40298006 0x9f201bc6f7006e 0xdc16a85670a6a)))) (q (q (q (w 0x29a01bc6f70a5e 0x35c45cf8c7b0aa6 0x15e37b86d70db2 0x8202dc0e5119d) (w 0x22f446a88cd05fe 0x8601483ff116e 0x18e46e80b911d9 0x1d7426a80f90295)) (q (w 0x12bc3e087c30fd6 0x18c17f88330816 0x34402d802101ce 0x5045d586010bba) (w 0x82c1568a8d0582 0x1bb451383710ca6 0x11ec29a85370a76 0x15c0e185671a62))) (q (q (w 0x2941f483e7006e 0x8c26883f90272 0x1b642a28d7107fe 0xdd437b86d70c52) (w 0xa40018b7b001a 0x17246388cc48043 0x2a3437683e90282 0x159c47c853517c2)) (q (w 0x8445d8079070e 0x1b5c36c8d7109a2 0x2dec00683750dee 0x1bb2010c0290006) (w 0x17cc29a840b0906 0x234446481c305fe 0x190404488b711aa 0xde41bd8a8d14f6)))))) (q (q (q (q (q (w 0x8c05e82611b32 0x18a436c8d7107fe 0x341ba86f70dae 0xa6014800316f6) (w 0x8601486a50041 0x261f38009003d 0x2405e8379000d 0x1ad41f380a4800f)) (q (w 0x384003837b017a 0x841a9835d0082 0x341ba80030272 0x1f5c5e186d6800f) (w 0x26a2004c7051a3a 0x1a745118c891ace 0x110c28d803119c2 0x2e5c4ed89c90c02))) (q (q (w 0xfe409c8949019e 0x1efc4fb800d06ea 0x277417f80230816 0x1c4e881d511ee) (w 0x10c028401f8006 0x374004801f0043 0xdd409c8b7b018a 0xc0038891001a)) (q (w 0x3fc07687f8803f 0x244c09e8b7c8053 0x7c46b800d070e 0xb200fc0070006) (w 0x32242f28ac11276 0x110c018869d0992 0x27244ed851b0c02 0x4e44a48b97019e)))) (q (q (q (w 0x3741bc891307f2 0xbfc20587bf13ee 0x8c1ba80091aaa 0x2dec07989a703aa) (w 0xdec46b80c511ee 0x1c006801f12c2 0x224409c80210006 0x25845bd837b11ae)) (q (w 0xc003800d003e 0x26001800716be 0xa4489838711ad 0xca41958a93045e) (w 0x241ae812f11ee 0xc0068375000e 0x1ad454b400787f2 0x243bc89688013))) (q (q (w 0x2b2c35a86df0c86 0x1c54188ea8013 0x32ec36f80071346 0x26cc36b400d8dee) (w 0x26d200fc3b1022e 0x323402f402196b2 0x8041a1402383ce 0xc38488fe8053)) (q (w 0xc617b813e805b 0x2a6201bc0f10cbd 0x10636e86d90d72 0x13644bc86b70d3d) (w 0x10c66a80408087 0x1461c889728083 0x3f457280b3149d 0xe407888230402))))) (q (q (q (q (w 0x3040358bf680af 0x27dc3c98829057a 0x16e1c0877d0efe 0x6f402d8ad100a1) (w 0x259c4b180571266 0x25c4319889f10da 0x23fc02088e107a6 0x8b41148327040a)) (q (w 0x230401c80f11046 0x34407e80370202 0x1aec36c4037841e 0x11bc23d865080a3) (w 0xcc35d80bb00af 0x19dc08080371296 0x8b410182050082 0x3c44118229064e))) (q (q (w 0x208c10280430072 0x2462019c03901e2 0x279c62f40378d46 0xce01980368083) (w 0xce01980d512e1 0xc4df80071169 0x10e06d8c56806f 0x2efa012c02515c9)) (q (w 0xe1c206405b8aee 0xe4c6634063839e 0x16c26f868c80cf 0x1ae00189a280b7) (w 0x1a7c4f885bb0db5 0xfac58e847b0a82 0x1b041b683710176 0xcac1948a7d18c6)))) (q (q (q (w 0x22c0f98a7e80db 0x211402580490106 0xcac01c806d0406 0x2d246318a7d0652) (w 0x1b636085c907f2 0x11a038cb990d55 0x2382023c52d1632 0x1c203cc453037a)) (q (w 0x1ec4bb407199aa 0x22625d82de80f7 0x10c3ac89f70675 0x2452440438232) (w 0x25e427440098c0e 0x2bcc551863d0066 0x25e45c740338862 0x1824019869d0b4e))) (q (q (w 0x1b7c290807a8067 0x12242da40918b0e 0x138204cc637057a 0x4400c841f0846) (w 0x326a04ec47d0036 0x2bba052c14d0186 0x7943a340a78d6a 0x17ea055c4170826)) (q (w 0x1c044ff40ad8b4a 0x8e4114880c815f 0x2034549872a8167 0xcac53e8039029e) (w 0x77c4ed40b78652 0x25cc00388b10006 0x2ee37b8cba8173 0xe944b9800313b6))))))) (q (q (q (q (q (q (w 0x26ec1d280b8817b 0x1c244b940bd817a 0x1a7c37489db0006 0x8142d584c3149e) (w 0x3f440680290402 0xca41958039143a 0x48443a4029817a 0xcac19488d318fe)) (q (w 0x2fe05e86ad016e 0x30c1a3827b0e55 0x2dc05f8179020e 0xcac01c86ab0d5a) (w 0x1c2401480bd0652 0x22c405b8b18817f 0x25cc001800713b6 0x2f401489bb017e))) (q (q (w 0x1c3c2ac8b168053 0x2f63848412816f 0x22c405fc1510d59 0x9fc35540c186aa) (w 0x104406088f3018b 0x3e00789c48183 0x2fe1958411017d 0x41c18d855f061d)) (q (w 0x3a059c0390166 0x28744dd800f82e6 0x7bc0a9808f0166 0xf2c05880a5139a) (w 0x2ce4588029128a 0x124c4f98763020d 0x156c04f86dd0c92 0x30401c869b0166)))) (q (q (q (w 0x1ad44a283290656 0x2ba4014841113ce 0x257405f86b70d72 0x3140bc80bd0d76) (w 0x27e05e84110652 0x26ec2c1800f1399 0x234c03e81d903c6 0xf2c05f88b1013e)) (q (w 0x3044f386b50d72 0xca434d80a5017a 0x251435d895d0656 0x1a844dd400f8052) (w 0x2963848414813f 0x40c198400f801e 0x2874549880d0466 0x2ba431d831a8167))) (q (q (w 0x35bc0f78555011e 0x2c405b8b170dae 0x203403f87090826 0x3c081810101fa) (w 0xcac0598a1d014a 0x25ec4e9400f813e 0x22c2007c709001e 0x95a04fc70916ae)) (q (w 0x367c1ec8b1d0126 0x32ec4dd40938882 0x274a052c7090d42 0x1712059c0a5190a) (w 0x31d44ed40b78c12 0x2c8430489c518e6 0xca411a88f306aa 0xa44a280b3139a))))) (q (q (q (q (w 0x2944e9800f0766 0x3372007c3a5013e 0x3c05c40298a42 0xc4ed80bb1376) (w 0x1ac2007c00f12e6 0x1c244ff409f8a4a 0xc58c89da814b 0x2ce290886912e6)) (q (w 0x105c20a83110e8d 0x3c0598da88173 0x2b2454a805e801f 0x2f637b80b48167) (w 0xdba02dc47b00b5 0xdb200bc01701c6 0x1bbc3788017176e 0x18443340178d82))) (q (q (w 0x12c2898a3880c3 0x182444340bf809e 0x18408c80c88183 0x124306845e818b) (w 0x12f429380c9809e 0x14b40038064819b 0x4cc40040cf903e 0x146c1aa887f0086)) (q (w 0x12ec0648065103e 0x2c0098a5f19e6 0x3c12786ff002a 0x18402783331a6a) (w 0x3344188cf910b6 0x32600a800b0026 0x1724238860d0111 0x32444880031a92)))) (q (q (q (w 0x4c33b80150016 0x22453688888113 0x19dc00a800b1a92 0x32444880030026) (w 0x17c42f388888113 0x326027804d0bd6 0x19440c874f0189 0x14b42e6883110fe)) (q (w 0x117425c85090a36 0x2c009842f08b6 0x196c0648049002a 0x3c1278891111a) (w 0x19c4027804d0bce 0x184046808908e2 0x3260858bba818b 0x2340458083066e))) (q (q (w 0x93c5f8881b0f5e 0x14b424540cd80c2 0xd54431885314c2 0x31444380cd069a) (w 0x184024800b0096 0x179c0078891111a 0x11c4338804f009a 0x302026c08d0112)) (q (w 0x22440308355019a 0x3162b786968183 0x14145f8887f102a 0x160c304852d110e) (w 0x30442981e91062 0x12c009865b049e 0x13c02480150016 0x30603088910116)))))) (q (q (q (q (q (w 0x13406086011111 0x136044888d08de 0x20c350802914d5 0x306026808d0116) (w 0x19bc2e086990169 0x31ec304842f0f1e 0x234060888717fe 0x1c0c044847108de)) (q (w 0x14b466e404d809a 0xc05e87f8816b 0x5400580131046 0xc35a87f8817b) (w 0x30600a800b0026 0x75437a83b30145 0x464287869b01a2 0x13a441885810cde))) (q (q (w 0x12e4300887f09c2 0x116422e8a39091a 0x1c535842d0a42 0x20c02780490096) (w 0x11bc030808d0116 0x2c00987f908e2 0x2f2051c003002a 0x2c411846f0182)) (q (w 0x207a05ec0150026 0x221c05e8a390d42 0x20fc30086090cde 0x20c02780490096) (w 0x214c2968471011a 0xd4444682ff0146 0x4c005882300c2 0x28c4298b49002a)))) (q (q (q (w 0xd4400182ff0ff2 0x2c009804d1046 0x2244468061002a 0x1fe45a48852809b) (w 0x2c40f8003000e 0x21ba051c0150026 0x1fe205ec0a31a1e 0x2e5441180031b0a)) (q (w 0x540058013017a 0x20fa05ec04d10b6 0x12400586110a36 0x2f40448083009e) (w 0x322060c04d10b6 0x164639889118ee 0x184441f852d00ca 0x13c02480c110fe))) (q (q (w 0x184046808b0106 0x20c4026885b0112 0x540058013017a 0x20fc29080ce80b3) (w 0x12400a800b0026 0x1fe2032c083009e 0x2c0098003001a 0x2a444294089802a)) (q (w 0x216c02c88230112 0x540058013009a 0x207c3508886809b 0x116c290860900b3) (w 0x54005801308b2 0x123c249804f0092 0x290c007404d809a 0x3062d2800e817b))))) (q (q (q (q (w 0x3a064c5c913e1 0x174c00740cd8baa 0x35e2e48266819f 0x3a06dc5f9001d) (w 0x16b400740dd8c02 0x386297800e81bf 0x3a071c5c90d7d 0x278400740e594ae)) (q (w 0x3be420800e81cf 0x3a078c5c907c1 0x172401240f3866a 0x2b6056800e804b) (w 0x16a007cbc1001d 0x34143fc405b8b92 0x5400988230006 0x3e666e80f78016))) (q (q (w 0x1ebc5cd8be9102d 0xd5438a82271036 0x12c02481e9104e 0x93c00a80130016) (w 0x321407b40fb80c2 0x3740738216820b 0x1fe408287ff01f6 0x1fd4026804f01f2)) (q (w 0x7a400580150026 0x3dc38a804b0092 0x3dc5cf801c81ef 0x3de00a800b0026) (w 0x2bc3fc40f99a1e 0x22400180a3104e 0x3dc13480f91046 0x149c00a800b0026)))) (q (q (q (w 0x2c00980588147 0xd202cc97b002a 0x14b403284c10c12 0x1c3fc88270dfe) (w 0x5400580130006 0x28c026804f0092 0x20c046808b14d6 0xd43848822806b)) (q (w 0x16400a800b0026 0x2c00982ee806b 0x1bdc3fc404d802a 0x32ec00580150026) (w 0x1a8c3ff4059806a 0xd4027802f00cb 0x22e00580150026 0x22c04f860900c9))) (q (q (w 0x2c00a8013006a 0x1ffc5f1801c80cb 0xbc30681190a1e 0x208453086b1104e) (w 0x13c024804b00ca 0x2fc40b80a31062 0x93c02c80350a42 0x5400987f500c2)) (q (w 0x1d2c5f8401d8016 0x1b84304884b0ffe 0x134389865b107e 0x13c024824f003a) (w 0x148403087f50106 0xd405f88170ade 0xc41180a31062 0x54009800b00b2))))))))) (q (q (q (q (q (q (q (q (w 0x39c389883e803b 0xc411801d01ba 0x4c01a852100b2 0x13c02480150016) (w 0x209a00ec0a30106 0x4c4118a8b0112 0x7413480150016 0x2e00e8611154a)) (q (w 0x1fe2009c39900a1 0x108c21280031986 0x14940aa40158016 0xbe0058094803b) (w 0x1f6201ac00b0e8d 0x2c3bb40498016 0x136005882e8097 0x107a027c00b10ed))) (q (q (w 0x2c18340518016 0x18600583dc80b3 0xf2032c00b0155 0x2c011403d8016) (w 0x2e00580b88047 0x2c03281db00b1 0x6a4058802e80cb 0x2ad2041c41505b6)) (q (w 0x37c34f40898c7a 0x23606e86aa8117 0x19544db40958e12 0x1c2435684cd0a42) (w 0x1c5ab88ac813f 0x25bc00189a7136e 0x9a400640a3813e 0x269c65d80a28157)))) (q (q (q (w 0x27e04f896f0006 0x28e29080dd0d5d 0x1a7a057c60918e5 0x6a41a240b98182) (w 0xc341d08412817f 0x1961c780648183 0x25dc04880330419 0x238203dc07b013e)) (q (w 0x1e340e64091951e 0x2c4206fc0030a42 0x157c2aa84dd0c72 0x39e2c68caf0c0e) (w 0x1ec02f80df006d 0x157c2aa890481bf 0x14840848c4f1432 0x3de0a384310c12))) (q (q (w 0x19245c784c50139 0x48c0a380f70d9a 0xc8c4f381cd0a42 0xc02f803701be) (w 0x12942e5405f80f6 0x1c4cc407b8942 0x1bc28a899c81bf 0xea45678a47028a)) (q (w 0x75414088a480df 0x151439f806f12ce 0x1be251849f0b1e 0x3de38486f700bd) (w 0x231c0e589ff1149 0x3dc35189a500de 0x2e32037c73f0b0e 0x204c03d858701ee))))) (q (q (q (q (w 0x259a037c06f1006 0x27207cc003172a 0x66c565808900b6 0x16e2ac87070a3e) (w 0x16c044c6a31349 0x1bc04f80f91362 0x1be552896680b7 0x16e02d86a51331)) (q (w 0x143c4ce878f0111 0x27602d809f01ee 0x29bc044c6090111 0x16c28488a5013a) (w 0x3de0018966813b 0x2ca07ccb550139 0x142404e80f90112 0x149c04f405b80b6))) (q (q (w 0x1aac383805e8113 0x299202fccc5154a 0x37c452409d85fe 0x3e628e809e8167) (w 0x27a07dc70f013d 0x1c1c04f41058e02 0x43e295809e821b 0x27a088c559013d)) (q (w 0x154c04f41158b32 0x4660ee809e822f 0x160204fc1eb013d 0x161c0f8411b8b0e) (w 0x47e2c38566823b 0x7ba090c58703e5 0x44451941238b0e 0x8e04380228223)))) (q (q (q (w 0x2fa004c7050011 0x2407340bf8356 0x229429080de8013 0x3744d88a8b1592) (w 0x25604a89670006 0x1ab408780f90165 0x3ec35640b3821a 0x2cc044896701bf)) (q (w 0x240b380f68167 0x1c1404a805b123e 0x17bc53988e68013 0x17ac04a8009134a) (w 0x17c455488e68013 0x2604a8009135a 0x17ac66280731361 0x2cc00489990a16))) (q (q (w 0x142c2774009933a 0x1ba02dc4a30942 0x1be66289b10006 0x1d3c02d88691331) (w 0x2cc004807b1032 0x259a02dc99d012a 0x26b4473805b013a 0x1ec409882b1832)) (q (w 0x1ba004c0950012 0x2d64004c0090c22 0x16e00189b10dee 0x2402d84e712cd) (w 0x16e08686ac8013 0x23fa037c0f90d59 0x1fa039c897000e 0x3fc07688270756)))))) (q (q (q (q (q (w 0x3d403980f5000e 0x1ec03f882280f7 0x3fc07a80730756 0x6c57e407381da) (w 0x1b2c290814480f7 0x10dc34c86090b82 0x265a04ac6b70d72 0x298c5a9408f811e)) (q (w 0x2ce34c8b4a813b 0x6c0088051016d 0x1a6405986490032 0x2a92028c6b90d6e) (w 0x6c41180510b7e 0x25412880050022 0x1adc324801913ce 0xd544c540058d72))) (q (q (w 0x35a008c3cb049e 0x243ee401b8402 0x2ce004872c812b 0x2fda05bc0090e31) (w 0x2450240d78012 0x1adc5bc807a8013 0xf203dc0510d72 0x18245bc85c10032)) (q (w 0x14435c86b70d32 0x1ec1158005800a 0x8b4002401980a2 0x272002c0510032) (w 0x1411a860b00be 0x164f380510006 0x6621487d10129 0xd201ec1110db1)))) (q (q (q (w 0xe3c0058413013e 0x1464d18c04806b 0x263a02fc2e3005d 0x41401e407b8ade) (w 0x35bc3208250807b 0x2561ca86bb0dae 0x207a04ec003137d 0xb04439409f94fa)) (q (w 0x1b7c04a8051014e 0x1461ca8329072a 0x2fc02c4095813a 0xf541ca800b0826) (w 0x1640d3836a813b 0xca40058413057e 0x2e04a896b072a 0xd41aa8c750041))) (q (q (w 0x27449e8ca311d6 0x1444df809512d6 0x2c1d983d900b2 0x194454809512d6) (w 0x27a005c09512d6 0x1461d080358bc2 0xd61d6876f0069 0x14241e5807b1a15)) (q (w 0x330c06480ce80cb 0x33203dc9bf0dda 0x2f4c1a3869f0036 0x104c0d58123010e) (w 0x1b7c001896b082e 0xcac16280c300f6 0x2d0440f8ab719a6 0x7c325800b0ede))))) (q (q (q (q (w 0x1b6429b81170a6a 0x190412883ad0d72 0x7e01a86ab0c9e 0x13a01ac1ab00bd) (w 0x11c420983db00ea 0xb240548034809f 0xeb45224035859e 0x19449e405f803e)) (q (w 0x1ab41288115009e 0x1b5c2a285390d6e 0x255420b81bb0dba 0x25ac1d0801f0016) (w 0x13e02f89bf0006 0xd1449e8c770041 0x8602681190352 0x18449e8c6f0119))) (q (q (w 0xc3402c88eb0042 0x26f402888a9009e 0x25ac1d08c0f00fe 0x255402f89bf0006) (w 0x189415740218016 0x334054869f0596 0x1d4402683db0036 0x31c0618345068e)) (q (w 0x1845c98239103e 0x9a41aa893d0d56 0x22a4195801f0016 0x2e1d0807f00a2) (w 0x3041868035082d 0xe8400588eb045e 0x14b4454400b803e 0x1ab430888eb06ba)))) (q (q (q (w 0x84005896b0d56 0x6e04486ac8017 0x1aec0338093162d 0x3ac454401f8016) (w 0x8600189bf0156 0xc4df806d001d 0x1e0459c80d6801f 0x25c3df87c313ee)) (q (w 0xf9c0258403127a 0xe1c0e480170766 0x241c17d897d02f2 0x46a00bc35d0be6) (w 0x20464c86ed01c2 0x2842ab83b307d6 0x9c49e80a7007a 0x22a41ae80171196))) (q (q (w 0xbec01088eb001e 0x1b044de800b120e 0x3e1cc8003137e 0x2cc1d9816506c9) (w 0x194c3e68be5016e 0xa4c14687170852 0x2642da802b0522 0x1e4c408874d0572)) (q (w 0x1f1402a80530f62 0x34440d887bf0f82 0xde417d863303aa 0x6c1ae85f30436) (w 0x3c4aa887b12fa 0x26e44de800b120e 0xc4df80ab11d6 0x1942007cb571152))))))) (q (q (q (q (q (q (w 0x1aec00f8d6f0e4e 0x25ac1d2800b0216 0x440794017801e 0xd0c0a8893d1152) (w 0xe412182050d5a 0xbdc10d83291502 0x26f447585f3120e 0xb6c00b89551372)) (q (w 0x2f944df80b10636 0x2a0c04784150092 0x25ac1d284130016 0xd5464c4017801e) (w 0x26e45ac803b127a 0x241c4de88eb05ee 0x5c12182010766 0xe45ab81071152))) (q (q (w 0xe9419489f31502 0x2a0c005800f12d6 0x25ec1e386ab01ba 0x1c38489768017) (w 0x9a40898a91116a 0x5e55489be801f 0x1c00b400f801e 0x7e03b86ac802f)) (q (w 0x32ec4df87831549 0x9e29a811a8043 0xae55d800302ad 0xac4df80fd0039) (w 0x4ac55d80030ea2 0x129c090401d810a 0x27fc1fc8023134e 0x115465a84e88047)))) (q (q (q (w 0x3f4292802302b6 0x55c4df40239516 0x354200ec01d0046 0x22406f4023805a) (w 0xb6011897a8057 0x8c65d86a1120d 0x104a011c02d121a 0x1405c402d8106)) (q (w 0x1aec002895a806b 0xf60058ac68077 0x82024cc0f1379 0x2c64497404b8e12) (w 0x13656289190006 0x246400389230a42 0x1342908ac7015e 0x2264296804c809f))) (q (q (w 0x1a84491404f809e 0x1aaa026c04d0a42 0x13c497800314c6 0x13602689290c12) (w 0x5650e80151045 0x2252027c047113d 0x1453d400d801a 0x2fcc50780c480a3)) (q (w 0x22ba029c56f0cb6 0x2a244eb4055800e 0x275c001897080b3 0x1860e0802280bf) (w 0x8a032c76f0045 0xbdc51540678476 0x1d61d6802280db 0x2dd202ec05d0049))))) (q (q (q (q (w 0x1aac0cc86ad0a42 0x22d4001889e80f7 0x1ee03d86f70e12 0x20658b8d6f023d) (w 0x248a041c0e90661 0x43c06f40858016 0x1460288022810f 0x2c5c1d280f10101)) (q (w 0xe8401140938dfa 0x25e1d58022812b 0x8a04ec22f0045 0x192c011409f8472) (w 0x29e1d880228143 0x8a054c2b107a5 0x334c01140ab98c2 0x2c65c98022815f))) (q (q (w 0x8a05bc2b113e5 0xac4047407f80fe 0x8e5298022811f 0x10a02bc2b100ad) (w 0x25aa021c355049e 0x35402f40b9806e 0x1e603c804e817f 0x30606d80890d5d)) (q (w 0x25c2061c10d0035 0x27c197405580aa 0x1d419540c58206 0xfc6498c568193) (w 0x31400a403f8396 0x56434807500ca 0x1ca062c0551371 0x25c03f86bd0e12)))) (q (q (q (w 0x4e40648015020e 0x327440c822680e7 0x23844b6851b01de 0x72c34880af007e) (w 0x1c2403c88c10a9a 0x31c19980d119aa 0x144400380c901da 0x8c02a403f8186)) (q (w 0x8e09c803f0e12 0x352a01fc06b12d5 0x8c01fc03f07f2 0x1d41944023802a) (w 0x8e0118073013e 0x5401b806501d1 0x13c37b80030192 0x2522011c0230e12))) (q (q (w 0x1bdc0278003003a 0x7609c80230e12 0xca403386a100bd 0x1bdc38480b900ea) (w 0x2d5c00ec015003a 0x2c003807a8047 0x745ab8015003a 0x1d40288bf480ab)) (q (w 0x15400a801d0016 0x1564f3809280a3 0x270c47880431285 0x2d6406e8609063a) (w 0x196350800a8087 0x10a033c015003a 0x30c19986ab0c22 0x5400e800b0192)))))) (q (q (q (q (q (w 0x19c028809500fe 0x250c012808c8017 0x2c05880ab013a 0x32409c8b5900ce) (w 0x14404a807f003a 0x1aac01181988017 0x74032800b003a 0xe6c415400b802a)) (q (w 0x76351804c802b 0x1bdc46b80031181 0x9604680238e12 0x1c46080550039) (w 0x148446888931196 0x9460c86090a5a 0x22458c8cc50dbe 0x21a446040259632))) (q (q (w 0x9601288d70006 0x232c13a802312f5 0x16fc0414023804a 0x1b5c04080571a4a) (w 0x1a445528b8b13ce 0x2c60c83f9074a 0xe8c631402582f2 0x9604380250046)) (q (w 0x34c2a4815f0539 0x1c5c00c87890166 0xb5c0fe86150f9a 0x1b415c88290852) (w 0x88404c85b50062 0x1c10d85f30c66 0x20443c9859b070e 0x1d343e187810f82)))) (q (q (q (w 0xbdc1ae80630f8a 0x2c4ca888f017e 0x4e401b8c1913ba 0x12c4bb800f11ee) (w 0x3c03e8022801f 0x4e40258977006e 0x66086806e801f 0xc60078139006e)) (q (w 0x3c01889ab0035 0x22d40128046801f 0x96643800f801e 0xda018c00f1979) (w 0x7e0108977003e 0x2e42021c1cf0285 0x2840844051828e 0x166012805880ab))) (q (q (w 0x16c021805100a9 0x16445a803701b2 0x944eb800f125e 0x1dc29080368087) (w 0x8201bc3f90086 0x8601b89770d22 0xea43488a47003d 0x7e010802312ee)) (q (w 0x29c002856300c1 0xc400389bf0046 0x660ea80188063 0xde0038373137d) (w 0xdc06880190285 0x22d400389bf0ac6 0x944eb800f125e 0x7c02c88b50062))))) (q (q (q (q (w 0x25da007c0210046 0x16445a88f7002e 0x2e2a007c04b001e 0x5e026804f074a) (w 0x3c0018d4b16ad 0xc019805e8033 0x149435180a5001e 0x4e400c80170032)) (q (w 0x17a00bc00f0006 0x662968ac51512 0x5e00c86a1002d 0x1c00781df1129) (w 0xe9400cc8e10006 0x5e05a8016803f 0xc010c0bb001d 0x23ac1d288e1004b))) (q (q (w 0x21a4470401f803e 0xa4018c00f0006 0xa400688e08053 0x3600f8b8b0062) (w 0x28ba014c01f0651 0x12fc4754005800a 0x143554031801a 0x7c38480290062)) (q (w 0x7e0ef800e800b 0x3447580050031 0x360808022800b 0x6617980a912e9) (w 0xf2014c5570045 0x26c001800f0dee 0xd12018c003001e 0x3a016c343005a)))) (q (q (q (w 0xc44b540378dee 0x1b2021c049007b 0x11400440498be6 0x116381800e8013) (w 0xfda007c6ed001d 0x1594011404b8dbe 0x14607a8022809b 0x8a02ac0ed0045)) (q (w 0xebc01140598746 0x17e2b1802280b7 0x8a030c1e10045 0x61401140638312) (w 0x8e0ec802280cf 0x41a035c1790239 0x5e408f406d82f2 0x14c3c2896c80df))) (q (q (w 0x30c038804f1266 0x2dc467180ca80a7 0x1ce02980c300e2 0x1cc02e80e317e9) (w 0x11c029832b0652 0x1ac5bb8d3880a7 0x2a3c470805b0732 0x30c02384d10a36)) (q (w 0x2954647405d80a6 0x16c2a681cb0b22 0x14c02e896d0ade 0x30c28880710cb6) (w 0x1a445b0404f809e 0x31c01a404f809e 0x1a844b8822d1046 0xcac02783290072)))))))) (q (q (q (q (q (w 0x2fd402780c0806b 0x6368800080a7 0x39411a86cf0159 0x16c00080bc80b7) (w 0x11c268806b0732 0x14c0278bf5006a 0x62b8803516fe 0x1ab400085210079)) (q (w 0xca023c691006b 0x5402440338a42 0x25b42618a8f11c2 0x401e85210016) (w 0x301a00ac0710cb6 0x5404886330032 0x2c02380711832 0x148401a810d12e2))) (q (q (w 0xf40518001007a 0x401e80330002 0x401e8521024e 0x2dc01c806c8003) (w 0xc200ac3291502 0x8943ff4019800e 0xc00f40318466 0x7c01280c4803f)) (q (w 0xac4b8401f87f2 0x4406e4025803e 0xf6c01640118bd6 0x18401780111286) (w 0xec5528d390046 0x83c36c80130082 0x1c240068051115e 0x15401888f105ee)))) (q (q (q (w 0x25c41d283291502 0x30644ea800b003e 0xd1c27c808a8023 0x12c68186ad15ca) (w 0x13d401340138766 0x1c240078ac50d3e 0x3c4a78012801f 0xb7436b86290c32)) (q (w 0x105c35b8d67011e 0x19c0318c4b082a 0xbdc0088029009a 0xc4100820511e2) (w 0xca40288055063a 0x30644ea800b1502 0x7c4b88709074a 0x5c4b8400f804a))) (q (q (w 0x21a44b84011803e 0xe940058015003e 0x44007801f12e2 0x4602b806e801f) (w 0x25c43848a83001d 0x34195400f803e 0x3c3528928801b 0x3c29089b8801f)) (q (w 0x25c2007c7090d5a 0x6a007c00f003e 0x1a840074013934e 0x5e00e800e802b) (w 0x4436c401b8016 0x1ea008cd6f0dae 0xf200ec03716ae 0x7400080070042))))) (q (q (q (w 0x2c5c02f8064800f 0x306465d8010803b 0x279c009800f003a 0x1c00b8045074a) (w 0x2c0108ac6800f 0x32ec0214007800e 0x1c001801519aa 0x5401f80848017)) (q (w 0x32008cac70646 0x4008801700b2 0x12006c0070006 0x442908017151e) (w 0x32a41e788aa800b 0x337c004843d00d2 0x340c4098569034a 0x20ac41a8c07146e))) (q (q (w 0xbdc319865b0092 0x1c005800f0be6 0x2e05180108013 0x14005800901bd) (w 0xc00080a5001a 0x6c0088521000e 0xa002c6090007 0x35400140079512)) (w 0x40028aa48007 0xc00c807a8003 0x70002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h64 h89 h92 h100 h122 h123 h124 h126
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),Z1623,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3925,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1018 u92 92),(R u37 Z1906 37),(R Z2881 u64 64)⟩,⟨⟨Z485,Z4003,Z485,Z485⟩,Z1201,(R Z2219 u123 123),(R u124 Z3296 124)⟩,⟨⟨Z679,Z4087,Z679,Z679⟩,Z1508,Z2430,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,Z880,(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z341 7),Z3946,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u37 (R u7 Z1971 7) 37),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z515,Z4024,Z515,Z515⟩,Z1234,(R u124 (R u100 Z2263 100) 124),Z3324⟩,⟨⟨(R u7 Z722 7),Z4118,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1537,Z2486,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z911,(R Z1788 u36 36),(R u126 Z2788 126)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3965,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1109,Z2061,(R u121 Z3144 121)⟩,⟨⟨Z564,Z4043,Z564,Z564⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2320 101),Z3384⟩,⟨⟨Z764,Z4140,Z764,Z764⟩,Z1560,(R Z2588 u122 122),Z3615⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3903,(R u100 Z186 100),(R u100 Z186 100)⟩,Z956,(R u100 Z1870 100),Z2821⟩,⟨⟨Z456,Z3984,Z456,Z456⟩,(R u71 Z1167 71),(R Z2164 u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,Z1461,Z2373,Z3437⟩,⟨Z798,Z1588,(R Z2641 u123 123),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z853 65),(R Z1630 u64 64),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u71 Z322 71),Z3930,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1022 u92 92),(R u37 Z1912 37),Z2886⟩,⟨⟨Z490,Z4009,Z490,Z490⟩,Z1213,Z2223,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z691,Z4091,Z691,Z691⟩,(R Z1525 u62 62),Z2437,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,Z895,(R Z1734 u36 36),Z2753⟩,⟨⟨(R u71 Z362 71),Z3951,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1064,(R u101 (R u71 Z1997 71) 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z523,Z4028,Z523,Z523⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u100 Z2267 100),Z3333⟩,⟨⟨(R u71 Z736 71),Z4122,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u126 Z1542 126),(R u121 Z2523 121),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,(R u100 Z1847 100),(R u126 Z2796 126)⟩,⟨⟨(R u65 Z424 65),Z3970,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,(R u121 Z2102 121),(R u126 Z3187 126)⟩,⟨⟨Z571,Z4049,Z571,Z571⟩,(R (R Z1393 u89 89) u123 123),Z2333,Z3390⟩,⟨⟨Z770,Z4146,Z770,Z770⟩,Z1565,Z2594,Z3619⟩⟩,⟨⟨⟨Z261,Z3907,Z261,Z261⟩,Z970,(R u37 (R Z1888 u5 5) 37),Z2837⟩,⟨⟨Z469,Z3989,Z469,Z469⟩,(R u71 Z1174 71),(R Z2169 u122 122),Z3241⟩,⟨⟨(R Z625 u5 5),Z4069,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1476,Z2382,Z3445⟩,⟨Z803,Z1594,(R Z2646 u123 123),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,Z865,Z1652,(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u71 Z331 71),Z3938,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1028,(R u101 Z1936 101),Z2898⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,Z1222,Z2236,(R u124 Z3307 124)⟩,⟨⟨Z701,Z4095,Z701,Z701⟩,Z1529,(R Z2458 u64 64),Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,(R u100 Z1752 100),Z2765⟩,⟨⟨(R u71 Z368 71),Z3955,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,Z2025,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z535,Z4034,Z535,Z535⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2291 37),Z3341⟩,⟨⟨(R u71 Z745 71),Z4130,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u126 Z1546 126),Z2537,Z3589⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,Z928,(R u100 Z1854 100),Z2802⟩,⟨⟨Z440,Z3974,Z440,Z440⟩,(R u7 Z1135 7),Z2117,(R u126 Z3200 126)⟩,⟨⟨Z585,Z4054,Z585,Z585⟩,Z1399,Z2347,Z3412⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,Z1571,(R Z2619 u59 59),Z3635⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3912,(R Z270 u5 5),(R Z270 u5 5)⟩,Z991,(R u101 Z1892 101),Z2856⟩,⟨⟨Z476,Z3993,Z476,Z476⟩,Z1191,(R (R Z2193 u41 41) u59 59),(R Z3260 u123 123)⟩,⟨⟨Z637,Z4073,Z637,Z637⟩,(R Z1498 u89 89),Z2389,Z3454⟩,⟨Z807,Z1600,Z2654,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1659,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z335 7),Z3942,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1041,(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨Z503,Z4019,Z503,Z503⟩,Z1230,Z2256,Z3318⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,(R u126 Z1533 126),Z2474,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,Z1758,Z2780⟩,⟨⟨Z387,Z3961,Z387,Z387⟩,Z1098,(R u100 Z2048 100),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z546,Z4039,Z546,Z546⟩,(R (R Z1364 u25 25) u59 59),(R u101 Z2310 101),Z3359⟩,⟨⟨(R u71 Z751 71),Z4134,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1556,Z2573,Z3599⟩⟩,⟨⟨⟨Z179,Z3899,Z179,Z179⟩,Z947,(R u100 Z1866 100),Z2810⟩,⟨⟨Z452,Z3980,Z452,Z452⟩,Z1151,Z2150,(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨(R Z597 u92 92),Z4058,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1406,(R u126 Z2367 126),Z3432⟩,⟨⟨Z787,Z4158,Z787,Z787⟩,Z1582,Z2627,Z3661⟩⟩,⟨⟨⟨Z293,Z3920,Z293,Z293⟩,Z997,(R u101 Z1899 101),Z2862⟩,⟨⟨Z480,Z3999,Z480,Z480⟩,Z1196,Z2200,(R u126 Z3292 126)⟩,⟨⟨Z652,Z4082,Z652,Z652⟩,Z1502,Z2414,Z3503⟩,⟨Z811,Z1606,(R u100 Z2676 100),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z843 65),Z1627,(R u124 Z2682 124)⟩,⟨⟨(R u71 Z319 71),Z3926,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1019,(R u37 Z1907 37),(R Z2883 u64 64)⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,Z1202,(R Z2220 u123 123),(R u124 Z3297 124)⟩,⟨⟨Z682,Z4088,Z682,Z682⟩,Z1511,Z2432,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,(R u101 (R u65 Z1703 65) 101),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z344 7),Z3947,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u37 (R u7 Z1973 7) 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z519,Z4025,Z519,Z519⟩,Z1288,(R u100 Z2264 100),Z3325⟩,⟨⟨(R u7 Z723 7),Z4119,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1538,Z2487,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z913,(R u100 Z1799 100),(R u126 Z2790 126)⟩,⟨⟨(R u65 Z415 65),Z3966,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1112,(R u121 Z2093 121),(R u121 Z3149 121)⟩,⟨⟨Z568,Z4044,Z568,Z568⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2325,Z3385⟩,⟨⟨Z765,Z4141,Z765,Z765⟩,Z1562,(R Z2589 u122 122),Z3616⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3904,(R u100 Z187 100),(R u100 Z187 100)⟩,Z958,(R u37 Z1874 37),Z2824⟩,⟨⟨Z458,Z3985,Z458,Z458⟩,(R u71 Z1169 71),(R Z2166 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z609,Z4065,Z609,Z609⟩,(R (R Z1469 u25 25) u61 61),(R u126 Z2374 126),Z3439⟩,⟨Z800,Z1590,(R Z2642 u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),(R Z1631 u64 64),(R u124 Z2688 124)⟩,⟨⟨(R u71 Z327 71),Z3931,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u101 Z1932 101),Z2887⟩,⟨⟨Z491,Z4010,Z491,Z491⟩,Z1215,Z2224,(R u126 Z3304 126)⟩,⟨⟨Z696,Z4092,Z696,Z696⟩,(R Z1526 u62 62),Z2440,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,Z897,(R Z1735 u36 36),Z2754⟩,⟨⟨(R u71 Z365 71),Z3952,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,(R u101 (R u71 Z1999 71) 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z525,Z4029,Z525,Z525⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u124 Z2268 124),Z3335⟩,⟨⟨(R u71 Z739 71),Z4123,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1543,(R u121 Z2525 121),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,(R u100 Z1848 100),(R u126 Z2797 126)⟩,⟨⟨(R u65 Z428 65),Z3971,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1126,(R u121 Z2106 121),(R u126 Z3192 126)⟩,⟨⟨Z572,Z4050,Z572,Z572⟩,Z1395,Z2340,Z3395⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1566,(R (R Z2615 u49 49) u59 59),Z3620⟩⟩,⟨⟨⟨Z264,Z3908,Z264,Z264⟩,Z976,(R u101 Z1889 101),Z2843⟩,⟨⟨Z470,Z3990,Z470,Z470⟩,(R u71 Z1175 71),Z2170,Z3246⟩,⟨⟨Z628,Z4070,Z628,Z628⟩,(R Z1494 u89 89),Z2383,Z3446⟩,⟨Z804,Z1595,Z2647,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,(R Z1654 u92 92),Z2700⟩,⟨⟨(R u71 Z332 71),Z3939,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1032,(R u101 Z1937 101),Z2906⟩,⟨⟨Z497,Z4016,Z497,Z497⟩,Z1225,(R u100 Z2251 100),(R u124 Z3308 124)⟩,⟨⟨Z702,Z4096,Z702,Z702⟩,(R u126 Z1530 126),(R Z2460 u64 64),Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,(R u100 Z1753 100),Z2766⟩,⟨⟨(R u71 Z369 71),Z3956,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1082,Z2031,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,Z1341,(R (R Z2299 u41 41) u61 61),Z3351⟩,⟨⟨(R u71 Z746 71),Z4131,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1553,Z2541,Z3591⟩⟩,⟨⟨⟨Z155,Z3896,Z155,Z155⟩,Z938,(R u100 Z1859 100),Z2806⟩,⟨⟨Z441,Z3975,Z441,Z441⟩,(R u7 Z1139 7),(R u58 Z2136 58),(R u126 Z3204 126)⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,Z1400,(R u126 Z2358 126),Z3424⟩,⟨⟨Z776,Z4153,Z776,Z776⟩,Z1572,Z2621,Z3645⟩⟩,⟨⟨⟨Z287,Z3913,Z287,Z287⟩,Z992,(R u101 Z1895 101),Z2857⟩,⟨⟨Z477,Z3994,Z477,Z477⟩,Z1193,(R (R Z2194 u41 41) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z644,Z4074,Z644,Z644⟩,(R Z1499 u89 89),Z2392,Z3458⟩,⟨Z808,Z1603,Z2660,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,Z877,(R u37 (R u1 Z1666 1) 37),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z338 7),Z3943,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z509,Z4020,Z509,Z509⟩,Z1231,(R u124 (R u100 Z2257 100) 124),Z3319⟩,⟨⟨(R u7 Z716 7),Z4115,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,Z2482,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,Z908,Z1763,(R u126 Z2781 126)⟩,⟨⟨(R u1 Z389 1),Z3962,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1099,(R u100 Z2049 100),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z548,Z4040,Z548,Z548⟩,(R (R Z1365 u25 25) u59 59),(R u101 Z2311 101),Z3372⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1557,Z2574,Z3602⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3900,(R u100 Z182 100),(R u100 Z182 100)⟩,Z948,(R u100 Z1867 100),Z2811⟩,⟨⟨Z453,Z3981,Z453,Z453⟩,(R u71 Z1161 71),Z2152,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨(R Z598 u92 92),Z4059,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1408,(R u126 Z2369 126),Z3433⟩,⟨⟨Z790,Z4161,Z790,Z790⟩,Z1584,Z2630,Z3663⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3921,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1000,(R u101 Z1901 101),Z2869⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,Z1197,Z2203,(R u126 Z3293 126)⟩,⟨⟨Z674,Z4084,Z674,Z674⟩,Z1503,Z2418,Z3505⟩,⟨(R u1 Z817 1),Z1607,Z2677,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z847 65),(R Z1628 u64 64),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z320 71),Z3927,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1020 u92 92),(R u37 Z1908 37),(R Z2884 u64 64)⟩,⟨⟨Z487,Z4007,Z487,Z487⟩,Z1205,(R Z2221 u123 123),(R u126 (R u124 Z3301 124) 126)⟩,⟨⟨Z685,Z4089,Z685,Z685⟩,Z1512,Z2434,Z3514⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,(R u101 (R u65 Z1704 65) 101),(R u101 Z2746 101)⟩,⟨⟨Z360,Z3949,Z360,Z360⟩,Z1058,(R u37 (R u7 Z1974 7) 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z520,Z4026,Z520,Z520⟩,(R Z1309 u25 25),(R u124 Z2265 124),Z3327⟩,⟨⟨(R u7 Z725 7),Z4120,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u126 Z1539 126),(R u121 Z2516 121),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z915,Z1817,(R u126 Z2793 126)⟩,⟨⟨(R u65 Z418 65),Z3967,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1115,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z569,Z4045,Z569,Z569⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2329,Z3386⟩,⟨⟨Z768,Z4142,Z768,Z768⟩,Z1563,(R Z2591 u122 122),Z3617⟩⟩,⟨⟨⟨Z188,Z3905,Z188,Z188⟩,Z964,(R u37 Z1875 37),Z2829⟩,⟨⟨Z462,Z3986,Z462,Z462⟩,(R u71 Z1171 71),(R Z2167 u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z612,Z4066,Z612,Z612⟩,(R (R Z1470 u25 25) u61 61),(R u126 Z2375 126),Z3441⟩,⟨Z801,Z1591,(R Z2644 u123 123),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z859 u89 89),(R Z1632 u64 64),(R u124 (R u100 Z2690 100) 124)⟩,⟨⟨(R u71 Z328 71),Z3932,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1025,(R u101 Z1933 101),Z2894⟩,⟨⟨Z493,Z4011,Z493,Z493⟩,Z1219,Z2227,(R u126 Z3305 126)⟩,⟨⟨Z699,Z4093,Z699,Z699⟩,Z1527,Z2444,Z3522⟩⟩,⟨⟨⟨Z61,Z3827,Z61,Z61⟩,Z899,(R u100 Z1749 100),Z2757⟩,⟨⟨(R u71 Z366 71),Z3953,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z529,Z4030,Z529,Z529⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u124 (R u100 Z2269 100) 124),Z3338⟩,⟨⟨(R u71 Z740 71),Z4124,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u126 Z1544 126),(R u121 Z2529 121),Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,(R u100 Z1850 100),Z2798⟩,⟨⟨(R u65 Z431 65),Z3972,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1127,(R u121 Z2109 121),(R u126 Z3198 126)⟩,⟨⟨Z573,Z4051,Z573,Z573⟩,Z1396,Z2342,Z3397⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1568,(R (R Z2616 u49 49) u59 59),Z3632⟩⟩,⟨⟨⟨Z267,Z3909,Z267,Z267⟩,Z981,(R u101 Z1890 101),Z2845⟩,⟨⟨Z472,Z3991,Z472,Z472⟩,Z1182,Z2188,(R Z3258 u123 123)⟩,⟨⟨Z631,Z4071,Z631,Z631⟩,(R Z1495 u89 89),Z2385,Z3449⟩,⟨Z805,Z1597,Z2648,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,Z871,(R Z1655 u92 92),(R u37 Z2716 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3940,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1034,(R u101 Z1938 101),Z2909⟩,⟨⟨Z499,Z4017,Z499,Z499⟩,Z1227,(R u124 Z2252 124),(R u124 Z3309 124)⟩,⟨⟨Z703,Z4101,Z703,Z703⟩,Z1531,(R Z2461 u64 64),Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,Z905,(R u100 Z1754 100),Z2769⟩,⟨⟨(R u71 Z370 71),Z3959,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1087,(R Z2033 u36 36),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z540,Z4036,Z540,Z540⟩,Z1358,(R u101 Z2304 101),Z3352⟩,⟨⟨(R u71 Z748 71),Z4132,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1554,(R Z2564 u49 49),Z3595⟩⟩,⟨⟨⟨Z158,Z3897,Z158,Z158⟩,Z940,(R u100 Z1860 100),Z2807⟩,⟨⟨Z444,Z3976,Z444,Z444⟩,(R u7 Z1145 7),(R Z2139 u41 41),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨(R Z595 u92 92),Z4056,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1402,(R u126 Z2361 126),Z3425⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,Z1580,Z2624,Z3647⟩⟩,⟨⟨⟨Z289,Z3914,Z289,Z289⟩,Z995,(R u101 Z1896 101),Z2858⟩,⟨⟨Z478,Z3995,Z478,Z478⟩,Z1194,Z2197,(R Z3263 u123 123)⟩,⟨⟨(R Z647 u69 69),Z4075,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1500,Z2404,Z3485⟩,⟨Z809,Z1604,(R (R Z2668 u36 36) u60 60),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3794,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z878,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z339 7),Z3944,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1049 u5 5),Z1958,(R u121 Z2942 121)⟩,⟨⟨Z512,Z4021,Z512,Z512⟩,Z1232,(R u100 Z2260 100),Z3321⟩,⟨⟨(R u7 Z719 7),Z4116,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u126 Z1535 126),Z2484,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z909,Z1765,(R u126 Z2784 126)⟩,⟨⟨(R u1 Z392 1),Z3963,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1102,Z2051,(R u121 Z3142 121)⟩,⟨⟨Z555,Z4041,Z555,Z555⟩,(R Z1366 u59 59),(R u101 Z2313 101),Z3373⟩,⟨⟨Z759,Z4136,Z759,Z759⟩,Z1558,Z2577,Z3613⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3901,(R u100 Z183 100),(R u100 Z183 100)⟩,Z952,(R u100 Z1868 100),Z2815⟩,⟨⟨Z454,Z3982,Z454,Z454⟩,(R u71 Z1163 71),Z2154,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,Z1411,(R u126 Z2371 126),Z3434⟩,⟨⟨Z794,Z4164,Z794,Z794⟩,Z1585,Z2632,Z3665⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3922,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1002,(R u101 (R Z1904 u69 69) 101),Z2875⟩,⟨⟨Z482,Z4001,Z482,Z482⟩,Z1199,Z2205,(R u126 Z3294 126)⟩,⟨⟨Z675,Z4085,Z675,Z675⟩,Z1505,Z2420,Z3508⟩,⟨(R u1 Z823 1),Z1609,(R u124 Z2678 124),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z849 65),(R Z1629 u64 64),(R u124 Z2684 124)⟩,⟨⟨(R u71 Z321 71),Z3928,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1021 u92 92),(R u37 Z1909 37),(R Z2885 u64 64)⟩,⟨⟨Z488,Z4008,Z488,Z488⟩,Z1210,(R Z2222 u123 123),(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨Z690,Z4090,Z690,Z690⟩,Z1514,Z2435,Z3515⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,Z894,Z1712,Z2748⟩,⟨⟨(R u71 Z361 71),Z3950,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1060,(R u101 (R u71 Z1988 71) 101),(R u124 Z3095 124)⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1331,(R u124 (R u100 Z2266 100) 124),Z3328⟩,⟨⟨(R u71 Z733 71),Z4121,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u126 Z1541 126),(R u121 Z2519 121),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,(R u100 Z1846 100),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z422 65),Z3969,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1121,(R u121 Z2100 121),(R u126 Z3186 126)⟩,⟨⟨Z570,Z4046,Z570,Z570⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2330,Z3388⟩,⟨⟨Z769,Z4143,Z769,Z769⟩,Z1564,(R Z2593 u122 122),Z3618⟩⟩,⟨⟨⟨Z247,Z3906,Z247,Z247⟩,Z966,(R u37 Z1883 37),Z2834⟩,⟨⟨Z467,Z3988,Z467,Z467⟩,(R u71 Z1172 71),(R Z2168 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4068,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1473 u25 25) u61 61),Z2377,Z3443⟩,⟨Z802,Z1592,(R Z2645 u123 123),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,Z1636,(R u124 Z2691 124)⟩,⟨⟨(R u71 Z330 71),Z3937,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1027,(R u101 Z1934 101),Z2897⟩,⟨⟨Z494,Z4012,Z494,Z494⟩,Z1220,Z2230,(R u126 Z3306 126)⟩,⟨⟨Z700,Z4094,Z700,Z700⟩,Z1528,(R Z2456 u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,(R u100 Z1750 100),Z2760⟩,⟨⟨(R u71 Z367 71),Z3954,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1075 u69 69),Z2011,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z531,Z4033,Z531,Z531⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2278 37),Z3339⟩,⟨⟨(R u71 Z742 71),Z4125,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u126 Z1545 126),(R u121 Z2532 121),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u100 Z1853 100),(R u126 Z2799 126)⟩,⟨⟨(R Z436 u89 89),Z3973,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1128,Z2112,(R u126 Z3199 126)⟩,⟨⟨Z576,Z4052,Z576,Z576⟩,Z1397,Z2344,Z3401⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,Z1569,(R (R Z2618 u49 49) u59 59),Z3633⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3910,(R Z269 u5 5),(R Z269 u5 5)⟩,Z986,(R u101 Z1891 101),Z2855⟩,⟨⟨Z473,Z3992,Z473,Z473⟩,Z1187,(R (R Z2191 u41 41) u59 59),(R Z3259 u123 123)⟩,⟨⟨Z635,Z4072,Z635,Z635⟩,(R Z1496 u89 89),Z2388,Z3452⟩,⟨Z806,Z1598,Z2651,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,(R Z1658 u92 92),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z334,Z3941,Z334,Z334⟩,Z1038,(R u101 Z1939 101),Z2911⟩,⟨⟨Z500,Z4018,Z500,Z500⟩,Z1229,(R u124 Z2255 124),Z3317⟩,⟨⟨Z704,Z4102,Z704,Z704⟩,Z1532,Z2462,Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3832,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,Z1755,Z2772⟩,⟨⟨Z386,Z3960,Z386,Z386⟩,Z1097,(R Z2034 u36 36),(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨Z541,Z4037,Z541,Z541⟩,(R (R Z1363 u25 25) u59 59),(R u101 Z2307 101),Z3353⟩,⟨⟨(R u71 Z749 71),Z4133,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1555,Z2568,Z3596⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3898,(R Z164 u36 36),(R Z164 u36 36)⟩,Z945,(R u100 Z1865 100),Z2808⟩,⟨⟨Z451,Z3979,Z451,Z451⟩,(R u7 Z1148 7),Z2144,(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨(R Z596 u92 92),Z4057,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1405,(R u126 Z2365 126),Z3427⟩,⟨⟨Z778,Z4157,Z778,Z778⟩,Z1581,Z2626,Z3651⟩⟩,⟨⟨⟨Z290,Z3918,Z290,Z290⟩,Z996,(R u101 Z1898 101),Z2859⟩,⟨⟨Z479,Z3998,Z479,Z479⟩,Z1195,Z2198,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨(R Z651 u69 69),Z4078,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1501,Z2411,Z3501⟩,⟨Z810,Z1605,(R u124 Z2675 124),Z3724⟩⟩⟩,⟨⟨⟨⟨Z35,Z3801,Z35,Z35⟩,Z879,(R u101 (R u65 Z1692 65) 101),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z340 7),Z3945,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,(R u37 (R u7 Z1962 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z514,Z4023,Z514,Z514⟩,Z1233,(R u124 Z2261 124),Z3322⟩,⟨⟨(R u7 Z720 7),Z4117,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u126 Z1536 126),Z2485,Z3564⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z910,(R Z1787 u36 36),Z2786⟩,⟨⟨(R u1 Z398 1),Z3964,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R u100 Z2054 100),(R u121 Z3143 121)⟩,⟨⟨Z557,Z4042,Z557,Z557⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2317 101),Z3382⟩,⟨⟨Z761,Z4139,Z761,Z761⟩,Z1559,Z2580,Z3614⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3902,(R u100 Z185 100),(R u100 Z185 100)⟩,Z954,(R u100 Z1869 100),Z2817⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,(R u71 Z1165 71),Z2158,Z3211⟩,⟨⟨Z602,Z4061,Z602,Z602⟩,Z1447,(R u126 Z2372 126),Z3436⟩,⟨Z795,Z1586,Z2636,Z3666⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3924,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1009,Z1905,Z2878⟩,⟨⟨Z483,Z4002,Z483,Z483⟩,Z1200,(R Z2217 u123 123),(R u124 Z3295 124)⟩,⟨⟨Z678,Z4086,Z678,Z678⟩,Z1506,Z2421,Z3509⟩,⟨(R (R Z833 u25 25) u49 49),Z1611,Z2680,Z3755⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
