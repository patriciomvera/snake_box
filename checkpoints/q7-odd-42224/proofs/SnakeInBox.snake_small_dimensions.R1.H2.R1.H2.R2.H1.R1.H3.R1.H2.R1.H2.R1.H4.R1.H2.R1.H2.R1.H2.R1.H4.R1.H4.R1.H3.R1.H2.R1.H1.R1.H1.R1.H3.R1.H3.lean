import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2456502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539315) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 99135754527523827993837576) (lf 7047258185)) (node (node (lf 24740957888517) (lf 13087506460) (lf 24740957888517) (lf 24740957888517)) (lf 96218878664867) (lf 5839151123) (lf 679987)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 119311307448473) (lf 3178761)) (node (node (lf 8117414157133615939732) (lf 139652204838996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 123710025212113) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 876635) (lf 7449960547)) (node (node (lf 2214731785) (lf 116559507521576) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486564) (lf 990910679573102740) (lf 2089179)) (node (node (lf 118209782145171) (lf 13893107776) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 51133398294557) (lf 3375385)) (node (node (lf 14966579355) (lf 15435956326) (lf 14966579355) (lf 14966579355)) (lf 106115691389105) (lf 1876069) (lf 3195211))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (lf 1384489) (lf 14027432133) (lf 68726792429613)) (node (node (lf 5570224147) (lf 123156845821996) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 122060287959190) (lf 140203706269886)) (node (node (lf 88520954929289) (lf 15436636262) (lf 88520954929289) (lf 88520954929289)) (lf 35738222026781) (lf 121510733455517) (lf 3162407)) (node (lf 123705863954585) (lf 55531042054213) (lf 127558718357668) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 101716168319113) (lf 1827023) (lf 69826572574823)) (node (node (lf 46730922074117) (lf 15435874356) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 5973385289) (lf 3195139)) (node (node (lf 102815008792731) (lf 14362992726) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187741) (lf 53332690034775) (lf 3309873)) (node (lf 11476983971) (lf 1630279) (lf 130857454854310) (lf 3506533)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 119311039013063) (lf 7584161833)) (node (node (lf 918820095555379332) (lf 126454307012636) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 48933972369429) (lf 974935)) (node (node (lf 47830836387863) (lf 13893058618) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 6376104027) (lf 3211535)) (node (node (lf 1302559) (lf 14362214486) (lf 1302559) (lf 1302559)) (lf 140200686117047) (lf 1013431976714764496) (lf 3408193))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 88858040197222780681601030) (lf 1794253) (lf 1941739)) (node (node (lf 5436088337) (lf 126455112319016) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488437388) (lf 1761367) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 125357211287616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 53332555702301) (lf 3195163)) (node (node (lf 8191210140627843104918) (lf 17046683760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 869299194305118384) (lf 59930162274341) (lf 3342667))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 57727112224777) (lf 14832738501) (lf 139104127639781)) (node (node (lf 10403111059) (lf 138550008840236) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1777753) (lf 1040449)) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33539064438813) (lf 123709890928797) (lf 3326247)) (node (lf 123705863938201) (lf 97926681115943859833552900) (lf 57731273482279) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 116558433779736) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 46732801122309) (lf 102266795671606) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 53332287234073) (lf 3285391)) (node (node (lf 981886983952621714) (lf 917583) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 140202833862875) (lf 3473717)) (node (lf 29139809902627) (lf 98531217821735768159698950) (lf 1908841) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 647185) (lf 94569274638376) (lf 647185) (lf 647185)) (lf 90673421184014633310388236) (lf 12544200349672429731908) (lf 7986798647)) (node (node (lf 84022336846697872777953286) (lf 125356808634426) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437512784544503578646) (lf 6107586587) (lf 3326223)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 1013431976446263456) (lf 3342661))) (node (node (node (lf 11074084997) (lf 12214255623) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 1794243) (lf 62129722712165)) (node (node (lf 10805715081) (lf 11543150636) (lf 10805715081) (lf 10805715081)) (lf 3154468903) (lf 48934106488855) (lf 1711436585126035516)) (node (node (lf 48929945346069) (lf 139650862661696) (lf 48929945346069) (lf 48929945346069)) (lf 33539064422427) (lf 68725718556701) (lf 3391773)) (node (lf 53328528744465) (lf 869298094524989600) (lf 13134550210374361710628) (lf 3424597))) (node (node (node (lf 1122313) (lf 16912539772) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 14832738445) (lf 139104127590573)) (node (node (lf 46730922074131) (lf 12885426228) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 48934106603545) (lf 1024065)) (node (node (lf 7969822190145161560200) (lf 117661166649416) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311925) (lf 139103053717709) (lf 3522857)) (node (lf 106113677861009) (lf 117111478853765) (lf 56631493189671) (lf 3342687))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 123709085524113) (lf 1144045712696787118)) (node (node (lf 117108525670547) (lf 13893025846) (lf 117108525670547) (lf 117108525670547)) (lf 3691405347) (lf 123709622509781) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 17046683727) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1135011022429847708) (lf 140202699612375) (lf 3408183)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 57731273498665) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 1026915284316102788) (lf 8560262142083443769480) (lf 128108541313192)) (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 103915728511141) (lf 12544200349672429617172) (lf 2072811)) (node (node (lf 100615985504407) (lf 139650460008506) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 14967070875) (lf 3211543)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 35738356162593) (lf 6778806307) (lf 3342663))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 1679437) (lf 62129722662989)) (node (node (lf 14027071633) (lf 13087637548) (lf 14027071633) (lf 14027071633)) (lf 12819243183) (lf 103367511405016791359471638) (lf 2089087)) (node (node (lf 10330573015638421454856) (lf 14228676692) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11584825526706189451290) (lf 123709890978005) (lf 3178785)) (node (lf 88521357631641) (lf 811075) (lf 128108474179749) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 94568200896536) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 778319) (lf 1067481769849749676)) (node (node (lf 15944596496389) (lf 14227767348) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783085) (lf 5973401625) (lf 7584096321)) (node (node (lf 50031738724379) (lf 13422690376) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810925) (lf 9298167940976811344028) (lf 3375405)) (node (lf 2617548835) (lf 125908377182341) (lf 108203214782563847118569510) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 92369446043676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 5839167571) (lf 974931)) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (lf 11363464594523139899412) (lf 123709622509721) (lf 3490053)) (node (node (lf 103914654638229) (lf 125358553464916) (lf 103914654638229) (lf 103914654638229)) (lf 34638576148511) (lf 1843297) (lf 3522871)) (node (lf 55528894308389) (lf 48933166948361) (lf 57731273269289) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 88255274414894044026257412) (lf 99135754527527676485877768) (lf 7047258153)) (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 102157552558725185994768402) (lf 1666396739890462770)) (node (node (lf 30238247673875) (lf 105565599039546) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136010772) (lf 123709622395033) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 123159664394326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117051) (lf 123710025212065) (lf 3244349))) (node (node (node (lf 2483101701) (lf 3178881) (lf 2483101701) (lf 2483101701)) (lf 30239724199971) (lf 12175328519692063703106) (lf 7449960491)) (node (node (lf 3288473609) (lf 117659019165736) (lf 3288473609) (lf 3288473609)) (lf 8707655931444491223180) (lf 120960776315028) (lf 2089147)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 53332555767885) (lf 3408153)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 106115691389089) (lf 57731139264581) (lf 3244363))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 22542605918217) (lf 14832771277) (lf 59930162339885)) (node (node (lf 82814444134824463330082835) (lf 125355869110316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 118761685827734) (lf 1040509)) (node (node (lf 119307817394327) (lf 917571) (lf 119307817394327) (lf 119307817394327)) (lf 33539064504365) (lf 139103053766813) (lf 3211559)) (node (lf 123708011454623) (lf 55531042086981) (lf 129757741613220) (lf 3178841))) (node (node (node (lf 79791760533807327459983364) (lf 13087473688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160357) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 917556) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 48933972287513) (lf 3219847)) (node (node (lf 120407060603027) (lf 15034081376) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472891) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 93469629776035) (lf 56630687899719) (lf 127558852591782) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 918828891648401540) (lf 10469900316) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926403964965) (lf 46734814781461) (lf 974903)) (node (node (lf 47832447000599) (lf 116560715481146) (lf 47832447000599) (lf 47832447000599)) (lf 65424633159703) (lf 6241869851) (lf 3244303)) (node (node (lf 4228128799) (lf 138552827412566) (lf 4228128799) (lf 4228128799)) (lf 140200686117039) (lf 8302034753247350751392) (lf 3547567))) (node (node (node (lf 4630814725) (lf 11275395112) (lf 4630814725) (lf 4630814725)) (lf 88859811084653856798556166) (lf 1925325) (lf 15906726059)) (node (node (lf 5436219409) (lf 11275206696) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 48934106587159) (lf 8389501021)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 68725987057693) (lf 3244315)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 869299194305118368) (lf 13134568226422340206660) (lf 3195219))) (node (node (node (lf 1237127) (lf 917511) (lf 1237127) (lf 1237127)) (lf 10920940892388331929636) (lf 15906480325) (lf 130307900350637)) (node (node (lf 84672462880915) (lf 139649520484396) (lf 84672462880915) (lf 84672462880915)) (lf 26941189365801) (lf 53332287348821) (lf 8523751521)) (node (node (lf 7969822190145161576596) (lf 17047249022) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 139103322218701) (lf 3375401)) (node (lf 106113677893777) (lf 117111747322053) (lf 61029942616103) (lf 3277151))) (node (node (node (lf 110511187370117) (lf 117657945423896) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 62127843385361) (lf 140203773452463)) (node (node (lf 83418980732527781374738436) (lf 105565330604086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187619) (lf 6510288921) (lf 3293443)) (node (node (lf 1286173) (lf 1695856) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 140202833862871) (lf 3506485)) (node (lf 55528088969251) (lf 127008023060679) (lf 62129454243941) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 774711505958748292) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 9961593105864873607174) (lf 11274715176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307602444) (lf 12544200349672429731860) (lf 7986667575)) (node (node (lf 84023517438318590189256710) (lf 126456320278586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437512780695877238806) (lf 12765570287955625000986) (lf 3358995)) (node (node (lf 6375858207) (lf 15033303136) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 1013430876934635680) (lf 3211591))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 1925315) (lf 68726792478821)) (node (node (lf 11879456905) (lf 100067101294636) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 52232641470487) (lf 16980484317)) (node (node (lf 48929945346057) (lf 13423370312) (lf 48929945346057) (lf 48929945346057)) (lf 34638576050203) (lf 68725718491165) (lf 3440925)) (node (lf 53330676293657) (lf 565315) (lf 13134568224772871192612) (lf 3473749))) (node (node (node (lf 13745036271621) (lf 17046757502) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824421) (lf 15906480269) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 1597492) (lf 29139004465171) (lf 29139004465171)) (lf 62125695639569) (lf 6510288983) (lf 925793)) (node (node (lf 1269787) (lf 123158724870216) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 121510330736797) (lf 3195179)) (node (lf 123705863905425) (lf 125907571875973) (lf 108203214782563847118798918) (lf 3408225))) (node (node (node (lf 110512261177481) (lf 10201464856) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 1008921229322191048) (lf 7584194641)) (node (node (lf 86321931657349) (lf 116560447045686) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 119311441764553) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 17047347326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1564735) (lf 8265145767599913156766) (lf 3424567)) (node (lf 24741763391493) (lf 1646665) (lf 7584161895) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 8560262142083443753096) (lf 128108407095464)) (node (node (lf 927837191354318982) (lf 13087604776) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577765) (lf 121510599237829) (lf 2072795)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 104465954168998) (lf 1810525) (lf 3227927)) (node (node (lf 14966595743) (lf 15301738596) (lf 14966595743) (lf 14966595743)) (lf 11806208975238779502624) (lf 7181492323) (lf 3408201))) (node (node (node (lf 11074183301) (lf 1597575) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 6241755205) (lf 62129722662957)) (node (node (lf 14027202705) (lf 109962706092076) (lf 14027202705) (lf 14027202705)) (lf 16040468655) (lf 103367511432038939215052822) (lf 8523735135)) (node (node (lf 10330573015638421438472) (lf 14362894422) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 855787295844155546) (lf 139103322218715) (lf 3277089)) (node (lf 106113677910173) (lf 1614019) (lf 129757943210180) (lf 3424599))) (node (node (node (lf 40133852209157) (lf 10200973336) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824393) (lf 909391) (lf 1135037413930401964)) (node (node (lf 29139004497941) (lf 14362001460) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 53332287332425) (lf 14167666970339222224960)) (node (node (lf 10404224882845128286226) (lf 138551887888456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3391789)) (node (lf 2886000675) (lf 7822338331541218279556) (lf 131407277777063) (lf 3391845))) (node (node (node (lf 7379454313395251101828) (lf 10469408796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10994520702001000833058) (lf 6107603027) (lf 974899)) (node (node (lf 702645114753925252) (lf 126456051843126) (lf 702645114753925252) (lf 702645114753925252)) (lf 1387141674136125476) (lf 119311441666201) (lf 3514795)) (node (node (lf 121508719730837) (lf 126458065109076) (lf 121508719730837) (lf 121508719730837)) (lf 69823216705591) (lf 53332690051105) (lf 3359035)) (node (lf 55528088969221) (lf 57729259970569) (lf 7584161893) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (lf 95119098552483) (lf 99135754527527676485861384) (lf 57731139051561)) (node (node (lf 95118293049477) (lf 13892812828) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 1744981) (lf 1040503)) (node (node (lf 47830433718291) (lf 13087752250) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 977398781112287384) (lf 3227913)) (node (node (lf 8117414155484147122316) (lf 125358687682646) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691372719) (lf 123709890961617) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3342721) (lf 4630585349) (lf 4630585349)) (lf 56628540137507) (lf 1695949) (lf 7181459499)) (node (node (lf 5435957257) (lf 123156577386536) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 118761551593620) (lf 1925307)) (node (node (lf 6715326495144419672198) (lf 117660629778496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719529) (lf 68725987057749) (lf 3490073)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 106115557171361) (lf 59930162520133) (lf 3260747))) (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (lf 57727112241189) (lf 15906513101) (lf 68726792233005)) (node (node (lf 10134659219) (lf 126455380754476) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 999917878962077846) (lf 1040497)) (node (node (lf 119309428007061) (lf 1597552) (lf 119309428007061) (lf 119309428007061)) (lf 33539064504349) (lf 123709890928845) (lf 3260711)) (node (lf 88521223381137) (lf 55531042021381) (lf 1062977070777794724) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289417) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 29139004465157) (lf 16912449588) (lf 29139004465157) (lf 29139004465157)) (lf 797232803100295312) (lf 5973385241) (lf 3227907)) (node (node (lf 120409073885339) (lf 15302516836) (lf 120409073885339) (lf 120409073885339)) (lf 103916399599773) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 114912455598217) (lf 7047028777)) (node (node (lf 253969) (lf 138548935098396) (lf 253969) (lf 253969)) (lf 59927477723179) (lf 51133264076869) (lf 8523800631)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579116744491030) (lf 6376087635) (lf 3260687)) (node (node (lf 2080595991) (lf 139652339056726) (lf 2080595991) (lf 2080595991)) (lf 140200686117023) (lf 1013431976714764448) (lf 3178821))) (node (node (node (lf 78582687194285503361908741) (lf 11543830572) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 96218610196643) (lf 1794255) (lf 1958123)) (node (node (lf 9731940489) (lf 138549740404776) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 52232775721031) (lf 8389500989)) (node (node (lf 18143619768341) (lf 12885819456) (lf 18143619768341) (lf 18143619768341)) (lf 101717040758936) (lf 68725718556749) (lf 3277083)) (node (lf 18143888220177) (lf 869299194305052832) (lf 13134568226422340206628) (lf 3375445))) (node (node (node (lf 1368199) (lf 1106032) (lf 1368199) (lf 1368199)) (lf 10920940888539839889416) (lf 13758931085) (lf 139104127639725)) (node (node (lf 1220629) (lf 12214255668) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 48934106603593) (lf 1024113)) (node (node (lf 7969822186296669536392) (lf 13893173320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221977645) (lf 123709890863261) (lf 3408169)) (node (lf 123705863938193) (lf 125907840344261) (lf 57731273252903) (lf 3293535))) (node (node (node (lf 110512261111941) (lf 123155503644696) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 123709085556937) (lf 1144045712696983758)) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (lf 3557187603) (lf 5973286937) (lf 3318163)) (node (node (lf 51131384569883) (lf 16912449615) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472861) (lf 123710025162911) (lf 3522869)) (node (lf 29140078338083) (lf 7896134315035445444742) (lf 7047274597) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 1026915284316102818) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 1302673) (lf 100066832859176) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 12544182333624451366932) (lf 206716105719896)) (node (node (lf 100615582834835) (lf 12483166266) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503480342) (lf 14967087323) (lf 3178773)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 9371806279240076607646) (lf 6913040483) (lf 3227975))) (node (node (node (lf 10000375941) (lf 12483354682) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 1925339) (lf 59930565189677)) (node (node (lf 14026940553) (lf 102266124582956) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 103367511432038939215151174) (lf 16980353213)) (node (node (lf 10330573015638421454868) (lf 1695939) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11584834534455804051498) (lf 105181121531399715726983244) (lf 3473693)) (node (lf 87046201075363972919820304) (lf 581699) (lf 13134568226422339960868) (lf 3490133))) (node (node (node (lf 22541129293829) (lf 85772107743256) (lf 22541129293829) (lf 22541129293829)) (lf 101716168335525) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 46731190509587) (lf 13422362676) (lf 46731190509587) (lf 46731190509587)) (lf 91882494649641645491191824) (lf 5973401673) (lf 925761)) (node (node (lf 32437673631771) (lf 125357748158536) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 139103053717661) (lf 3260715)) (node (lf 123708011454617) (lf 125908377247941) (lf 108203214782563847118798886) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 941365585509941392) (lf 111225344864161882050265136)) (node (node (lf 117108525703317) (lf 117659958689846) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 119311441764505) (lf 3449251)) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3473719)) (node (lf 55528357437477) (lf 57729259986953) (lf 7047274569) (lf 3309935)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 745549) (lf 1925227)) (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 130304812884133) (lf 121510330671253) (lf 2072763)) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168982) (lf 53332555817045) (lf 3277079)) (node (node (lf 10671579287) (lf 138553766936676) (lf 10671579287) (lf 10671579287)) (lf 106115691421881) (lf 6913024035) (lf 3490121))) (node (node (node (lf 13221666949) (lf 13422878792) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 7315497029) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 13892943916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 122060287959238) (lf 14093884494345342271550)) (node (node (lf 88520954929301) (lf 15033983072) (lf 88520954929301) (lf 88520954929301)) (lf 1548349) (lf 123709890977949) (lf 3326241)) (node (lf 123705863954589) (lf 1630403) (lf 129757943210148) (lf 3473751))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 97318121808009) (lf 1712335) (lf 1957999)) (node (node (lf 46731190542357) (lf 15033172020) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 6510288981) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 95509714830349899919622172) (lf 9298167940976408625308) (lf 3440941)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 131407143297191) (lf 3424613))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 5704933395) (lf 811091)) (node (node (lf 954846693886673028) (lf 12214730806) (lf 954846693886673028) (lf 954846693886673028)) (lf 1387141674136125460) (lf 123709622493385) (lf 3547567)) (node (node (lf 121508719730829) (lf 14227996756) (lf 121508719730829) (lf 121508719730829)) (lf 106115691405495) (lf 106389051217826615441096736) (lf 3391803)) (node (lf 29140078338053) (lf 99135754527527676485877828) (lf 62129454227529) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (lf 125905424130211) (lf 114912455614661) (lf 7584161865)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064422562) (lf 48933972369477) (lf 974951)) (node (node (lf 30238650343447) (lf 109963645616186) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 1794139) (lf 3162383)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691372703) (lf 123709890896033) (lf 3375425))) (node (node (node (lf 2483200005) (lf 10201653272) (lf 2483200005) (lf 2483200005)) (lf 56628540203047) (lf 1679555) (lf 16040960235)) (node (node (lf 3288604689) (lf 125355600674856) (lf 3288604689) (lf 3288604689)) (lf 8707709974640019669132) (lf 120960574849172) (lf 1794235)) (node (node (lf 7896026205551489900678) (lf 123158187999296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719513) (lf 53332555767837) (lf 3522841)) (node (node (lf 14966841503) (lf 16912449648) (lf 14966841503) (lf 14966841503)) (lf 7121298999747529801888) (lf 59930430971973) (lf 3293515))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 57727112241161) (lf 14027432077) (lf 110016824881924623630630988)) (node (node (lf 10403094675) (lf 11543642156) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 122060220711062) (lf 1040481)) (node (node (lf 6789122479188201341064) (lf 16912449603) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860085) (lf 139103322218709) (lf 3309863)) (node (lf 106113677893785) (lf 97926681079912863791333380) (lf 1892455) (lf 3178845))) (node (node (node (lf 92918464454789) (lf 13892780056) (lf 92918464454789) (lf 92918464454789)) (lf 6789194545579406164104) (lf 62127843418185) (lf 110621361574202983892762670)) (node (node (lf 46732801187861) (lf 17046683700) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 6510288969) (lf 3252619)) (node (node (lf 981886983818403986) (lf 15436734566) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 123710025195735) (lf 3424565)) (node (lf 24741763391523) (lf 98531217785703672605851654) (lf 130857387475110) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 128107668971721) (lf 128108608659657)) (node (node (lf 385041) (lf 139648446742556) (lf 385041) (lf 385041)) (lf 90671650296583557193433100) (lf 51132995510293) (lf 7986798679)) (node (node (lf 47832447049751) (lf 123157785346106) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578662) (lf 6376087579) (lf 3293455)) (node (node (lf 4228112411) (lf 125359358771296) (lf 4228112411) (lf 4228112411)) (lf 105015911309487) (lf 1013431976714698912) (lf 3195205))) (node (node (node (lf 10000343173) (lf 1105972) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 1925327) (lf 1941613)) (node (node (lf 14026940557) (lf 139649252048936) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 52232775720983) (lf 68726792364093)) (node (node (lf 13745439023113) (lf 138551351017536) (lf 13745439023113) (lf 13745439023113)) (lf 1531963) (lf 51132995575837) (lf 3375389)) (node (lf 53328528777241) (lf 869299194036617376) (lf 107598382910851810972958756) (lf 3391829))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 10920940892388331929608) (lf 15906611405) (lf 139104127590605)) (node (node (lf 29138736029715) (lf 12482723892) (lf 29138736029715) (lf 29138736029715)) (lf 26941055115281) (lf 5973401685) (lf 1024097)) (node (node (lf 7969822190145161576584) (lf 116561655005256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977629) (lf 139103322218653) (lf 3457321)) (node (lf 123708011454621) (lf 125908377215173) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 123709085556881) (lf 1076488969238724782)) (node (node (lf 117108257235091) (lf 109963377180726) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 103971162662587912732344344) (lf 3326211)) (node (node (lf 85835946946058649289785356) (lf 16913129596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100905906333) (lf 140202833862815) (lf 3359031)) (node (lf 55528894275619) (lf 8486430125394151096454) (lf 57731273498697) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 1026915284114751620) (lf 8560262138234951729288) (lf 128108541542600)) (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 12544200348022960848916) (lf 2089213)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 1810651) (lf 3162391)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 1581121) (lf 7181475939) (lf 3260743))) (node (node (node (lf 11074117765) (lf 12885426183) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 1053962173398220994) (lf 68727060930661)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (lf 11879702695) (lf 103367511432038939215151126) (lf 139104060407996)) (node (node (lf 10330573011789929414664) (lf 14227767363) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11584834534455804051482) (lf 105181121531399715726917660) (lf 3490077)) (node (lf 87046201075363972919787536) (lf 680003) (lf 130307766132901) (lf 3539285))) (node (node (node (lf 40133315338245) (lf 92369177608216) (lf 40133315338245) (lf 40133315338245)) (lf 92919941079177) (lf 647239) (lf 1135037413930598604)) (node (node (lf 46732801122323) (lf 1695796) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 48934106505241) (lf 794689)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 33538661785629) (lf 139103053652125) (lf 3309867)) (node (lf 123708011454609) (lf 117111747289221) (lf 108203214755541699262988326) (lf 3228003))) (node (node (node (lf 6198790635083801870468) (lf 139648178307096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32438613270563) (lf 1008921229322190992) (lf 974947)) (node (node (lf 117108257235077) (lf 123157516910646) (lf 117108257235077) (lf 117108257235077)) (lf 33538661720085) (lf 123709622509769) (lf 3482023)) (node (node (lf 103914386186389) (lf 123159530176596) (lf 103914386186389) (lf 103914386186389)) (lf 34638576148527) (lf 9371950412022486253726) (lf 3506487)) (node (lf 29139809902597) (lf 44535120437257) (lf 7047274537) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (lf 30239724216359) (lf 876621) (lf 7315742763)) (node (node (lf 1140957193) (lf 13892911144) (lf 1140957193) (lf 1140957193)) (lf 6936768500368374268044) (lf 120960776315076) (lf 2089195)) (node (node (lf 100615985488019) (lf 109964048269376) (lf 100615985488019) (lf 100615985488019)) (lf 101167352037526) (lf 68725718605909) (lf 3293463)) (node (node (lf 12819095707) (lf 139653278580836) (lf 12819095707) (lf 12819095707)) (lf 106115691421873) (lf 106993846205060452603936802) (lf 3162443))) (node (node (node (lf 13221798021) (lf 1695879) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 7315628109) (lf 62129722466349)) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 999917878962077846) (lf 17114587327)) (node (node (lf 101715094462613) (lf 15302418532) (lf 101715094462613) (lf 101715094462613)) (lf 35738222026805) (lf 139103053766869) (lf 3178789)) (node (lf 106113677910169) (lf 1613893) (lf 1062977070777794724) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289445) (lf 1695943) (lf 62129856929895)) (node (node (lf 29138736029701) (lf 15301640244) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 53332287332377) (lf 3187075)) (node (node (lf 10404369013426501148690) (lf 14228774996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187757) (lf 1826911) (lf 3457325)) (node (lf 11476967587) (lf 8412670172895966150788) (lf 130857454854342) (lf 3457381))) (node (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318601250) (lf 6107619411) (lf 811059)) (node (node (lf 954848892909928580) (lf 138550679928886) (lf 954848892909928580) (lf 954848892909928580)) (lf 1387137825643986964) (lf 123709622493337) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 138552693194836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691405487) (lf 123710025212121) (lf 3440955)) (node (lf 55528894341157) (lf 99135164195684672269221896) (lf 62129454227497) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p2456502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23542e488d88a6b12bc29a88d11162191e16e8266883b015420e88928c7f0f342e1441d8b5e10722e7c49509972734403441d883a0a3408080a100aa015c029808f0042009400f8051000a000440e84cb0b9e08ac3d887430dea1b8c399875302e60cc413d45af8daa238a1aac34106aa233c34e88e48afb05cc1cd89e30e61132e20e8101014a028402a805700a6023c0468021004a007c028881d0b9e1eb43d787b10dfe1bcc37a87fd0fa61ccc0b9833109951076146808d011e014c02a822906160c2410d81010146028402b80910042007c0288007000a000c00081130e321c7437186e90ea61d143cb827b04fa08ac1f283310b36188c20e839b0f0e1bfc3f285d30be6238a29ac8df041a22c220ec893103a216c25781730e5e1bfc3f285d30bd21072257c32b11a1107613788d105ba22c2146c08d011e014c02a8229060e0c2c184810100ae01440028003000212bc08984a9083a14d41ab8353069205b414688930ac21b8c3a1822b0b8e15f431f8595014a028c047808d00460094002800311c617ac2d787d90fb61bfc37987fd0fee19d432f827f0eaa1ba4396815f0a221a0a31fc85b11a6235c4178a2311a915f605280a100aa015c029808f011a008401280510b9e1eb43d786ff0de61ff43e984cb84520c1c18584cb10b5158604780050ea6287c50e44cb91aa040426587c311a1132e23c80050006132c2be856102be1cb4374875504fe166c341453582020234047805300aa08a418483070002000c2578113083a0c2c05180a10122008c010801f000e001431f839b0f0e1e2437f86f30ffa1cc43ad81730526142c30f8a1d08461b8c3cf87430dbe08ac3e387ef0c8e165432089eb0dae14d2355c9390035191e3d386ab0c8e1b6429a47a78a621b54323463f82020234047805300aa08a418483070002000c2578113083a028c050809100460084012801f000e001431f82f914361d9c3b4876b0f3e1e843d386f50dee1bec36f86e30dda1ccc3ae87df0f6a1f1c3f787430eae05cc149822b143e187c5108a278b2a17b42d84a21931e288431e86d30a692896420895f013528863558646931f11e44c7463f82020234047805300aa08a418483070002000c2578113083a12a405180a100ae008c0108025003e0144002863f0a16287437187430456171c5108a2511c6165431d85eb05261f742d74a2590b6234c46b882f11aa224c511c8df11b20fc41e786150a02105a510c055000204040468053000612bc0898051003e0094010802300ae0284051863f103b149c40e498f899e12523eec75d10121f72411c905106a006a40ec85b11aa234444987c391ba1d66195871689df22942778758883f263c20f87598a06053a31fc1730e661cd437a86f70f621d7c14985cf0c7e18ec471463f8c5e235444988df11b214ce1e785298c2a16ea20fc92903aa263a20ec0a30142015402b8053013a023c04680230042007c02880050006107420f85290692057c13f872d0fe61d52294c63f0de61e241cd852905f21d9c37a87330eba14ca31fc7310eb614ce0b9843f052514a621c853305261d7c37b873502e6146c294852f0c7d1c5e28187168c7f216c31f88d911a2224c46e850106561c5e0ea814e8c7f253448f8953129e11d427f81d50b25173e2678498895f0234047805300aa08a418380a3014202440118021003e001c002800300021c5c38c871d0dbe1b8c37487290ea61e843d587450456286c50f815f143a0d2405180a10046008400f84af02e61cd437b875f052614ce31f88e289df22640ea88a4895f208c3e1808d011e014c02a8229060e0c2c18480a50146028402b8023003e001c001843f0a5214bc29982930eb21d6c37f86f30ffa20743c487f7100e0e6c2578483096612ac27786bd0b961a52277c695104617cc36d44af895e13bc51045c98a02127c1e788de895f288425786830b9e172433a86bd0db5288634185c90d29287e210815904fd28763d0872901220234003800302be09e42114a1b86ae0be43b386f50e661d740b98293087e142c30f8422845300140018001022208a438e87f30e8928663b7881f0e41285e04984230e12204c3d047e990121fa23bcc6fd0ef1285640f881c942718442f04a1193be20123b9c8090ee51eee40487ba941f08842ea4a0d89b22542505c6fd0ed9282609b8a078eca205c3914a0593d21daa501c0ef094528062fb895693ff1ff434149fd8126019438388110e0127ee34885d50cfe0c4a4fcc7990e23024c378871093ef054c0d449f583e20bea4f9c1ff05f507860f0823e93e3070c0eb809a93df1db434a86fd101d27b60fc82fa93d711e434149e98df61ed24f3c6fd0f6d279617482fc93c7205c3c44815902e20524f0c9dd1009277e40f87e493bb207c3b7417182e605c4040815702aa276e00480930dc2204c38449d980121b9637386e493af16b44eac76913a71fec3ef49d185ce0bf24e7c53f0aa210da4e6c8170f5d272e29d854b086d272636b8952938f002421186e510061e8a4e2c6f31387201c34a49c1886a156a4dfc6f50ecd1bbe00486f10ddd26f640b88069377201c4dcc8170ec926de34f86a1086d26d61b481cf075910ce219801a936708842ea867f061d150e2a18557086d26c625b8681062126be1e7849e935b26b44cc85f3133526b62fd85ed1341) (q (ReplayFast.packedGroup 6 0x1c7e02b871f1176057c46a471f8202014438f87d28fbb26f43ed47d3916e0cac38b88c10da6231a396c2db01351c7e080805102be12bc2b0c33311a110fe40b87da86671c5c46e86d311c50a3626e828d0db1057e0b680a30142014c048808d0046008400f8007000600041ab83030ec61d9c37f86f50ede1ccc3ae817305260a3c285843f0c3e108c2b087a50dc61ba438c872d0222044c0af86930665085e138826f03ba085a199c2ef06660c3a323c7b10a4e191a0b6c16d0eb51bb6376871e8f0f1adc34c89ce8a570d6c29581728eab1b3c36387548eb7015445586cd0d8a1d5645683318d2e22ba185c479092905b60b6802100460284051808d011e014c02a822906120c1c3aa42958382053a148c56b098105b600e8051003e00940108023013a014c02b80550142028c080821b011a023c114830906160c1c0b6829106620a54432885910c20b743e3886f05fe1da437b87df0e6321cc2fd85b50c6e1b142bec8750d2e21da14ac051003e00940108023013a014c02b8055014204040a9821b011a023c114830b003a028c184830702da0a44198857d05fe1d943b387690ed61bcc37a86f70df6201c39987df0f6a0a5448f88bb06560b7413785e912b21a5426486d3029e07544a94295852a0cac39885e90c2616c42ca892a8e630a5419588b71072247414c89230196006c102826b0b6617ec2da86370d8a0d5649786971261032e07780ca853324b42fd85b10d2a1654267892b124a0fac2f14295852a17a430985b10b2a2684495869509921b4c0a781d513210a56136826f06aa24744908839116e081414a82d70532006c04d87310f3e248a398c7310992140c24c8527124d1cc60a781c10332249c19d852712060d140b9435585ba0b6c41688bd06aa026c45f86df837e14040a7457d80a2007c012802100460274029805700aa0284080821b011a023c114830b003a028c184830702da0a4419882ff0ece1dac37a86fb0e661ed43c38341803a014404e8057020210740508053011a0084012801f0006000436f861506820cac45b820d0afa126424b8173099e14441a2872f8226057c1a9c71910261ca21a0c61504da09bc106882d117a1cc445b433190b60cc43e9834085231cbc148835307360a3c3c488170eb51cbe1ab82f9051e1cbc3b3429190b60cc4471863b0bf616d43ee82908e5f20243ae4331895e235c41788d511be234430a88e304de0b6c04d81bf029e140c36988dc851b132c34a427b813606fc0a3416d851a0cc40b6805500a6023c397808d04520c1c0118021004a0014000827b112505b60478055051a0cc4046805304520c1c0b68053011e0154397802300420094002800104f6216a0b6c08f00aa0a34198808d00a608a418383090202028c0508023004205b440e87558eaa16ba40ec08f00aa1cbc10d8057004600840128051003a0014000834104f70bfc3b486f70fbe09ea2d9c8c705ba24b21a0c8d5095e22c446882dd04ce0814469882f0f4e23620b6c08f00aa0a34198872f011a014c11483070616086c0808057004600840128051000a000440e82ff0fa605b413dc5b10b66187c13e87530dc61d0c2f6822a82db0a34046808f00a601541148309014602840108025000a000c00087db0fbe1bcc37b87890f660e6c1a0816d04f6125c3a9847911871b8c38c81128fa71f4c46a481d811e0154397808d00a608a4183830b00460094002800300021d8c3b486ff0dee1ff43ef85b30c3e09f43a986e30e3227ac089472f800a00042ca8597045609f42e4874286ab12142d0816b116e0d5410b801501fe051c0a681d509921cba3e9c4af1162234416e826f0bd2184c47085950b621f6c37988070d2a132426e814f03aa2372323c6f50e6605ca1aac8bd105a09b413385e90c260b6c462809b0b2a06fc2d8814f0fb613244e24331851a0234047805300aa08a418383090146028402b80230042007c1aa87550c8e227444888a710ae1f4c4508501079e0bfc3b386f50e660cc40b9851b093d1f4e44c82ff0ece1bd439987d30a3614c445686510fdf0dac35b47d382e60cc6198835b112e1a7445646478042008c05080a3011a023c029805504520c2418383550eaa0a3410d805700a2191c432885910de218416e87c7841a185413546478042008c05080a3011a023c029805504520c2418383550eaa0a3410d810100ae014400e864708391d561a7875505f226e43c4441d8f0e10743e1c7c3041a081c45b88bf117220b400d832b0f3f14043cf47c39252230c423893f12f20cac10287a78a02006c3cfc0ef0299107620e861504da0cac4918797879e1702323c355051a0234047805300aa08a418383090436028c05080570046008402882ff0eca1d9c3b586f30dea1bec3c487330f6a1d543238787923e255445d832b05ba08341334755869e0e6a323c101013a008401280510c8e1b7c30a820d116e20b445e832b04de1cc616d809b037e053c26485030e5f126429388c08dbf24a4195841f0db3149c26e84988c8f0284029808f011a0084012801f00a200140018001083a1854136832b116e15f424c8173099e0cc4089827b0e32172640987528afb14c449785358ca216f220ec92911860cac3234355851a0234047805300aa08a4184821b0146028402b8021003e014420e889310b614d41aa857d0a36) (ReplayFast.packedGroup 6 0x274050810102a6216c173841d0ec61bfc3b7830f06e61da437b87df0ece1bd4399815f05ba219c413826b054621bc5138871046a026c15e88730da60eb40e1886c857b0dcc1b5835f074a21d442f81a90a560dec436856f10ed0a8e029808900ae2194151879710d10a8e0288053011221840af82dd04d60a64192885d0d1605b400e802100460274080815310b60b9c20e87630dfe1dbc18783730ed61bec3da8867104e05ac397886d10e60a8c04d81c3035215bc362887685470b7415e88bf06d61b3443a429980a60224430815f05ba014400f80250042008c04e80a1020205b442d8867104e09bc138820d10de0a6404d82a310ba0e1c18e42a38d160b9c20e87630ece1bfc37a876f0e660c3c1b983a9075e0dac0e1886d0a5621d214cc8e1046a217451b887082bf014c044885b02be21620f0c7fb103502260b681010142015c04e80230042009400f8051003a1c7c0f0891f04f60ca425788eb083a1da437b87df0112184c30a80cb9256289c4944089803a014400f80250042008c04e80a10202054c38f81e100ae247c0b6827b065223ac34584af05ce10743b186ff0ede0c3c1b987690dee1f7c41c8921123a0a2404489230196006c102828d01360a64118892b144e1e5c494429984d616cc36986c5124e24c40e0856f03510a3610282d7045a09aa044c01d00a2007c012802100460274050810102a61c7c0f08057123e05b413d832911d61a2c25782e7083a1d8c37f876f061e0dcc3b586fb0f6a20e449086d9124e022404d81c1035215b44c7892481130074028801f004a0084011809d0142040438f81e100ae247c0b6827b095e05ac16b828d04aa107c15e8929117e0cf440e8531125e194415185c5089a0222146c71f00ae078448f802500420074028801f00460274050810102da09ec257832911d610743b586fb0f6a1da437b87df0ece1bd439987650de6201c345828905320d0213dc8d104f617a43098615125a24ac49485950d0e289c3ec87df0dfe1bdc3f287690baa1984498841d051a23aa323c22f063d0a3641c89210da6249c281814f0382026c20f8391063109ee41c8921051209ec4918501147e053c102826d04e20adc2d9809b03821b4c493427b91a220e44908289051a0834494827b01360b5c20f826e84f709ec32383450dbf0d6c481842f8d3a24ba20fc235046624ac51b88ea8667282c17f4295845a099a146c839124209b413882b70b66026c369827b924e140c14a41e18e3e05b408080a100ae02740118021004a007c028801d06560b740f08933129a20f446a828d129e09ec2f4833311de287404d81bf028e03bc00d8205045e099a199c68b05ce0bfc3b187650ece1bfc37986f50ede201c399830f0d2a0dcc264814f075207541b589530a56256a13dc83d129a24cc16e832b04e209bc106820512aa006c19980ef04f50a3641e894d05ba0cac20f85e9051a23bc50e842f01350a3634582e705fe0a343b289530de60754403814f09921a5220fc83d129a0b74195827104de08344aa8333013606fc519814f12a6132427c895108f212543d987b50dee1bec3ef876b144e255c11b88ef083b0b9c17f433391c208d44778a3712ad0786195871f02da05ac08080a100ae02740118021004a007c028801d0e2e0ccc1c085e90c26185420f89670133184c30a809906561c5c16e841d04b2078411787c3144a10be0df8a4283c31b7c0f088bf06d628e4280814f037e026c212842f0112195c15146df92ca1b7a20ec32b0e2e0b74144841d04ce08143e18a39144a0e1c18c409986561c5c04c8a1d118a08b43d387c314711e9e49f87a712f123161958a1d01321c5c16e8289083a099c51c82050f8714043cf89bd0035107e195871705ba1f0c4b3841f118a258c04d81bf070e0e9c19e836b1441259e42286d3109923163238a2b14660d141be89090135107e38b841f118a1b645158a330f5a0dcc04d86ff12ce23c43b78687145d1f0e1958717143a107c3e188c591ee2644173859514591f0e3238a2b068a0dfc3698914883f107c4cc868705190e06195871705ba0a24138826f040a01341c087c3147e29044628a2509f606fc4ba8689145223cc521c387075d28a617382ff0ec61d9c37f86f50ede1ccc1878a2906e60dac1d34a4191c208d451c4a3f8a021e7c51ec01b14770eec1de8416947323cc4bd8a3785ce28d62ca85ed145b0bfc49ac9d50b610e0616e832b04de0134138820d0e2e121451688c5099213ec49a809b037e28cc4c18479092a1ed437d876b06060cf41a283a70702243a519c6470db228ac1a287ad06e60e1c1c086ff11d21dbc518c68b145f0b9c1874935884a24d422e845f07be1052516c32b04de1c5c4708235058228ac4c888f705ce0bfc3b487fb083e16542f687df0b6128ae323833d07510cce1958332917f0a7c150845301111cbe0508053011a008c0108025003e000c00088bf0a4e125c1a2851108f21cba514c9770a5625fa511c3810135288645f881d0a62265250fc7df0ff61eca50ec2331271286e117831893d70ae44f1c199013526f61dd83bd084e24d423b841292730e1418c48c5829e06fc462809a91c30b6c46fc23304dd233e37b87688dbf026c36f8978918b117422f8418917f149c40ec1730e661bd43b387b106021a0424b46478c8e1b623e9c7fb0ebd))) (q (ReplayFast.packedGroup 6 0x25e400e8051004a008404e82a10656008c0b5832911d6107451c876b0df61ed44c789250ec61bfc3b782e70d16248404881c9029209fc4818175116e0d640f1427f868e078e497854f071d001e028809d020202440b580230042007414a832906560c0c47589210ec61a2c17380070dfe0cbc3b7827f116e05d40a481c9124e1b3c217417586ca03b400d8205050a05d419d8373061e086c0f1429580a204041504091923a1d644de400782d602240808053013a02340118021004a0144001800105420ca4195830311d6240c3b187670ed60b9c37f86f50df61dec40c87b51472263c08987190dc61d4c3d08007124e1b3c14a892e800f0094010898f124a02440478007000a07241c7851b0a9a14f42a78497086e24bc23d861d06721ac4211864504f90e3e2c6856b12620d36362892c854322fc0a781c712f10a5634b833706f624c2116c0990202028c050809d004600840128051003a08b42d7427b85ae237a0bac16102ea0a5404d422d84f60ca4150839b045a1b5442642a18a06142a116c57d067e0d4419e834d122e08b41c7428d81ea0a062aa84a2845b09ec19488e9083a1dac37d87b50ed21bdc3ef8909120a07242a7828f0292242c076898f00362434116809b0ada1632116c205050208b416b828d05421f1c2f4862f0b6a24421cdc27b06520c0c36886d50d921d943798789073623f41ba8561122915f636886c90ac31a7435189aa8a17142c3da86fb0ed6107436b88f68a171404520438f8dae243a14ac2d7053d09ee45f8a368133022405080230042007c14a809904f509fe08080a300a60274047808d00460084012801f00a200140018001083a1d9c3b586f50df61d743da827f14721d4c4c788c284f70144080827a87031bc43d4427b90fe0cac3944099803e008401180a101120a5404c8329065612bc47582e702221b7c17c4099803e008401180a101120a5404c80510202158204cc051003e008401180a10202022414a809910721c5c4b3411185d20d1417c4099803a014400f80250042008c04e805701420404044829502220cf41a2835b06ae026413d89210e2e258c369896a84f709ec0a78503070222dc46086d30b660ec21c0c14f0a0625e416e83a706ff0dfc511427b84f622dc0df809b06fe0d3e16d83a884f709ec2818501085e0b740df809b06fe1a744ca8a2b12fd09ee0a68195002e0e0448e4195829a065434e892f037e026c114c28306fe0cea04cc909120622d416e8099013606fc1d8409992061c5c4878a1d11d210743b586fb0f6a1b644858099051a28fa088c01d00a2007c01280210046027402b80a101460404044829500aa014c047808d000a000c000816f0e661cd437a86f70ece1ec43af841d0602044411482e90e321b8c3a9834f04fe09ea1c0ca3b01fe121404c427b8d3a09ec4598999116d09ee13d87170702288404c434f921223a44818a1d0e2e026c48781bf0db2053c280890a852b0d3c5194195832a031c04d801b05ae081414a434f8b5e056e1a7816f02b60c0a1a0c233071e0c6217cc16f05f2056e4df8732811301541a0889300aa014c1a08857011221e402b889d020201442be8899038e0a3c450850b0f6a1bec3b5815a851f1404147457d8682206a147c0f5029109fe14782930c3e09fa1a0c34100a6216c43d8861011221540a9815b0ed61bec3da850b10d215f44338863149a2922527c46d0b2529362a481cf06da1adc0c1845314971a6434d84368afb21b436386cf0af9292643a8a458d9a21ca43dc0530e610d06044810100ae02740288341148a234446a88d7105e21ec25788dd8e2e071c46e86c70d9e239c44388e4948b02240808057013a01440ad876b0df61ed428586e714731444195887f1246140407a8149039225e649389778da624b2288c729117e1444280892312be21044bb81c70d9e1b1c4bf8981110f0db4517472990fe1c5c44386d311151b9e48f8883129e0cac0e380f5028d14460a6814f01ea25e20adc08900a6023401180210006000420e82ff02220ba438d815b0dce1caa1a0c5af00ae0d043b586fb0f6a142c2888a45139114461a0876b0df61ed428580890202014436a888b12fa03d451c81488a170224029808d004200940018001131e044c38c86e30e520574288850b092d27264a784ff1391291e0a781c9139129162808021004a0d043b586fb0f6a290636b83529473072451bc6d70daa264a1a6c34d067e22d2519c6d5111528be1d58a2987160e3404d4a2584de0774138499986fa0c724bcc1c712452596119809a918b281424a43418112014c04680230042000c000830305fe0cfc173834102b522fe28181c9029d207650283008eb70dac3c3408981121d6a40dc0550fcb1b5445547c387260c723d3c23704d91cc636a88728e5f1b544ac408981121c7e36886d50d9214ae4d3841f8d2e26a21a9c4c90a0613ec4bb830b13050d061a9811085471bdc405416d86ea0e6a0afc3eb098502260b6810100ae014c0118021004a0224432886110b6057c2f486130c2a21cc438886f0d0e165451387d90fbe1bfc37b87e50ed2175420e866110ba21dc192829987120c720afc053011221840af80250042008c42d8299064a217420e87690dee1f7c151820d057b1cc443742a380a602244308299064a2174345816d00a2007c01280210046) (q (ReplayFast.packedGroup 6 0x1ba438e4185810e0614153815304e60ce2373c697129625cc52586990dce033407380e3111e21dc2a186f50e3b1c5449847198d2e1c5636a89a88deb0db40e386b708a6061a373c6970d321a7448c894b12e6292c37184cf0d120ba4373864f0caa26a44cf88cb0bf607fc4f783008dcf1a5c34c869d1232252c4b98a4b0dc60ba437346f18282099a374c9cb03aa140c52746e788f2133c34482fd0ec61d943b586ff0de61bec3fe88070f6a1a0c34a898f0b4617a41df85bb133d1b8e4b9894b067a0d141a1888f1196150c32a86b6811b1a5c4a5897314961a6404646df8d0e1a2c4d289010c8b04740af461f845e0c6a30ec1f304a115f621186e90f4914d610f8377061d14961e584f3093d14460ce81688a171f5439244ef8ece1bd440c86b0895f0d0c17489f4892f056c107826d0b7a1704225803307b510be08e831e86a7193c4b9894b06a60e6e4cb838f8da626a21a9c6b70d32272a1a8c3eb0c1e178a1a0c69104420c3a19fc68b09ce1a52198c9bb05f90be6021804506250af62f8822104950a864dd82fa852b14fc253428f81c60c0a10cc81f0f71085610a800f043109ee1ac82fa845b0744171832b075d0656107826c81d7002407586dd10221c520bac3d5093d05be1e7860f0b8105b624f86990d360f5421b415b841e0f642e041118232026a046c9cf01190226044888f0d8a222a046c3cb093d022644586cd0d2e223202bc5950b5901561f8861307d9014e23c84b6803f1a0424a400793aa0bea002c81910121ec2001c68d06f60c42000c055000e224c00088ad00060d1c0884003804a008400380551126000445680510202015c44e801f00460284044805310ae000c00288790da222640e3828f11420c9c44a841d0ed61bec3da898f11461b3c45285030ec61bfc3bd82e7011a044644b86a30d8622ba046c33706f60a44457400582b60d6c44c82f9064e0b9c44a4003800621e445f86cf1149000e0ad86cf09dd000600380551126014c42b8057113a227c44d80890202028404e808f011a008c0108025003e01440028003000205b4088887902de071c1b6869d064e0a3c44b889511420ba4345841d0ec61da43b586ff0dee1bec3b7877b0fbe1ed44c7811311461c7427d86e90e8a06541a1889102ea0dcc187822b144e229c32886b70d32150a0cac055000e1a7444b8089066e0dec19841759056227c0ba8755114905d62a789b50b1a0b642b6809a82df1f9444c416d9056227c0888879117e22940b68899038e0db451786c7115d05b645f86d711490446088869d112d032e1e785ba800f014c0038a4900a6001c01280210046015c42d886501961a7442f82e902da184c30a8871146a21ba0b6c69d10be0d0c42c82e905fe1da437b87df02dd032e00380530042008c04480cb10c2216c34e885f05d20c043b186ff0ef605b4192817510b905be0b782bc82eb1a5c43b837b066d05be106853482db014c003885b00a6001c34e885f00a6001c01080230202022417483010ec61bfc3bd833706e61a5c43b837b063a2172065c053000e1cc204cc7a10845024637d8736800f022408080a30142015c04e80230042009400f8051003a001c499894d107a235404c891f0656032c44186e7038e051c0a780ed003605bc483816d067a0d0c04888ba82df071c19582a082db13240e3832b107a253417483010ec61dac37f86fb0ef61ed44c7849912a213e419b895306e6149450d895b11de0db4517837b12b9032e48f8111120e032c264816d06b605d20b6c83d129a0444483837f065624cc0b787330dea1d9c3d8841d060223bc3408a1d1436125404d801b129e06fc077814681970444483891f065620f44a68933029e06fc04d8a1d11de0b9c17c833d06b60d5c0ca88ba8133056c4418099065223bc20e87650de61e24065857d120d032e19f816c8133291c4e48a470196241c1168099060508b61a881758d3a256a065c2e9067e0c0404cc76b0dae1bec4a987b509f2263c4a84007820202740288099045a001c46b882f095e237446840078202008c010802500a2001c02688390656071c147814f108213ec421898f0f6a1bec3b5841d1066032c41a837d0631032e1748301067a0d0c416809185ba0ec2003c02300420094003850109f60244194832b11d6248c49283410839024602880250042008c04e8101000e13ec280850302d6144414a810100a200940108023013a001c28084fb003a0244065814701da0cf4281827b07560ec416e82db02ea1ed437d876b083a0e3c1c3809b12120d0c45e41758a020d4c3678174871f23a41a188b284f7247449389251206006c4c783430f6a22dc37d82050ed61074475822f04ce1b4c2d940cb838e06e44908923124a240c04d898f06861ecc3da88b70dee1bec16b87df0ed61074475823304f61f1c30980ca812313ec280809106560c0c491892506831db44f3898e812313ec280850301220a5614a83410d9e1b1c2b04341924e258c150c36106fe0eaa14ac1c70372248449189250136263c1a087b511d61bec3b5841c8123140c048827f8d9e078e36689928123140427d8091038e140c0b5851102ea1ed437d876b06020ba44848917121e0db451786c7123105d60e384fb0a020d4c4c786c712c2262c443898c8123248c4928903131e0ba440e40078202014400382a10656) (ReplayFast.packedGroup 6 0x864402486f8d8219a421b885f8d9a251242dc6a306e12166366884c90af1644230856f013621560258049029d05f635481d506560ebc1d8838306e205f441587fd106b1b344b5482b80de02f240ec6a3136e15341b847fd86560ebc1d8838307160e341b8809b02f61ff240dc42b13811ff60258049028d1f9623c84b88abb08d433585e08ab315742148558832b01b40ca47db8cf619e43c3463d81c613941ac851b0c7a1d943b3876b102e20243ea880710321ed424c84930cf21a5435886cd0c5e19043ed899a8fbf040426047db8bd20efc2dd46f38eca205c40384e501c61dac3ea87b5092619e434a85e909ee1bca31ec3590a360bf41eb8681000a18f436187c7922a1ece35189a88f631b3449646f38b2206ac07187650ed6205c3ea87230f6a1bcc24c8051077e106a3d4c4e10e691e96039826e8dbb204436e80088f47053c0a880c502511c1640187048f370c9450e478785fa2814249475b8f52108a393c4df01c61c9a3acc1f90bfe09423a7c21b06451ca62ca85f1057a1ca42d647278276281c17e471985ce0c4a384c34505f91bde18f831d0582278a379c0e3027505e633f86b102f216b2371c075082d19ce173827a8aeb041c08189da89cf07e420e43d7868e2792198c2ff04e71a0424941e1919e1d3a002c6b1000a124a0cdc10b0d260c420c2c2e105b2026a0bcc1e10fbd05b634b835309ce2602046c69712e61a644a583531302273c525869d12320cc44cb808d133e193c1ea816d0b76170c3c384c909e217a40f2833d131a239c34482e90541023634b8331132e09cc43b89730d32252c1a98981139e292c34e891911ce1b8c384808d0946132427e84f112ba26342ba8689138a0612046c69706a626040668719011a25cc4a582730e121e1c5258699139e0cc44cb81a102f2127c1eb80fb018a1a6c2208589033615dc26183e1077e2574473869d12321b8c174887709da15d417e87650ed21bcc37b879b100e1f7c1fe86950cee16ac33989a88e331a5c47386990d3a24644a5897314961b8c1748331132e0d4c4c084c909fa13c44ae898d0aea1a243af47098d2e1a6434e8919129625cc52588e70dc60ba4198899706a626044e78655089626a4465849f03fe1324278898d0bf61a2415046fd8dfa1c9a273c4c909da02344ae438f8e12024a198c697071d09ce34b89730d32252c1a98981139e292c34e891904e6257447386e30e3224c42ba8759132e139c3ad899f07aa0cc23adc697129625cc525835313021c64498875b119609cc4ae8699139e1d644cb84e70aea1a7448c88e70dc60ba40ff87a28ebb16542e94331893e129c06683310eb91d6e32a875a8f470bec3b486f70fbe0a8433b86890b6226341df84f5093d1d660ea875884e71a5c139433185d20cc23aec4f50eb91e260ff82a185421a520c2c2e90eca1df417e82fb01b607940ff81848ebf27bc17e475d931a1a2434a475989fe06862c98441093d05a60d0816885470a8c3a747558dee1d3a3a9c9e10d291d3611b831a89971a2423c86950996124a39ac7350de6201c34a86770cf216c450f84948243048418f47458d16240239bc7a308451cd63d787db0dd11ca621f874c8e4b0474261457b8af604d237dc3c10bfa16d20c2c8cb030a223a288c0c90a211ba62d8867d092918fe26d863e86170f04185463f878212622a1c11d06390dd6030813a86a71a5c473894b12e6292c34e89190d320d4c2a183750e3224c41b686e9100e1bcc3b286fb0e520794392863f133d1ca617482fb05fe0d0c06680e3119621dc04381c7030d1c960f281ff03f2232c457808705ba0aa237dc69d0d2e2464174894b12e6292c34c86fa8dd31a5c4a5897313521a7448c82e914961a6437186b70c5e193c32a899f119617ec0ff82fb0ed21bdc3ef85ad0cee1a5436984e5132e1ba443b46ff8d0e2692373c11d06520c721bac69712ba13844a5869912e60d4c473869d12320ba452583751352181c34a88070de61d9437386fb8c9e1954371899f13e6232a373c69706a6252c4b986990a861c64498836d0d6d0dbe30885bc830b0dbc0c243758d2e0dd438c89308dbf038c24a43758d2e19dc4ae894b0d3225cc2a1836d1352181c35b869d0d2e2464174894b12e6292c34c862f0c9e1954371899f11960f040ff80070b550d4e34b88e70dce263434e891905d2252c4b98a4b111e0d1407382fd0eca1dac37986fb0e9a201c3da8725134a0dd44ae84e10aea1a5433c868b092a24041df83c1133e193c1a985c30b76079430889a9115e1b54498836b11960b4412582510436018443b811d064e0c7a2bac6970c0e26a21bac69d0d2e24641a280e705d21b9c4c682fd0ec61bfc3b7894b12e6292c34d869907d61ca443b84fb02be12f436f8101023a046c480857506221ba41ba89308e531a7434b8919068a039c17486e7131a0bf43b586fb0f6a1da437b87df0eca1bcc40384e50e5217a430786130d2a267c4d488af0cee19e436a81f9092624c42d6851b0c5e18ec35b836b11951ca61f5869712e61a642f185df058619c2392c69711ce1a7448c888f068a039c17482fd0eca1bcc40386870e4a21dc27286950be626a2392c69711ce1a7448c888f068a039c17482fd0eca1bcc403871d12ba09ce4a5897314961a64139839a8e3b1a1c27086f58bea1a52139c94b12e6)))) (q (q (ReplayFast.packedGroup 6 0x144e3e2851289071eac24140c38e26030a049c70f01251be638380928dd71c2c049402d8df200b2004c6eb001105c61a481708c7b012c31e477b8652225a2bac0430ae9125e00884968507116c14144cb899e132a338c04113f919be268877a834315140d045bf8c2216fa02bc5ed00ad01561de805480070bbc0014667864a2382115c0450455120e1db84828b3f0ee42cf466588b619921e3c3b3078d159622d86668ac711642b1447588b215921e4c3b307910196020806480c7010403143e9808e0fa21f3c04707cd0f9602383e48227010c08943db87760f6a03dc04900f501de024807680f3012403c445d88ba11d223bc45d08ed11ce22e84728253012c094412580960492093c04b024d118e231866e847b013411e423f809a08fa1eec3bb07b919b6231866c8aef118c338446188c215da2b9c4610ae50fc61de83f087db0ef41f643ef877a0fba2eac5950ba91ebe1c483ae8f4315ac2c6478187d6177a3bdc479021612da371c3eb0dc51c3638680928dc31b840044767878210023a4c22104991cae301860913351b9640589d30b69108e3c587808703108c1c087488cc7207c3bd40b7816e27aa2acc25b028d109630686948833207c4ff42a58202086c189415d82ba0024372872a8507108c33187a110261fc20bec17d0ece106428d84850d5220d421287b105060b7415282bf116a1b3443988ab101213940718449089e1f6c13986950bd2180c228c5bb13350e96091831c857f1a8c44342a5890a1aa414182d911260b842128327116e026c08c87c3110d0a0e3548485084a15643dc82830b06221c36085170ab6230c227845113e20b0c15f831b074a0a92141c6a9090a22ec3dc8283116a1b3421285590a360ebc19288870a2e156c21384430f5e245443988ab05d2038c17e87db04e61dac34a87d50c1a1ed44ac849310f611e44c447af8992133c27285910ad621aa3b6c69504e7203c403878b102e1db43d7827305f90a0e212855906be0eb428b88c313e2156c141844f08a20a92461c04b009a0c8a460c7a3117f08cc18d48bb8d52121444983270f720eba45bc0130096002c02480ff028d20d613f88350a9a202636689450d8626dc4d444bf823a12fa3dcc6cd0712220a3d9c07502a11dbe0fc899a8ecf1b3446344198d9a05f420c88c68ecb180434a441984fe106436686c30ede23f428d868b05ce1ecc45a89591116138407387b905fa266c3b287670ed6205c40487d5100e20643da86950d6212642f4860d0c5e0efc2df88aa916b0d6c1a3887c8edf25ac4a2876f135122ce1a386f28917122c24847f381261c1c4088738872b025c04a8394898b086c187442d87d61312212c425085a156a386c7f30e191d16342874491530b9c1a048a58d121a2c47a43df87760f7a20cc6cd11fa1b340be88c708321ec243fc16b0ab51ee61ad80e70f7121ee27b887e8f730b9c34582fd0eca1d9c3b5881710121f5440388190f6a1a5424c85a70d611dbe2a689b68e470cac1d846f385ce1a2c30181f90541106636186cd135221ec35486cd0d9e1b0c4d48993114a212c4b482e70d160fcc28d86f3131211e420c850310e6038c08584930f5a1ebc3da881f102e1f543b787b90e461dac0cd831300a604d409b82ff056a064c0118243014227f220cc6a9090a1b3c36186cd0de626244d48993114a21344b5851b083221cc44985910ade22a4073888b06d222cc038808305c202f2459ca2901360b641d648a988f2124c3da87d50ed60f5c453c6a31229106623c868b01c6042c26584930bd21eb43d7881f102e1ee439184b9026e0f8402884188de71b344a2896b0d9e264c36189a905ce146c2b584f710fe07540e788731116038c379835b05f922964a2896b090a132426784e5131221cc449887e90f725144b5887a91470fac25e48a185fe227e0f0824a891719f424585b08b7f08342df489b88f2124a44bc31d063604644b24893838e07542ac4891807603fa0bec17d110f1b34441c6c31351219e0d1809a8e5b145425e46ff8d0a1bfa31ec3ab0762068c396457f870e0e1404d417d8c7a09fc0be857f0f62217c433886f8d9a22aa433c2e70d160d6428d81f113ea1d8c3b5881f0faa1ee43da86cd10e625ac4a281d510de2564281887f131211e443d886690ff15ac2c8887b888626da437c60d09c20a82433c5910abe15ac4c484cf096a0a8424883e10bd20efc208485f8d9a23f242bc17909de0bea42ac2e713e9207640e860d0bea22a240eca01113915fe13f857f0f62075419383890756207423184610d81207614486a910be20722bfc63d148905f613f863d05121aa40be857f10c62184413886707120c9435189b706361534119837113e20eaa3fec2e30e5915fe19487b103aa0e2411683af05b61e8c2c0857f10ad1e8e36084630c5a0c6c11b866e8e2f0e441c9809a8b0f04740a7417d84fe18f40be8a450f6216142c382890d521c5c14486a90f620cac42a832b0ffa025403787a28ffb0cac221845d08ea28a403a83ab0ffa054242dc6cd13111ff60bd885a8e2f16142c3832b0e2e0b8c037822d076205441c1817b06e11c5e19584430b0e11743fe847505b601d438b804b0236026a0bec63d148a09fc14487b103aa0cac0be82e305b6215c2bf8859106a0a243548a2907561b0442d854d0a7a21bc316866e90f3) (q (ReplayFast.packedGroup 6 0x224a134c269016609b2520c0e701b621a2442c20f040e0ef42f147b9910a1ee22f2c61307d61792274c06109d204ea353c69d0d4e243251fc349066d28ee00b801101f528e6173868b0541272607384ca8c63272418945ab892a19f42d545a98b5218c423d8494943319ec33f8a190d291e2634582e706ae1e222ccc5970b3128d619582e305b615fc04d832182320c82519c1150f3d28be08e84f5098528ae4f3891514471b140464a218d0a023250ec24b14370a8c34a47a987821ea250cc7dd0b591e9e19487a6941b0ca408c814e93cf279c48b4a0983de2762500c0e713ff0f044c749fd83f216d24fcc1cb0376026a4f6c351047a1e024f5c6c701191c8e0e3872293cf1b3448a49e583ea276e4ed805693c728442ec49db887e270a4e7c4d102160b9c0718a090ecd272e10f821d13b527261218136938b0efc24f47bd8d221f043de87790e160c4c33f85d693830c4c4dec681097126de09b80d101c21b82184c6fd0ea20c2409c49b5838e03d40a548938782224a4d2c1e5060525e6017803b04d9069611c8322824b130c25e81a5018a04924b3c151018a04a24b2c4790969258e33e85d292c303dc2528033029921ae0fc886a92bf1bbc3c8495385ce27b24a8c1cb129f0b8c1d8494d8626286409b460b85a2182a4a5c809062512462d58a1f0921224e0718892929308241088432928b1b843c983e49283080417f48c580460094462479d83361e74337489383f2224c33f867d118b231417f489383f2224a49fc19702490d0611083410bb21c2c3ba493b894600f41ee47298a7215a42c640d980b2036409d470981b61c22088c3270afe0c6c18e823b022118d631a893a88ff11fc24089c685e307d4168863b0e510b0e17882f30dc108f6161823c927b16ac33e84908f3b1e743bb489b89a2226a310c62108310de61bc83770dd524ee2cb88489267165c2d5453585de14d231cc2ef020e18e2491c67d0bad166639b859913b1243e2b5890e86130c241274761887e27341e281fb0dd10b563b082d49243029c09d491d9096250c50b483189da253a17cc2f9106114de2cc8536922301041d98a16921f13dc2c6461d80b21872417c30f105e0c4245dc4af11c922de2b5858e8eb701640fd82508c730de41884099916e22ec31c80988c6318e431885a90eb61bbc23e80d1092924364b780190022005c3eb47f992be1fe2482c8f11335240602e81ad0275195632a88ec91e3193c476c96b0032004400b801a91c30ba43b348df8d16233229bc1eb0b59142628484930f9214da46ec24b0046093a46bc0610499234e328899a8f93124c21d84948a6f15f43e485368a2711ec0ac85210a12144a1d9c3b707661252284c47b0a12124a3f9c7f30369233e1db83b9083122ee45b85b507860262440c36b110122e61b983a681fb031c07e48b78c62165c2d648b5879a183c2dd48978496086c2f047f980221fe2449c5b10fc61f8450589e905fe1a0436f488187620eac1c38184907f248441f47b980221ee2020c043008204da43dc70b0ed121ae2ca85f10b59218e32786491083235c420484983ea16b2423c101026d1f3e47880190022005c3e7472184321c8215dc2bb08c515ee375878f07cd137e085847909be1d8c3b582190a1627a4337857b092520e60088838908b202417f41b180ba06c409d460b80c2182c128484380b20932061c47d0206030a149c2cf00fe0a4a41dc0111075210600c801700221f1241fc019002e00443e6476781c60bf237dc63b0df5188e30287668013188c004875704f920f613c89c69077005c00c87849073006400b88228f73006400b87b88ff300643fc482f843e20ba41ac27513b520be10e8574905b1ddc3ce84b883cf08740f3824c9053115c4fc83e8904f17042de844b07b51a360fa8250833b1a3418740c9833a0324094481f86fa0d7c19383a7030a046418e481785ba0cac1d348138d4a005a408c2e70ff60bf4404c9b90ee1200e4018a0d10c9200e26a84ed10d5200617582ed13b11ffe227844b094d019e03380bc86770d7c16c82e106fe026c0b0833a8ff70b9c18847f9802e1aaa3f5c3bb094d19be349866e8037213400d47db908a1faa3ebc8510fb51f5641387d68f9f20cc3ea47cd90721f3a3e2c82f0f991aae42086aa8f87210c3e247bf90921f0a3dcc8290f7d1ed642387b88f57214c3da4785905a1eaa22fc83d0f09015622f8054886f20fc21b43bd809e0ef21f8c45f07e10fb622f83ec87df117c1f743e988ae0fa21f3c45707cd0f9622b83e487d30ed41f443e7876a0f9a1f2c3b507c910de41d84368033006421b4011802210da00bc017086d006e4a2801a8fd724f400d47db9292006a3ebc86300351f56476801a8f9f247400d47cd91a6006a3e2c93b00351f0e4a0801a8f7f220400d47b9927e006a3dac94b00351eae45c801a8f0b24cc00d44318862006a1dec3bd0035109e213801a87770eec00d473d8f0a1cf2049c7cf012500263e780088f2b1f3c3e6459f9006167a38dc8030e351e3e40187948907204c241409990260262370c8130dc11e2e409878e8df3204437c474190221d023a8c78b0ea11c1e40b87068efb205c3be402d8faa00b23cec7d50f7d1c4e3ea879c8e1f1fec3fc470b8ff61faa289c81f0a25030e40f80c28d07200434147078ffe1a0a2cfc7d70b3d) (ReplayFast.packedGroup 6 0x1a2c34f86a10bb61afc1c4838d0716229441987cf013623e40d0846f11e605f42c745db8fde1a8434f85ad04fe2a841cb812b13ae176c0be8889116f1b344be48898a8a15242788aab147612922edcaa104fe1fbc4eb86a10d3e1a8c34586870b5a29a407184e51092211c42f88c30bb5211e2b588891226073c1eb890f0ed60fbc4ab850b108d176e2b586c10cd623e445b86cd0bb623b2558c017003529a6534856b0d8225ec47987f90cd6230c2ed88f90b1d29a62788a4f9556127a4ebc5ad12c71b3454e484780c2211c26348a3897a162423683ee9127151427e8a4e909319e433d8a688fdf221c2d6c27f15422ac42d686870d121a2c34b88ff1346262c42883890ad61a84360869f0cd6243447c81a11146224a0d0c4f1034116b6550827f15621a1433c86770cf626ac4cf868903f2180c4c689d71302038c27282ff0ed61da44f489d31352258c42485ad0a361fbc46549d78a8e13c44eb4ab18cf219ec34386890d162ac455980e309ca1a5c351869f0d4223fc4d1898b10a2245c48683890ad61b0433588f90bb622dc28d854d0f0e0d1444645db88de1114220809b0b76048c2ed832295671a2434b869f0d4225fc4c5890d155613c42a2849e95631a1404689aa94d314c41ad87868fdf18bc3f747db802e004400c87da84ff09fc552869714d12ab655689a2955f00441094aad8d9e2642555c3d907aa2aa621b8aa7802e00641dd4aa58d0a0e6a551c7dd0b612a8638a8aa10d2e1ec63d8892e914713dc4514aa18da21b5438a8a9f8d2e269a54ec68913112a5606280fa946f2a5451b892695370f442504a998032117a54bc561122d2a5636b897694cb183430489588e2b1a1449886850e29013e025804f0985224e456895b133a224c4bf496b841a170218ac96b0629219e4b588668ffb25ac3fe49b192d626c252bc96b14ad296e4b58a64854f25ac1534a3592d628d252cc96b14b128ee4b58a3a823f25ac08f4a2992d6296a4fcc96b13f104464b58110910325ac440401192d6004200bc96b002d204e4b58812830b25ac0c2433b92d60cea00cc96b0031207e4b5881e8aff25ac2bf40b792d602da38bc96b0e2d27c64b58a288c7b25ac31e477b92d61dea24bc96b092d23e64b589f086ff25ac1bf409b92d6026a134c89511fa23e447980e30bfd00ce01983dc832b18440ca403d893e00f42514195908a06541344a2d816a02ec13749d78cee19ec24f84a3019a0efc516463789e626ba24ac1f106860b4424a45ff8cee19ec0fc85ff0c6e275c17f4a9193362a444ac48498cee2122549c5ff0b59212631d85ff10912a46449897c892b19ec24a8250907320e44d34a8f879e1282546c5550a7e15443dc4a8b89ca1a52544c35713a12a1e3778798902f071c40b4a85819e037c377496f87c612d24b5c96b0d9a25ba4b9c8c5062525be4b7896b0d2e25ca541c327038e0e9a4a0c1f912812a0608a831e94ff07c4181470580c61c143754a7d83e219ca0cec2ef033929ee181851b067a1ada155c2ab04991b9627083c10dca1a52179c1f90499015e02b876882070bcc081831292e71b144b94a79840e081432c4a7789d207fc003431586c225441bf8a58861b1cac4554239832204d20d2c3150cf60c3209fc239034a04fc18d4a758d9a26a2503ca07026929ce2688479021612e2380c6dd0e0129c636887b094df1b144d34a6d8d9a23923b7c8ab0ede238a535c6d5125d29a64ca89ed8da6269a4e5c6d5134d0a9e10482a71363192c4d849b385ce066a4d8c653003106761bd819c9283286417f41ef81c625040f782fe92c7038c249476181c21d8202bc9d300ad16ae1e084e10b550cce199880e91e323c447f491d80ba04e23fac0930fe92426407880714160cc64e6833091e31b3c47b486780920ec41d582b90166219a346c1f703d22762302c32706391426302868c88b317c42ca86910442139c43d85d687670cac037814681a30ecc22c40c381a2030a22cc4590a111ef634987bc81631a3c05848d38d2626c2462c045139522f634889b286831a441a0488581d2231223fc68f12c5047e009811e876f0edc23f46f792d2247224bc04d0ded06560ca8496908b184444248298c1e27b2384c2e90e11030e17980c28cab011c414464d918e193432a483b8c9223c241cc8d3118d1f8645e883a8d4f242441c46a58d4a1a9a02ac04f00a90fc602783f087df013c1f7468385ce038c42283128bdf066c3bc86828a2b1454230449583c20bea058c4cd07c611e42ca85ef078216c43ec87e104321c4c4f484b9080212540808051019a053203dc0b100f5248e1e784a48f7b0c4c3de877509721c2c4914a67812a01bc094814e94cb14e42a2801894c7110422e49638432277c4b184b894c308dc2d44a5f86fa0c6a0cac6150329297607c80f10f8916a630885e283df07bc2d443ed809e0fb252dc57f074a026a134c26900f209b22abc36d0aae1ada274c1ff0c7613a252cc3a907560b6c4fc446988d2101252bc3b107520e2c4fc404d8096013418f4a5584660e4418d4a53818a129a528c923097122c645888e506862322458c347069622c22f5c20f04e113a62ca85eb0b59047e2bf809b023e0c720d9c1b309d1293607a85010941016e06f805b0275292e11c831e948f01ec0a7402f829600bc0a7489b8a62226a449c4e30c0a))) (q (ReplayFast.packedGroup 6 0x27e24bac4eb0d291d96276876489b7136c49647358ca6192c00b44db8d8a1b341aa4291943e27fa074c60101af13b4150404f80260f0426d86010d2a1cd440380d701d210fc02782908917074c0df848a8feb1a241f185f50bad19960fc825088b7116c3fa866492d7192c2de407d8a3601f40b94853940e2742291c0db13a11476227865a898b2774262448f90a62742100c2011411013e291851d091e013a3e8c69513c2066a23ac7d108e9258e50886949137037444d48e985ce0ba447449619076266a47dc69311f51f7634f88408b57180434a87dd0b55255e0ff895594320a82368c6c906a61b4249dc47b092524e6446854d132908e634b86a3122d062e0c582389257038c3b384d110a7042c50345b18d3e0bd6350801110a62ac2027c04f0b6109de17a827706690f6e22683da924f276440081ed04f5105e33f8aa2844b0c3c1888227044a15d203bc03d093e0f2c5544031879e105c20880b500ee00c43cb49198d321a6c527491385de066a283c507155523ee08589dd043223ea487c0db0dc523ee4de819a91f318543cb48f781ee2a6a478c03f07750c2e073830a918703dc00d46ed9316047443a41138e8e1bb4089487185de21c40ce4889846e0ca421780548523136c14846e58c021b922ccc6870b31175634885d48d07184c341471784121c5a408c443088a1ada2f7c6930bdd17c619288888b3317c44f2404f87721662005c00b009d1b8e00988108543004c15041b9801606e22eac5f10ba91a0e27d86e28c8b004c3414457808e115a279c4f30c892296308896a876707441d947fb80261fea13fc54704fd20e62d088388f4311343d0412385da0bf2025c04b0246026a266c10102910c2e26689d1140a0c2a3b3c2e70ecd21de00b8011153121c619a886d83b608aa42ec061049d211603781508ba70ed41dc85d28fdf11e4267849287b700e41ed478380c2183412847218fca1c8409b43ff88461eda1f4c3ff080a17d41f4435d8f060d72198c9b906611f4637787d08f171e2c1e347cf9276127a3aec5ed0eb907660ec822a8f4f11e423e81128bab08842ea453f8442067213fc53f04fd069607389d0808b010c02281a48f4300e41ee479f950e0f9a11ec5e30bbe077411e474583fe0c0a394c79f01ee0ef2365c2370c2221143d3463f879e185420b41c58d96006a0dcc06901e607140a381b90135071603781c5028d15ee29389c888df010c02384ba80930124237448b891624c4363892689171b5c364899688af115c2bd4291878210fc4e6848b0c7d068607680f30fad004e00986870d1606842ff86ff10e223ec394829113211ca60d085ff0d0e1a2c47d801310e2047437f872907121812394c1a10d0e1f3a38ac389045a013224ac11d09ea28bc4b083bc8343125434480130e2a1fbc3a281a114920c9c43685e683431d1438a84950fde0e5c3458013114a217447f856b09f207543d0817d11e61ca40d0486d823a13e435f47ef8d161d1447886890e8a21b400987ef0e2a12541c4811d0c0921b64c186cf13151fbe43686cf10e91f56464836911191cc600880190fa91c5600987310fde28dc27c87148e63125434586890e6228dc43b892511d615ac08e84c090ef1d1436848538d3e1a8400c47458d2e1252398c0130e2b1cc443044958d0a1d14009887710a61a244c6811d092a1c54457c327037e08ec49c44958d0a004c43b8689131a12541cdc4f9073512563a28685002621dc38a83270d12263408e8853029e125445788c300de15fa24ac6850e2a26a4342801310ee1d141938689131a04740a780511332246442984951196220442444958c121252461c329046e0c62451c2371469222611b8a3504dd0f661ec82110b8506fe0e881bf01351f5600b87d490df052c0a8811b00de026a3d7c011002e00643da46bf863a1afc260404d86520132148c11d09f20a4238bc6510b85013602687170ef516b61b9865d0abe1b02237c071013502de1948237063d013e034802f029a02dc01d82668027013c2d68aa10d0e1a2c437846f0bfe23ec1c483250c3e004c3d7446f8d16013c550886f08de288442f88fe90df1a14510884994ea26aa3d7ca55145223e417187ae908f11142dd48338da21ec2418c4e510611b4636889ca8bcf216c4c540558bce01542f047ef8d121efe4c486d51249004e009800b0f7d1f6e45b897e8f9f1b5c49545ad8b5a1a1c55286971559192632485c28bff1a1c34489868b5b28dc552804f0d1616b423788f68b5b1a2c2d686d311f916b60278aa5146e11be11b8389064a0c6a13fc5510fb509a6134899b0c022562134c6070bf62552027c685009e22bc34b886f1159013e550827f0b5a1fbc134804e83431a7c0d04269872e05f435089630ad61a7c45b81a18a8a13c452d8011002e0ef425e404f954209fc3f7846f0b5a013c1c4838b0d162294419856b11f216342788268809f2a8413f87ef0b5a1a1c02781a101c625ec36687ce83432a8413f85ad08de1fbc343804f03421a8c2ed85ff0f9e25ec2728849108d1f3e13f8aa10fde16b4237804f034215ac360868b0cd609a454888c311f2243a2edc6cd13350686344898512ea038c2ed404f8d4204ac4b1856b09e21b0434f87a1009e128c0e781a11475176e2ff8a9c834315ac27881a1114619ac47c446f8b5a09fc55083970fde) (q (ReplayFast.packedGroup 6 0x7060e081e28387070c0f145678ace078a29ec53d03c514ee29d81e28a7314e40f141d583aa078a278c4f103c513e627c81e289ef13dc0f145038a06078a2c2c58503c511c623881e28b07160c0f145818b02078a2b6c56d03c515be2b781e28ad315a40f1456b8ad6078a2a2c54503c515362a681e28a97152c0f1446d88da078a2a4c54903c507260e481e2839b07340f1454f8a9e078a27fc4ff03c5151e2a381e2839f073c0f144fd89fa078a45ac64f116901de34c869b00ed254e1f585e290f7004c34a487992a621ec2ea46f18de221e450841e193ea0784125496992d21b34362896d0d2e25c237ac4ed0de91bc626a896e8813102420384a485bf005400780fa85af0b7c16b809a8cab06fc11986f10f35078e0f18654908b074442245f18c2601d42f8433b879e01d447c8207041e287c14bc0ef094908a6056827082c30cec0c2829702c208a2017c119005d1bee0fa86fa89870fac26145cf8b9e1a524e2c9550b6a13244e2427f8c1e032a03bc27f00ed295e13b88348ef715fc3bd4a51837e053a318c63107de28ba527c2e9068a0bea525c0cd05fd291e4078a0b100e29ec19849b18656004c1b986e3061e040410d838b13e206fc037814f04de099c26485e903ca0a824cac3631361264e2bf83ae8e8b0d5c3a246559326288c4ca424b85a2092a235c46b0ca928f6194874c9453046404d4705872e231c2d9836914510af610c89df14a1028e11082e700260c4c4548191057a0bcc15680a30e0928de1f083eb14e62622415c2e3105528d645389150d3a213644389a68f3f21343cf44ef909a13ba24ec84d0939050e4268142937b21344de49b1909a26c2114c84d0451122e426848a879721341e548f1909a23c23f5c84d0fd5228e42688a2837f21340df486f909a21ba457c84d115d17c642685f0862b213418a47fd909a1ff2514c84d14ad28864268a5893f321344fc4949909a2522088c84d022122064268880830b21340c243bb909a0eea218c84d0861287e4268a3c88672134219433b909a0cea213c84d084d207e426881e8aff21342bf49f1909a27c23bdc84d0ef50dfe426837e8137213404d4a1381ce14c426784790f0d284626a86f4906b0d2441a4a0983ea1b92449c35714fd20ee1a1836d011a155436386b713261a6c34c862f039e20ec4b088ed03fe2554449826893230d0c4c84a0786860ba40f889a18c1a035a2e3c0db06b62742002c68100090aee2e382ba842b08544d0436f86de2682394c7291341222644489a08e9b1d344d04a0594c22682365c6cb134108f611e89a089e713cc4d049ff94962682451c8a3134117fe2e385fe93e7284c4d046ff8b8e1bfa457c8af1341229645289a08d071a0c4d045f18be2268205bc0b71341015602a89a0827f04fc4d0442d885a26820cac195134117962f289a08b5316a44d047818f022682414c8291341044608889a0916b22d44d04897912e268240ec5c7103915762ae89a08b7f16fc4d0416f82de26821a8c3511341057e0af89a0847708ec4d04235846a26822eec5dd134108c611889a087d70fac4d0466b8cd62682334c669134108de11b89a08c2318444d046138c262682307c60f1341118e2e38462847f171c11f45e18bc226822f1c5e31341177e2ef89a08cdb171c33649ad8b8e26b21f8c5c707e1185e2e3861687df171c1f746198b8e186202bc2e713e607fc02b49e583e217dc51c49d7875a0eac16e832c90b30d140d24851888e11723a4c0610e91134e26982a0909b214404686c51099214642c885093ab006414340c7818e05a24d1c4e1147124fe270842489df0cac1b1893f07560b8c1bf41798c8213bc0bc89f49343268c04686c51341268e4d186cd1341127603a811d0b0e1e6c0df449b893612740a84029879200a40158300828706fc0a1879a939701d419582708b0f13ec2c349bd87620eac170837e8897112c32d49b785d20d1c17d49b1865624fa4ccc36d0e45265e3008a1901d1264617481ff01d1261e1b0837d150517ae03485ea92e713d4251433985d20ce248ec37306211876168861c8187055c06147ef835a2472123c247026d0a4614886fa8f3f0ec41d583870ff90d9629887ee84530d941148182896b26c42e1447f8d920232082c4b7096a04143cf41238d0e17d41f1847e819f033c091472980ea184c136463180ea13d4194811d145e191c394814c82d314640b44039807211341ef418b8216038c17380130f5a1edc4ee821914161bf44d983130fca0bfc09b813503160ad43188023014219c404983e30e8e07624abc01305d21062261c117098524fe1d883a903a20dfa41ac337066a05540ab8834805f00bc523490f89b21a523dec13d018a24fa1e8c8e905f50f2e1e883cb154d19be085890e88af004c34488da842b08540ee8054886f13a44ea897a87bb17ec4ab42d3886e006400880170776127a121c69b0d32129c3ff801107b9076612181d8849f0b4c127424b83e2092a10fc3e30f79064e0858479100a086425c866f101e1bf44ee831303360874110821f0326115c1f3805d136e1e4a49ac68b0c0627bc27348fb8c061a5242ec2ef0c7225ca2d6c5f910b911fe085821911f611fc2d684ba913f24d4180427b83e20b9c110889f04f526160f882a093071324270891910d125ee17481ff06860bea114c3650452) (ReplayFast.packedGroup 6 0x24ae36989198d8e26a2488c32904ce195405ac06f132502562508a63012a02d40a88149140625cc19381288e9313c43a441c183a6070404d490b88e2026a483c54b0a7623b2482c1d308e2078a462c4710b25230e0f8860d054122d6118895290fb21f425245cb843617a432e85cb0bc110b64a9842d04360404127489d8b2a266a43ec0ef118521c62a484ff01ea280c2c6816903011ece28187b282c3222c4638161122912de240810d096d218e16d81be806b060401a818290bb1844455484380ea14040a8483d83aa0eba131c13504c604da41dc1ff0c82265a0fbc325046e297a06fc1f701be10722b2c5650ce902b605780ad08291c661ad84c90de50ade0fd8842849f004c38c405d80ba093a139c0db06b6004c29884e504e62a2a11fc2b7047d122e2c3811d0916125a41ac9cd087e24f2365c0f301da1eaa05bc0b7022a1b2a417c1ff14711fce15d8a570ff907360e6809a8f2b027411247478b1a143e22181e282e306dc0b844d785de135c19b87470a1e1e542b146b582ae056435a455b8892156a3a4c56b09791cde0e7856b0b1d1cb61f5872c8597070c0eb809a83e707fc33941e7844201842fc85ad03ce07cc16582cf06650dfe1af89bd0752075c1bf4717879e1524526402f812a00ba388c11d064e07540a780710afe150a386c539135d137e00982e905fa1d8c4ee863909be066c49589cf06ee098e0508670838b071413146ff92d21d22051c9690145062e4b4818a8df325a442e46eb92d220d235ac969138d08964b4822483df25a40f746b392d223121dbc969076d0de64b483788ce325a43f9465192d220ba327c969142d02664b480988afb25a4488457592d215f22a8c9690e2114a64b4870c871f25a41c7409392d2024a226c9690df10e064b48736869b25a4375433392d215d216fc9690ce105c64b481708427038c1998a8a838b023434d86990dfe154432782130d321a6c1a6824106d629840e28a8701190716046868506da1ad419e834d03ca071434e82df1372201c362838112fa29944ac842789c21a521c0c08d0d8a071445a85f7070225f216fc2fb06060ba416f43818d0a1b1434a8a8b0d8e1324439846d10e1084e1c0808d0d8a22aa00ac00d002a084a1c0c7170ca215441c08423879a14a21c0c08d150e0dac1b6833d08720d340f281c5011a1a742138a7512d223a422686070bea25f448a88c711fa212c4a1888b09c20dec07382ff08461d8c3db89dd0cc6144c0ce8335056209e41c084d6889b1b144be89a311f9109e046834d041e081c213833d0aa2079434e83251446256448a82e90fc217d406b86c70d6621cc0ea85bb0ef601bc226844105c602f23f0ca05046e04841f64717811a1a6c34c86ff8d8a23b2359c259063e045448246518aa2193e4f589708b6f181c44e45518d361a6404685a114f5108e4b482e91416108c1808a3f066a09dc0fe815902ae20f21a6c08d069a2a1a23fc6850ea614fa1a6c47f067a0d3434d86990d3a005c00c80110d4e0eec1a185c30ca21f8223fc08d0d361a642d0847f002e006400883bb14f6170a23fc64f0b7a17a42e1844908820f341df8263038a0234342869d08fe154417e89b90d8e201c34a84c91062164c0ea898310c9154634082e91216241c27085ce88ff193c13181c5011a155c362808901ce25f21a6c64f0b86112435b42df9216039c43e4263811a11fc1a641c5811a1a6c34c8aab038a098c2e1864f0d9220fc41d886284c71bfc2db82630aa21adc0468a83038a02341b682de84c71a6434d8aab0d66071404680170032098a37fc1c50d321a6c5558a688d671a6c34c803b0022154425342638d921f3441d8840838b1a6434d8aab011a098c2dd85c102b6193c3598a79002e071207dc16b01f5098e34c869b1556023413185c30c9e1acc00b80190022071625381c50d921f3443180fb02d61c5a131c611041e081c12c82630dfe04ac51d46ff811a29cc34b86ff0d321a6c555808d1232129c2648a7f150f1b144714a7f83ca023453f8a838d92136a53fc0cd0bd21a7438b816b01f61a54062880f063e282c47482fe9477023453981c5120b1b1443941c58d321a6c555808d1232129c27f80ef038920ee51d871794461a6434d85a1120a2aac54684a70b8600ec48c84c90d3a222c48a80f11076006c38b88c6947702340b582df8d8e151c16f84ff12310b7e34c869b1556151c2538a3b05be193c2e186b700760dac1094a7b8d8a241253ac6c512b129ce363854694d31a6c34c85bb0b82193c3288a6180322aba183c67f060e175a2e8c3ab07620e1c0c244198432277434584e508f2042c20c84b90ba20c4a52dc1c30135296623881d703c5295e2b786c094270fac27b8410942307540a540b98b1a02e42c449718a961ada4b7c50310e307542c947498692295a112c6910449135e1bd887082f307c40bc412389ae048a027c969009d1bc634786f08bf317e43a4496d86b6284a1eec63b07b9195619586548677140419d48f78d1e25ba422c68f142120ae1958844898713ec261479f83a220aa24ec32709391646192879e80ef13f403b448b812e122a2bcc50111ed11de2bc847688e715e423945738af215ca0f1c59103c5162e2c581e28b1f163c0f1458d8b1a078a2c4c58903c5164e2c981e283a7074c0f141d783ae078a0dec1bd03c5))))) (q (q (q (ReplayFast.packedGroup 6 0x164a058c2370c2602c20dcc8c703be06e2090c7fd0241077e46386cd0d2e23220eec013094e127c06684c90ebd074e278849e83731b1446541a18c2622d20ccc201070105c6110824e82b3073c2a48147893e1f3c2208592828713fc5084081839213fc2a4858c80ff020403f82ef08e5050621d86b08243048452d83ae8243075c1d740f7807a2a5425140b5875e0ea40e7837081630c941c3857f0ffa1e9202ac6c311c900fe0ac81550c9d002e0058055007e047419484f9085e08cc11b8067092e026c21981a707de12fa033c06f03a6053a02ac6e7007d002e36b803f00aa00dc01f8329023a191c03387cd00d2053c2a180370652002c0cc8233013624b436981d280cf00fc08e832900ce01d427d86bf0915019e01f8329024208dc1f7872500ab13e401b8976809b1b4c281403f806e1efa01cc72f123d00de0b8803704ba0ca40dc8141016900de194803f085e00fc19483190ffa05c401b8215022a019c01c804d0076097a026c03900ce00dc10a8115007e0ca418c87fd02e20134107825e809b00dc415832902e2085408a803911e2019c02a83f1007e0c643fe826f0c2e104c23b84290a5e24aa01cc067006e01541f8803f06520c643fe8039090a05c400781df040e02c402680f710560e1452a82c70cda10ac1ef84770825013601f832906321ff40338037042a04f402640b1807e0ca418c87fd04b609ba033c03f06520c643fe826f02e2015403382070c2e0ca40b8803703aa054410a811500721214448832903aa054410285910afe05ec462406782e200dc19481d502a200ec10a811500aa0fc401f83190ffa00e40f288f10f86019c3da80b108be104c238899280cf00e4267817100760454080803f06520c643fe826f090a0154343820d0c2a1f14448878508be261c1f188230fca0ba41a187c114160c0201bc03f0652019c540803680cf05c41038143007e0ca418c87fd04de015430b8503009b0ebc1c4892a806f050c01f832906321ff4137805502e201344c9820f006e103c30b404d807e0ca418c87fd086214bc22687aa807f05c4194823304a606fc01f8317075d00de01b8066807f08cc0df859102e2051c01f837d071200ec194825304b208bc026821703ba1b2c36181a083bb07141b8404d846606fc1948881127900fe0b88233037e0c7201cc32900720774026803f05321aaa18ec25306520eba01fc0390cce05c4194803e809b077433381710652013401fc03b028e046401f41dd82e20ca40ee8a250ffa0c661c38320809b0134171877a809b013427f8667037e0ca4521831d00aa18c412fc4310d8e14bc3d5404d8cce06fc1948215141a00fe3fe809b04de0c5c116403980aa05c4194825f04b20e6c24e803f007228cc02683ff063224aa205c99f0d8a266a1ffc055093a0fc4280841303aa11c42bf8204842b0ca410a431986520e2418c861f023210c4297404d865228cc280817111e2102c026892b0712187a026c32903aa126c2c94039865201540b8839b093a185401f897d0da60754219850307fe0464205803907be1e7c2148449009a11842c543ff80aa0e6c24e83f10a06104c238804d0a2100fe1f8803f00760ffc4be86d303aa1eca1ffc5010af20c7c4158413088611da1cdc17100aa0ffc2b9839b02e2015421a86aa8ae70ca414cc11505321446148898087ff01541f7817104b2097c1948a2f063a0ffc288825b08621eac1c48319023214be1c4832911820ebc2b981d48a230ffc18e825b089b1b1400d4435840e185a1ffc05502e20e6e1078616863f075427f815084b705c4103825a863b0454077814684b7185c02a42158f3629420a3c3290f3606fc0a341b982e20ca412b806f0afe0c620b8c1b902e208543628988842b06e410a831f0652096c0a786c709f10a46362897c837305c410a831f0652096c0a78715073626320b8c715086a26a40dc84350652085418f829108660c741be891502e225620dcc435042a0ca41ff831f04b6051c1178233037203b400d4171886a222c02a83ff04360ca418f821504b6053c2648591028e0a4418e839f04e217a428884790b0a1ccc3bf80cd086a15fc04e8373067a0e5c09585770cfe0ee42ce859b066a0cdc0ac815502e209d436188c706d6269a0b8c84b071e113437b85c90e7214bc0b8827c8b0b0f8c34787bb0fd223dc35d85d88aef11e434787f50fce1c1c17488e28a2310d412d8329042a0c7c0a7829109fe25f2239c2770dd510d612d8329042a1c5418f814f052213fc21a87150d8a0d4c42444358d8a260212dc3ff042a0ca4037825b132510ce03a8503029d0c7e1ff8233063d0ffe10a8591065224443fe839f06410c7e08c8317045a026a0d0c36d03410a4638a892a842b218c32a420586520ebc50687fc81ef06fc194882b1452052a04bc97f01ee1f5a02ac2371146244402a806f022101560888097016e08dc1948a3d085e0e2402a8205042a18b42bb4055846e0ca42178a3d07120c7c08a83730222074404b809d016e079445181f70be2015400e803b006e082c0338151111215dc215843508e6144427f858502fe0ffc21986c5111e239c4ae898d1302232c073829087ff212c4a18959122a266c471898912fa231c44582e914020ffc37f493d909a2126362884888671b144cf4055886615dc02a430183ca033401d83010f89) (q (ReplayFast.packedGroup 6 0x25f402e83ef07e2093431b405d8e92262202ac3ff00561b3409885a1044217dc3458805101e201c40689dd13be282c40a8713020627ec2e982050bb222f4021859d00b213b41f287930dc2037c02a40598bee08843a88043025e0ab408386fd00ba0f943c987990dc2154402c802112410176156810700861d4437e82210bee17e40f3805d025a011c1cc837480bb018405380ab06ea101401086ef0dba1e4439f820301c60bdc1e4843d0281011e04982d4805704c40e283ff0056139427681250262262c4ad897f04b218dc2a2890d0d3e2122015c1250bee1a2c15b8947109e1a5400ec5f707fe088411c805d02620904402880d13ba277c0238713040a27ec1f980610b5a17e42cd810703ce186416681e5069a06e418c878f003a00ac1f48467104e17044b585070c9d011e2fb822100ba1a2c4ee89df0206174c10285d913f61674023812f07ca041c16682c6824b04c418281eb02660fcc1f789a70a8e2624278812504b507ae2fb822107fe04c40f5823904821a2c18282b7128e213c4bf86d1151624bc402880f100e083c4ee89df0dfa273433e859d0b36040c45e89fb0bb20dcc083812f05920ab4184888d039e0cce19683ae8613037448084930f9214842be42b7838a04c211cc5f70d16286a0f5c4ed09ca25f4099c133134d05b62a2890c8267151c4c4863712b104c61ff82210bee1a2c0f5816d06121d2c4028a8b056e13b426c899b0baa1fb43bc8239126e2364099824f0262116211cc309100a07ac1ff816d04720adc26c899b0ec626244d3854704b60334273805486130ffc0f589df02da100215bc5f70d161a5211cc5f70d1625d40b68403100906c63c987990dc2154401081b082db1b4c11085f70d160c242ca85d5041e1fb416184c90ef21d4408182b700ba1b140b68947131621242b582390982040437c430994462672161c9df100a1a2c48741eb87fe101c0f5424d8a8a16c20f5c6cd113a01541074133856e040c02383e50f260b0c370831303d604cc126412f8b5a23744a2412d8ea204bc096802106120ab41994407880e21e42ed44078d9a1ab420187d910d6266a201c9df080317544cd43ff87ee2922155c70300c60e3c155875887fb15fc1d440b181621d321fbca2310e50df63038426833319f4243847d08f6066444f422386ee088c51842f58a062962122c6870eb9083630a820d139506de294873b036d032e3958609043608842f4824507ee2994065897d0d16221c2f185e10d9e19ac33488a707fa28dc439837d05e90ff63e08a0b136e238a065c71f110e24b406585e10cd219ac1fe81b90ca623b4367825887fb1aa4144851d0d9e13f412f43f78c120f7e0e289a6869f14f41a743b789ee078a1cdc4790216066c268882c850728541c082830aea167c35e87cb12ae12cc2b1437d8a0607041e6846d06fa106a1c3c2090371004600c8011002e0ef21bec1e30ade01221b3c10b01c61344390435f841a06e21a7c34f0a9624e21a7c90d0a9e1ee219cc32b10790c86177837b0669015626484eb09b2236c27288d909da235402a832106532a1c47343218a8e127c2b584bd080e162202ac4ed11aa139446c84d911b613ac02a88e70d3e1a8442085450a490c7644081b8832b1f8411b8194824315bc090431984421a444ee89df141e27ec2ce8332862f01842fe84e30c4611ac20243018ade1ff2163c78f06990ae61958295037e0e2c1a741a387560ec41ca81a30572026a152c36b03710a561d583b1071a1ff2140c709145504e606d874481530d7c1b5891680bf2034389880f0dfa017c20180a9027109de27884bc848717dc23f41cd869228fc13b86b482bb06f40e6414d802624fa03dc14b00f60532013c02702ba090c1b6891f062e01da121c15d004e0a0448f869712ba1b1c0e7869d04861a6434d80f901e20a9454c428d840e23e2140c15d13d601da0c7c80b0e1e201c21f880f0ea207d41f982d10c7613a430d87590602063c44b4027804e05720c7c65d07ee19d20aeca2312f900a617488c2804f0b1c1b68317004e218427f828c804f06e4163831706da2344009836712060ba448d8837067a0fcc0b584ed140e264444c8929125a181c34a82a1100a203c40681e503da07f44ee86630432282c38982fd019e033454286e10f221d0c140892507da00a40ae831907c62814475810b004e000c498415d85d2108413c8339066a063c0ae402992520efc0148649052a10e441f431987fa1004233812f076e12e2140c4f105010c5e1b68976858f1a5c49582c6848715540e282430d6d0c060ff85b4858f06e416385550d3a071448189290c02234449481b9068625ec3b489d3125206e40ff86b70c5e2712163c555039e071434e88710d321a6c15286a70032005c00887eb0f5e1cc44c88a5c854b155435b88110ffe114c2c780f102d2060a0f7c4ed03de0a663b28807139a13b407185aa84df218c277426d8a0607540a8425f859616342c9856f1215096e27884a284b313f4386423389fa26ba0acc4f102b1048e0918804845f196c2e14095812a164a115c64d0d6d085e2af86f0804f2774173810b0336048c12782b50455008601080270499085630a807508660a94136420f8d1617dc4b182058d1617dc50742018c1a235a0efc0490b0d02ee0ea85030e220eac1d88389070e15fc05d89050a2a) (ReplayFast.packedGroup 6 0x15ac545858d0bd213dc13485b1088a11042dd402780b212140998397009e009c144869b0c9a04ba027c9150266238c19288fd05ce004c1cb801b10e605ac42589a7068e013c06682fd0ec61dac4ee850b0c721b3c4438549039e02fc4c4810b09b2066c1bb8262809f269c3678915134e013c09988e3068e006c4398549039e213419288fd11c602fc07584fd094503ae4c484d90372269c4ac83ed1076266c075869f0c2216a412a836f08961702075c123108902fe27880818ad61632027c13305ba0da43678549039e061c041888713e20eb200dc01b065604ca00dc71f125a006c36789a706da1c7c496808100371c7c49680bf144202fc02788e30e3e24b401b88fd05ce071c07a897d01e603b4066833d06da05ec0bb836105fa269c48a876313ba006c4ac84330a06040400189a904be0b6c41e401b8e3e24b401b88fd05ce0bf44dc88070026006c1f984e10e3a1a5411888870bd2157411685e301360fb408d856f035102fe02788e30e3e24b401b88fd05ce033405f833d06da0e7c17e89a70ec627744d88882817f1c7c49680bf134e0ae444340bf809e238c38f892d006e071c00980f512fa153c15c812d1332071435b81a30b66266c317843303fe1b944ac404f8e3e24b40e3804f134e0db405f854f13320eac0c0819f0ff902fe02789a70e3e24b41b68081857224aa027c71f125a013c0dc85b306d21c8a027c6cf11c60d64144871f125a00dc47e86a9038e013c26484ff09f21ecc4be898912b20fb40be8887062a0ae403480810282266a040c2b90f66256401b88fd05ce0904040822d107a1ff416d856f0b1e1b0422e8a6308561114231885d0b8902061cf89f100de0ecc13382710202086c2f4821f0c2101a6173868b03ca0bec15087630bd217d44ee85e30436094c18783730169013e471804f13361c7c49681c71056052c0a8871f125a00dc47e82e7020204ac0b589431096056419e836d06d20d844d381b9122a06c43b889b90efa205417d81e501021b3c034408185f607b40fe82fd066a0cdc13c828b017e1ac407589270a3e14b41c0406980ea01a401b88fd06e60dec4d4883d0ffa099404041b180ea1c7c496803711fa01a43fd800306e626a4367883d0ffa099412e80818ade020441341598e3e24b40e3863c809f013c0e487b30296054403788e30e3e24b401b88fd0c7a050638f892d12b21684134833d06d206e441784e109aa25f40ac8988809f238c027897d036223f42d0871f125a071c4da8843020209a44ac833f100a203c4ee8a0b0ff60dcc0a081b9004e07cc4d3414186d2205a027c5a10282052c0a8810100ea09a44ac804f11fa06c601b8132809f212c471871f067e24b4027880503fe27740dc85b30ff60da445c4141838e04ce38f892c8263078c2c6844308b904be2ab86990d3623b201ec4f5093e280c01e83ba825b09bc4ca41038c2a0cea06fc29f03710316330801c80e30ed41dc85d680430b44167845a803b008406288d1003a01540ea807109f20ca42b5858d03c6110c28b87dc818b16bc010c0c505ce007409582210bee1a2c18285950baa07e410787ed0fce1de43a8843f05f20bcc51383f90041031608180df0d8603141ef899a8207007402a82e700e213e4110868b0ad6040c3ef8312820715ac2fb87750e1617641f084bc81bf26a4062c6d50d9a1b140388055003a0d5427c81d5011a26ac2b5858d03c61a84221869f1219029e046884880e3029c362808d00e1028e0a780c502a101c605380df131601c40dc88e5044217dc345824b0e9604b411c4071803a015405386d501be24bc0ea86c51356262c2fb868b07e2088414480a3020604bc03883ac825f075409782d9030a0e842b786c10c5a118a097c3b107560b844f8407183aa04ac427895b1356239428189f10716008423882f500e202f412f899d0ad2104c04183cf0ab5040e0dc80df00aa007409585f7067a0dac427898b12b61f5447285030042267409781a5020625fa097c2210bee1a2c3b189b9025a270a081c3cf13a2033425240df8d9a029e47180a713121a2c2fb82210146015400e89590e3e140c49681d501be040c4be40df8bee0074095868b0442028c4258021133601544ac850305ce0f3c12c871711160d6c06f8125037227d43b1812d93ba277c12784b10bb1049608385c3041221f206fc5f701be28e40dc81e50b86041e325865311d9040e38f892d05ce17dc345896d099e05f4445869501be20140dc89dd06d222a41b983ad05b2097c44140df86b22792053c0a7134d008611085d503f21fb450587790ea2008427340a79312238c173869d122a029c04640ab8d32241a053c5f70d16090c29f837b0ee60d0441084ad0d79028e1f189e31089008601080a280bb12d40dc4059865e28d202ac6c700571b3c369852a803b17dc34583ff00aa00ac4ba83ff00aa00ac2758239026208842fb868b100a203c40689dd13be1bf4389810313f6174c10285d9117a010c083859d025e0ab40d883e500c217e40f381e500b2007441c805d08d20efc2e1405d855a041c02186fd025a06cc0234059900a277c11085f713ba27ec1ff868b0ba6015401584eb0bb2203c08182050b3a22f44068713100e205409885a10da6016202ac2210bee1a2c08584d905861d4c4fd402b82620ffc2fb868b00561b3402a88871516))) (q (ReplayFast.packedGroup 6 0x275c0dc4155851214720a9c7350371052e4b581b882870a9c0dc4141929206e209bc185037104be40f81b88107020c0dc412d85b206e2094c2890cb5048e14d81b88243192c0dc411385121962042c085037103de14281b881d70b740dc40d185120b92043c0870371030e32981b8817f0aa40dc409f85120dc2045c29d0371020610581b880b308440dc403585c206e2013c3690371006e01389a7057e006a013c69d0037006c36780d0803704cc01388fd006a016447189a90d0a2454099832512b200dc439801b11161c244dc88070eca1bd40ca899a806b04cc01388fd00b20fcc0458034804f238c0998035004e033400d888b01b621cc0ea832b10860c7c040814309fe20ac433837105ba0ebc4f8884c8103075427f85470129009e48a801b11160d14177803502660bf43b189dd004e21cc27f832b03aa02044d480030202019c219884d0a8e164c531849e81030bf43b189dd010226c419c40818572075427f82dd0ffa0dc42b785470b19009e48a82ef0036222c1a282fd0ed6142c3b189dd0d1600d44258639010226a404f80271312066c085848f06e60c4c09b81ab035a02fc1bb8550817f086c4c489b9100e1a5409989a90ec6086401a83970f32209436d80bf0abe12ec1fa85cd07cd02fe2f486c1017e163427e895907da17d42f140bf9372201c4df88190a3614e42a286b111da18bc33486f5135a14cc4ac40278ad6009c08088530356093405f409f825600d400d84c909b226242b580270b62151407b4081922a0bbc00d888b068a0bf43b189dd0d1600d435c837b033a000c337810113120204276808b92b201dc426408189e20bf44dc88070ec6285434a85cb0d7a157c2604035922a006c44582411286212c4be80350d160bbc04088e3068a039c17e876313ba198c50a80eb0226015c31c809f0186022c1bd819d0cde135c2e586bc81870bbc1bb830f05620cd204fc2ef01ce0d1417e876313ba1a2c31c80c300ae1dac4f480910a4e1b640d7872702e60fec012809f05be01941118700822703ac4d3897d02261b1c1a9411381d6269c471897d122a00d4177801b1116039c1a282fd1372201c3b589e90ec602043458943022626242678479131e144c34a87c906a6198c4ee837b033a000c19089570562076c08785a30c4a0a0a089c0eb134e238c4be8915006a0bbc00d888b01ce0d1417e87630cc62774040824109521a5c4d4837b033a000c1908337056221b40aa8157022503ae01a88e3122a006c44582ef12fa04cc1cb86a912da1b3c0be8989109a15ac075887303aa046e27c858c81d7238c4be8915006a0bbc00d888b01ce0d1417e89bf103214c4358862f0ed627a42728057093217a41df85a708a1020604089a90d8e238c4be80811352245400d888b01d621cc36189a700ae07144d640eb922a00d404089a906f60bbc4be81330036222c0ea832b11c60d1407386e305fa04044dc8433100e1c744ac408192fa020435c86cf01170d4c4d340818d7225f41a98915006a0bbc182897d0266006c44589a7010226b42fa895901162624075887303aa0cac03a84330a06028c08d856f0251046e0ea8a5913e20ce42c6881b0fe503ae44d84190f59022e2b584f70b62108c236844f0b1102064d38133122a00d4177897d072e006c44588e300ae05f44b688731312075427c808080d3037426540358036222c48a897d026623f401b887300d200d447180578026015a034c8fd00d2022c068c9a70d8e107a045c8fd0d9e01a60998059038a213202cc3250712295409087a280af1c24027c9bb151500d61928269135a02c2013c4f10981006e09988e3072e009c00d887300ae269c1b6804f039e153c18a8a2112a207141d8891513360b743fe85b31322067c0d38959030600d42c7846d0115013e027891880af221c027c027003621cc0b5884b009e015c4be86d109ca24b4471801301c60c543828295122a0a241a1836d05d223844d3876313721b3c0be89dd100e034434a88fd0bd2137c4c4856b0e6e163427b826900b20dcc4f8830f043628b202cc0b505c616c4531884680af04cc0138057062a245202bc697134e013c013801b10e60cbc02b828906960164471801305d21b3c2a480bf1312136406888fd021601a41b9839f13e226cc371877113ba03344dc877d100a26dc19b869503ca054c2f4822902fd01a60138697065e269c02b8289003621cc47186cf01a223f42a4804f017e262426c834b016a1ff4171856f0b1a163c27e845d14c625641f68445107601a42e1899a81a30e2446083010169016602780270529015e0138704809f013c4d3871f125a1b3c0e7404f8e3e009c49689f906da0e2c51040278266013c4d3802713d6073a013c133009e269c1b68059122a238c00d8873004e25f4071832511fa0b9c1cb816b1096015c1d687fd0b660d0c3b384df0ec626244ee86630d2e26a4495837b000615b419b810113ed015e099804f134e0db402c8915003621cc013897d09ca238c009832511fa05ac425837301d60e54495854f0d6e0714317899b05322564068898909ee16342b685670136193416082c50686015c2f240d181c60b9c23c818b0f3a17bc2cb80d081d72a7c027c059122a04cc471801b10e6009c4be80e3064a23f4009839702d6212c0be834707ae1b3c26f89b9039e221c4c488070e6e) (q (ReplayFast.packedGroup 6 0x5340f8880f143a282c10d84af14be245a026c00f12f208fc2f54023915a256c4ce86150046013447286d3016e1c7c497404d915a256c30a895313161a24032887509b201344bf81b9016223fc0858695100a086415687e4809b1364344827f02de0f3c0bb81e511ca1c7c34a892f101e02c40fb8a0b11fe0a8420e8343019a245c3ff86a480472674456895b0c2a019410d823711fe057c4c5804d031621d4085813512fe05bc1e780a104ae106c4728409019a008a0c5c04d046e23fc345821b0c2a0194081807512fe23942678695100a2774127810103b223944bf86d70af624bc0e3832b029d0136026823711fe086c0328875021604d44bf86d309f904d643a868b0269057e4ce806502be1b4c27b415f846e23fc0d0887507d61a2c10d80a102be25fc0808135951620144ee824f11c901962f485fb0be6182430388ad12b61b4c10888750316086c11b88ff11ca0194011898b09ee0fac25e86c504e902860b782570c7d008e34584d900450196472821110ea1b4c06d80e312fe083c12d40238216093c3bb850b0ee227344dc82e712b626744a6841d026a079401180a10f2e01944bf870308f21b7c3e4878a8423181c4ad85fb133a182445685f30da617a447281d9816e29aa0d0c211034102de03a80b711fe140c19581ad03aa09b421980a3019a04040ec821b0462093c3eb877101e626e454441d98e5225e410387d6831717cc2fd899d0bd2181c4ad895313161b4c30488ad109e21d4472871f125e02c40fb88ff031625fc13f83cf04b605dc314815483171364344847901c6062c3e4898f03b20ab61f085e283b3038c23c810b05621f9415687c1110a282c3bc83c7083a0c4c3c682b50e8207620fbc2e905ce245c0fb88fe86330bd43d08186848b1974122403f86f600fa18bc95b133a25fc30084e1078220d440386950cee19e4248427784ea09da034c06913150c5641884e110c90aa6456899d0552256a186c8ad003a23fa184c2cd058e026a183c32b038e0ec2180c2dd0d6d0bfe278827509810bee0418088803f26e44e6801f05fd0be629889c885ef13fc07a820f0945001e0fc800713f9089e113867085eb03d410784a0837b277410c89c083071974053406b80d603cc0a8416b80e611c404180bc8173163405c81bd013502be0578186813f05ac04f40ff82d603fa0b3c16b02cd02260c180888303060404441bd837a0222179c54f01110b962a6808885c314f404441bb83760222041c08301110216042808881e703cc04440f981f202220bdc17b0111072e0e58088838f071c04442df86c2022216ec36d011103b6076808881e303c40444087810e022216cc553011105960b2808882c7058c04442d78d721182053c6c1014d0b562b780a685a719a405342cd871a029a163c38b014d0b161c880a685870e4c05342c18ae2029a15fc66b014d0af61c180a685730e2405342b78d42029a159c69f014d07be35180a6831f09040c74199802607ba01fc349007d064e2448198820b11bc082407f8d26064a03dc34900fd0036006807a836313640d84021855e0082158c69307350ab60098366832b002c0ca42ab8d1e0af20bcc35902f10aa63458a08831713440c540cb8d26032a05dc32701750a9e33d8306853f1a1c37a40b1864a02c214ec693096d0a6e281871084cb16841324299854a1f5214ac01b06190a2e00d876e807313b401c40af815e2142005c00b140a12a41f6407b81de01ea144c10d0d190026159800882bb057404442858ad2029a141c101019a1b8a099c6d5026509e600982e9119d09d62b580a684e3036c449421f867a0b9c34586950542203c0f88a0b043d09be34b840a849313fc29c84a2830f061c04440cb85ce032c071810b09a21914124894c84d304840ce426592c2269a126c24d0111097e2a08088807300e412f8a75014d05d62a28174847708ec2f0425f89da13ac264825f0ad60994418874907de1a7c13485390a8a21da134c0b90b1a27c4165866b0d810996275825f0ad6139426486a10d2e1a7c25e8263002215143ed42638b1211b416987f884bf136412f86971315097e26c885a837306e4497425b8bf6181c4ce823312b5065e30489848237159c08d404f809e0a3a093c1970f7a096c09341c1838213e4437425d93de0a0212ac8cd11e623bc44a88e909c2230a01fc335147e09d401f42538bda1a1c4ed400581c6134423c80050f0d090e38f8242849b05ac1a7424391c6269c0be897c84731b3c4f6419b8d9a06ca040c19b0102037a08ac01311bd01ee08a807a845f0f3c12c805c845b0fbc4ff4229802623ea0e4c1c90111088e03780a314cd03d607a8088843f0694013c027011108461e98682834313ec0d0420f8a920222053c0a71351083637082aa839f073c044420b90ea262c4898916841328ac0fc8a4e840b04dc1d641ad81d606b20d0c61300ea06842618a1e840718bc4a041f388da164a0f5c6cd003506fe19382a5063a06fc1c2812d075101761c3805c83cf0b9c47e41b98da225fa0d9c01b115506c634587d081c30f1407086e8835f0f0418b4125824a06e2083c107037106b610681b8816b0a2405a40a9815206e20d3c289045d068e14488b0833f0dfc0dc419d87b206e20cdc2d7037106162e881b882ff0a245304015851200520bbc8a5037105ce2df81b882b3) (ReplayFast.packedGroup 6 0x1a2c02288ad0c06009434a880d0e26201410c8947109e269c086810b030a086c10e829507c2178c30d83f309fa01fc4bf410d931613dc278895b035e25fa070c67508ca078c2c784f709e2146c18b40998992139404c897e81b31a2c301894706e60af41848917013a00cc177869503622014403898b13ba273421f8651062207ec070809782020bfc4bf409191fe1a2c45689470256157c16a8275026e262c26c810b0d2a201440789dd04321bf4469829d06e601f419981ef0fde06ac48b80d90df10116022819a80c713dc52c4045804a084430186cd03de0adc471828b122a0ad41a382e912fa268402240338992296401c402582660844012806300660b6447f89a711ca0c9c161809704b610dc48b4033948a066c0998063004a00cc36682c311f900ce03180250d9a238c10881f50c0604cc0ea864106b2215c4aa851b0992163413a88fd006625f426785e680c70094099806305b223fc0ea82b9064e0ebc09b81190c09018e0128063148901f60e780270759018e09980630d9a075403e80a711fa0c9c05b82b3006a04b4231811080fb075416a8137075e0c9c47e40638572217a012c07d134e009403e82d9012204cc0ea8211115a180c159806309fe02643c488e480c704cc03e88ad0422009417882b30c760b4416c809103aa251c427897f0552018c281808f13161cb443f82750a1d02464d38211026622b447281d50c061a2c31d82b3049a023c154895b12fe063c21284ff0131023e0ea850312de16342368285121901f60cd8025011e2914108813300fa1b3447186cd09fe075430181790f120acc28d85930b1a09d414285e711da13542368958811f0094522821103ea180c320807d09fe0bd41df85b50d9a1f8c5058a7d11c501f610880470c061904173817906b21b343798007091a25f2023c6cd11c500960998211004a22b416c81d511ca011c03e809112fe13fc08683ad026e0b542c685450a72023a086c33d0de603261598099813204a42c6409984ea0a144c584d512b624342a281f2812307e430180e7126a1ea426484cf12b6262c13a81e308da0adc047c2b3121901f616c88e503f207543018947109e1a2c1cb8373057a0b3418482c7122e082409b809d068a1d8c3b587690de6277404887550a6a28c43fd821d0202269c047897f05fe262c26a810f021a256c10681b708e20124072896f00fa02f2047c4c90292133c4ad898b04ea2962023c8ad026607540138047075a057c09b82d5014e197400e82d3049a0adc2c6858f121a05142238186808f0ac416d40258336023c064813304221b3401288e306b61bcc2648047026e070c16a8092808f08440648133011e1b3417c86cd060a009447183af065a13fc0238093814e163432e85450a72007416988ec808f0eb419e86f305ce180c13a82850bce1354022c959056623b41e5854503b90096301868b072e0dcc15e8309013a238c1ad82e7041228ac3b1876904f22774331875513a60cdc19a804514621fec29a8157031a076c04986b3008e1d5c332827d004a0262047c19b019204cc108808f0d9a0be410f813705aa238c12187190b190be60ea8872843f1b341d6897d11c6180c1cb82f902fa087c264858d04ea179a047c13306121b34471897d042221cc298839701ce0d6c0be808f12b20586238896e819304cc18280c9042205840cd42db804e073c15e82cd06120b1c09b81690761058601381cf0d9a0b6c1d6813705aa238c121858d02c2132445942db804e073c18282bd059a0c24163813707620cb412181698106061c17d80ed028a05a405c418385aa060a161c1d5064e0ae412bc3ab03de027a0d4c2d50351049e278827505fe049c2c64033841e073c27f80f5064e0bd42c9831f0882103401940c98266073c01380c9065a056412b83b08193083c09981cf09fe03d411b82f50b26060420680c882db0c9c0b64295897212ec286848108e9094603a850312ce10ca06ac2c3074902962fd8294813318cc499408f80261804270876c80c718ec0fa86030d12133c34a86e50b32203c403880b0ea2273421f870f04a218d42da8537004a018c04c86e10a42035449d40638e061fc4031808f014a1592114c4e5040707e43018229101e291c505820285b30fdc43a41058d12180c129853702090ad600980e309ca013c5458213100e2864357833085630acc126413394e204cc1aa414983f2180c1e084e1029a105c15040c98b1a052413a80c8855b0ae419288bf05950a1e00985c7007226e4403842484df073c15c832504db0ebc3fe82d5014e0acc15d874c84b7073c15e82df0755095e1668136847f03340c04237841e13fc07a8318842309bc2ed899c83ef13dc040c2750859003e00782870101013e009804e823714ec0ea811a83b30bcc18041a184ea029a0c5c2d9010e061a0c2c68b09b2042c34a89e1062505b60c281bb039604dc1fe415f87520eac09682ca82a3075c4a7414f8d8a006a037c1d500de0c2409fc3af0ffa0b6c09ac2d5014e0acc23141298a7205b2079c5bd056604a2030c0610eca0a8c28440b385720c9c08881d10165025e15c811103a20c9c04b80b3806a0eba04bc2b911ca04440e88327025602dc05983ab067a0f7426480a302a2053c09f86ed099e025a05bc2b9075d021604280f3030d028601b88ad064e019416888e50026)))) (q (q (ReplayFast.packedGroup 6 0x170c00040918b8a000203dc3cd000101de1e7800080831854000402f805e04da01fc00101620c940ca403d8002170c1598aaa8067011c472402d800217041ea80f2804b1684000400d806e0c9c27a84f3023a00344ff8494800302e401e807b007e00943618033134e01040198077039e0004013802d004a1a1410888e305e61adc14580ab0c5e1934372811b12b2262428184cf0b1a24d428c823e808300cc108802d05b2010404888e280830844016860305b2139401286850d2a201c40786fd006601dc364894711c608440fc8603004a1a1400084e50ec2038c109804f008203a2043c0870d4901de01e807700f70a440124077821a01dc012868504220b6427280dd005a180c545880700f600cc47181f9066101ee03b82d9004a1a1401682110c062a2c4078a0b01ba139401f80010a3600cc471894100ae18bc05486b7134d01de086802d004a1b14471807b00ed02ae0df88fc80f702ac4d34077842200fc00080e7134e0a9410186b7099e193408d8988807b00f401fca83004900f601286c3006600044d382a50a8e1a6c11540338d8a0092016c0250d8a06ca003c0f101f21f5a001c33d0a46009a000c0250d8a238c01286c30002041410880b9004a1a1416c81391372201c3b289a70366256403b80bc8003009436180b9004a1b2449681d5020a0d5c10881ff0036269c01981b300020c9c0018959029225f427f85470d3600bc2c682d7145e0474116803c800702ec14d8363131228ac17482a1099e000a000c0b9036607540828357042223f437984c9000225640a4897d0a8e051a000c8fd01720004001c07712f9000601981b3042204141ab88550ed2274c31a876b0ec61bcc17389431096039c00386430326044c10886430cc6277417381ff004a000c1bd8957007e01ec0e685a5000200b2003c211036604141ab803310aa1da44e986350fa61d8c33182e71286212c0ff8025000e0a4c1e1803f02271a74515410d8d860092082c8e3004a1b0c10881b30172041416c89a7017a28d403b8a0712b1041601286c9017224b40e489a705ba0bcc0ec810512fa01dc11b41058c5e08440ff80250d0a1b944ac896f08da1a6408940b98d8e0092015c027005600d405c813681fb0c241d5404986e60b3416387fb00921332074c2e910020d72070c3730f2a0c2206ac02702d9031e01380eb060d02f6439809112f902e618481bb075502961778379044900ae1d483b103960c22012c02b0049011601b81d10089026616083eb098d02460718228811b13740738527121221ea03fc54301aa0b140ef4025811a0092031c2fb01fa061a030c2d50b060812019c0a504210096099802500660ae419282ad04d900ce1088133004a01fc47f806300660244030809910ea239417380c6813301840ea825680c3073c1d783ab05c61ff416a80e10132132416c8061026102460198063042204cc012807f11fe1a2c075807d033e0ebc08288e5122e075443a828100ae1d8c4dc897f13be201c3b2869512b613640864033842204cc012807f00c602e41848151067a0b3408282c7057a0dcc47f868b11ca024413a806710ea00cc12e406789f2070414180668123075c47f898b0cde0b64128809112b60c2c4bf40b98612054419e810503ae0b1c15e837311fe0a64472882f017a132402282750171031e0ff835701d2256c06384e509b225fc4c58277003629dc1f540c786ae031a031c2110266009403f88ff065621d4031809911ca1a2c0f782810ec626e44ef88070eca256c0828695151613644bf810d931609dc13a83e107d6091405341058bf6006a04cc1cf01c20acc04c40e1812e239400d83dd01b307bc0d18916818f0f7400d409781d601f2031c07f02660094195887511ca08443458373057a0c241d18917017a025c1408345137219bc403898b0eca09d4031895a817b245c43a897b13221d8c4ad89dd08e2082c13a83b6812f04cc1d0839d07460c241b9807f004a2394173832b10ea08443458947109e006c2fd81b1131609d405e803308e21a544ad8805101e201c4ee8a0b139a0c440cc8096817313e40e0817b017102f6041858f017a0b9413080bf01be18ac32b409183ae13fc022407f83d60092034c08305f6031c0c340618f66140c0bd858c808b0cac1114025808a269c0998025008a0414108807f00c20adc1598069121a07bc48b82b9014e197445681f50c0618ec12982bf05961d1c048898b0d121a544078a0b11750246108863b05a2180c07084f709e21fdc4ad897f087e1bea034c90d09ca02442a2897e80c322b430188ff0d160364053865d061a269c15982bf05a20b2c03082b712b6243423687470b1e13f427b851b049a01a44bf4105808a084403f8025115a251c2af82751316269c344860309b21a54403843f101e1d44402821903ea0b4431d861d00c22a4c33e810480ff009402288ad0422180c09988e5002607e403f81ef056e0acc48b890d05d2084c4bf854501221a54150880f067a0d1450581cf1496062a048c4c904c600e203fc045026601fc47280130572009445682110c060b5413a8137131601f426c8695101e282c0f7828080ff009402288ad0422180c095813311fe1a2c04880d9014e197418682b3057e0b2c0f782b70666245c48682c9026e0bbc0c480990d2a201440789dd0ea214d43ad87470422) (q (ReplayFast.packedGroup 6 0xdf44078a0b10b22a5a005c833006603c40058003022a015400a8069010625fc47f895b115a0b9c27080d91185020e03c8359116e066c36681f111fa268c4ac4069872e000c034897f11fe22b44d3806505ce07c4109887501060acc03140838566023a034c139039e0e5c0018359116e05f40cd86cd03e2079c47e802d0ec627740fb8989099e0a8406588730a0625bc159858d08da0a14476401580aa073c1cb800303de009c015832d0566018c007803d0b1e140c00a406385c20b94126817d0ff100f60e7800f0b1900560a280ae801f009c0e782d500d204dc184807c801b021c01380850112061c07687d701ee050a005c83300aa053c006815d007a000c08a81ef0036002c19580c714da23a4366897f11fe005448b837d0686201440789dd14160bf406681c107da051c10d830f06260dcc08085590169002e0a7801b03de00f40018115001629b4366897f05b2005448b837d068626ec470400b80aa07bc006815d000603ac0c6802702b2002c1668309017203a404180df001e27541708062811729c40dc405d81d6025c0b58308807b0fcc120801b0d9a008a017c1f10119006609c81310f0204840c282d30436093c080809900b2006403d8090802b0904011801a801b0afc01e400b80060634075817307b602fa001c105106600540788003064e0ae400684ff056e075415983af021a0bd41618003064e002c02e802e801b03c400a8003001a002c019808b03de1b3c4d388ad00ca245c4c581f105d20d0c269408b802a03c4059800280bb000c193850102ae04cc091808b074e05e409e88ae802b0054419403d846a052200ac0f1047200f4019801500ba000c0ea84ff012623fc4d388ad00ca245c0f88343019228e2049c00303aa23a427f835901561b3447e80130366256401688c30ec613544ee898905fe09d4080891d012502ae0ab81330c5e07941e889bf103205ec28d86b080bb000c0ea82f70656027c0a880fc807b03c40f7403b8026252c339402d91fa21540d9401581e2000c00a802d09fe269c36a892f03aa00ec02c8189007a02ac0c280b1052e1f5a02cc0b901d22432016c9ed002b00cc0788a710006005436784ff03aa0bdc1ad81ef00761b34083802c80770a1429c858c805b2454016895911d2000c27f8079002600ec4dc88070d2a13542f382ff02ea045c15b88ed028200f201dc003149e0bf40f280cd049200f2016c0030a0204e4099823d030a01641de802581de05e200ac14b031a0372005c0030206002a001c10514921c7c26d80250066004c0938003007e08e415b82b3021a00ec0168545115a074c4c584d900ba00540c9807912b6286c0b1405d807e22b4009815712b6269c21282a302c500b6001803f024e0adc1598359005a00540cd86cd12b2281c51a403b82fe05ba00ac13309fa00540bf81550252111401d80fb039e164a016c003024e0adc159810d007e004c0ab80a9007201e40f2817f0d2a15144078a0b0606033425340258e3e1ec40938003057200fc11c82b70566009405c81070d9a2432012c10d00ba00cc0098157031202a401c807903ca1a544078a0b0ea20094456895b121a1f5c100854514a61d3a012c10d015207944db86cd0f8d000e0828127023a21d447f80330d160b9c0b2817712b600e400189a700ca1a54407875102c622b401681e501ae0d0c54b4003823a21d40bb80390e3e24bc47f868b134e019434a880f1416000c0f2818d083a0cb406d802a8007047443a88ff0e3e24bc0bb80390d16269c0328695101e282c001802501e61c241968917057a057a0bbc11d10ea23fc17383f302ae04e4099815302ee064c0118241047a06041f58357131613640cb4165823a27b2093c10501e10476354803301e20474367816510be07ac093835903ca19cc0f5876b0a161d8c4ee813903ee08f41f081810d9a004c0d988731312036c26c810b037a091c51c4181841e05ea08ec1650d9e00cc078818d02ee0cb4538811d005505de09c81530155059642f816502661b3c01980f1005a049e08e807906b2083c0938803147207c40cd402d829600b20b2c6cf006603c45388133004a0476366804c81e7052c06ec2b701b90096099820f0056049c19683ed029603cc0bb80250bc608c41dd40ab80b206140c6823d077a047405582b3021901e653280790365037606e811b0219058e0f8860a81130b7c0b2808881e31b0c537407994ca16da026c1b311fa25641438872804b03c40bb814b0236043407580f3004e097c0b181810376072c03c809b046a09aa000c04d0001008e012802282eb05d4000419584d200020c9c2650001002e0058000831f08bc000405980b200020c6c35f0001062e0d6800082830504000417382e600020c4c19d0001041e0838000824b04940004143828600020c2c387000105ee119800082f3248c000417782ee00020b7c1a7000105b6146800082b70854000415784fe00020a9c2590001040e081800082971844000414993e600020a3c5a9000104e63078000826705bc000413190520002094ca8f000104861a8800080bb0174000411d82a6000208dc14b000100c60188000822718fc000410d95560002082c1c5000103e6299800081e7056c00040e98242000206ec5c10001030e1038000817b00941e340b981860002058c5b9000102ae2dd80008153) (ReplayFast.packedGroup 6 0x1d44505895910e6186400b81ef0009005e00182b900fa0b2409b878305aa0794053811b05750056001800100aa049c0068687036609042fb8695101e282c19688e3002a0d640f389f4802b0004026802a801b000c1f7880304ee0032009c8e502c6256a008c105134d003601c831510d1001e01188ac800304140018015001a00443438947109e08e400388e5001623fc009897f005a0004073898b134e22b418684cf08f217cc32f887b0b9e2724402880f087614844ee8a0b070205c4144841c8027000c1738103115a269c2fb822100260d5c0f0401382a6140c0c78059031200943eb4001806e0002006c003002221d400388e5002a269c2f9800d002625fa006c0030022269c2f9801510ea23943438239000e054c00683f11316007c26c8545002e1a5448688ad101e282c3848271122e063c0ca88130fad0056537801180321b0c008400b83aa0c9c15c82c3056e02dc097812d006a04dc08f800a8023005436680108003000c11c81d50a06001c020832b000100b611c81d50a06001c13a858d0e8e0adc43f40118006001c008897d11c606cc4c485310bee272200ac0070472140c03b8153001a1b34001868711c606cc425812513120d6c2fb82c303e223f4016801d05ce09ec4f282210ec600ec16782af021e12ac310845a800301d43d980010029006636680030032001c4be88e310e606cc2fb8272802308e427b8275056e0acc25e801108da090c2c44019800600641f8823909fa054c03b80070336090401885e9008e0d6c36680030bfe21cc4c484d901b61a544078a0b04e20c0c08381e50151007e11c817a802f08e42a284fd02a601dc003804102261044039806d0b020c24053817901f6005c31380f8803308e4361800d89fa05d40a9827705660042003c239000e00bc0e7801911ca25fc006801f134e00f4456803f064e0a6c05d825b13160cf448b84cf05d2065a01fc003115a0b440f885f30d0e140c47f830d04420b9c32e824b143a22843a584cf019a27744c58049034100f6001801f0472001c00c88e5001a1a1c28181cf006e010419580750f6607bc47f806b0146033448b88e9143e068c06189d11012056a00fc01914dd00360018239000e140c0c58a6f01aa0c3432e800d056200f2006c027039e007c00640198472001c28181cf072e00fc3618019008e1b340be896f08da0acc476403f916e00be28180f5041e04a200fc2bd00c2029a003c00304720fcc343803f109e251c43a88e5000e22b42fb89a7009e07c402884e501c62a2c109880f100e1a0417582ed0ea2273400f861d0f9200ba028c18112fd013e001803f0472269c472800700661b14025c2b900fa04b409a81368067000c45688ff065a00ca003c8750096269c003897f001e23fc362826e801f000c34385f31516203c50587670686245c36281ee800f083c007816d000d012e0e78a6f00b900fe0018239033617dc01f80470d9a0d640f88873009e22dc03b84fd041e04a40e980cd13120c0c26c89b9100e21ea01fc397008e00fc0be86c3056e0acc034403f830222da019c0c5005500be4af80bc801f01dc253400b82ce04640d44005836612bc48a4003820a20cc0028003001600dc00780f1006600fc4bf88ad134e0194059802f058500fe02583270d9e075401f80b680971b3c161400f801600141938003038e003c07882b90096096c06a83ab067a00cc014897f12b6269c27080a0805322dc0cd86cd12b22454270802880970014005800f01e2000c02586cf12fe256c4d384dd0141012e00582b9038e0c9c01383a7007f00d40884023895e245a007c005038e002c1938037000603c415c807f08ae003c4c5897f11ca22b44d384cf0166019416881f1143a086c18d400f8272008c0e38327006e0e5c00180470d9e02dc06a82b301a2018c0b040058006022c078800511ca21d4007800312fe269c032801380ae2a5a007c003000a25fc43a84e511ca002c07889ed056e09bc0e789a7056622b4032824d121a21ec402880f04321d44009895b02c6003a009c9a70026000c4bf813900f611b40118a130b1e262c2af82d512ca026c1f080ad0bc6115410d824b00b1008e15f823a800b002c078804b008e1b3c002803f00f2008c1398a44800b0acc15b800314820d6c09c80230a621b3443988ed00f611b450985e706ca00143db862f14162694048404b801603c41cb800300a200fc02386cf00f20acc031800f06b222dc36681b310e607c4027400f80160ae4001807d03de04b401a803d001e1414053804b06461774263405181e20e5c1f9813900461b3c15b81cf0566011c009817d00d20d6436681b310e623b40f884e501c601ec236828f1426163c3b1876b0bce157c16a82190a16259402983e107ce04242ef84150f320afc028873d013604ec04e81b480d3073c0f7800f0b1e11b436688ec80330a14170858c801704140054015814603fa005c05500060454005803301e2005403489a712fe23fc45682e700320d5c42a81970ec6132427084cf13ba256c4c581390101006603489a700ca22b447f800312fe020c0d28763137227744038695099e05344c5801912b5020e1a28a9680d3217c011835b05ce1b340d2896d0ec626e44ee8807036626240a68959027207da011c003116d00560788033001604540f588ff000625fc120801b0046))) (q (q (ReplayFast.packedGroup 4 0x23a41b9800f06b6000400d881d0d521a1c0d98221003a22a44f387710eea26e43be870b07ae0f4419a807101a603940f4884b0011004600081b311fa000c110801d0cba029c13a8959001a2622007c1d5072e00ac01388fd001e0af418482c702d205f4107897c801f000c03e81b3026e060c00e400d800617d4343884507c6135440282ab13ba277c153830f0fea0dcc33e8217014d001600181270d0e0154000800d000a0b64007801f002217cc34a880f14161d4400a8017020a004c4564017820a006400b401584de0ab42c88015020a158404f401f820a2392007c003001e001416c8001024e0414472895b053e203c50580198e122a5a007c00300aa001416c8001024e00341f7810503de2394427894712b623fc48b85f5053e201440789dd1416004400c8343001e0f44067897f03fa07b413b89d9131602941f1810b00bd006600180550d0e049c000800d000a0b6408288e5109e251c4ad88ff03de23a414f880513ba203c37e89170c720064008809700650066001839706e60c24070830f013a089c02d4011800a004200bc04b0005005615c80eb055a0c941d740058d9a000402a8127001a06cc471800510e607bc00186870bee1a544078a0b0d521c244f340058006238c0938015000201540068687036609042fb8695101e) (ReplayFast.packedGroup 3 0x49c00280090026000c19580150612054419e82cd0ffa0af447482c706e601bc00885f3002e006608288fe802f000c195868700ce011426482a10d2a079440284c504cd0056001832b03aa04fa009c009003d0046001800107de25640d988fd0006088400e865d001a2624007c27509f212f2004c055000a049c36680470002006c0048359001e23bc44a801111ea13540f388c28023000c00083ef04ee07bc12a400f8006011c00d80090002207409581b300060b9c1ac868714fa09ec110801d03e227943b182af059e00ec4ee804311520644010838f069a1084310871b095603043d38482801323f40018011057a)) (q (ReplayFast.packedGroup 2 0x14004800d003e0414001800d00020fbc007803712b6002c4c580d503de21144dd8006801b0ae40ea832707560cf400086a9001603540f78047005213fc07a820f012900260018055000a049c00083ef00120044009800f0019004e0048018801b0004082800312b60c34456898b0cba0884006401180aa) (ReplayFast.packedGroup 0 0x1c7c26d8055024e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456502 : (runProg 6 (evenMask 217) (s2456502,get4 s2456502 0) p2456502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h90 h120 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3841,(R u1 Z3 1),(R u1 Z3 1)⟩,Z884,Z1842,(R u60 Z2661 60)⟩,⟨⟨Z264,Z3967,Z264,Z264⟩,Z1050,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,(R Z1313 u58 58),Z2264,Z3351⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,Z1582,Z2463,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,(R u37 Z1885 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z339 7),Z3990,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1124,(R Z2165 u105 105),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z535,Z4069,Z535,Z535⟩,(R Z1392 u123 123),Z2336,Z3432⟩,⟨⟨(R u71 Z746 71),(R Z4158 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1637,Z2541,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,(R u101 Z1932 101),Z2771⟩,⟨⟨(R u1 Z402 1),Z4010,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1172 71),(R (R Z2219 u105 105) u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,Z1503,Z2362,Z3498⟩,⟨Z791,Z1726,(R (R Z2591 u113 113) u122 122),Z3724⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,Z1010,(R u101 (R u71 Z1999 71) 101),Z2811⟩,⟨⟨Z455,(R Z4029 u90 90),Z455,Z455⟩,Z1222,(R u60 Z2237 60),Z3319⟩,⟨⟨Z628,Z4117,Z628,Z628⟩,Z1529,Z2383,Z3550⟩,⟨(R u65 Z849 65),Z1765,(R (R Z2642 u113 113) u123 123),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,Z1849,(R u60 Z2665 60)⟩,⟨⟨(R Z295 u69 69),Z3975,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,Z2121,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z500,Z4055,Z500,Z500⟩,Z1358,(R u37 Z2278 37),Z3384⟩,⟨⟨Z705,(R Z4143 u120 120),Z705,Z705⟩,Z1586,(R Z2482 u128 128),Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z938,(R u101 Z1891 101),(R u125 (R u101 Z2734 101) 125)⟩,⟨⟨(R u7 Z343 7),Z3994,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1128,Z2170,Z3158⟩,⟨⟨Z545,Z4073,Z545,Z545⟩,Z1428,Z2344,Z3443⟩,⟨⟨Z754,(R Z4164 u120 120),Z754,Z754⟩,(R Z1654 u128 128),Z2560,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3930,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z986,(R u101 Z1936 101),Z2784⟩,⟨⟨(R u65 Z424 65),Z4015,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,Z2223,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨Z594,Z4100,Z594,Z594⟩,Z1508,Z2368,Z3506⟩,⟨Z797,Z1737,Z2598,Z3746⟩⟩,⟨⟨⟨Z181,Z3951,Z181,Z181⟩,Z1018,Z2029,Z2843⟩,⟨⟨Z460,Z4034,Z460,Z460⟩,(R u57 Z1242 57),Z2241,Z3324⟩,⟨⟨(R Z651 u69 69),(R Z4124 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1540,Z2411,Z3568⟩,⟨Z866,Z1791,Z2647,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,Z1865,Z2677⟩,⟨⟨(R u7 Z306 7),Z3980,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1099,(R Z2138 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z514,Z4059,Z514,Z514⟩,(R Z1364 u28 28),(R u37 Z2294 37),Z3390⟩,⟨⟨(R u7 Z722 7),Z4148,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1597,(R Z2486 u128 128),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3905,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,(R u101 Z1898 101),Z2754⟩,⟨⟨(R u71 Z365 71),(R Z3999 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1141 7),Z2179,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z550,Z4078,Z550,Z550⟩,Z1455,Z2348,Z3452⟩,⟨Z776,(R Z1658 u128 128),(R Z2565 u58 58),Z3710⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R Z996 u28 28),(R u101 Z1940 101),Z2797⟩,⟨⟨Z444,(R Z4019 u90 90),Z444,Z444⟩,Z1195,Z2227,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z598,Z4106,Z598,Z598⟩,Z1513,Z2372,Z3515⟩,⟨Z801,Z1753,Z2610,Z3757⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,Z1022,Z2055,(R Z2856 u120 120)⟩,⟨⟨Z473,Z4040,Z473,Z473⟩,(R u57 Z1250 57),Z2250,Z3328⟩,⟨⟨Z675,Z4130,Z675,Z675⟩,(R Z1551 u90 90),Z2420,Z3574⟩,⟨Z875,Z1817,Z2651,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z916 u90 90),Z1869,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z328 71),Z3984,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1113,(R Z2143 u58 58),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z525,Z4064,Z525,Z525⟩,(R Z1388 u89 89),(R u101 Z2317 101),Z3424⟩,⟨⟨(R u71 Z739 71),Z4153,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1614,(R u57 Z2497 57),Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z1905,Z2765⟩,⟨⟨(R u71 Z369 71),Z4004,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1163 71),Z2194,Z3211⟩,⟨⟨(R Z571 u28 28),Z4086,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1472 u61 61),Z2356,Z3469⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),Z2583,Z3716⟩⟩,⟨⟨⟨Z155,Z3941,Z155,Z155⟩,Z1000,(R u37 (R u7 Z1973 7) 37),(R Z2802 u120 120)⟩,⟨⟨Z451,(R Z4025 u90 90),Z451,Z451⟩,Z1210,(R u60 Z2233 60),(R u64 Z3284 64)⟩,⟨⟨Z609,(R Z4110 u120 120),Z609,Z609⟩,Z1518,Z2378,Z3527⟩,⟨(R u1 Z814 1),Z1758,Z2619,Z3775⟩⟩,⟨⟨⟨Z189,Z3960,Z189,Z189⟩,Z1032,(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨Z484,Z4044,Z484,Z484⟩,(R Z1309 u28 28),Z2256,Z3336⟩,⟨⟨Z690,Z4134,Z690,Z690⟩,Z1565,Z2435,Z3579⟩,⟨Z879,Z1833,Z2657,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,Z889,Z1843,(R u60 Z2662 60)⟩,⟨⟨Z287,Z3968,Z287,Z287⟩,Z1051,Z2086,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,(R (R Z1314 u28 28) u58 58),Z2267,Z3352⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,Z1583,Z2465,Z3601⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3887,(R u1 Z38 1),(R u1 Z38 1)⟩,Z928,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z340 7),Z3991,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1125,(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z538,Z4070,Z538,Z538⟩,(R (R Z1393 u89 89) u123 123),Z2340,Z3433⟩,⟨⟨(R u71 Z748 71),Z4160,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1638,Z2544,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z973,(R u101 Z1933 101),Z2772⟩,⟨⟨Z410,Z4011,Z410,Z410⟩,(R u71 Z1174 71),(R (R Z2220 u105 105) u123 123),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z579,(R Z4095 u120 120),Z579,Z579⟩,Z1505,Z2365,Z3500⟩,⟨Z794,Z1729,(R (R Z2592 u113 113) u122 122),Z3725⟩⟩,⟨⟨⟨Z163,Z3947,Z163,Z163⟩,Z1011,(R u101 (R u71 Z2000 71) 101),Z2829⟩,⟨⟨Z456,(R (R Z4030 u90 90) u120 120),Z456,Z456⟩,Z1225,Z2238,Z3320⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,Z1530,Z2404,Z3563⟩,⟨(R (R Z859 u89 89) u113 113),Z1773,(R (R Z2644 u113 113) u123 123),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,Z902,Z1856,Z2666⟩,⟨⟨(R Z296 u69 69),(R Z3976 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1083,Z2126,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z503,Z4056,Z503,Z503⟩,Z1361,(R u37 Z2285 37),Z3385⟩,⟨⟨(R u7 Z713 7),Z4145,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1588,Z2483,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3900,(R u1 Z45 1),(R u1 Z45 1)⟩,Z940,(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z344 7),(R Z3995 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2174,(R u64 Z3172 64)⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,Z1437,Z2345,Z3445⟩,⟨⟨Z758,Z4167,Z758,Z758⟩,(R Z1655 u128 128),(R Z2562 u58 58),Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3931 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z992 u28 28),(R u101 Z1937 101),Z2786⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4016,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1183,Z2224,(R u64 Z3272 64)⟩,⟨⟨Z595,Z4102,Z595,Z595⟩,Z1509,Z2369,Z3508⟩,⟨Z798,Z1749,Z2601,Z3754⟩⟩,⟨⟨⟨Z182,Z3952,Z182,Z182⟩,Z1019,Z2030,Z2850⟩,⟨⟨Z462,Z4035,Z462,Z462⟩,(R u57 Z1244 57),(R u60 Z2242 60),Z3325⟩,⟨⟨Z652,(R Z4125 u120 120),Z652,Z652⟩,Z1541,Z2414,Z3569⟩,⟨Z868,Z1799,Z2648,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z911 u90 90),Z1866,Z2683⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3981 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1102,(R Z2140 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,(R Z1365 u28 28),(R Z2299 u61 61),Z3401⟩,⟨⟨(R u7 Z725 7),(R Z4149 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1598,(R Z2487 u128 128),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3906,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,(R u101 Z1899 101),Z2758⟩,⟨⟨(R u71 Z366 71),Z4000,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),Z2183,(R u125 Z3192 125)⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,Z1461,Z2349,Z3454⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3712⟩⟩,⟨⟨⟨Z152,Z3938,Z152,Z152⟩,Z997,(R u101 Z1941 101),Z2798⟩,⟨⟨Z446,(R Z4021 u90 90),Z446,Z446⟩,Z1201,(R u60 Z2229 60),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z599,Z4107,Z599,Z599⟩,Z1514,Z2373,Z3519⟩,⟨Z802,Z1754,Z2615,Z3759⟩⟩,⟨⟨⟨Z186,(R Z3956 u120 120),Z186,Z186⟩,Z1023,(R Z2058 u120 120),(R u64 Z2873 64)⟩,⟨⟨Z477,Z4041,Z477,Z477⟩,(R u57 Z1251 57),Z2251,Z3331⟩,⟨⟨Z678,Z4131,Z678,Z678⟩,Z1553,Z2430,Z3575⟩,⟨Z876,Z1818,(R u60 Z2652 60),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,Z1870,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3986,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1115,Z2154,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z526,Z4065,Z526,Z526⟩,(R (R Z1389 u89 89) u123 123),Z2329,Z3425⟩,⟨⟨(R u71 Z740 71),(R Z4154 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1627 u28 28),(R u57 Z2499 57),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3914,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R u37 Z1910 37),Z2766⟩,⟨⟨(R u71 Z370 71),Z4005,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1165 71),Z2195,(R u64 Z3219 64)⟩,⟨⟨(R Z572 u28 28),Z4088,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1494 u89 89),Z2358,Z3472⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u113 113) u122 122),Z3719⟩⟩,⟨⟨⟨Z156,(R Z3942 u90 90),Z156,Z156⟩,Z1002,(R u37 (R u7 Z1974 7) 37),(R Z2803 u120 120)⟩,⟨⟨Z452,(R Z4026 u90 90),Z452,Z452⟩,Z1213,Z2234,(R u64 Z3288 64)⟩,⟨⟨(R Z620 u5 5),Z4112,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1519,Z2380,Z3528⟩,⟨(R u1 Z823 1),Z1760,Z2627,Z3776⟩⟩,⟨⟨⟨Z190,(R Z3962 u90 90),Z190,Z190⟩,(R Z1044 u5 5),(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨(R Z487 u90 90),Z4045,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z1310 u28 28) u58 58),Z2258,Z3337⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,Z1566,Z2439,Z3589⟩,⟨Z880,Z1834,(R u60 Z2658 60),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,Z891,Z1844,Z2663⟩,⟨⟨Z290,Z3970,Z290,Z290⟩,Z1054,Z2117,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,Z1341,(R Z2273 u124 124),Z3353⟩,⟨⟨Z703,Z4141,Z703,Z703⟩,Z1584,Z2472,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3892,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,(R u101 Z1889 101),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z341 7),Z3992,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z540,Z4071,Z540,Z540⟩,Z1425,Z2341,Z3437⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1644,Z2547,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z974,(R u101 Z1934 101),Z2773⟩,⟨⟨(R u65 Z415 65),Z4012,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1175 71),(R Z2221 u123 123),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z588,(R Z4096 u120 120),Z588,Z588⟩,Z1506,Z2366,Z3503⟩,⟨Z795,Z1732,(R Z2593 u122 122),Z3733⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,Z1015,Z2011,Z2830⟩,⟨⟨Z457,(R Z4032 u90 90),Z457,Z457⟩,(R Z1231 u120 120),(R u60 Z2239 60),Z3321⟩,⟨⟨Z635,Z4121,Z635,Z635⟩,Z1534,Z2406,Z3564⟩,⟨Z864,Z1787,(R Z2645 u123 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1857,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z304 7),Z3978,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1085,Z2128,(R u57 Z3012 57)⟩,⟨⟨Z509,Z4057,Z509,Z509⟩,(R Z1362 u28 28),(R u37 Z2287 37),Z3386⟩,⟨⟨(R u7 Z716 7),Z4146,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1589,(R Z2484 u128 128),Z3632⟩⟩,⟨⟨⟨Z61,Z3902,Z61,Z61⟩,Z944,(R u101 Z1895 101),(R u125 (R u101 Z2740 101) 125)⟩,⟨⟨(R u71 Z361 71),Z3997,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),Z2175,(R u64 Z3173 64)⟩,⟨⟨Z547,(R Z4075 u120 120),Z547,Z547⟩,(R (R Z1444 u90 90) u124 124),Z2346,Z3446⟩,⟨Z769,(R Z1656 u128 128),(R Z2563 u58 58),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3932 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z994 u28 28),(R u101 Z1938 101),Z2788⟩,⟨⟨Z440,(R Z4017 u90 90),Z440,Z440⟩,Z1189,Z2225,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z596,Z4104,Z596,Z596⟩,Z1511,Z2370,Z3509⟩,⟨Z799,Z1750,Z2604,Z3755⟩⟩,⟨⟨⟨Z183,Z3953,Z183,Z183⟩,Z1020,Z2048,(R Z2853 u120 120)⟩,⟨⟨Z467,Z4037,Z467,Z467⟩,(R u57 Z1245 57),(R u60 Z2243 60),Z3326⟩,⟨⟨Z662,Z4128,Z662,Z662⟩,Z1542,Z2415,Z3570⟩,⟨Z869,Z1813,(R u60 Z2649 60),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z912 u90 90),Z1867,Z2689⟩,⟨⟨(R u71 Z320 71),Z3982,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,(R Z2141 u58 58),(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨Z522,(R Z4061 u120 120),Z522,Z522⟩,(R Z1366 u28 28),(R u101 Z2304 101),Z3412⟩,⟨⟨(R u71 Z733 71),Z4151,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1605,(R u57 Z2490 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3908,(R u65 Z66 65),(R u65 Z66 65)⟩,Z950,(R u101 Z1901 101),Z2760⟩,⟨⟨(R u71 Z367 71),Z4001,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),Z2191,(R u125 Z3194 125)⟩,⟨⟨(R Z569 u28 28),Z4084,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1469 u61 61),Z2350,Z3455⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3713⟩⟩,⟨⟨⟨Z153,Z3939,Z153,Z153⟩,Z998,Z1957,Z2799⟩,⟨⟨Z447,(R Z4022 u90 90),Z447,Z447⟩,Z1206,(R u60 Z2231 60),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z602,Z4108,Z602,Z602⟩,Z1516,Z2374,Z3522⟩,⟨Z803,Z1755,Z2616,Z3763⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,Z1025,(R Z2060 u120 120),Z2882⟩,⟨⟨Z479,Z4042,Z479,Z479⟩,(R u57 Z1253 57),Z2253,Z3333⟩,⟨⟨Z683,Z4132,Z683,Z683⟩,Z1554,Z2432,Z3577⟩,⟨Z877,Z1828,(R u60 Z2655 60),Z3824⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,Z919,(R u37 Z1875 37),Z2700⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,Z1120,Z2161,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z529,Z4066,Z529,Z529⟩,(R (R Z1390 u89 89) u123 123),Z2330,Z3427⟩,⟨⟨(R u71 Z742 71),Z4156,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1633,(R u57 Z2503 57),Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3916,(R u65 Z70 65),(R u65 Z70 65)⟩,Z964,(R u37 Z1911 37),Z2768⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,(R u71 Z1167 71),(R (R Z2217 u105 105) u123 123),(R Z3237 u61 61)⟩,⟨⟨Z573,Z4090,Z573,Z573⟩,Z1500,Z2359,Z3475⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u113 113) u122 122),Z3721⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z1008,(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z453,(R Z4027 u90 90),Z453,Z453⟩,Z1219,(R u60 Z2235 60),Z3317⟩,⟨⟨(R Z621 u5 5),Z4113,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1524,Z2381,Z3530⟩,⟨(R u65 Z840 65),Z1761,Z2639,Z3778⟩⟩,⟨⟨⟨Z247,Z3964,Z247,Z247⟩,(R Z1046 u5 5),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R Z490 u90 90),(R Z4046 u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1311 u28 28) u58 58),Z2260,Z3339⟩,⟨⟨Z698,(R Z4136 u120 120),Z698,Z698⟩,Z1580,Z2457,Z3591⟩,⟨Z881,Z1839,Z2659,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,Z894,Z1845,(R u60 Z2664 60)⟩,⟨⟨Z293,Z3973,Z293,Z293⟩,(R Z1075 u69 69),Z2119,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z499,Z4053,Z499,Z499⟩,Z1355,Z2276,Z3382⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,Z1585,Z2476,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,Z935,(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z342 7),Z3993,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1127,(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z544,Z4072,Z544,Z544⟩,Z1426,Z2342,Z3439⟩,⟨⟨(R u71 Z751 71),(R Z4163 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1653,Z2553,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z980,(R u101 Z1935 101),Z2774⟩,⟨⟨(R u65 Z418 65),(R Z4013 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1177,(R (R Z2222 u105 105) u123 123),(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,Z1507,Z2367,Z3505⟩,⟨Z796,Z1735,Z2594,Z3742⟩⟩,⟨⟨⟨Z179,Z3950,Z179,Z179⟩,Z1017,Z2023,Z2832⟩,⟨⟨Z459,(R Z4033 u90 90),Z459,Z459⟩,(R u57 Z1239 57),(R u60 Z2240 60),Z3322⟩,⟨⟨(R Z650 u69 69),Z4123,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1536,Z2409,Z3566⟩,⟨Z865,Z1788,(R (R Z2646 u113 113) u123 123),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1861,Z2676⟩,⟨⟨(R u7 Z305 7),Z3979,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1097,Z2135,(R u57 Z3013 57)⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R Z1363 u28 28),(R u37 Z2291 37),Z3388⟩,⟨⟨(R u7 Z719 7),Z4147,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1590,(R Z2485 u128 128),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3904 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R u101 Z1896 101),Z2753⟩,⟨⟨(R u71 Z364 71),Z3998,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),Z2177,Z3178⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,Z1447,Z2347,Z3451⟩,⟨Z771,(R Z1657 u128 128),Z2564,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z995 u28 28),(R u101 Z1939 101),Z2796⟩,⟨⟨Z443,(R Z4018 u90 90),Z443,Z443⟩,Z1194,(R u60 Z2226 60),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z597,Z4105,Z597,Z597⟩,Z1512,Z2371,Z3512⟩,⟨Z800,Z1752,Z2607,Z3756⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,Z1021,Z2052,(R Z2855 u120 120)⟩,⟨⟨Z470,Z4038,Z470,Z470⟩,(R u57 Z1248 57),Z2245,Z3327⟩,⟨⟨Z673,Z4129,Z673,Z673⟩,Z1546,Z2418,Z3572⟩,⟨Z873,Z1814,Z2650,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z915 u90 90),Z1868,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z321 71),Z3983,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,(R Z2142 u58 58),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z523,Z4063,Z523,Z523⟩,Z1384,(R u125 (R u101 Z2310 101) 125),Z3422⟩,⟨⟨(R u71 Z736 71),Z4152,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1606,(R u57 Z2493 57),Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z952,(R u101 (R Z1904 u69 69) 101),Z2764⟩,⟨⟨(R u71 Z368 71),Z4002,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1161 71),Z2193,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z570 u28 28),Z4085,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1470 u61 61),Z2353,Z3456⟩,⟨Z783,(R u37 (R u1 Z1677 1) 37),Z2580,Z3715⟩⟩,⟨⟨⟨Z154,Z3940,Z154,Z154⟩,Z999,(R u37 (R u7 Z1971 7) 37),(R Z2800 u120 120)⟩,⟨⟨Z450,(R Z4024 u90 90),Z450,Z450⟩,Z1209,Z2232,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,Z1517,Z2375,Z3524⟩,⟨Z804,Z1756,Z2618,Z3769⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,Z1028,(R Z2061 u120 120),(R u57 Z2920 57)⟩,⟨⟨Z481,Z4043,Z481,Z481⟩,Z1305,Z2254,Z3335⟩,⟨⟨Z684,Z4133,Z684,Z684⟩,Z1564,Z2434,Z3578⟩,⟨Z878,Z1831,(R u60 Z2656 60),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,Z922,(R u37 Z1876 37),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z335 7),Z3989,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1123,(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,(R (R Z1391 u89 89) u123 123),Z2335,Z3428⟩,⟨⟨(R u71 Z745 71),Z4157,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1634,Z2511,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u37 Z1913 37),Z2769⟩,⟨⟨(R u1 Z392 1),Z4008,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1171 71),(R Z2218 u105 105),(R u125 Z3253 125)⟩,⟨⟨Z575,Z4092,Z575,Z575⟩,Z1501,Z2361,Z3488⟩,⟨Z790,Z1712,(R Z2590 u113 113),Z3722⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z1009,(R u101 (R u71 Z1997 71) 101),Z2807⟩,⟨⟨Z454,(R Z4028 u90 90),Z454,Z454⟩,Z1220,Z2236,Z3318⟩,⟨⟨(R Z625 u5 5),Z4115,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1528,Z2382,Z3531⟩,⟨(R u65 Z843 65),Z1763,(R (R Z2641 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨Z261,Z3965,Z261,Z261⟩,(R Z1049 u5 5),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R Z491 u90 90),Z4048,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1312 u28 28) u58 58),Z2262,Z3341⟩,⟨⟨Z700,Z4138,Z700,Z700⟩,Z1581,Z2462,Z3593⟩,⟨Z882,Z1840,Z2660,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456502 ok2456502)
