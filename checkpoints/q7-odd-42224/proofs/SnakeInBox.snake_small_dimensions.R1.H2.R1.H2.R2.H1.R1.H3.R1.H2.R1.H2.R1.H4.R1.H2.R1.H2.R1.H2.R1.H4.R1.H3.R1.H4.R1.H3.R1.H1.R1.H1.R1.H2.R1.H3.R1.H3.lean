import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2292555 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214362166) (lf 286725) (lf 286725)) (lf 3020202019) (lf 98530627489893313900199942) (lf 132507192090799)) (node (node (lf 918828892453707908) (lf 1695828) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736874783114616866) (lf 1712335) (lf 17114710238)) (node (lf 85772108734610) (lf 132504104607917) (lf 4501428942933745877018) (lf 3178833)) (node (lf 4228128799) (lf 35738356244511) (lf 61029808136231) (lf 102264782405656))) (node (node (node (lf 4630585349) (lf 12482895930) (lf 4630585349) (lf 4630585349)) (lf 94569074278532) (lf 468418346611163144) (lf 508967238012370992)) (node (node (lf 927837191354318982) (lf 16107044948) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 132505178579089) (lf 3178761)) (node (lf 100615985504407) (lf 409636) (lf 69825498701911) (lf 3309933)) (node (lf 1318945) (lf 140200686117051) (lf 7047274537) (lf 100066027552796))) (node (node (node (lf 73735) (lf 123158187999296) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 647245) (lf 1007667)) (node (node (lf 11879587985) (lf 139654083887216) (lf 11879587985) (lf 11879587985)) (lf 11745452199) (lf 46734747664404) (lf 3326231)) (node (lf 84122774184073) (lf 104465954168998) (lf 140202699579551) (lf 11275395112)) (node (lf 87046200935750735069642768) (lf 1581121) (lf 128108608430249) (lf 100066832859176))) (node (node (node (lf 92919001325701) (lf 16107044931) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277356552) (lf 1925339) (lf 8523833435)) (node (lf 1677893651) (lf 35737416605713) (lf 999917878962077846) (lf 3326257)) (node (lf 102815008776339) (lf 549471593488007194) (lf 123709958062288) (lf 14362001415)) (node (lf 1335331) (lf 811075) (lf 7315742765) (lf 102266124582956)))) (node (node (node (node (lf 1335429) (lf 13893025846) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 7896134315035445444742) (lf 140203773485287)) (node (node (lf 385055) (lf 15034081376) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 1712209) (lf 140203706269886)) (node (lf 1237015) (lf 132503030800529) (lf 53332555816989) (lf 3293523)) (node (lf 6375596055) (lf 69823350956087) (lf 4353927054535982366758) (lf 109961363914776))) (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 114912455614601) (lf 132507124957392)) (node (node (lf 5435957261) (lf 126458199326806) (lf 5435957261) (lf 5435957261)) (lf 3288719403) (lf 132506252353681) (lf 3195149)) (node (lf 118209782145171) (lf 294932) (lf 69825364418591) (lf 3309935)) (node (lf 53328528793625) (lf 140200686117039) (lf 57731273269289) (lf 13087506460))) (node (node (node (lf 1122439) (lf 139650862661696) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 876623) (lf 549504032302579762)) (node (lf 1204243) (lf 16040452263) (lf 52232641372183) (lf 3244321)) (node (lf 119307280507017) (lf 104465886920854) (lf 1843297) (lf 12214919222)) (node (lf 123705863954585) (lf 35738289045536) (lf 128108541313192) (lf 13087604776))) (node (node (node (lf 110512261177481) (lf 17046683715) (lf 110512261177481) (lf 110512261177481)) (lf 101716705222823) (lf 6241755205) (lf 13946306040904549089338)) (node (lf 5704425491) (lf 62125695639569) (lf 119311441666201) (lf 3350935)) (node (lf 981886983952621714) (lf 1581243) (lf 843875) (lf 15435874311)) (node (lf 6644080675) (lf 5167980613) (lf 13429734148749316948012) (lf 109962706092076)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 2751766533) (lf 44535120453701) (lf 8855513644349823500462)) (node (node (lf 1187975) (lf 16107823216) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 62128917192777) (lf 3219847)) (node (lf 30238650327059) (lf 483379) (lf 53332555702301) (lf 3277149)) (node (lf 12819112095) (lf 69823216705591) (lf 130857454854310) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 139650460008506) (lf 13221568645) (lf 13221568645)) (lf 30239724199971) (lf 119310502109321) (lf 1085498367650955440)) (node (node (lf 3288604689) (lf 126458870415456) (lf 3288604689) (lf 3288604689)) (lf 3154468903) (lf 5704933395) (lf 3244303)) (node (lf 7896026205551422750854) (lf 34638307581975) (lf 123710025195735) (lf 3195259)) (node (lf 35736342732817) (lf 140200551866551) (lf 8121032777) (lf 10469670940))) (node (node (node (lf 1122313) (lf 688195) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 1695949) (lf 8121147447)) (node (lf 5570207763) (lf 26941189365801) (lf 531476438915268630) (lf 3260711)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 53332622934096) (lf 12886007872)) (node (lf 123705863938201) (lf 12953575601) (lf 8255283307) (lf 11274977320))) (node (node (node (lf 24740957888517) (lf 13422461000) (lf 24740957888517) (lf 24740957888517)) (lf 128104984289445) (lf 3984911095072614285324) (lf 69827243532351)) (node (lf 5704458261) (lf 97318524526761) (lf 119311374549144) (lf 3260743)) (node (lf 3394345040695296950284) (lf 12953428125) (lf 6913024035) (lf 983047)) (node (lf 3615787041520735256611) (lf 5704884293) (lf 62129856897071) (lf 117659287601196)))) (node (node (node (node (lf 1089541) (lf 105565599039546) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 57729796874309) (lf 62129856946257)) (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 486415151055323172) (lf 101553901283135817486237712) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 3691405347) (lf 1826911) (lf 3318163)) (node (lf 14966579355) (lf 69823216672799) (lf 1908841) (lf 10201530392))) (node (node (node (lf 13221666949) (lf 12885549120) (lf 13221666949) (lf 13221666949)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 974931)) (node (node (lf 10805715085) (lf 131956831289446) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 46734814781461) (lf 3178773)) (node (lf 17593863946260) (lf 531454995955236886) (lf 140202833862815) (lf 10201653272)) (node (lf 53328528744465) (lf 140200551833759) (lf 66528037642281) (lf 131951865233436))) (node (node (node (lf 79790579942186610048679940) (lf 15033172035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 216195324652584968) (lf 1794255) (lf 7986798679)) (node (lf 5570256915) (lf 62126769446959) (lf 122060287959238) (lf 3178801)) (node (lf 10404368998033204142098) (lf 279255615845777434) (lf 53332488618016) (lf 1695751)) (node (lf 123705863905425) (lf 869299194036617376) (lf 7449960491) (lf 131952670539816))) (node (node (node (lf 95118293082253) (lf 131954818023496) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 663631) (lf 572024230804963390)) (node (lf 5704425477) (lf 132504104607919) (lf 8255152219) (lf 3195211)) (node (lf 10537312397) (lf 105565599924380) (lf 57181181870116) (lf 85772107743256)) (node (lf 93469629776035) (lf 112163609419970) (lf 110620845065368920025317422) (lf 11543707692))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087719478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020202019) (lf 98531217785703672605851654) (lf 140203907735783)) (node (node (lf 253969) (lf 14362001487) (lf 253969) (lf 253969)) (lf 10994736881380318601250) (lf 1695943) (lf 17114710206)) (node (lf 83572884127876) (lf 132503030833297) (lf 14967070875) (lf 3211601)) (node (lf 6375612447) (lf 69823350956091) (lf 4353927054535982596166) (lf 105563317338136))) (node (node (node (lf 2483134469) (lf 13893058618) (lf 2483134469) (lf 2483134469)) (lf 94569275629700) (lf 468418346611146760) (lf 508966138500743216)) (node (node (lf 1187857) (lf 983124) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 132506252353737) (lf 3211529)) (node (lf 118208171548823) (lf 409620) (lf 53332690001951) (lf 3211631)) (node (lf 35736342749213) (lf 106115691372719) (lf 66528037642343) (lf 102265050841116))) (node (node (node (lf 188423) (lf 126456722931776) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 630851) (lf 811091)) (node (node (lf 14027071633) (lf 17046683768) (lf 14027071633) (lf 14027071633)) (lf 12819226795) (lf 50583239688212) (lf 3195163)) (node (lf 119307280507029) (lf 104465954168982) (lf 8265145767599913156766) (lf 11543085063)) (node (lf 88521357631641) (lf 35738356162593) (lf 132506789159081) (lf 102265856147496))) (node (node (node (lf 110511187370117) (lf 16107724912) (lf 110511187370117) (lf 110511187370117)) (lf 97318121824421) (lf 1053962173398220994) (lf 8523833403)) (node (lf 46730922074131) (lf 62126769446957) (lf 122060220711062) (lf 3244351)) (node (lf 120407194820755) (lf 12819325099) (lf 123709958062240) (lf 14362402902)) (node (lf 2617548835) (lf 1614019) (lf 7584194637) (lf 105564659515436)))) (node (node (node (node (lf 1597573) (lf 12214501430) (lf 1597573) (lf 1597573)) (lf 3020234789) (lf 8486430125394151096454) (lf 140203773485231)) (node (node (lf 647199) (lf 15435874383) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 53331750395977) (lf 3162371)) (node (lf 30238247673875) (lf 132504104607889) (lf 51133398294557) (lf 3178845)) (node (lf 6375858207) (lf 69823350956079) (lf 4353927053985891008550) (lf 10201194520))) (node (node (node (lf 9463472261) (lf 126456320278586) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 128107668906183) (lf 132507124957360)) (node (node (lf 2214731785) (lf 131955757547606) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 8855446076609906966672) (lf 3244301)) (node (lf 118209782210711) (lf 1499191) (lf 105784551419033653416149022) (lf 3342703)) (node (lf 53330676293663) (lf 140200686117023) (lf 8121098345) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 876611) (lf 8523817079)) (node (lf 1543675923) (lf 16040583343) (lf 531476438915366982) (lf 3277089)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 53332690051153) (lf 12482723847)) (node (lf 123708011454623) (lf 35738289045536) (lf 131957033337000) (lf 109962437656616))) (node (node (node (lf 110512261243017) (lf 17047249022) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824393) (lf 7315497029) (lf 2089087)) (node (lf 1946361877) (lf 62126769446929) (lf 123709622395033) (lf 3178821)) (node (lf 1286173) (lf 12550774941) (lf 876643) (lf 15436144742)) (node (lf 2886000675) (lf 5704851525) (lf 1957999) (lf 11543371820)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 3020201989) (lf 40136939708425) (lf 9372026984762365821102)) (node (node (lf 1302673) (lf 983119) (lf 1302673) (lf 1302673)) (lf 26941055131685) (lf 53331750363153) (lf 3227907)) (node (lf 47832446984211) (lf 417827) (lf 51132995575837) (lf 3342685)) (node (lf 14966595743) (lf 69823216705583) (lf 1071984270166769830) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 12885450816) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 128107668971721) (lf 132506722107568)) (node (node (lf 5436088337) (lf 131956428636256) (lf 5436088337) (lf 5436088337)) (lf 4228243499) (lf 6107619411) (lf 3260687)) (node (lf 1253401) (lf 279253416822489110) (lf 140202833862875) (lf 3219847)) (node (lf 53328528777233) (lf 140200551866543) (lf 8121032745) (lf 117658213859356))) (node (node (node (lf 40133852209157) (lf 1597524) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 1679555) (lf 8523800679)) (node (lf 1812127763) (lf 35737416622125) (lf 122610110881991) (lf 3309863)) (node (lf 7969822190145161576584) (lf 105565532897432) (lf 436900847076114464) (lf 1105987)) (node (lf 123705863938193) (lf 12953575585) (lf 7315742763) (lf 117659019165736))) (node (node (node (lf 42334217805837) (lf 117661166649416) (lf 42334217805837) (lf 42334217805837)) (lf 6789194545579406164104) (lf 14027432133) (lf 69826438225983)) (node (lf 1946329093) (lf 132503030849709) (lf 123159866572952) (lf 3293511)) (node (lf 414348759850450956) (lf 1581229) (lf 7315431461) (lf 1106040)) (node (lf 11208532131) (lf 5704818693) (lf 69826572574767) (lf 123156845821996)))) (node (node (node (node (lf 872488965) (lf 12482797626) (lf 872488965) (lf 872488965)) (lf 95119098552453) (lf 44535120437257) (lf 508967238281003088)) (node (node (lf 1433759) (lf 14362001492) (lf 1433759) (lf 1433759)) (lf 486415151055323148) (lf 123709085556937) (lf 3293443)) (node (lf 84023517546408279781031942) (lf 3691405331) (lf 53332690034775) (lf 3342687)) (node (lf 12819095703) (lf 96111964126363120197550110) (lf 7584161895) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 13893107776) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 8560262138234951729288) (lf 974899)) (node (node (lf 11879456909) (lf 15436021862) (lf 11879456909) (lf 11879456909)) (lf 7449600047) (lf 51132995510293) (lf 3211543)) (node (lf 13745371906056) (lf 531458844581478422) (lf 140202699612375) (lf 10469212167)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 66527500509225) (lf 10469965852))) (node (node (node (lf 79791760533807327459983364) (lf 15033983072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277372964) (lf 1925327) (lf 7986798647)) (node (lf 10403111059) (lf 35737416605737) (lf 999917878962077846) (lf 3244337)) (node (lf 10404369013426501148690) (lf 549473243359494186) (lf 123710025179345) (lf 1105999)) (node (lf 123708011454617) (lf 565315) (lf 16040943787) (lf 11275272232))) (node (node (node (lf 112711552868493) (lf 13422755912) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 647239) (lf 572024230268092478)) (node (lf 83418980732527781374738436) (lf 106114751766697) (lf 6376087635) (lf 3244363)) (node (lf 720662262378037388) (lf 1564735) (lf 59380607778852) (lf 92369177608216)) (node (lf 1351717) (lf 112163408068740) (lf 110621361578709332567638062) (lf 139649520484396))))) (node (node (node (node (node (lf 1106053) (lf 109963377180726) (lf 1106053) (lf 1106053)) (lf 303139) (lf 98531217821735768159698950) (lf 132507192058031)) (node (node (lf 385041) (lf 14362992726) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 1827023) (lf 17114579134)) (node (lf 85771907383428) (lf 106114751733905) (lf 14899962010) (lf 3244369)) (node (lf 4228112411) (lf 35738356211759) (lf 4353927054535982596134) (lf 10201096216))) (node (node (node (lf 2483200005) (lf 12482936890) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 128106595147973) (lf 132507192074449)) (node (node (lf 2214731789) (lf 17046683732) (lf 2214731789) (lf 2214731789)) (lf 792728653582860428) (lf 123709085524113) (lf 3326217)) (node (lf 118209782161559) (lf 3355738132) (lf 69825498701855) (lf 3244399)) (node (lf 53328528793629) (lf 106115691372703) (lf 66527500755017) (lf 105563585773596))) (node (node (node (lf 319495) (lf 131954281152576) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 876621) (lf 811059)) (node (lf 14027202705) (lf 16040452267) (lf 1761367) (lf 3244315)) (node (lf 88520954929289) (lf 101167352037526) (lf 9371954918371161129118) (lf 11543830572)) (node (lf 123705863954589) (lf 4362584112) (lf 131957033582792) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 983107) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 5436448837) (lf 8255266875)) (node (lf 1946329107) (lf 35737416572945) (lf 123709622509769) (lf 3277119)) (node (lf 981871590655615122) (lf 104466155389082) (lf 123709957996704) (lf 15033171975)) (node (lf 2885984291) (lf 1630403) (lf 7584194605) (lf 11543273516)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 8486466157489704943750) (lf 140203773452463)) (node (node (lf 647215) (lf 15436734566) (lf 647215) (lf 647215)) (lf 1053944578930204834) (lf 62128917192781) (lf 3187075)) (node (lf 30238650343447) (lf 7084346957107568115856) (lf 53332555767885) (lf 3195229)) (node (lf 10805829787) (lf 69823350956063) (lf 131407143297191) (lf 13892780056))) (node (node (node (lf 10000343173) (lf 131953878499386) (lf 10000343173) (lf 10000343173)) (lf 56628003282983) (lf 128106595147913) (lf 1085498367650955440)) (node (node (lf 3288473609) (lf 14362280022) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 5839167571) (lf 3162383)) (node (lf 6715326495144419672198) (lf 34638307680279) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 35736342732825) (lf 105015911309487) (lf 7584161865) (lf 10469629980))) (node (node (node (lf 1368199) (lf 13423370312) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 876635) (lf 8121147495)) (node (lf 1812111379) (lf 8781505959783715651750) (lf 531476438915366934) (lf 3211559)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 53332690051105) (lf 12483354682)) (node (lf 88521223381137) (lf 4362469408) (lf 1925227) (lf 11274936360))) (node (node (node (lf 6198790635083801870468) (lf 13422420040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716168335497) (lf 7315628109) (lf 69827243663455)) (node (lf 46731190542357) (lf 91882494582086001678942224) (lf 123159866687688) (lf 3211591)) (node (lf 18143888236565) (lf 1532077) (lf 811043) (lf 16107044871)) (node (lf 3422871587) (lf 46734143692805) (lf 69826572574827) (lf 13892943916)))) (node (node (node (node (lf 1597603) (lf 12214796342) (lf 1597603) (lf 1597603)) (lf 368677) (lf 44535120453641) (lf 9372022478413690945710)) (node (node (lf 1433745) (lf 1695864) (lf 1433745) (lf 1433745)) (lf 26941055082509) (lf 62128917192721) (lf 3252619)) (node (lf 47832447049751) (lf 417811) (lf 12839366271999406604316) (lf 3211615)) (node (lf 10671579287) (lf 69823216705567) (lf 127558852591782) (lf 126454038577176))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 8560262142083443769540) (lf 1007735)) (node (node (lf 5436219409) (lf 15033368672) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 5839151123) (lf 3293455)) (node (lf 18143619768341) (lf 531458844581576742) (lf 140202833862871) (lf 3277179)) (node (lf 53330676293661) (lf 140200551866527) (lf 7047028777) (lf 123155772080156))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 1794253) (lf 8523800663)) (node (lf 3422740499) (lf 62125695688749) (lf 122610110881943) (lf 3195179)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 53332622934048) (lf 13422362631)) (node (lf 123708011454621) (lf 12953526449) (lf 7449960547) (lf 123156577386536))) (node (node (node (lf 9887797112474236461060) (lf 123158724870216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123428) (lf 114362968211596) (lf 572024230805094494)) (node (lf 46731190509573) (lf 106114751783081) (lf 6376104027) (lf 3342663)) (node (lf 10805813403) (lf 1581213) (lf 59380608024644) (lf 17046683655)) (node (lf 11476967587) (lf 97926090784102505085681668) (lf 69826438324327) (lf 126455380754476)))) (node (node (node (node (lf 1409359877) (lf 13087752250) (lf 1409359877) (lf 1409359877)) (lf 94569275629730) (lf 468418346611163204) (lf 508967238281003056)) (node (node (lf 1695903) (lf 15033172052) (lf 1695903) (lf 1695903)) (lf 486413501586505740) (lf 132505178579145) (lf 3326211)) (node (lf 100615582834835) (lf 3959840803) (lf 69825498701915) (lf 3178861)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 8121032807) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 12885590080) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707747) (lf 8560262142083443769480) (lf 1007715)) (node (node (lf 10805715081) (lf 139653412798566) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 50583239802948) (lf 3227927)) (node (lf 17593863946248) (lf 105015642742935) (lf 122610245099679) (lf 10470088732)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 132506789404873) (lf 139648446742556))) (node (node (node (lf 79791760605864921497911300) (lf 15435874371) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468396903785332744) (lf 1794243) (lf 7986667575)) (node (lf 84672462880915) (lf 26941055115281) (lf 122060287959190) (lf 3260721)) (node (lf 87421711769747) (lf 549473243359494170) (lf 123710025179297) (lf 688135)) (node (lf 123708011454609) (lf 581699) (lf 15973834922) (lf 139649252048936))) (node (node (node (lf 95118293049477) (lf 139651399532616) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 778319) (lf 572022031244836926)) (node (lf 86321931657363) (lf 97318390276241) (lf 8255168603) (lf 3260747)) (node (lf 2214846491) (lf 35738356244535) (lf 1892455) (lf 94568200896536)) (node (lf 24741763391523) (lf 1630279) (lf 132507192090855) (lf 102266795671606))))) (node (node (node (node (node (lf 1204357) (lf 12214460470) (lf 1204357) (lf 1204357)) (lf 3020234789) (lf 127008023060679) (lf 140203907735727)) (node (node (lf 647185) (lf 15033172047) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 1958095) (lf 140203706269886)) (node (lf 85772108734596) (lf 132504104607913) (lf 53332555817045) (lf 3342673)) (node (lf 4228112407) (lf 35738356211743) (lf 4353900032388126785574) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 117660227125306) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 119311039013063) (lf 132507192074417)) (node (node (lf 3288473613) (lf 123159664394326) (lf 3288473613) (lf 3288473613)) (lf 1433647) (lf 132505178546321) (lf 3178765)) (node (lf 100615985488019) (lf 3355738132) (lf 69825364451415) (lf 3285391)) (node (lf 35736342749209) (lf 140200686117047) (lf 66527500754985) (lf 10469531676))) (node (node (node (lf 581639) (lf 12885884992) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 745551) (lf 679987)) (node (lf 7674638256168252833928) (lf 12819226791) (lf 47834326425623) (lf 3178785)) (node (lf 119307817394327) (lf 855785096552431766) (lf 9371950412022486253726) (lf 12214255623)) (node (lf 106113677910169) (lf 4362584096) (lf 131957033582760) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 1597560) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402149) (lf 6241787981) (lf 8255135803)) (node (lf 46731190509587) (lf 62126769446953) (lf 123709622509721) (lf 3326271)) (node (lf 981886983952629915) (lf 12953542813) (lf 123709555343520) (lf 15033491552)) (node (lf 3422855203) (lf 1613893) (lf 7315497005) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 123157516910646) (lf 1335431) (lf 1335431)) (lf 335909) (lf 1646665) (lf 9372026984762366017742)) (node (node (lf 9961593105864873607174) (lf 16107044943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 53331750395921) (lf 3195139)) (node (lf 47832447000599) (lf 450611) (lf 53332555767837) (lf 3244381)) (node (lf 10805829783) (lf 34638576148527) (lf 130857454854342) (lf 10201235480))) (node (node (node (lf 11074084997) (lf 12483231802) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 128107668906181) (lf 132507124760752)) (node (node (lf 5435957257) (lf 139652339056726) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 6107603027) (lf 3211535)) (node (lf 7895918115861830975622) (lf 30239992635415) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 53328528777241) (lf 105015911309471) (lf 7584161833) (lf 13892812828))) (node (node (node (lf 1630343) (lf 1695811) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 8121147479)) (node (lf 3422724115) (lf 1450033) (lf 531472590289027094) (lf 3227943)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 53332689952801) (lf 12885426183)) (node (lf 106113677893785) (lf 12953575609) (lf 7449976939) (lf 13892911144))) (node (node (node (lf 24740957921293) (lf 13893173320) (lf 24740957921293) (lf 24740957921293)) (lf 128105521160359) (lf 7315496973) (lf 69827243663423)) (node (lf 1677893637) (lf 91882494649641645491191824) (lf 123159866687640) (lf 3227975)) (node (lf 144131132739452940) (lf 1532061) (lf 7181492323) (lf 16107233392)) (node (lf 3422904355) (lf 4899512325) (lf 69826572574823) (lf 11543412780)))) (node (node (node (node (lf 873787397950718084) (lf 139650191573046) (lf 873787397950718084) (lf 873787397950718084)) (lf 303109) (lf 57729259986953) (lf 1974385)) (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 216197523944275980) (lf 101553310987325458780586000) (lf 3260675)) (node (lf 84022336846697872777953286) (lf 3959873587) (lf 12839352759550854397980) (lf 3277151)) (node (lf 12819095707) (lf 69823216672815) (lf 130857387475110) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 7969930299079227113608) (lf 974947)) (node (node (lf 2951695242168969035784) (lf 139653010145376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228243495) (lf 102157552558725185994768402) (lf 3326223)) (node (lf 18143619751945) (lf 531458844581576726) (lf 123710025162911) (lf 10200743943)) (node (lf 35736342700049) (lf 140200551833775) (lf 66528037642313) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 14362894422) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 1925325) (lf 8523800631)) (node (lf 5570224147) (lf 35737416622121) (lf 122609976533143) (lf 3309867)) (node (lf 10404224882845128286226) (lf 1531963) (lf 53332622835744) (lf 13422878792)) (node (lf 106113677861009) (lf 12953460897) (lf 8255299691) (lf 126455112319016))) (node (node (node (lf 95117487743109) (lf 126457259802696) (lf 95117487743109) (lf 95117487743109)) (lf 8560081976655523119240) (lf 1695823) (lf 572024230805094462)) (node (lf 5704491029) (lf 132503030849705) (lf 6241869907) (lf 3162443)) (node (lf 10805813389) (lf 1417373) (lf 59380608024612) (lf 17046757502)) (node (lf 11476983971) (lf 112713432342661) (lf 69826438291503) (lf 131952938975276)))) (node (node (node (node (lf 2483101701) (lf 109963645616186) (lf 2483101701) (lf 2483101701)) (lf 92370051022980) (lf 468414498119122952) (lf 508967238280806448)) (node (node (lf 1695919) (lf 15435874388) (lf 1695919) (lf 1695919)) (lf 486415151055273996) (lf 132506252353741) (lf 3350935)) (node (lf 118207768879251) (lf 3959840787) (lf 53332690034719) (lf 3244397)) (node (lf 14966841503) (lf 106115691405495) (lf 7047274569) (lf 94568469331996))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 8560262142083443753096) (lf 1007699)) (node (node (lf 14026940553) (lf 16107110512) (lf 14026940553) (lf 14026940553)) (lf 16040468655) (lf 50583239802900) (lf 3277079)) (node (lf 17593863929864) (lf 855785096552431766) (lf 140202699612319) (lf 11274616839)) (node (lf 87045020344130017658339344) (lf 9371806279240076607646) (lf 132506789404841) (lf 94569274638376))) (node (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277372936) (lf 1925315) (lf 8523833451)) (node (lf 1220629) (lf 62125695672361) (lf 118761685827734) (lf 3309873)) (node (lf 120409073885339) (lf 549473243359428634) (lf 123709622460577) (lf 1106004)) (node (lf 7084274890716363292816) (lf 680003) (lf 7584194667) (lf 100067101294636))) (node (node (node (lf 774704907479523460) (lf 688207) (lf 774704907479523460) (lf 774704907479523460)) (lf 32438613270563) (lf 909391) (lf 140203773386943)) (node (lf 86321931657349) (lf 132503030833321) (lf 6376087579) (lf 3342667)) (node (lf 2214846487) (lf 35738356244527) (lf 61029808365639) (lf 100065759117336)) (node (lf 2751766563) (lf 56630687899719) (lf 140203907735787) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p2292555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x146434440c18182247a532c6450aed298e094834294c314cc3424a5f80d620da52ec57714b7191419242f386060bcc0504a3381d2238237cc0671465113e22785f90df21ccc39146dd8dba1c9c3654a59809601341a44a57823a041252ac4e709b9294e006804b000a0124082814a94a3049426d4a4f8096013419f4a179046285a526c06b02a9292e2ff86829493083c3bd4a4781e2278a522c4b9097928fe51f808e948717ac2cb4a41811e06fc51fc6ad0e5e1b1a270c40709c128f6028814c8dcb1b9404746b38e4e1aca264c4c90b0d271e32589c6947708940fd827694730c3c4ca4a378c9e19444064a35905220c429088269467129c47643fb87c60fea518c5bd0c0618c2517c30f11c928b620384d8945712b425e44b98c8612e42bc494186860d040908940945300dc08249ab8c9626aa513c3a507460282512c30f11dd288e51185bb0b4a1f5a511c7cb0b4e21da48bc305122d28861db83b90141287e0928152943b037c1914a1b80ca031a50cc4ad099d285e3a680a0942b0424509c51909b928462ed828a941f090c3028590941b0c24034827a941712cc28d84ca8d171cbc345800294130aac19a4a0781e203dc0df4a0580d609ea501c6030b1d246e1a5891a940303dc45249ff81ee27864f083228dff1bfc22749fd841e16bc13049fb844a0d224fcc30f067124761a28343058e24724fbc37b069127d6075813e93e703c409f49f187d613024f7c06b087527b62b7857111a927ae31f84be93d3043408588e093cf083c49149c387d6270a4f2c4910845278e19289e18c8e12fa4efc51909c52776087865d066d276e1ff858691a7234c04746af8d5e023a4ecc3ff13af15a42c149d585b60f320b4c19902d1274e24c808f0e021cbc35649d1848a0d024e7c1b50799273625684be939712442ac49c982520d124e3c651102d1bee37d844e938b06b41e349c38ad215d24e0c12509bd26fe1f585ad0af526f6112825a937706ec09c499b81b6266a4dcc0f7136f143c4d849b58af2190c26049b387d6240a4d8c3eb098526be0928342935b0dec1a049ab8c9a22f24d4c125134f0d3c1a149a581e213024d1c3070c65268628c8564828b0514139499f8b8618ca4a6c4eb129926763268651117a25f440b46fd847a0d0234cc44f0d321bf2147c2c103ee0a3a4cdc19502d1266618888ee91e707244794997824a0d124cac65b045e0cd24c9c043008a0ce2111c0f10651087610e8009044526460eb830506a20f624c7c08f073a1b9635987270dc91ae60c980c1014103ee00180fb0d161cbc35c498d8bfe18a24c5c53109b1262609080a0930f06841e342f785ee02824c2c2450b29260e203858e9303180c122859085f30c2c17c80a092ff129c05046f7874e1a12346c68d0dee113a4bec125126525ee2f785210cf525e6188832092ef15a42bb49758e661a3a4b9c40d0b8210224b8c5cf0baa15d24b7c1990a0615124b6c4ad099925ae20f80af083925a6078867d8646191c260467b8cfa18d433d49678cc60d6a4b2c63b0c8219e24b1c65707220cda4b0c5f50ce9257e188832492bb101c271495b8df2113a4acc3b3076a02824abc5350d09255610c827292a70ebc1a149518a4219e24a7c37b0685174e3038682853f09041d6833e85070a5c14f85d30505253624d8566929707444a4c4a309d6159a4a3c5c3128b09ec0f9827c92870e7c1a149418482028249fc3b1068524f627581d102a524ee17f86329273091413c493786da20a249ac6030d05249e27584e9124e2272378c6bf0e4e1bc2499c40709bd24c61d38342925f08f41a2492d8ad216742bc492b802e24a61f183e50875249e48188a6924b0c3c19a4923861e0c9248dc2411235248611e833e923f0af448ec1910141246e1d1833e92330bd4120827a922f0bd4050491584fa09ec0f98220922710f421d847307f524462038594921f1aec361c7330d850bee48782fb05fe2112487c7e3060e1fda486c50f09851b5639986d492170d4417d827290a7214c00b4909894610f2483c351108d24163af88810141240e25684c0903b20743a68016920313ac0ed815291ff0c1c31548fd89d222b247dc3070c611b4639386d091f30e4433c48f7811e113c35787330df123d628781b50aa904b60ca80db025923ce0ec80a091e30c1c0e383d88d6f023c02e86ad0e5e1a8234fc08f0d3e1ada477c207064123b603c80c691d7085419048e987ce1302473c30900ca09ea472c20f0641236618883228d2b12a42b245d18d0a21c42e8880507621a4e40f831106420c8c10a80f70d231fa41bb87aa8ba31a1443d86810c0621dc326837b10e21d5c437884d0816181c30b830f0ba221cc46c84e28ba30c3c2ce864d0ad20dec4258755095a0cdc19a86490226045411a82330d2217441908215042e15cc00184bd0d1611b4346871d0bd11a463ab886f10da212c3aa85770aea085c1f880030d1e1a4c34886950d5e1bec04780a301420ed440f86650cce113a471c20b0aed2386001808f0d1e1ccc35748df86220c3c40f83b11009237600186950d25236e187832291b3042419b48d787e22356001844f0d261cb437d48d38d5a1cbc36c48d183a6071405048cf8b7e091413d445f88be005a466c1150a460e1c465c4cd0c8e0cda464c5090a361552463c5ab0b3a22e2462c2e30789) (q (ReplayFast.packedGroup 6 0xc5c1c88994968312c426048e38ad6238a59fc17f031215520bec38102fa0f1a18fc31f0962192259ec2b9055e096a0bec17d06b92cee2b585749673190c2c34b378bfe1a0259ac6fb0ada2372599c73b0f4e23da598c2d707160f12597c5bd04921642596c3f3042226d2595c1b707992ca6167861c964f11e423e855096470f7c1ed84bc9327264c3a348e981be23a2589cb1316461f0a592c3a712ad2c8e3e88a7d0ef52c860db869a88df0a6414b846f00e92c7e03e803c963b09840f1825e95a72b0c56985e30e11038e2f185df0ae61bfc34e84b101c61302589cb131632209258dc0eb06452c661078978962f06ec1e347c991021f22589cb130f020c444cc83230efa03dc58ac3770ef12c4e10782229623193c4b64b0f87320e5c3574b0d830e04e2585c1b30ab12a563118a95092a1aba584c1b5078d2c1e1c18b0585ce0f12581cae3097e2bce57a8af29603096c00f825e95ff0e0c53a4ad795ae0c5c4004afd8a0e155257dc043008204f257cc47908fe188241ac46708ca130a18ec31d10692bde23c847d0aad1236246850d0aa12bd625f846909812bce34c87110a291c2e57186ad0d661c2c38b852b095a240c25f84690a292bc6014868f0d992bbe257864895db0f7c1ed84c095d7069c574c381078d2b9e16b837f07892b960d3818902712b8e25784f5097d2b86290811a8a0312bc283851d0a012b7e25684b115bb25d408d4adb8302060c33c4ad988fe11f433a4ad787be0f8432443958cc614941ca4a958c4618742468a9495ab198c1c985f30ced2b4e561857b07e21c2238cc7cf0e312b462f186fa959f0e0c33c4719801600540098718959b0dd43ce4acb958e228a564c5ef0ca619d2563c0f115092b161888a849587177c2b585769583042409c4abf895e141c25f4abd8c42153c33d4395872a19e23e4c00b0f912aee1c189c49573089455bc109069129fe41d8a7e94e3002c5384ab58086010409d4ab3840e0ca2558c38b071a1a6a557c5690b4215da380c4990d1a1c02556c66307062542555c10902752aa60dd81ad0f692a9e40480150016004c39a4aa581da2a8e28784be9543198c4a84a9f84161fc254ec66315252a6e07480f911a92a661f58578952f141c28686fe946707fc1068a32952b17b438449518caa2542549c6530bde19da548c69b0dde100a547c65b045e1684546c5690b0d2a2e2da8a8987d626d2539c00b14e52a1e0cb819f0a0925ce0058972950b083c1924a838a3a149447b4a81896212fa53fc0150026002c3994a7d81e2236253dc0f1064529e62f289be94ef023c39485f88daf123447b428180061b5c140490f82b2243c08c4a7585b60f12539c01500262072538c01500261cb23e4c0150f9127b628c868492e70054009875e83fb089c0fe825c92b70b8c311492984160982435c6570669219e304858e90c71f343e388e090bf2164443876511c1216e2548632850b0a1410c823d03f10d961d8836490af019c25380c690a70c4c18a88dc909b017c06348358ada1922401c20f0f391f9e18783368f93004c39e476f89d224a200bc76f002d1ea63b387c88f0f1ce43c3475f8ee61ea239ac7490e691cce3a887328e7b1d7c42947318ec61cc2397c76b0e5d1cb639e872c8e4f1ddc39347198e821c62386c7450e191ba63ab86e888c7120c4b943e5809e0f92206c4830819102624184088817120c205440588f61012201c47b0805100623d8400880b0f74202440387ba100a200c3dd0801005600a84628017002c23140138026118a00bc863002d1f2642d80168f0f1e1c00b47a990ce005a39ac803002d1cce41a80168e63215c00b472f90be005a396c7a9002d1c9e43580168e331f2400b470d8fce005a374c84d002d117622e801687cb0f9400b445388a6005a1f1c3e3002d1a76374869c8dcf1ba437346e18dd21b82360c6e90d811a9637486a4896f1c6425b408f8e32023a001c71900051bce38c86f28d2f1c9c34b46cf8e5a1b3a35ec72d0d791bbe39686ee8d631ccc35847098e66256a347c7330d1d1ad6399870c8d531ccc35446ad8e5e1ab2334c7350cd11ac63988668896f1c2425b408f8d6a023a356c6ad011d1a6e358808e80071a6c00146978d2e000a34ec69d000525061a7894093d3010c4f448cd8cba2332227c47f089d26761f089ec9253192c4ce49139252244a35bc0410d6d23c61a888f0941b170c50649778b3a25da4b9c3e512e5258e18b896292330d2c48c423b808a08ea11bc045046d045e02181168473011411c44b787be12da2fdc47f0bf5126623c84988bf311fc2fc452f88fa14ba295c47d0a5514b623e852c87eb0f6c1fa405d8082017202dc04100b501660208058880b011c2024403808e100a200c0470801125e23c84968237010c08d411980860462507c5bf141d28461d886888d73121435c406d809201b2255c481095504be025812e8263012c098424f809a093a308c4870c210936026824c84a301341284545890a15121fcc3e307f1183e243860e8c27121c3094547890a151a2a1c4850a8510361f2840c88130f942044615890e1852205c3e508150b161628a1092df12144b7412d809604b2537c4a5014129b62f78a6b8ad216124f7c40713dd1ace359808e92eb000c4ba86ba8dcb1b941cd468f8d1e000a534c05f04e5299e2f58584923f) (ReplayFast.packedGroup 6 0x237262cc52109962eb4201805b18af1a9437a4c55869a0d0a629c53509ce158a51fca3f038131464b28994925316d44944b5d96ba0d22143c2870bfa1772627c0f7064531362d58620989708543fd4c4986a201940a54b0395da2c0a56fc3df15bd311e026804f0b25311624184870b252a562908a948e1711f43854b0388fa2c0a5edc5bf17b5309e32a8c2696f311f45bc4b8388fe2e0a36bc4790dad2e4e23e8b92919719744654ba3808a2e8a30ac65d0c292eae32d8baa9887195433a4a8388fa2a0a5b4c65916d1300e0068c0287eb0f6c1fa4adf80862b7a599c7ad1665218e39f8862923b307448e497d89d225f24ecc59b13b131061888b1a94d30bf453449c38b3e270a280c6610a01260e2de898294e7208c5394973912a25ca231c04f08c51036027840c8817013c2054c3f878a0f341bf81bd0d3530f62b4859f1531007600e80fa98770fbc10b8578987315a42cf857696d32da42674c37873e0d02534c21b14d110ae271842b09b9244612285c1122130d61bd8aa081c708140714409809e1022619c241075a0d02618c59f151930be09484e2985b124c0de85589857124c2ab49db8b3e15a44ed4c298926108a613c52112a218fc2654c25868a066c1a04c23833e138a610c1091431307e1d88682980f179410a8c06983b012c026834481b7036c1b24c1b84820edc1a04c1985fa017c10d827c96732ce42674c17894e10e2097c20111b9036e06d812e982b194c1c585f70ced304e2878554982317ac2c94c0f907e0b8c3f84c0d8a4230342f7822516e930362f7865518091b8637086fe9817195c58786af1813149433c4c078ad2166c2bb4a6d8ca629b2601ca2718060282602c5690b361612601c12706853006035827c97ff01a413e42a9837a0f0c1ad81e505522382097c195025d2ff62fe859697f7053c0168152806300c41fd4a5b8b6a296a5fcc0f701d61e3a538c7af14e12fde32583890cf107e616182c703f12fd6241848509c52fce10387c097e3121c242868097df03dc4e64bed8982190c2ba40e38ae6038c25784c097d70c3c4754be98a1214742aa4be7848a0d125f1c22504e52f6608e834497ab12442a84b358ad62cd25e8c5ef0b092f061a8830505ea289c050834782420d1a3a6c74d10320dcc3f0821517812f0e284851d0aa11bae5d7893505f20ea44bf43f58d161bac1fa4a578bca1f824c4c60d07521a0a3a6c82f104a295c4158be51052167407b8bd1081e2f0c3a5881b10420ca419181fb041e081410b830f062a214c3e18bd90ffa1a3c351874d0f0206b409f83cd015a01723a6c37b10461d343a5882100d613ac1a78be3156220c44a0809503b2262252bc82501ee295c3e18b81841e0ca252bc82501ee295c3c081ad06460c3c1e387fd06f60914560834894af2f4403585c1104a03dc0b58be5105213ac191830f17aa1ff41a78245068a2e0452b4be58a1e27fa49cc34f12712f665ec83c497c706c41e682cf05d609f42e1882c97c302b44c74bdf869e04840a94bdd869e233a0c7c155031e05425edc34f048a09ec0aa8151031e0bda5eac8230e9a0c3c5ea87fd069e091413d80c102a92f065e0832897b319341e381a303622f5c34d88dd10a62ef25ebc2af055616125e8cbd1103d2f5618787fd17a709141a7834097a320945e7c0f7179b0fac33e4bcb905e193c32888270ffa2f261228bc7869e265a5e2c64511c92f0e3228323178303dc4124bbf840a085c429868f177b03941914bbb864219142bc4bb9840a23725dbc0f7136528c63018bb0930717f44c1497f94622ebc4bf4bb58b5620ba5d9c0ad015e188a5d8c5350d012ebe3018681033e1a0a5d6c0af0156155a5d5c995045e19142c24ba9861e0c825d3c1e306412e9610283208a5b1c542964ba38456089c4704ba18a6a13625cfc3ff14312e7623288f697370c3c1e2833504aa0c825ccc3c5079a2d841c281bd11ed2e5e1728b95837a0f325c9c5230a3623da5c8c10906892d2e28c8b4a971f03ac1944b8d86520c84077885297171abc34d868f10a603841914b8994ca0c8252dc3eb14b5135634284d5068516be17385af041e096a5c3c38b071a23da5c2c5f10c412e0e2f985ed11ed2e06016803704f12dfe4298ab096fb032c08b4b7b8b36194c2f789d694db166c53649d98caa17bc4ec4b798a42148c4c74b778922155a54ac3cb0cf625440d581bd0be617b433088f7152a1b5c236855096eb0d041bd867a8d4f1ab4353807496db197c5b64b73895a132a5b8c96506692b461c582d90795177e2ef8ad096df035408b4b6d8cc223da5a9c57900a22d4a5b5c85306492da632185828daf125436b4615821e277432384cc857f18cc31482bf0c292abe1078aae9537141c2868a9a96cf0c3c53d4b658bca1872083c63f169104060808007020d296e0788a5a96c706bc09c4b4b96961a025b0c38716bf06ac1e34b5d858e0b243414b5b893a11d2145c2c105152d6610b832496ab195c5aa428b83ee0a2a17bc30905ed2d5e07681ad02712d561878389066d2d4e1f3843694b7083c52d8b4e96a31bbc37d4b4f841e15e2537c4a3087d26262b185670a7229ba125c34d144e0d041a1824b1311238e2f088e2969b0c6418d868e94970ec4525460b8c161a0a5a5c5eb0b052d2632a85210ce92d1e2ba864309792d162ea86489687))) (q (ReplayFast.packedGroup 6 0x79c56685af18d309141d38ca283cf18ec0f38a7b1139079e404864d03ce25fe3ac889e83cf18ec53d897f03ce0dec58b883c92ff202432886898eb2202a0f3c63b14f62b3449a883d0d12209445081bb0eba214443f86350c760c8c1e680ef05d60b640be81e706411a260dd8809159a24d4450875d10fe16bc328864f0d120d5c634897f079a0bac16c83c716ee062c4c74c699222226a623cc470c9a193c4544c47915a196445d48d18b7e180c6238a37048a24d42c98baf076e102417b88d0988b16ac2d8887898070ec41a44ba184820282585c2e307992b363448639114a2b3423b887c959b1a2446189ab0b5e193c4578911138d16be34485af14b61f6c3ee864f0ca21f4c3e083a712ae296c2d786390fa22b346344acb8016004c00a873094b718ec472478d874e24d2304c013002a002c39745af8b5e1d643e845af95961e3458585af107a193c41f85350c9a210c34086091742296c41b4ba1880e13944c58a7f09361582516c4e514592b06272840717411ebe30185bd0c511e363d7889d01e21e343ea47af958220f43d787c495832b2c3288b0b02660d540dd85af0fa21f040788ac111b21f0a2d7cacb0ca22c2c09983550c76300c53d8b190b5d300e32687af113d2b061d88ac1068516be4058825076224d41a088a1044a16ba5fac2e707992b2e31d8acb0fb52f6e00a86e8978312743144a038b7a280a585c6890fba1a243d788a4944f012c02784de8a83223434286830a82288630380a092ff1d644384959844a0dec19f49418c06164248ec215041e1efa19dc71b0a5d027604e833a922f027448b48f3813a2f02470c09d1805234604e897e913302745ed46eb813a1baa125c09d04950bde04e82f6801702740054013813a004a00ac09d0029225604e8a2681830274060488d813a2882444c09d12b1221604e894085e702741794881813a247217cc09d05f121be04e88f281430274050484f813a234241dc7ff0cb6210a411c96f09b9202631d8a7b11451a2632586890fb6195c40a865311761954456891110f618e423b88a28fdb0fdc21a47cf817e031413d47af81e21e3631d8a848eb318ec53d4689841e1a22233c55508ce155a344c63b064a192c07888a2890f0e0c1e3447787d6269204ec895190e0272180c37d0789079e1028b8a813b027441d83011102079c46287ed06da0ddc41187af062f03dc46c41e786f60c5c180884f0eb211dc1c1838b071a208c1b6836f0fda1ebc17180f7079a0c8c19481b103ce0c5410988e0890b29ec111864703ce13040148b8b05d62caa241c2eb0795120610a832888a306f41dfc2eb07990c5e3448898813b027463f409f892a2c2a04ec31706f611441808483013e0274243866b0902208c1df8a9d111a09142cb4481862e1204442837b073e20243f3810917e91206180831706f61144444878d10120e7c4118a9d111a31142e0886f090a120463c87af176e22023c6c31711120dec3e7878d021e1f9a444c301062e0dec241848711122a844bd8823111a0e7c4048c89124932961128c6b82120cfa18bc31718d5301634e86f4862f3014404831706e60c8410a87ec98d70da44114c0586021a2444c8451069631ac44685ef194a08946024ca588a2328e1a5834098d7274422847cf89021214635445188a21f3a622c4510f9e09146224ca187fe132a636c1e311c131ae0ed856488a3114441d8c6b10460dcc4cc87ec98d711441b4883a88b714844b6445199420dec344845111311166635832888a3116c22c8451070629cc18082e7109e1d6423b836f06da29c43f68207079a0ca447781b118d932865828300993f03a41914689890a121c3444c9d8c7e2b22649c52111e9323e0fb824c9123042426843018602224424084870c512fc6116825e86030c045f88481090e2244647862e97e30c0444a8bf11925326e07889ba993314844a889650c7a0c9425d8578992b191c1904bf188b611642288c8711122fc444c8c9506da29ca64bc0b511ed3256427875908ee0c441ca897911b20e0c331835d004a0f141e380cd0551324e44a8301190e1fb44448599109e1d6423b845908b61214228848717d6202410a8321065225e4320864514ca29cc2bc85e70bc22844013889910a61bec28e867919232ac45cac2e11729323e2408485059e0f340d0856498fb06f434f4c77845e0cca180c8910902121c41d83010f9e0c1c317430198ee202441d889109061204243862f060208941178c7c991b131c2c3430186021fb416785990416096a645c5f50e1131de41d8c770f1a22040788c8b15661fb2645c83b1122120424383010c5d31de2cc88910902121c31783010fda0b3c1a6845908b61144103899904b631dc5394c89844a165a643c64b18fd3216107825c90d70c3c1c4886a99071c2416982e10d5d320610a857698ff2fc444c4c7d8b2e223263dc21512ed31e60ea856498ef089461b433b984a30cc0504333867618ec1994c758c8a18dc19a4a15942a19e2639cb2301d21a3a638c0f10f312af655e83ca92eb03e4074897516f9277618789dc959b1f542878acc98df0f341e3832906420b94636cab118d703cc42940e381e22d64071832498d303c425f4c678426214a632c5b117db0fac5f64c6386220854192427f84fe2372630c679057619d262fc08f0e5131761068c5b83fe) (q (ReplayFast.packedGroup 6 0x16bc1e683c7090e0b941c688271522334a2d7cccf035606f45488cd311062154413869b12f216bc46c4cd38a422dca548c47b152133461ee8c2710a9333e021804714321d825a8c52112a2309c51585510cbe1984201846516a1332e2aa84670a0e1c2432f8b4912a217541c68b6f0c91116622c832099931ecc55687a2994f2f943de879d0f4e1cec3d68b7f0f452dd65ba8ca7137d316e28789b71362039c07a8c5a994f329c65ec7bd17ca2292653cca710fe21443ae87d10f6232ee0da8c6f841e31ba653cbe50f561e743d3873b0f5a2a6a649cbcb0fa12dd6149837706de1f445e58b7499031fc455687e0979721fc428875d104a0c443318383090e25e446c835d078a083465c4b7f8622198c1c184870b6f25e446c83c5041a16da149c37706de0a4c3ee8b758ff62664418429396ea1f0c3df83110cc60e0c4bc835b05260f125bacb7516622dfc3318383090e25e453a839511b22b6433c81bd03fe1d0c2a68bca96ff206c3a588210fc20b6c4ea88ef078a06f45bf4c57953621f25f3c1bd0a9a08340ff8bcb98e61aba5bac20d01f20ca254dc5b3148b0fac1078a449533236440e4a8b8b6623943228311103e083c54c4a458af226c4545856b0ada2a6a4d8c3eb148a26c2566c1ab0aa926fe4df863a94b709142df859494ab0d3c122899709d926fe1a78245132e22d445688c30a420d3c1228ca716e926ae3e987d119261e72154c487078a23644bc80e901f20aa24c4c14709a925be07e80ff0e61234607e80ff0e79208e3dd87d791ea228a3b7caad105d18ee3ed8637914618343dd80f711b220bc1b68ab30ff118361bb836f0ff2266441745b781d20aa226ac1cd110104a609480dd12de30ba228c12910460372017c02f007610e20f3c1e7197619343288451188e26ac3ca881109aa219c45844d599761144623864d0ca220440f38795024a26ac26a83a718a9135665d8451188e1934328881103ce1e54092888b10ba1da44d588430b6e0d3c49f882b113e1834665837b09a918362288cbb0c9a311c0f387950ca220442db863b143a0d3c092815100d630422dbccbb0c9a114431d88e50fad114665d86510b6e1dbc51b81e70efe114429a87490c1916de46882450b6e2f1c0f384510b6e1dbc31d895707621e044bc8323042a2fe458a877c8b6f23443b78cbb0c9e18dc2db88aa92730e9c4c88c688c6f09143018c788b6f32ec32788d103ce1e4431b876f07622f2c49c88730b6e18ec44d83eb06462f9c07b82150f660ddc3f848d188a2296c3b78cbb0c9e079c3bd87d310cf049452a478d883e25ac02c463783ce32ec32789bf0f21114665d86510f1a1dbc51b81e70efe296c3e08867100a234440985b70c6e11443ff83730fbe179464044518f1a32ec328876f146e296c3e088d11026079c3bf8867100a114440748d18e92180c2df8baf05ee18aa228ccbb0b6218dc61d81e70ca2193c326849110160fac2288c5690cf13a4203806b0b8227bc433843d08e62a9c29d84d88f1b1dbc52d8cbb0c9e1e3446883a7069a26245278c5307b223cc65e87d291a31e344688125159a3322666c2150fe533263b78cc907620dec52d87c50f9a1f1c39f87d50f86332c3e84cc98f1a23440928a5b0ede32ec327864d03ce18dc66389350f8a1f643ea85ab12fa1f2c2488c3b08a2315c1f587d091a31e3452d876f1976193c31b86350c7620fc3b0888310aa229c3e988d1115626fc1bd83b1104e16ac49c8cc910e524e603585c1127227960fd8978937f32ec3278a5b17a61f4a3c6c76f14b632ec32781e70f221dec4f287830f1a1e5c1b989110efa1e242f28215137e1e3a4f2c1e70f261cdc3c2878b0ede27941bd83b10f021e3c665c6350c760c8c07c80e9078a0f1c154832099930c8c1ae83c5078e0c8461d8cb9819a0aa24f2ccbb03ce296c3bd87930c9e1e4439b87850ede18ec49a87970f1e16ac19180f901d2114419082050d161a8402c89110f120fac4f24c57883a108c2028c5700b1271e005801519711dbe65d864f0c96079c4e3879b115e04946648cbb0c96079c3cd864f115e16cc1078be7114a0fac3b74cc9959a1f72663c34f048a0cfa3b7c76f10f923ce12288f2998b0c2c3194cc3848a23cc13d4cbd824a3152629c1d7038e02824a1c12512851836340860d10de314a65dc8a3197a1fe465d8cc186ee1eea65fc37b078d32f631d88ea997718ec6274cb980261e1a65bc755109621b45dc869a996b0e1416c83c4996707340504aa381ee2a8a658c1cd195f052c656c0ff01fa1d7a655c2f7119d32a61a7834498d30d3c634495594d20bf44aa875e994f17ac63c430386061be60e686f894ab14d452a4ca38c5203143154c89859e0f12643c2490b2931a660e888d1109304620589c097cf18dc2bc42a983560aa2592c06701412b361a78be6901301845fd8151018200dc1394759844a0ff4608468981fa1cca2d7c0e918b9079e0f38759101219343288acd0b5e311c59288108b5f16bc0f38759101219445668c690a6a1bdc3444c6998d228da3acc63b0eb220243268a7b113d31e62cb84630b2125fe2df86030b251d660f38acd101231e41bd897f0a6a1a0430187590c7620f4450832301d61ec44628c7f86ee1fba4bfc64f0c7625fa63cc64f03ce18ec4ab897f94f6226a0f3c8090c9a25fc40486510d12) (ReplayFast.packedGroup 6 0xd3c1298133183a0d0c1a2837b047a0b1c1818ced1a121484370814b01be23d466483af014225ec48187b907ce170c60b46e186860dec29084ad0656068444085550146143c29087a70e761eb4266897b0cf219ec1e5846718de197c33085f70dc20bb2181c343068a0b1c1bd8c1d09d226240a580df01fa03fc398872f153212b41d780a112f612fc2ce8c99042a005c181870c99c708ec1498d05069e338c06f84ed024a0d0c1bd840b1a1627c44efc63f13bd343631e866d0b09338e149834f09da04941a18345047a0dec11d840b025234146718061130f261c0a54d0b97ca1eaa684cbe50f6d3416276812508160d3c6828d0781be03f407f8c1d06860d1411e845d1532138c1d785449a0b13b42058c2299ff20ac567c663159d308e092834f183a0d0c1a28989058e052c0328c2301410a4e1498cff1169340e245855099ff0a4c3ed829319fe228c680cbe50f7533fe149860c93bf277c33c4cfd98c215542a88adb19df02cc52046bd8d7a3352674cbad04c132061ee83df10aa148426542938526210464087a519d233ae542883e99d31e9442084e9107a26e441b4c8185261f1411d88430b4e04cc640883f107a06fe42088490a4205ac3e2884306562c440df8b6b197b0ddc3f14b6b9082141c28685a70e9e20cc41c820711c624b437d83f309762daa0dfc9cd0aaa154459f8b7d01661af436481be990321043e2874f106620e4274883d148a20da149c29319fd26ae44388590eca1f5467e8d008527320465e8c81052604944d5832b04760a4c0928c8119d604cc6774c8184760cac6408775112e33a43ee4ce586d62c644184c81852604940848c810fa6148458887d099030a4c092837704760cac099836f19ca3202149c29319ff22dc44388590eca1f5467f8d018f6a33765ba8bbd1662337267fc8b719fb1f543b28887026605ac0be86f295cf0b6c53a820713aa2cc41c68261015702ac51f417d8cc60c442438ae702fa28fc1c180b107890a4e1498cbd05260cac3ba88970fba08ec674c8bd19d233ee1bb87fa99d3169c16d899914ea081c4ea825b035606f4116898e85270a4c67489ab19d20a4c11d813319e133e63db8cf787fe1eaa65dc7611106215465d87b299eb2ef466d4cf38086011c2684cf1865633bc675c36d194d339e23d83dd095a14844bd89510cf6197c33085f719ce33aa677ccef0f621fbc0da89d499df33b42908ccf19a62c4423d8be50f6e31bc3cf4ced8f662f9444d4ceb88f60f2c233870105ae0ffc2274ce985260dbc67487c3155a1f4a674c23b065604cc67283771901339e0d581bd19212f9e3b08883113622a4413866312f20e5424388d90cf230545f34ce595fe20ac4108a35104e1d2c4128c6f162132465b686b315ea1afc5be4c6f96be335435f86bd19222d7c33d83c70bee06f435947018796119c2ab82e50e012c960248b24952b0b9c2dc8a94964f2c9c1c68521139a2c442aa8b7d037a1af45584bcb8fa22f943ce429397961f445f282930f392f2e11d84e90816288c5e584e319c214640da855515ee143c3ae885118dd329e6728b090706329c4124ce5994e1ec2671c72d17ca1cf2670c7a70e761eb43d88a450f552f2e1b78bca99bf25e440e4bcb85262f2a615c2cb18f12f262908b10950b20f44e9c50f17dd26fe41f8521135b09144d6863f1722133211dc9d3108221244df823b179220fc290834f048a0d1452ac109162220f24e9c23b0e2629524d6c245135a2542389c34f048a01ac2e0827b059e26b41e246e7836630aa2eac647096a0c8c190820d03fe03ea2d7c50f01ee0c7e10789e2847708ec18f883c87371c4c3958517089a17e218fc9bf0476210442487c5106620e42be832b02662a142d7840f09d220fc2908cd31622100c37686f513a61b04373865f1692254463085d5030e0e6c18f81168b5f08ec3e285af137d2a164df8841109215f419581330b5e103c274883f0a42334c588840302fe1bd43608b7d022e035454245af908220dc2dd88330e9e20e4522423b937e16bc11d889c99bb33641e683c719b70b945584cd9834606c434d4bbd98ba11625bac31517792c761e280b1147d08ee45b87d504761ed4582c0f7170108ee3ea8b310eca221c2be832b026608ec27688a7081e2c141e683c705ca0e345588a910d7a335450c4b0582d62cc43b28859110e15f40998b05147e0b941e283830de70dbc414423b82d61f543b28859110e0cac09984c509d221d411d89d5090e10163f9836b105108ee2dd8b31160a28fc172805701662c7412f84210476101437986d2960b2cc41c6818315b62c1433d89650cbe0c8c19085f901d2317439249d38aaa119c28387088b5f2dd4274840f137e15f419581330b5e32f45af89ab16621bc444d887f0eba1ec429081b5079a2fd4233855705ca274a378cb5f17ca1bc43d94a338b9e15da2d7cb750b5e1dd443488970fba229466c83cd078e0b9416b82db0ff60dac418897911b20e045194cd9914a225c4348775081e0cac09981ab037a335c3fd836b106225e45738a3311b1335e4cc82db040e23bc1e2832906260c544c780f90d160adc350805b04b116be2d7836f192516be4df8b5f09d2103c2be832b026616bc3e986f18a42334c58884030de233525afc38d16bd33565be811701aa0c8a2d7c4e9199e103c2be8b3106de)))) (q (q (ReplayFast.packedGroup 6 0x7e616d820704b1018e053857d182208ec031829308a2049426f8b2503f20f9211dc0a7024a08ec0a641f9848e07e41a4423b8342171c3ed823b0c5a0dac3fc462d834227522e3c1a1090e16241a4822506de1f0c2d38a8c8b13068465f4293814e15f46088451024a07ec1498063025227041f281f3087f0d24214c19f09b904a60318125014e137c592842907ca091c1a482bd05960eb409487db105e2c1c31688be825325e43e185a7025218b441642938afa30442288125029a06840e181cd09be013c0508293007610fc2448a130aad149e1fe89c0884b25e421285a10f8505de053857d182205dc21689c0884b25e412e87c282ef029c2be8c1108a204940a681a10386073426f804f014205dc149c3e5048e32fc1a4423b890e20ba0bbc4df084a0ff40d085990afa171c11d8177007908ee30b801903f60874148823b090e0dac417423b8ad225dc2c18587125a2bdc2fa804507b60fc42f4871f0e3a214c346866115dd04a62f785830b1218f411289f71525029e05381291149050e25a80cb099d04a60538849116e08ec1498129081a22f41a78be509da1ef4293814301fe03f44978726928f170c60388c0924f086413982f105fa028242fc8c1180e1fea293c84900d60c0c090811d069e149c39386fd06f6217c3fd88c5078a2304167894690bf08f41a78219050a09cc17883bc8a4f04840358777069e149c42f88c1180e1fec60c821b0142090413c485f824201ac1a782f704f609f419e802f094e2212293c5c3085e230460387fb04362c7a181c34f1312052c0d081c3058d04a627488a5081622dc092834f17ca1ef4683834f024a24bc3bb812913121c9c03088570137052c04d81a1058f32fc1814149848209ca053c149108222d43b28859110e08ec4588293058e0424092811d114e13b444e84ad1622149c2948a990f6a03dc5ba88d906460ca44938641062600a460a88dd10be1b1466c815b079a029c0b74a9990821d94443813302d62a6441486630706121c60a8b1c9533167437cc16b10821d94443834f065604cc37c87a9050a1fcc4ce837b0df926761e383c501620b4c51f46f982d61d9442c825300321be41c586730ce215a4324858506260c5434446f98eca221c1e383c5016228fc2b48bd6858f22d43b28859110e22c4129832b058e229c37c80df11b220a42768927113a12b425f8af512a61b843da8b750a160c8c19486410c8a0c4c0148c1512b3237434786fb0d9a17d411b859d0b091b8607f86e092a70d3c14f8767047a2484142837b075e1fcc05088c5141a22ca37cc8a70ece1d9442c8887069e13b4035889d029612b40d0848710520a7c36f87b501ee27fc1e383cd124e0c8c1948af50a160dec16780290c8a214c0fd833f04fa1bec11285990bea161236fc9890dbd1a2634786cd046d0b1e3b38765110e22c41a784e9125e227420588750b4a1a2406f88d910520a7c4d483af01420dec05189df097e130457a83ed058e1ed45ba850b078e0f14191899d03462f5c189885e858f0b1c370c0fd0f511a261a7892f02521ea4030814b03421b820a4c23b02921a2428c8521107e0494274840b09c51a260a486890212049441e883f1622211a344c1490df21e943448cea8e5f132c31f86430cf225642c346898d1220f237cc149107a052411d884305260d3c344883f09da01ac37c837b12420cfc120875110ae1ccc07e872e8df301ac3a8834f154225ec40c8845053e170c42b895305ee028437c89148d130a4c1a7894f0d11215e03080ff0e5f26240a586df83860282344c23b09d2102c149867913be198c40c868915461e92344c34f183a0a7c4d483af014224bc4c482c70d110aa62fa8b4882930aa4149834f04761cbc084804b024a04740908147029213b444d889f0a42133431f867915920dec45085c305ee09f44a2873d110a00d442b412f95321da442e888b10ee22a43db81b516ea0f342668b5f078e1b9c5bb864707162ac4047832306421b7c079812f05d92a666408a9919e61334268863f096611ec67c86790cea30540da838d0bea0f342ab8467192d2a6643987b3036a1b9c5af83c707162a62397c2a9052608ec39784e91136227c43f875d10a214845568825157a1ec40da8be9079a0f1c2ab846716be25861c580b516da258447b4abd869e0a7c4a989051312234411e8921141a0dec4bd88a0949f009418883830cc60d742438cb907891cbe15482930e5e293c2764a9988ce2bdc3b087b316da1a7c5f486750bea1bfa527c7b1036a1b8637083c68e5f08ec20582a905261cbc276498980ca07340a5472f869e24bc4688c228dc30dec4d4445b838632ca163c0ff18450aa667182c702120aa422d88fc85530a4c67182c700960474090823b09d20424370814705511b865e488a885533204667872f08fa148437088270cc60e0c18882a88dc3148423e806b081e0d3c61980a101461b8445585ef0b4626241bd8ab106821bbc11284010b1126262f78521069e2a4c55e8d0d059e303c1128273050a086c398472f869e1cbc0508b1118662b3c413472f814632046678b1111061b8445585ef1592123433d865f0cc22e1a370c06b0b860bdc42b894504fa00d439842c78526338c03582c711fa14843eb87bb069e0d144c4823d195d0b1e149823b058d0c0e5278ba1067d0b1e274840d00d6) (q (ReplayFast.packedGroup 6 0x18f4564412f869e0bdc184812111022f7a00ec01d014e04bc1de87670476121c4538841075a1ed43898875176e22721d6c2450ece0d3c1d6841f02421b8465586fd124e22cc1bd88c50fe5121e1228767069e01840328345023a04843d480a118561bf220fc767069e063c0aa81a1039a121c0508c3310510ef609783bd0f6a22c445a88410eca2164443801d04a60cac20f889c89ab3274266441f96ea03dc4ff83230652144c28586410c8a191c1898c15098200a44ac43bd814e00742c4812f114e22c445a8841113a12b41de8529083e01ac1d681210ece0d3c2ce84d501be1b84194823d124e333226ac84100d60d3c37881550df206842438828883f029c00e812f116a227425688750b4a0ffc2678109075a01441f5841e875b1d9c1a7815102a6037c37081cd0386236449080a1075a20a21dec34f0b5e25b443a810900d6054406f86e111b2254c414412f803a0d3c053812f108e1d441de823b137d0ef600e80a710860ef441f84d5150a1e9226ac34f0a4216bc41b806b14aa13522d7c5a507fe11aa26ac34f0de224bc0a880ff0e650ef61a780a7024a27042c4840b0f4a01ac0a981a109ba20f428c8c12825f04bc1de80a7003a0d3c60e823b19da148400e834f13590ef6053801d025e0c7e1a78c1d0476091463c8c2506820b2c1b783bc847709141a7812513822724663892f10120f92097c01d069e094c053831f09aa1eec09788a3024a08ea26ac589115a0dbc3b7431f803a0d3c12980a709aa16bc097c12f00d60c7a2d7c12513820d141fe82250d79135600e80a70b1216bc290840d069e2ab438e806b09aa04240908b11099a209431f8c33120a227c56482931141135626a81528e3b2ab4290871d06de33fa38ec34f0b3a11ac1ff836f103d16261a7806301fa1c72149c5c305250c7e676852110461484306859d08d633cc640847b063e1ec4588810902a616241a146bd848e18322d7c36f0d790ebe1f58215136904be6768521025e04241a183af0b5d1c761a7812500c6270449780ff07c91bc608e80fd02a11af6441876110aa18b4413468d8c7a15da2d7c7b119f2334a235c8910e5d0a4e253843c803b00744d58840830f061c266401d803a1f1441e829308d61e9407b843e88d720644cc8cbc88532eb412f4293803a1f141b785af0f490076149801d117611ac21487ba88d71a344be846a8d1b228c4dc887a88530a4c45187db0ee22194449836f08511836684889e8b8f2c24346429385261cfc3e387cd0c5a1f0c1b78bca8527171c30681331926333c640832b16be2cc45cb86bd0cc60e0c56c82928d7b333c4108a35104e1acc4b686bf19a91a363d187a70e761eb4316c8d9149e25e2306c5c71926171c0538125003a18344998a8a8c1b1da442e888b16fe20aa2e3c5c717ca175643f875d10a233722e3c01d026617541b784c506561ec42e3840f0de1175600e836f0f6e1ecc4be85c78f5616ec670401d803a210445a87d50eca216444381330b8e20a466e817c8b8f1f542d3876510b2221c0998cdd0f6a2b9c2dbc36b0fe50b7616e8ce88a4f037c46c446b915a14843eb445186de1ec205ec36f0f75018e0928151029e02f4440401d80c6007441e443f91b22062216c52109990076031801d11450fd623583f4803b00740318c92803b018c00e87d0863f06d429083cd16be0f1c2ab8467119225820dfc0b50aad007603181bf0b4e007406f8329040e1ec40da83c706da0c8c3f583cd0fca1d0c18a8cf4803b04cc0b5885106d600743f741bf80c604cc0df812506de042465d8c810a4233cc26884cd08f618fc25984b5169217d42ea8bbd036a119c37d401d85b6081c477826106520c4c18a8041003906fe05385a7037e018c1b687ee837f0b6c10389d504c2068451e406380c6037c0df87c5063e2b1440c431f908e1f1406f842d0f4a143c18f442d81be0dac3f1820716d6278a214cb7f105d06fe03181bf194e037c46c87c306ee2acc3f041bf837e2f94212c36f0f3906fe03180df17ca0dbc1b68ab30f3d018e0318847037e04240928bc9107d06fe03187c5085220643318999084a211c3e2857d014e04cc0df883f142605ac3a7883310722b2433a8cfd0bea1434283868d0e3a17a4557442980c60dbc212cbe50f490ebe0da8cbe85270c442db83c680c7018c29084ad05260aa608484cc8527018c29081330526208c29084c50afa23d4678879c85270a4c30687da84b3334c23d8521162233cc2628c81095a339c1c6838b164e09642868507075e2eb464882a911ed0ebe2d3820f04c10a4e0318cd308f614845888cf3065604cc637829306ee1efa149c1330656334c23d8521162233cc0538ce70b4e0dec12c8293029a06841e6429380a227ec12f4259871a0b9435e8ab080c715f403187d304b20dbc676425997ce0e0c413423b942623d2094c51d15f9018e09280631a022f94653842502521e741d78349052608941fe85870c8a0db4477879e8253096409280a708a22f94653879d025205340d0823a82532f942be8125014e137c20583fd100604a2212cbe50b4e1e72149c0a71381096605381250afa137c205842d029a06845f2879d194e08ee4ea817786da1e7a031c0a7024a05dc293823b00a2018c1b782590fb610fc112820f084909660538063024a10a40928349044a091e2b4859d0b0d) (ReplayFast.packedGroup 6 0x29e20bec01d101600745f2817d0f420ddc3ef417d8ffe201c400874716be05f41c5821506420ca4189831501f20c663478b950d5d05f65af83c5078e0b4c170869b0d5e05f4286854d16da19e20bec9e101f231cc4298201064105c60b8801d101e1f5444e820f124603dc0be87b4831f0e242d38319031d123e2908bd4891b28543f344878a420e245fb86410c7e197c3308335119a132c33d85570572160420fc6d70bf2113c395848f0d3d08ee2f7823a866719ec33c85f3091a2db2142c0e9150109664928cd30eb219ea0b8c259003a0a1441c88330e9e1ffc3e2883d083e0ccc1c88399072e121c28e850f01ee1dbc25f86c50d3612c40d9815b0ab202a40b84487803a1ffc1998397073220f4287874f106620e42aa81b30ede1a6a199c83d02d6211c00e87ff0e9e20cc41c84870a32148441f85a110860ccc38f45a1845e169c63b8c750e5d121e287867912ca15542a8863f0cbe198419a81b3034a12f41158b9c883f0a14423883d003a1f143ff874f106620e412c8133090e0e641cb85b30b42107c28e86710b530c3c10789e701d203e425c84bd0c920fc459a45a1908e16cc3a7883310721434283820f13ce03a407c84bb166a15e2243c847107a00743ff874f026616cc2d485190a4220fc2d088430666121c41b45a9908e16cc41e874f106620e433c89650c7a197c19a8337042208ac11385a90226045434e8a97083d16a64b2833702123144421883f126616a2142c285036a16ec1c483c68b7700745f2880a850b0a142dd879c8b4315a42d0822f18ee1cbe08484db0d7b0ff42c345f7922600ec21d421184221af2202c25f1602016a199c40709c204241994285880a16ec3e687c70e7e18b43e1836b050916ee2fb840486670ccc19b82250c82290c33b4405803a1e8400e880710021d1c316836f0ff9096620288410faa09643da876510b2221c66e446585ca06c41e5440584b210143e2801d107a1e9428787ff0e9e20cc41c872f07320e5c2dd883709d220fc29084ad1456334c2aa8551097e11940d9816d16da2c3c5488501191619d22ddc01d0ffe1cbc1cb8399108e20f43d2874f106620e42dd880303661f5a401c5bb107a1e94287874f106620e42ac84930fad1dbe07b89e30ede12fa3ebcc5b0d351dbe2588c5c8e5f007441e87a50a1e1ffc41988390e3e13a441f8521095a28ac2aa8965097e009c0d981a50de11c7e41b883d13721e92202c259080a2f2a380c0f711b51be60d58c7c880b096420246c1808601141994405880a17de1c48b9a880b00744058be50f41096612c87d502fb04cc420801d101e1d94443838902d605f453a840484b309643e2873f0f8e1f341b7862d0f850a1648e8ba884b30964142801d0ffe0e5c1cc8847107a1d3c41c816b026616a420784e9107e14845888331083e12b42d9820f13ce321407c84bb125a316220fc55519de154212cc285003a0e2440a880b100e20043a3838b071a04cc20f840f09d2203429084ad04b2334c3608b10883f0e2440a841f10150a1600e8285107220cc3ff883d147216a420784e9107e334c20186ed0dde1c9437c45a9906620e43a7883d106e2a6c4234285803a0a142be85a9081e13a42fb880b0eba214443f889b114614845fb8a950cbe198449288cd0e0208ac0de86de8bef13a42fb471d980a100a2fbc40f0afa00743708b9b101916a62d48a7519260dac3f745a98b5221ec3b88865112616d62da8a448b5300745cd841e890f083c1f589e7136215e407480f90a1a141c31e83e115b22cd220fc7471002201c54d8804850b00740998285081e13a420f85a9090e227a2d4c4870dc1107e20f88a8850b007409984ed098a17dc2d4871d050a227a2d4ca23117616a443d471d850a1da442e888b148a21da2fbc8150e8e2004403880b100a288c52244c987e228ac236857a863702cc51f4319845e169c6288c7718ea13220c7c389045e26546288c7717560c6418d81890bee046435d86bf031e1a3a0dfc0b1037d1be6290895112ca19ec32f8661066a1c24115848d0bf11b062018a910dda1bd40de86c119951bc619a833702262e8a370c4c519a2334c4a8847b0806197c3308b510dda143438446df97ee259433d865f132611fc53b46bd87e615e22c4c3eb0fd1152e324866f0b09121e2908cf312a2309c4b2863f132a1334673880a883f04cc20f84e911fa20343e985a707120a1220fc8050f9621ec1c48a2305090c7e1c483830ff90c0e1f5892c850b08bc4ca8c77175631d42c3831b12ca010c23f85f707ba149408c86bb0d7e2d340c7c6b305ca2c02053c32918760146189831501f5007600e88a5003a107c02888b717ca1ef4053831e80a3007445b88c317ca1ef420f834f0eee225c3ba80a7065604cc45e8589115e12b40c7805100d621f42d283ff0996286421085230212152c24984bf01be2df40a786bf0dbe0a9c359418f803a029c20f8849116e2f943de8589115e12b445e834f0de2063c06f80ff11b21c9c418828509021fea0c7c34f0eee0c0c0aa818f021206840e684cf01420ffc120887d090e1fec4a3827b059e0f32243c24106d60bc441889e504e5107e00e8849116e230c3ee889710d21dd41958133090e103c20f89d5172e06ac66b4487912e21a43ba8c56883f1fec5f28ce50f790ef60d58ae8875b0dac418423b8b0a))) (q (ReplayFast.packedGroup 6 0x27ba370c0410dc112360f3848c8de31974378499587b6265220fc47f083d02be60e80ae8c7318e44ef4a238696330a448c4eb112105061a781408477194c11d4a1587c22cd2404c0051011027660e809c90af001442b46358c6a3432509c65519a5249e007892693df13a44f749f983ce27e2401c659100527f60238a90852701a414949db8cb2276a4a1c34d128525f60eb8c488fcf079c3f3492583ce24924adc2c1191d254e18d85bb078a0f1c17182eb05b2068c1b6895292b3019413949538e861f940be431b87060e244ad831b0ce31ff4212c36f0f410c6e4be8425063616ac1c18781069e1d2c40d882104a60dec4e889af105619c4413431b884a256c4be85ab06f6254c1bd838d071616dc2a489ab069e274418d46718ce225624fdc0a311090c6e1b6836f0f5a1e7c3db82e30bde0c6a212c95b12fa0e341c583830b6e152421287c30b7227ea212c97d0b6e256c2d5838d0716152421289fb85ce2be41e680ab13f9278e18a832293570dbc3bc495b92b6275c1c487471002201c1c6838b02f9256e4be89ab06f6278c4d4895313ae0dec4d5834f13a203dc191864115b20c4c129838b07122ac4367823713f6168c4ad88a9132a240a4fdc0f7064619144fd899512062f4445449fb87ba161c4ad49e381ee0c8c3208ad913f6275c4f149fb8082011439f82e713ef16e412f49e381ee0ca41c6838b041e1f1c0be49ab93ae0e341c587370f161e140be412b809604ac050497d87061e64417897d017a1f6c1c4881506f626a445689ab13af0bac4dfc1b1079926b660387f893571dc44498ab1095a03dc3b888650982265622c88d3064525f61c1882f017a1dc4449886519b91c2e33c8ae50e151216078848492c32d3419b415d96aa0f1c46d815d175119c62f7837b0c7a19c42c28ca509a925662d185ef095a0e341c583890b6e15244ac80f901d203dc18d82eb1562214c46e85710c910c6e18d83cc92b71e145e9885c92b312b419183290c8a0c4c18a8585046e2bc42604483836e120a4a9c7371352333a3ebc65f0cc21f5a385c6770cf217cc38547d78c7e1f5a18dc31b0c4102ae02080aa84b30f141e382eb05b209624a3c01300162f6a490c183147d243e0d38b2092130f6c1f0857491a700a4429415d82fe032a093c12702ba0372464c5c305ee2ffc050489189ce102452d4141848a1dcc1a28c25028232aa41ac4eb00d620d40a881250819222e27389c0825f04bc48a4875881a20d2420c12302a51b4603281548cdb0b8c5b245298ad20ffc256832b0c9214a46188c1506261afc368823688d718f4336846a8b3f167c45d4529895a0cac2358649143214a45b744218a260fc425e40b5816a02b4210466d8cda160a41ac5c31211208e1ee83e10b05200e2568ca0805b00b401c8a6e8b6f19ac1e085b68faf2bcc4f540af984a0bdc13940218a1e243409f8021015d1f5615b85848b6f0e5400e883d0f0616dc53e88188b6f21042db850f0e0f0dbc3d246a58a1e278a2dbc01d0b6e1e0a057c4c30ab204fc05788350836126402e86a50e0d04f65d6813c8f2729ec63382228edf234c176471f87e2130a370c64706260c5423b85c78d1e1a8c02e45b781e227822d6c315193d0e5600e83950f26221c42c8765113a03c453e882906460ca432389a50052214c2d68aa9078e0f3409f80ad156116b610a85b6872b00741ca848716be16b43c7887f03762c5c31683cd071620942e3836f0f6203ac191813f06261b7e056801f1715171e1c481bb06420ca45c68313062a03bc558868f015a06fc35d8ae1027916b600e8be50b5a171c3bc45ad837627cc58b8a7b0446326c1e6838904ae16b22e3c01d0f1618b41b787808b5b191c189831508ee26941f9868f0d461aec02e808315c22eb22d0c20515bd121e1ef83db10a226943c2439580861d7464d873686672d846418b98819700943f380cb0665034e02b8ba2803b034c45280d3109222dc00e8817061e225c434877517ca1ef41918b61175203e4074833306fa0dbc418431984020c62199c3c5078e249405882ab18d909660d1817c81a70074069880f061e227442083890eca221c09987e710d60f141e38323055602c40bf80f7147d05f6357869b177e11620b8c5ad0bca12444ad40d382fa034c41e838910fe21443ae862d104a2c2422840d381a61d3c419883902fa04cc1878be506460c843d280f901d20ddc1b787e3103208041c8896315421c7a0afc15f0a0904662ce89d681a705f40b8801d02660e24069837706da171a069c3890232143c12c87bb06de20bc331895101a50966283850d0a1e0e241e381ab037a15345fb86c110d616ec33d86630cbe0ae45b68b3304630dbc40d4119823208c412c87f8846308c41ed8a2a82330c3c19180f9023108c61c4852104622dc212cc521071209644358cd30cf6160445d85c10b7e21ec2d088be81a7198c187838916aa0d741ca867901a613fc48742858a4a2b32118c3890b761b0429084870dc22334669867b037a0ffc15c83330dbd04661c485bb10d62d543608b23050a2cfc08c871f0d7e08c435981bd079602d42ac475981f22d62370c3890a421b84669867b12ca160419a472f81d22d0238fc69d0d2e1a3c35f81190112020c59f8c0b0cbe2a5a2ddc47f08fa19ea12cc521071209644358cd30cf6160445d45a1842a) (q (ReplayFast.packedGroup 6 0x2f42d9812f0222095421285bb0d82063c1e586410c7a197c33083350456113c1f88b4e884b1e9c1b78a38879700b432585b30b7616dc097811104aa1b040c780bd061e083c43589e70eb22cf411380e90972000c32487290ad617e212ac02d017a204c3d0894b0fae2012088c5b7005a192c2d985bb017a152453a846510961b040c781110cee19ec320863d0cbe198419b83350422062411586b3011e1c5c390852b0de2110c2f48908822300b432585490222109433c4111805a192c2d986c108ca16ec05e86410c7a197c19b8335042208ac11385f90e561ca434f81a302220f2c001825507b615e2212c02d0b661b0423285bb017a2cc41e381a30d66023c35787170e5217e4225844d0ad614ac108842488d715d423684bc831f00b4325818f07ba2a3a212cb4d0de104be3bf812f0ef20ddc5f5877c8637109405385b706361f6443086c70e2611ac3484713805a192c1e283c7016216b42dd8549042a0b4c194832101be03e4320831312ca2b6c49088630eaa0d3c38988348d8f00b405e85b107d61cbc2a4887506ee1e9c39d86c690eb2eec10a87430fca1b1a430c02d0c9603dc36e8323078a0f1c2d68bcd042e19040d881a308d619dc1578cb68fb300b458c820f0dba1f5c01685b308d6295440f47d78b661db61f58a3c8dbb03dc194446b878e06844a4445194ce18aa18dc0a7005a16dc05e84250b761524430876d08a21f64235831b117216b43898c450a520fac363c3c5078e2eec0588205042e085434586c70db2070404482ec863716dc05e87b903a21f641a78861005a16ec2a4864b063613ac035893d02aa042409280df115612b458887d710ea2c0a18dc02d0b3a15f405e87d9069e16dc294840b0636222c455446b817a1f643b685bb01ee0f141e38a4f06520c8c0d881a30e260854320846b117111463b688611632337453a882d0f720dac3fb4425805a192c05385b70a921cdc3c5812f0ef20ddc3be831f842a26741e383210c822b6a097ca430b6d02d617686dd038102ae00680050f0d029e1c180ab104a1144055837b0712202c3c788510eba21fc1c5838d0b6e0c7c45080a7025e17543e840a7805a21443ae887f0f1e21bc43880a70fa20d3c4d4817d13a2226c0d8889f079a0ffc05a431f93ae05f2055c3890b6e02ac18f8425109702f440980f7179a201425188010e8e201c66e83290f8208542e1893b0fbd02ae01680bd070616dc52280ab105a1d343d1837712961f8440f82150b620fac5dd40ab8b6e0dec522802d109629bc540812f14ee252c3ce85b3005a192c2a4832906422eec07c864107b62b641b7879d0e7602ac4298cda950302f41b787b894df02f41bd80f714de04bc1948a7786da2472537c329042a27ee1b687f690970dec425802d10de27ec10a817693f727ec5dd4a55947a27ee1f5836f0f55212e1bd838b071a03dc5e6832910da212c3aa8757041e05f44fd87ca949f2f3c2944a45870616dc3c0836f0ef2290e5fc80bd0f2e2f343c484a30f161e1439b8cdd06521dec10a85c312761df22dbc02d0c9616da053c20f19ba2f140538320947b083c5e2857890df16742d985b110ee2f4c3e54233866a0cdc11a823313d10e562ab8467093100b645180bd117e21bc016866b0782079c1ca84a3044627d610782150fb61fe44b4c5c31275226610a82229123148430a48758bea19da437c8a3005a1e4e43d863b87d625a231bc215171d167e25684768a5321c405e887889072aa44fa87b4825b138c096850488d72a4c60a876e85cb170c17b894482830b944df403b80760f8a055c38b071a337405583cc825f13ac1a7806b1352274443a402d914602f445f81e70cd60f043cc801d005a22ec31b87db0b7e04bc27584a308d618a2097c1e70cd60f043cc801d114602f445f802d0c6e1f6c0a0812f1029050645d85bf0ee605044488245113232a40308125023a1024643875e88d71dcc302886f0acd00b60168815114604be5d488db042a03dc66087f8805b228c05e88bf03ce19ac1e08799003a18ec2be8773069e11ac241806b0b86128c41a893b005a04ba241c46b0f3218ec1a782530afa228c43d840b0b3e270418d88ac88d71e6431d834f04a615f445181e70cd60f0400e84eb09ce21ec456859f06370ffc0f3846b0a51034e02a80d282e72244122889900ca0272055c0ab04c1011e02380450b0d02f618d817301e202f44e28482817b02f418d877194fa20ba0b9c0bd071a0e2c1c18793105d02f618d8173017a1dc407884828ee30c6c0b9838d07161dc2432c24506911e4e18d864b01e22ad4099848714f6056c242477181e22ad4099848706de1eb424240bd817a05ce18d89c5063603b43b8864b15da06b457d8ad1071a1214191815b8c822b62037c38d0b5a03b40d687930d8a2ac4037816f02e6142c0ad4771863606b41e3838d063606b4568877110ca224c1e682eb02f928e640d866315ad1c2e1ed83e10b5615e2241c31b156a2bb418d864b090616ec2db85490fae1c2a51ac4e508150c6e0f3831a93df2c9421b495382fe2b6c320833686370c6c2db854912a628d41e282d9118a28e41bb85bb0e7627bc3d14a398b761f843a189ee946b0c6c4a988c502ef0dbc0bb49ef9242198c33c495392a603dc46c874c92430f1c1e280b1124116a60f385a88633084c18c49df8b82) (ReplayFast.packedGroup 6 0x12943a687c305fa1e8c03481d311d9046e53e81b102360ec43a6812e8237044424b81990361044608880850ec2220c42a811b055e22aa08dc111092e229c3b181b10ae6028c42a80f1078204cc53d822314fa2e0410b88270dc20ec4555811a836306dc0888085146e09bc4ee82ed1002201c0d882af088506c60d8808504de27743a483c102660d4c0788a7b04462e044d9841911be07ec3e083b3076a23220d8c1b7022228dc136808504de27743a483c102660d4c0788683126a06c42f58811136616742b488050b0a2e041128a0d0f8109be08880f111b62032136c497010a121212ac2ab078906de0888255117e02140db8417115a12b40f383c102661a1428c826d117609bc1a1886506a909be15488ac84db22b425681e70ad2166c0cd4255810a04440db80f1026622b412a88b509de29f441783b1126a10343b983c102661a1434186070bfe26ec4d9810910f609bc1a1834906aa09b4149843d0142127429f897284ab04444568085036e03c412a8b810fb5066e34286830a3217ac0cd42558ee615cc07883090b1609520cdc4cd15721612088c111092e066c134c5151165066e134853512ae1a042f582cb08ca139451684dd033604ac252856088cb29ec323847711bd066e042852b0212012c0cd87e701422044051846484d302141348b17116909a61348957082f0ec43b84111892e04443b3885901e2105c2a080a3170229ec1118217042a1b843f98377090516de05088890ba504462db853514622ec4342852b0bd6181c0cd81090096028405181110762119453e882a88cb03c40f3859d10462e0453d82230276085c37041118c0e02840888b5708c916de3b980f104d215043c984a713ea0ca2242c485101d162e253899e8ae722340d8452b89c628d426e4515810a21644438765055d125e0dd83ca890f021446287e0890b2774453446596ce1e82221c81313ba22aa20cc30f06221ff20dbc1b711590f2e04283c6873b14ec096436583220eea157c3c505b20f1c0d38484853301a421c41b793ba20520adc3b1068104464278694810b0444042806f0656225c3ba815b0f7a06b41e5415b81e201bc042836f11b220c2088c08500de2d9c40b408580de03c40f3837b078204cc04284c5095a0bb414c81b7035a06ec157832b06ca0c8c322831113c2121c33e8af502b61b8c387839d0a2a0aec15b84f5162204241a1834906aa091408881ad078204cc08d88c706de16143db4365836e06b43dd836f0ee10abe0db81ad01e20c8c18783110ce109a65b38814836f021422181b682cb14e453084c5055e24fc601826f081a22e41aa826d044a090430884570bb60d941b78165000e0fec20c89db10f1066609983c1098a12b40f386850a321334084811b033229f4414419994b20d0c1a4826f03620d54134885a82bb08544bc411b8d061a146018a590236140c0ae411b927e0d54601826904de1a0c342811b0a8606640aec36506da0572227c2151711110e5b381e705da0f2c212c47b08fa063a137c343069209bc1aa44198872156c21d4255936621ea0dbc77101e204e40848b67102a0dec1e08133127e300c1aa826f04d20dbc1b687bb0ff206dc58588be836f1dcc342851911ea22d408dc85b03610216078837b083206b404289570f660c8c188836f104d02161bd806f08320f0c0dd81b7034e03c40f388590eca221c19186450c8e0c3c1888313062a269457a898f044600a40ad82bb056e1a5c34e87050d7e1bd408d813b04aa22c449a88b30ae6021220cc41911061d845b383ca883310645b38afb15ee0f2a20cc41906560dec4ab88870eca0f2e078806f06460f2c1e6441986f6255c20bcb67101d0f2e18882ad05162f844f9435786aa0d0c0848b10863f06ec57b431b8a1a1c7a176c4c5199d0abe4328355127d0a660c581868517060458642558b16161420b840080eb220c03a422b8d0a146429c8b11014204245ae41b18d0a1a0c29c8a20831f193c5b941738bd6284203ac8550ec223da011c29b0532008c03a415d8bb60a2a042c0850576187c30e8419092d056e4698222815b28542bc406f815a01bc097ca7d02231e8c1bb8223042a1f82037c12f04a62aec03740ad815a22640bb40ad86ae04bc129806f815a00b432580ed15da06b457d83c714f6056c03740ad817a06b407683c7079a2bec09f838b015a0bb408886da825f04bc0998b12825f0db448e8222822303dc4ca867c816b03e41098328814f02d408887b118fe00b405a81110eba21fc05385b70a92192c18f4111816a1e3c05385b702221f4401688510eba21fc325812f0fde0964450818f02e60574405418f8b3216c449d84a310e105ce3e8834f10fe1d744288259114205ac016864b078a0f1c0d081b10346294c3b782ab055e19dc33d86410cc618d4191874d113e037c0b9412f90a21d7443f8215078a0f1c22c82d319b104462ea80b5831e04bc053831b022216dc2a4822b005a192c05e86c10b760f141e380b1016a254c3208a09147d08ae0c7812f014e16dc2a486c10b7600b432583c712a626720c7c701025d02d6058867715b60abc05a412f814e0c6c088812f017a16dc409884b0f42252c3638804822304bc016864b0b6e16cc2dd811104aa1b04212818f0cee190431e865f0cc20cd41088227041e279c2bc80e911ad063e016864b0b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x101e5d7818086d71bac0c0424b84960602176cb2f03010b76507818085a326140c0425192660602121c2430301093e2c68180847f08fc0c0424984920602122c4070301087e3028180840f17f40c041d5848a06020ddc5bf030106a62e0818082ff15f42e4414d8b7a060209ac57d049d04462be8610821715f412840ab8b2e060204cc5930301025e2c88180812316540c0405d8b1e0602027c57d0c1d01363018180809315f4206403f8afa1712007c57d081500364678180800b1504187803f000a0dac4758744800b150404c80970122003c002800d0e5a1c04482403f8a82003c002800d0e7a00fc3a880490e021cb201fc00f000a003440e85410ca21d4c3ad803f06fa25e446c80cb0fce012e0bf83c6809315cc02681d5001e0034002873d0a8201240258b670e72052c1a880aa809b003c00680050e7a1ea4026805d009e274c3b184e913721d5a026c04d001e0014006872d0a8219440078005001a1ea4399873d0ea61d6c01f830f06ee1d1419185ad06422d840658385063101be0fd8ba8809b0014006800f0e5a1cf402e804f0f521d4c3ad803f009a1d8c274875700de0d442da874080df01742a081cf0092012c176814a809b0174002800d001e1cb40e785410092012c02681fb1246037c0a58351043d0136037854100ba0134055ca2f0e8101360268049121501be2a0874500de037c2e5406f8e8a1504002800d001e1cb402e81cf07821cf409987a900921d4c3ad803f0096052c1a887410b662664103892301f203a447184c9010a01bc588855505ba04545208ba305a2096a037c5410ea61d6c01f85210a361a6433485a880bb1504187814d001e02ac0278005001a1ea402e873d09e6103c2a089f301e2248c00f813902161d4c01f806f0a322eb44f3811080df012c037405d801e02ac02e81350c1101762a08651009e0cdc19c84f3001e001400687a9015606e40d482b70376103c39e875b007e1ab435086b30d961504503813b1246083c02e414d809e1314277413d837204f2027c04f144e1d8a027c099012e02440278904815b03bc5ac404f801e013c05580ad01e22732086c10d035204e2027c0490096013c2b9814c809f003c00680050e7a1ea402780490096068405685550ab2146424484db0ec628ac1f3843707d61d5a056c00f001a001439e87a90a1e1434283872d0c1212ec007800d000a1cf407c80e9009e01243ad803f0cfa02b4137859912261d5a33ec00f000a003410a83770e19182646d85408ae70bb42a0c5410ae60c443a4804d00960d14007800d000a1cf41a5834d0e822b1c05545738e9201340258345001e001400687330a821d2439e80690e720d3c58c87408a831d2404c80970122285c025804d18061ddc007800d000a0d241cf8733001e0014006853f8e7a0ebe03480a685db037c46d41818a821a540c0836d0fe9060645d853f1162227c33e8133014e22f434a885d0ed20bb445c8b0b11d60c3c1898315102223142f488670762060434b88a90d0a1afc28c811716210bb644f867d0266029c45e869506de1edc176870110210bb629f88b106de1edc07b867d0ed615cc1d88a4b03b20bb4304894d10ee21bc1d74695905605743fa83770f6e0c5c44f46918266029a33ec89f0f2a01a4421837311321fd231ac06b024a171c48d8c5283cb198c0f2461f91d608542f28a648c1b0194634444f8bca113a2eac69b0baa23da247c4911786123c29085110aae1b9c0d28b8306a618820a3cc53028e246a2f4c0f90cfa00a419445db80d60d4413e45d5825e2b0a2e5c2151245171e2748a1e8a83210c1b48373105605743fa453f8c1a0dbc41583110c1a23ac1bb87f48a57198c47c451586f626ba26fc34f047a0e364ac8c6887170d3c08e898918d10d762498550835b06b407589c506460f341c6838b06260ca436f813e81c303844f142b580d6170413c401d83ce13644c5853b003905a628181688503079c18886630c91047e08f84de83cb0ad4012896706ba19dc2ec81e5019a0a0210ec21d03e631e2227c5ab089d13560128b8a892f195426a44878e0e2062242c68305861772241c603183d11de0fd821505f609f2232c4a70c61110e29084d0882f0d04506888c87970d8c1618288872717944bb42b587260d6c15a8676876b12b458884cb02261c721d9c4cd099604544fe43538cea19ec1568b6c85db14cc34a42af847a249a154c5bf130109be1f585b1136a03a407c8085136109b62ca85970c06172a134c1890fcd08ae0ec8c53003906de32783ff0b4a161a0d8c47f18be17ea0d3c3dd07be133a0cdc24512fd066603488a282cb085461c412f842e2ee208dc241076e0d22088c2050b8d017600f805c810b143428384bb015901be02784e30ec5017e02f821b007901a6037806910d2225c3ba808501e22e043ee8111055e2302088c06f00d2125c45b863b10fa128c2e1893b11321fea034c497023609a408d81b7036203c40888069025e0ec42328199094a29f4051874d105a1e8c0b281d3134106661d883b70772236450b412f80d206dc0d881e70222046c52c86850d06146411580a302ca04bc53e882c82cb03c404283c507962f340c782d9034e27f2097c519095a0f0409982a902c901a60db81b103ce03c4088811b095a16742b4819b07720edc1d8846514fa2e044168487142e) (q (ReplayFast.packedGroup 6 0x1d461dc85330d090776179862e8397072c0ee80a08e830ddc3d844d589aa1d043d844d5814e1d74428836f06ee209426a87ee8e831d7442881ad014d1c7e251843c8e27126c25480a10f921804315470f895214dc36d4709895218ba043c5c3010d1bfe24f86848c6314cc33f82f70c611bee39285f88df3076444040758a06151200fc075003d012e03a804a870301d41c046c780ea1b1a0d6c0750359123e03a848e89ab01d426a45d580ea17522efc0750bbd0d4e03a8352810b01d404246eb80ea2352119c0750465096603a82588dcb01d45c340d380ea034a368c075121d05f603a817c863301d418c433380ea0cca35bc07516d91abe03a8a148d5b01d437c46a780ea2902316c0750c59038e03a80e28d3f01d461f469b80ea2e8a34cc0750d4d1a2603a8ab08cbb01d4587465b80ea23da32ac07515a5194e03a86988c6b01d438445b980ea1bfa27fc0750d3d11fe03a86ae811f01d4047447980ea1ab2224c0750df5111e03a869a888301d44f4442580ea1ada1b0cc7111450c7e24d855c86030c8419482df8622209407b87a285ab29fc0098015001614fa145c4a5086d09fe3be80690fc5069603a81b3034a153c145869f0d361c6c29784fd157e13fc1b080f501ce09fa145c5f105aa1882046c5610186157a03ac28b00e9022e24f8b36810f128c319407580ea1b94436407585be20e443f8069014e0b7c41c889306021f3443f8449010e02340458441088e109403a8897048a11fc23c8593063e223a23ec49f14a111ce21e843b08e6002a1b5c49f0d010b7e0f3836b11260c043e6847f08f216e431082df08f90ed632e83b48467196c11945af8ca616ba1d9c65d076509be372826e8b6b1b942da4605808a1a220a2c35102890cde1a883368b7b196465044438caa110a2ddc5c30c09159e1a886d08acb13a4387454983ae18d2295c6570a5500161a680048457025411544ed8a9213b2279c54909e513be2a484ee8957152425545458a9215122a1c5490a85158e2b286ea8ac3158c375455f8ac21baa2aec5670dd507660ec86ea83bb077437541c5838a1baa0e4c1c90dd5072e0e586ea8a6314c437541db83b61baa2adc55d0dd5139e27386ea89cb139437544eb89d61baa29cc55b0dd514de2af86ea895312a437544a5894a1baa251c4a30dd514d629b86ea8a6714e4375450d8a661baa24fc5350dd5126e24f86ea88f7126c37541d183a21baa0e9c1d30dd50c7e1738c4c860316ec375828b0dca21b40d4847b100e143441c831f0f1601ac2de882106fa0c041678925147625e22dec5bb0dd6143441c8af7036a0dbc3d6450d8e26057423ec3730fd50dae447836b0e82225a23dc28b0dca21b4449847d08f614343a945bb85161b9443681a908fa11ec0f385bd0e3e20e42dd8ad9100e18fc0ea84cb0e92220a38fc5bd0e3e1d443c547539106063c43f475186d20dd44108c410f591c7e14586e510da06a403583510e3e201c48083690212258c4104749848a02422dec87f112611f423d85bd031e220a2dec6e510da225c14585bc8e8b07544cb46e5912611ec23c85b10dca10723a0cad90cc61c4e1b488208dcb0fac43f428b912615a40f3859d0515181618387128b770e242dd428b88f611fc2c1401f81c2079c3018c4101d606bc191813f0652236c3208313003e0a2c302852112a22eb463086e485170a2c60447398ce6155236fc2fd05e202820a2c6b30482051448d43378dbe0032025c30f03ce2ea4191804b066d1cae08e893e854b170c600428f851e0a92368c1d70da11c860d4871f80d615ca0cdc34f033616a403584088e3b07541a58a0d0cfa171238bc2bb0bf5073e1a881cf07b11c4e1a88a048e1f091408f470d809a1a02383c1bb01311bce10385dc8de31acc0a943818ad2079c0d1817d06fe2f5c1e241a38702068c1e346eb8dd60ca410a88d9126e1fca375c89d01ee1ed41bb889d01ee1ed43f9821512f21bca371c04d03761b8634186810c56328c0cf8611057a19a41dd46df8b8a019433e46db8cfa0f62365c34f0b890ad61a781d5056909d642b80cb82420282025c04b0195090e13a824301411b1e39780f9142918d61828a1a800b001431a4147800a051a115c0050455116e002845a882f001420b403b800a00ea2dbc0050b6d0b9600282e48d73001446445bf800a16fa359c00518a516a600285a88ae700142b94695800a245a1b5c00506d5092e002824a85ef001417b43e3800a0f8a22ec00508b91a1e002892a88bf001422f4453800a114a33ec0051129030600280c08cd300144464611800a2222307c00511090bce00282f285f3001417c4609800a1ae2050c0050141135626a82e116551356188832104020c8c57584d506fe0b4c1e2460580862b72292c52515b61552301c0eb16c517f6034873c8533170c25382988907181c1d48686800b00143b941818906060210ec21d030109b61368180856b0ad40c042a9855206022e5c9410301066e0cd81808b932f740c045c593a206022e0ca5b030116fe47981808afb15f462345bd958206022d4ccab0301165e66381808b2b1ebc0c04593940606022c8c57d1075163e64381808b1b277c0c04573944606022a0cc790301138627081808a1b24440c04287850e060226dc95d030113265fe8180857f15f415f440d93060602205c9350301) (ReplayFast.packedGroup 6 0x8260ea8bc683fb0d3c326864f03aa265c4554113822622820f8c1d9039202820f4c979077a080446e81150d3d044e08980f70f720ddc1b787f702ba20b20dfc29106f1044e46c8481022506ce0468561027b1a0434286690c220b2c1b24137894a157208ac2e105a6111a089c9fb1059034e11f87488167139c26e40998ac6158425184f080df115424d8563033e151a02cc4eb149901561e08369039e0dcc0ae879e805310442a8401b85ea1aca000c00107220e2400d80290f8a0da43e140298a4200041c483910ca20cb4014881906da23ac3f1402980020dec1c4839100b20264014805506d220b40dd806f01a5015608387828053194402a809900b200041cb839907220e242908029092a155c0d980b3090d041e1b4878081670da408a40558036026402c800107220e241bd859900aa07ec05987c30f0220640698bb51059034e1a8830711e2264412140b38002026400d838900aa194429084c51902166402c80b3020e034c1b485ab0b62297c23b410786d21f12069c65119e60d442d88217040a0ed441e40b386d21e0a038c0b30aa9015600086510a420cb4190401b8b6619442628c8101320164000839707320e24290801b005210a41748495066218842a88623162213342e7846d0966194c38880708053148467984c5190200a44fe83b31416041c2f68b830dae119c2a885110d4d00a62908cf3098a320424786a716ed006e290865119e61314640805900020e5c1cc802901a6006c047872900aa2d2431f86b7076611b468140558b9e17e2014c5210ca233cc2628c8101320164000839700aa10a45d68331044e2c4426684d10c7e12d45a481130dda1c8c20185f90dce0d746148445073600a434e4113841a1a3a038c5510aae06cc28b40558a420cb467984c519020e5c1cc83890cba11e436c8071026e1334265811306620154580825f0d1e10540f485510aae192435385110d6d04de22384b518b901c61cc839708f21b64350865d071214844fe83b3088612d4198840500ab095c177820903fa1a3a00dc6510a4200041968cf3013201641cb83990712034c32e8479011e1a8436c872900e20ce412e825b02260bbc02a83b300b618fc00d8b490bf2176414e40558a4233cc0478729098a320402a868f026e132c31f8643169207c42ec85f8826f148467984c51902131c20a85510aae1a9c5e185110d6e18d45a2835280e300041cb83990a42194467980d3011e1ca42628c81013201641988b11099a134431f84b509662d244fe85f9088a176403840d38a4206fc674407180020e5c1cc83890a42034c13081bf0cba11e434d86b50db20bbc09b8071053904de35380ef8a2e155204cc001073214842628651021e320419684cd027a0ce425a809901de1a6a04cc521021e194426883fd00020cb419c822500b2133431f8b490bd602642cc8397073233cc09e808f0e521b4c4fe84b30c861314640823903c608bc5bb8619026e248a117c599146617e202cc0010a42194402c810f065a133426883390c7e16045a44059800214843288059045e169c1f6841f065b191c19684cc883f107c19c43ed8a42190c1f684ca883f32342a5405980b212b400085210ca22c44509832d06620fb42ce854a87db18f42bf8b48839f206408ac3750f450166000839107120dec2908059092e168c198823a80b301643e18781103220b418381cf01531d343d1405986d220f2000c8910a42131432886c11902232c4a8867b12ca0454089863f0cc2197c2f583350996089415c83fd0b02026420f85990aa202a423c808f07661adc35086d308d2108c0698059000208e2054c5210ca2254433086c1098a320433d865f119604544b28335057218fc2658581083e15442ab82250bd60ff404c8599022618b45d681b3084611a432984490e22145c25d83ed11ba078c49140a5814a02a42ab40b381661542316c0830a42131464089510cf606fc31f86610cbe132c20f84030aa21bb437786350e4a11b431185f88c3312445ea8b8308d2108a214c521037e10a22bac1db07b106fe29081be86970d2c0ea8c3681df083407789228a27128c0e884eb0ab912e61b7883102ba33ea16ec2dd01410efe1ff856907d6200c50c89db0b06270c4b5841d03120ae44b8861903610e362d883eb0aea2fb42bd8b3b0c8615b401280e7097a1a7428585130b7103d625e84c3095e12c407a84b904061baa093c11d01fa262409380a086ff00a4013832883cb03fc07e872681c328bc40540b1904a02c431681e5114a1d04070878f06fe0dec1be86cb10150dfe1e28979059e07ec1bf880b03aa0d3c1c6437f8eba214402540e18c5a22843ae885115d625e4070863106fe04bc36883bf088d18c607089790eba21441e283c705b204bc36841e59142209418881e70eba21441c188c511b207944bc462d8eba214431887570c5a22923abc75b0eae202a3adc75d10a20e023abc2a90e832c643e84631862218c426a88a48c6318c447287d08e2716941ff8582816302c4412871312f10e061be804a828304840a540b1904a05041e283c7016221443ae81a38b3a0e020a0c8d917f2068c1c1837d06fe229440587410146050463487d08e831d74428817c8e2708543a087ee83a7074c05046318376102c38684070a1a18c417b87128eab0af4305475396a609822d7c5210b5d))) (q (ReplayFast.packedGroup 6 0x20dc0998c690037029c43e401784ae0d3c00d899700360d3c1358695000a05e400b80350066042408e806f028e013c01b845d0e622f241328726809f00d4002817900de00cc084801b03ae005c0fd804f0b7624e4040404f806a159c1a780cb002e00cc08e8147007601bc0eb8049003609ac34a827b007e10dc255845508ae114c10d82650746013c16683690519051e037803503ae012400d834f04d61a5413d8017001207d40a385c303b6032c2b383a318360b34027845707f612ac21b41db80360d3c135869504f6051c2e18017043200140bc806f006a00cc08e81090b32075c0fd8a290dfa0d9c1bd83a710be085c5e488aa828f005c0eb8005127205e40378035006604240fd808181020c0c4394081987a2f2443e406f806a006c1a7826b0d2a09ec0eb81db00de00fc2ba867d09521572037c03503b6097c09b867c806b00d40a3801b069e09ac34a8017001208640f985bb127213b42ba870f0cfa286c0378375010107ce00b821900360d3c135869504f6075c01f84eb0dfa0dec1d3839f044e217c550897b105900d60a3801b069e09ac34a827b03ae005c0f986db006a10cc276821d895200fa0f9c01706e6088200dc21d003500d601a884c80370dcc00d8017069e00dc1318267122905e61a7817912321acc0f9823b0e7a047400d80df054609c419f42a3802e07ec1cf895f104909c600b8263069e0f6211dc1791232005c1a780370036048434a80a104f60cf44c841f3802e0d3c0f9823b128909ae1d28346842f19342f7821680670d3c019417982f2170c4508005002e07ec0eb89770bca0dcc3f74179802e099c138800503ae0d3c438817904d600dc01a803f003624e409288a5113616bc0ed857502aa19f43878a1a84d7005c002826704e2075c1a7873d0432265c01f889b127222942d781db0aea19f41ba84a905de15220bcc00503ae0d3c08e89c912360cfc498889b0d660dec1cf88a502a620942d7866302f22a4c4504265874e0d3c34283d90a86076a019c91b0de100161ba801703f61eec002882f114603dc4af4005873e00143dd401b869e246c359814a800b006c43d8005115a228c4e9806b03b613ac12f401b802e07ec1a78033024a250c48d801b105e1acc0a580df12bd00ce0eb8033021222b42be8261973e228a019c34f12361acc00d8153069e075c456803304130cfc0d2c22513b500ce4568033069e24c446181d702f2276445f41798cfa0c1400b891b0d660d3c00d814b006e1c3c50d82a302f20bba019c40f09d9006e00b834f04ca019433e833e802f005c00d88ad069e006c019893903ae250c4d7882f118622fc1bd8a9c828b23f443d401b80660d3c104822503ae19340a2801b034a00144d7887906f6168c16541a5828a075c3268033002e09841a78209044a22ac2d181a4803705140eb864d0066005c1a78261041208942d2801b115606964a782ca8037075c2d281450066006c130834f04d6052c06f81530412089427389af06f60ba41ba81a485d3193416588a0834b103c00785a50c9a0b2c17487b8828b075c0198017003609841a7826b0296054c104823d127222bc3ba8869118207943de80051286139c2d1887d114a20c4248850f06220dcc2a88559034a1fea019c01b04c20d3c135814b01be24e418383d9073e00cc4188311064e0dcc6254033869e075c00d826104d6054c0a58307054a0f641cf800f06f6037c019814509da21c41ba82e90f5500ce1a789390036082411e826104d6054c0a58017060e0f6433e84e70e1e25bc0194145801e037c0a284ec85d3143c31c84be828b15a431c89f10502209200bc2e9069e006c130814503fa005c1968878802f0bd4174801b069e0824130826b0296054c0a2834307a219f411e824110ae05e407e85490e1e005a196c209044a276c0eb42f584d60d3c00d893904c2052c0a9814506860f4433e84c50e1e00ce50d803306e60bbe037808085d30d3c00d8261028a07f413581d706860f4413e8617007d0b2e2f78a93053b18f42c2426b8412006c1a7806504d61b6a0fec06b09d6054a0a2c01b12720d3c0a2829d05960f6418388a106ea07f2165c37b0cfa0e7c1e8858b11822a84416429d898a098400d834f053a19f403284ed02a50a764d3826184120876120821c84130d3c104823b8d2a0f441a3421d82420cf44c880a0828b006c49c81d7069e087410483d9044a08f433e833d04c205144be421d860a0f4430741458b460874290823a8037006c0a2425f869e097c1ec426183ae24e4461834f1819097e5ef869481971acc1a785670196053a12bc0650cfa183a117c9d30f75089e45588af153a209a10ec8a503ca274c3de41fd93a61ee20ebc34f03aa16fc0eb81fd04e5075e0eb81fd80ca092a0ebc5730b3207ec0ea834f0d96265c1bd83a703ae086410e85eb06961c840fe81e7045e085e33b868d0cc6295a0ebc1d5069e265c36583a7068a04741bd824b03ae02542b9859903f616fc19b834b0e42083401b80350436213424482170bd6184c230899b02f6089c30d81e7045e179433b86630fc1090e43d88a314f21fe2117c87d114a29e43fd422790f222ac4508bb70f71085e0ea8540841b117c309854083fb16fc19b81fd117d08261a78273028a019436d41fd83fa07541a5882d04121b2c1bd83a71182198c33b85eb0a81) (q (ReplayFast.packedGroup 6 0xfe03281d902a500f64d4800c8073005c006804f09ce00f406f834f024a24bc01f8733107a00e441b80ff136e1e92027c017001a0d3c092892f007e1ccc01c89a91012075400789c080730d3c03085c7007a00e42c684e9006e079c0928569135e01841a7880901820644112824104fa02842cc80c30d7a10da01fc00d002e079c1a789c9044a075401f84e9023e0ff41238846807f005c006803d107a03f43d2834f1392075441b800f138226e4273403d869e04944978017007a1ccc4e48a6300c609040ea84e9001e006201ec125069e01840a5803d012a220201ec017069e049442b87a5002e04941a7806102a220f407b84e90296079c4cb89af1102030411580b9127e2064188832703f6085401e87e3009e0fe200cc34f00c6139c092812701ba30bc0cb850300ea24fc0b3400d81920d3c006823d0c1a056c413801913ca02ba00cc019001a08f402887f1180e22aa00cc00d047a01443f880c9069e309400b883f033622ac45685ab0189003600c80c9002e20fc1a7800d00de2f64306803b04f2166405788ab018a0d3c064806f17b2183400c803b015e09e401f8019069e03240378bd907c600e4306803b04f209cc217815501820d02037c01903aa00341f38215125a22b2006c01901920d3c3f8800d0e562f64634882705fa01bc4f2804e80df001c1fd404f88ae01ec147400d8fe20064064834f0c1a00ec1f1800d04e629a436f8669068d00363f880c90c1a003400c8039069e032c0ea804f0f66116c07d8155183210bc01f404f8fe20324306800d11560db40ea8827002e20fc42a8761115a068c17589bf034500361a782ff115a00341528148803303241a78019115a013c45581bb0b86051c3f8806f0102099c10d8bd90e610206064806f019219ac00b883f069e00cc040860d0e621ecc065896f00fa017c07d41498192005c41f808106ee1eca037c21900dd051e00c804f1156170c0dd8143915a21cc10a83031135013e456804f0fe2179463d8017009e1fc441f80190b320754062c5410bd619b2027c04f03aa0146064834f17b218346348c2514d20abc398404f8c2e006401f806b002e20fc064834f00a231a404982af018a013c398807700bd03164b78cec80a3185c00c803f00d6118c06484eb086e12946344019819219ac00b883f069e0314634809300ca050c00c82af18321cc401988ac8033050c0648c690fe200640648c6901261fc402888ab05ee01941a7891480a3051c439401980ca024c439834f0032051c45582f704fa07ec45688730192005c41f88550ec204cc040848106420c0c02841478bca270c44d414388120b42062c0c918d2050c455806b002e20fc1a780c503aa09ec17e88ad089e1fc2062c0a300d6103c42a8761009215a42cd843b087215f42758489018a1f3c44d827d044a07ec2c285870be2100437686f50caa13fc356851f0aad050e064834f18d2105c14c804903a903ee1a782748193005c41f88af075e226a040c00f069e020404d85151611026e273847c81031674040832301ee226a040c64d069e1914188882702b608942c285eb183d00d632683ff034e133c32384b5064603cc04d40258c9a0cac1298869004a00d445783ff16ea020439380c90212133c04d864701e60c8a064c34f125d02065ba83ff0c9a21a41a7832b04a600640308081013604240a580df0646191418980c88137193459c8b69099e0ae404d408196ea0ffc32688690656094c0d083cd078e0dec156808102122ce4267809b8c0a191c5d34081869e082201ac34f024a22944978be50e4e139c37c8bfa804b0d3c3de8025115e0494497872703ca018442b8989013500963de864d10d21dd4099832b04a60ffc01a8147010223644bc8143004a080434780fb0d76200c50c8189022d051e326886901be0794191832903c2191418a821301931c4c0db82b90c0902063ba8831028e0d3c064808100c21c9c11e809c828f0d3c19581a108b607441e683c7054e0a7c170810916f21342040c34f0102052a064c34f131202060848a19114900d63de81330ff60eb41ff864d10d21dd446c8979028600940a3403380361674326834f0266032408e803318d21dd44348081006a20c446c8979140200943de80a9115e051e4ed81e3077e03ea054c34f132e09040934035806a0372019c01b0c9a019408e834f006608ac0a5808181be2f34452403380ca0d3c3958033009f04741a7834306f6261a019c0df01fa2364054401b803600ca01ac161053e028200dc017106e04cc438801b069e1cac01a88d9103d00d606f80f707161eaa019c34f006621e401a887d0c1a020402786e9047a00fc13c40cb85e20522027c03310f20204438803510fa18341a7803f04f209f412080cb0dbe048402740cb90f2301c3f4408183f6032c374821b0101032e0fd821901030e4c3f44035802e20dc2948033802e20dc0998033006a1ba400d806f89be0c2463440358066005c41b813300360d3c03080350fd20bfc13982410c9a16740378873044a15a42c285eb10e209040278109067a247c4b6404f869e013a037c34f024a21c4027c857127e1eac18b881e806b0d3c47588df135e0d0c439810910e22c4428c85d0806700cc0fd8267002e20dc099801b069e0d0446f832080670d3c2ce80330c9a0194184827b044a15a42284033802e) (ReplayFast.packedGroup 6 0x16e439187110d5a17ec28b83c9185a1b92075c5690b6208542bc40db8a0e12f2069c4bd096212bc37540c985761f52063c569008e30c42c182b9150617ec0d887230a3e18d2062c5e70bc216c41f58b2301e9030e203804d0c560be437040b9880e01340dd86e30d2a18aa057c1c503a500fe12482ed007d02a62d5807c81271e6c00087908103001440a407d842a15ea032c0e301e23192031c51b076900ee3f780650fc600ec3ef870100c501e630b82fb0b8618aa03bc5d7168901d62f58b2880cb00ec3ef830f0fde01943f08c4f02ed01be12c89d7196a0e1c0be40678bfe17741b1868280cb00ec3ef87e50e860e02019c4ad09d60254033803311d2055201dc03b00ca0c8c18883690fc1019601d87ef01ee018e1ba879e80c3120c0e5856280771fbc01d8b190fc2083c36e817680b3089453581d4807700ec13f87ee809f160c2c382b9046d00ee3df834f0fc601643f4806b007607540d486cb04f60dec644403b82661f8c01d804e80bf0c845dd8b8906260c541bf83f480771efc00685690ff216741a7803b03ce056c49f822502121fbc588851902e6161202cc7bf001a0d3c099803b0fc6017c4ed822500b1017e1a7813303aa01660ad804f814e1fea01dc7bf0fc61fe40f387e50e861f8418887ef075e09fc03487fb069e003426284ad00761fa42c485b109821cbc19080df01ee04bc1df81fb0f3e1b240ea8c690c1a09cc05181cd13120b3c0aa8109079a13b45888183038100ee13f800d062212b43ac81e70fca1d0c035803b064207ec10282b50b5a15a434e86490cce19942dc83f108d500ee3fc85ab0b3a1fdc63483090b9100e60d480d2806f1474330812918c201c429286a6800f036c49f4005800a001c3cc83730ff20da441783750f7603ac6314025832a1412003c0050f32066442340058fb6001c45f800503aa06ec01b4005804a1f6c0028847000e22fc01688c3001a13141a78049007221ec03585c3006e0904017809318d100be2e182f70d720284017891480731f6c00681a50fb60d3c00684c50afa0d140848260806f0014423802d11860d3c4738c68806b170c01c402f894e00ba003c025009e00d40088007044100d63ed80250ff2013c0fd834f00be1d7c01d803700c2301c01a8059048500d60ea81e7000a211c01688c318d20194006834f02e221ec0d488a30f9e00d421c4061800a211c17181a1180e1b2c1bd83c880bf1fe4603823d001a0d3c02f81a90122079c01a88a280bf07ec121404f8fb6009402787f9042a090a027c9ad056900963ed834f00be0094027875f00c2086c06581f11146003402f875f043600941a780610196116c117404f8fb60014423802d118631a4012811d0236116c3dd81d91146274c006402580be0014423802d118600341a7804f023a31a40328cb10f76228c4e9802480bf0014423802d11860d3c3068062809f0d3c3af80610436032c037804f0f7632b403e80fb02aa017c2178c1880df1d7c0308005108e00b4461834f18d2255411281d510f600341ff84c50afa0d3c0028847005a230c6348c190b32018401284ed02a6042459c404f800a211c01688c318d2003410d82b5069e018402789d31145018e008823d12aa31a2028c5cb009a053401fc409015500d61fe8b91143100ce0508b2503b20a2c0a983fd184100961a78025034207640e480a1055e032c10d82c7023a14fc6348726804b00d4012802d18d2230a012c035069e00940a98bdf023a028415782410196086c04e81fb19bd009601a834f026600940ea809d014e31a4418897903f6032c13980a1059e04841e2837b0b2d0096275803503ce00341a7859d00360ffc01f8691006601440128a190cd231aa028cc69114900fe0f384eb0b3a003400d83ff069e01ba01ac1e7001a0d3c01a84eb007e01442ce801b07fe018c037c2250b0e2ce43228109143a052a031c01b069e024c15782fd026629a413981fb014e00cc181873c80a30d3c04982af05fa07542d48bd914d209cc62286e90e7a07ec1f589b501ee0ddc396403f869e00fc0ea8bd912a900fe275887b069e024c157800d009e1d7c0d28bd8806b0d3c0aa80df007e047404982af012a0034262803503aa16a4534820d11b2056c40e4035869e00fc08e810902aa024c157800d098a0cac1298049009e0f8c3af859d00a22344396828b006a006a028c34f02aa00fc08e82fd001a041403c8051018e129400d404f85fa013a028cc3d13b607ec5f1404f983201dc06384a5043900f657a8ae30c6a14b201cc06b09d61c7a00cc3590c820d7a006c34f001a013c2748019001e1d1200cc00d009e13a4028803d007204942718519033e01bc0548019005a21ec45188c30f7619fc0314019801a013c037803d069e2724120801901be075409284e30a3213a41bd803900662594191406f807a003409284e3033e01441a7892f00ea1cf422e806f0a8a1cb449f8669103a149c4c44075801a04940288039069e0184040885700ea06840da814b0f62037c1d787bd127e0c8c18887a2810300341a78241132d01d601c8cbf007901be5f2805080c7143c0da89cb0aa622fc24482f70c5d013e01e804f034232fc01c404f807a0034092834f02a601ac03289970482075402780a080a300f40068125069e139c4cb824103aa00fc44080a103fa013e0cf800f14a1)))) (q (q (ReplayFast.packedGroup 6 0x198c549848d09b613ca0a3c1350efe0e4433180590cd6024c246852b0a32016427981350efe0e44331866b0126195c4b18677021217ac21584db09c62d0c21388fb0ef504d605c8798800f056c60f8007059207dc09a411981f22cb205cc0b90231047607b8c62817304743c080b90f2e04a62d5861f024f0db401d40b9823a1e04053879b07621a0c2f5868503020f040f380b90b3a15a43c48585044a300c0ad819d06aa0bdc2c585b6823b016439b878506221e3c5f283230ef203a407c81e902370ddc01d406f814e1e0a02cc0590efe01bc3c1811b06ea1de208dc7010f1d01be08d87970e6e1e141c0878100de2fac0bb40598f32046c3cb85ab0f1e04743c180a70f36049c34286ff00b214641ab8790824f1e6408d87970b56187c01d87370f0a0dec12c8b1480b3079c34286830dfe14642f587911622016455b411d8f32046c3cb85ab06ea0dcc3bc803b17f2179410a8a5c823703043cd80a702331e0c1b9803b06d205743c040c18f1e1e6406084a30f1202e43bf8beb00760ddc380877881830304319811d05ee14cc08d40c1818217fc2ee8b370d060b0c299811d01420bdc38440c181821a0434286270c0e18942b1878f015e04643bc87010efd030628c849f0a1a14cc3c889c70f1e12b4060804d0c4e047404385bd0f1104763c78a4906420c44194878101ee26aa060c49b0d0618bc0ee83d101820af417b855d061a13c421780bb16b5046e2b180c10d09008e2ce8023042a017a08cc3b10f0204641298087000a1e2405cc0b90762049c3c040b9823a02e408d8783004600ec342851906ee1de447a878e824f047405c811b0f06008c01d87370f0a19a4051837703461de208ec0b90ad2169433581e706561cdc3c2811b0f061e3c1f583bf0f22127c37f872f0af230ec340837b040a083c2f5858504aa181208dc3750ef22fe43c789b70dee02e40f3849f0f220e9c2b486830bd61c4a05cc1810f0202e408ccb190ef500661c7892505620062085c80d145e1f4a07dc64d023103d600a800b00260f92077c79100d2226a075c94502150366326829c81af148c0c340d58946157a068cc6100e211fa067c65907fe2d2c40140b78cd21a12047c2bd0d0501de3ff883f109200044234057858a0a241608096809f0dcc01d404786e6057401d402998821d32011c023161203541698023036a19342d889d501d60fbc1f483db02e215a4014804716be2d840c581850aae10446188583009e25dc2f086350e461c5a027c203052a08dc302816f0d9a033c06880770c6900a632685b10ad2035c0278028808f15a42d8864d008e03ac1ed83ef01aa0b4c17084470d9e11fc01181b513aa02dc02b84ff0e360fa432d85e112ee080c14a823711ba023c1c4852f0aae10442c1807701a203640b740b78ad216c4326804701aa0b8416984ff0e36008c0da89d501d630c44ed8585082202dc2ab86730a5d03564e78022805310442c140238c9a16c401182d30ad203241e2402381d60fa41f583db0ad216c432680470046160c2c28411082603bc01486cd014a156406b85170e22194c2f08977040608dc063c0a5079a2d84170847e805319342d880eb0ad2008c2c184110b0a03541f783e907d60f6c023802901ea1b4c063864903da0c5434740d781ae1562063c0c7096e034424040f58c9a16c42b4804701d60f6c1f583e901aa008c2c184110052104c077858507de015c32480c70c6a17840b240298d6a00a431a865f0a2e15642a881ab0d5a0cea077c2db1251031e27d84f70aa1015e0f68b4d046d00a627e84f90aa1008e07583ef07d20f6c2b485b10c9a011c0b880230416238c16d825b1252160411480570836031c2ab81ab014a06c434c86d515fe0a0a011c1710c9a16c407583e907de15a40238023089a02dc0d581bd014a06c434c86d50a3a198433c83c3070608542b48283052e07bc0f58649186213dc01440b781d605c41e3804f8c9a16c4077844d0ad2011c07a86cf016e06c4339866f071215542ab84f70822192461881ed009d02de32685b10ad2147c05b85550aae13e427b84110c9207b461840f58e4a1a242fd40ef985a124c06bc4f50aad02de0c583870aae104402740a5835606f423f402382e219342d880eb07b60fa41f58569008e03bc2f081710c9a16c42b4804701d60f6c1f583e901de17642fa80d507de25dc10180a50d521ad428b8c2d004602dc0d580f50aa902de616804707b61a3c2fa84ff088e1c6c367852f0aaa15441e18411009e2d344b080d700ed029632680470d9a1c5407d852f08fe029417081bd09262eb405b40fb8c9a06ac5b0804f0822155c07ac18b078d03be31a865301ea1c8c38882e10bf6145c142865a81ab19342d889db0ad20ffc2c182b9141603ac1f483eb07b6011c0b880ef11c60352077c6350ca616e439187110d5a17ec28b8739184d035632685b113b615a41ff85830572282c07583ef07d20fac1ed804701aa0b8404781e312ee178432985b917261c4435680ee811f19341ff85830572282c023808f119a0ccc23f868f169a12d403b408f8c9a0ffc2c182b9008e013c30286d3096a023c26781891941035632685b113b615a41ff85830572282c07583ef07d20fac1ed804702e203d42f085d912ee0a6c10180fb0c0a12d403b80d5099d03ee46683cd037a1a6207ac6350ca6) (q (ReplayFast.packedGroup 6 0xc4406283b10f85014e023849f09d6014c09381430a3201844388215192a16f2030c053024e0dbc056800280a7011c29c855b0a1a14cc24f800900a62b2c03088270c0e0c4419080a1041e085403d87d302ce286a029c03f008e13ac28c88030d25011e004870d008e126c25484a3016e014c27385d10afa1a1434085eb0c0e02840cb850512e6051c565405380a617ac3404053808e1c34251800f09360024029884714fe20dc2c885690e260e7441f40538e1a011c251800f09360024065839d008e14dc04c40478d0a022c04a80470ac606840ec80af107a000c06088470e1a16742b4864d1066028c1bd80ed01760ec40c08139027e043c030883f0bd613942c28837065e014c11940bb800603046208818808f022c023806900b207642b14047807e0ec4023880a811704f42b140098bfe00243404067830a20da01fc8a3016220f2004c5ff01aa18bc2998755014202ec30482f705f205e44c6808b0bba1a0c033816f077606fc0088009007e05a40bf817b0a26040a06ac53309521214050406186d6018443981090d0101861b584a300c226342ca862f0b32170c02482cf0fa615a4340853302f20be40b6883f01de13ac3a9406189460dac086806101aa20fc27580ee821b128c1b585330a1a2b2c071862f09d60be4077883e82131434299836b115a103c20481091596126c314862f02f216c416782f7042a1f4c0bf89bd04d904261b5840f0a6617743418067058602842548ca30c5e05e417b815702fe00fc08540e38c5e0c7c0478608817b1ffc40580bd1025034e0168846818b2fac3e0407d818a0e3203bc44f022500de2c6880c803b02b404383af0e9e08540f3813301a601f441b801d0c8a190c03b87c50b661d6419280e9010a00dc25e83f10d5d01de4228569029a18f40438019107e01dc29081d5012e17ac621401d810e04245f580e2803313a403585c3081a091400c801d08e5042600183af13320dbc40c40e3875e01c42568003075e0a041b781ce81a7000c1d788450266144c41b83eb0b621d3c41982150e5e0c0c4da857901f219142b6868f0d462fac477878d0ffe1f141fe85c080fb0fac2d883af0e9e20cc10a81e70e5e0c0c03e89b50af217842f380f90d8e18f42b680d309ea237433a8c610df502b607b848080cb05240014039821a0c3c19280ad00ca038c102803902121104212813a821306e45d989f281bf1c0400140d7822616ac30f811a810f021c06b883111b2229407b808881af021c09340cf89d601ac0c840878902229407b8086813703dc55940898236000a043c4b90005018e07b8abe80ab2c643a6400380061ec201cc1090c3a0aac1568924806b170c2324019835201ac01c85650d0d000e0018019000601543d080350f760ebc3de83b1081604a43dc405b80c61baa02ac003008f2fac093401986d21e92001c7a3008e1e8c18880350f4e1cec3d281bf00d20ebc3bc87bd16321d644bc85ad0f3a07ec102812f00061b14369801900aa1e8200cc31103ce0df419a82390112006415881590cce0d6a02ac1d5069e31a4306815504e500d602a87a5006a0c3c47587a70e760e0409387a2807b0544043403580aa1e941d787bd0f4201a43bc87bb0f4e1cec2d680350bd200f4207805b0f3a003406786970d1e1afc04d80830146045c33489ed1621033e1898ba4813701543d280690ef21e8439d87a70f7616b401a85e9007a103c02d879d001a131402484ad00d60d3c32686bb013606840d580a5022e0a9c588854d0a9e278451580df07ce052c09080a105321ee42d182d91709026e39d83cd078e0ab406b847e80b701a42d38b9701362374345868f0e0a1a8402d80cf026e029423f83c703160e5209bc2d717e1033e1738bf513ee08b4052403d8f5600d43d080550f4a01a43bc803d019e00343ce40cf8f4e1cec2da409b83fe0c4c190403d8f761eac2d2803500aa1e941d787bd00d219343d3873b095a33dc2de80cf1432148c09b40358f7601543d283af0f7a1e8403487790c9a1e9c39d80350f3a169c01e87ab001e026c3d984ad19ee16f40678a19031204de322857112ea0c8a01ec0550f4a0ebc3de875100d21de4275803d030e04dc0504187876e182c342850d14e211ec2ae403d834207c45fa83b70ba61ee201ac7bb00aa1e941d787a100d21de4326834f001a1314024803d09d601ac01a87b9089e061c0f8819197be00ce01980a0830f30cc01d81fb060100f602a87a500d21de43d0800d095a1eec3de864d0f4e1cec3d58cf70b3a16f40678a19031215c42b78975007906163c4806910e103ae075827a83071cdc3a3874f002e1cfa065c0150195039e25880e7097d06063ff880b00d21dfa0becac30af626d42bc85e3010a15b406940cb8026002c2fe878680af0a4402b402f852200ba01dc0cb007505e60ee803a82e725a401d4171850e00ea0b7c291079505b61488a9e82cf0bcc01d4165927600ea0b0c2a10075056e178803a80ff0a4403f415785220a2203dc07b0075055617e803a82a30bfc01d414986e200ea0a3c5690e25042615c82bb1249036e0c58268819b00343e989430f8501c63ff800d0f89009e257851d0cc2192c33a85f30a0214940688abf01b601c42aa84470d86009c0b680cd11ba0c740ab4093826a01640a387970efe0e4433580930fce042429585190722) (ReplayFast.packedGroup 6 0x7c0a6804f018e007405c863307ae0f5410f80a106d2001c07f8103005601fc5ad8105087a13a45894105886201b408f812301aa053a015c3f708ea00ac21c4103811e092c470858f09de1fb422940ff848a093c612808f81fe040c000808e8207226c380880c806310d4018843c820304ac26d40ff91460c5c41740738bce144403983e908e103f607f88a2817306ec4d1401f800e007c43880fd13fe031a00fc101018e013c3ae88511146001c5f5801f101602e400b87d106d20152080c00701ff26e406340fd8a1e031a07cc14d08c903be003884481cb013438340e3814a030206fcb1b01b7022404c815d10310346194832101f20c4c37540c381a2030c39940d78c1e02d405040d582d6041203fc16b00fd034e0b581008007070c00140d181fe000a065c1cd0005031e1ba8002818703f400140878d02021a060c683010d02ee1d58086816f0ea404340b5876e021a059c3b9010d02c629d8086815f0e8404340a9874e021a053c607010d01360268086814b0ec4043403383e200ca051c52501a101463258674803f014400f408d8c9e10b2042c5e5015100d6184803480470ebc0114083804620f2028c0690045012e07980e50dd50116262840f00d6051448385db0d2a071c420403f807e08540464041808601144fc8746807f00fc011804b17ca02245f280b50b5a0c845d4831310021d1c34780510e06020c0d58b0b08ce155c1378498807f008c0258be50006046c0118069007e04d405a85ad0082028c0d5855516160f1c089837b0816167410a8085090101060f38041008a33cc00681f90e7d028e034813517ca000c05183dd031e00343e389990461028e2d680b517ca0854028c3210626214c34786ab022a0f341e281bd014a0acc237404b809614640118be5000600fc028868506f60ec43a5881b023602d447583c7078a214c0d58114811b008c5f2808880a3008c5f2800301ae008c02581e717ca000c33880db061e02344c98925070a0142046c045007e14643868be50006036c11a80519752023402883e1023616b418c408d97ca000c1ef84b10632046a028c30f03ce036c32484fd11b600fc3358be5000603a408d8319018e112c358404b80460c445f2800311d6046a01fc3af010d008e451803f00a2044c01187d1011a1354043840b016228941d8880a804700fc3ae802300a2044c26a80870146202c428875d08160dec02540a380a2044c26a80870552023601f875d0047008c0288061800e044a028c44f007f049c1e0803e807b0104022825c804f141c013401d894e3312007c3670005001e0048051001e001c04380d30c2e018441e87ff007a0074045c11b01bd00f60288007010e003c0698061107a0164046883f0b3e00f441b4061814e0ebc058813310160e244e289dd000603bc298815e80a30144003808700c2022a028c007010e034c30b80590146014408d40a38146001c001803d015d01460288086815f021c053883d107e2edc41b40a3801e14c40468059024a02ca046c007011a028c00785310a0a05d42b0408d8266003c2988505015e15840c6808c815f001c051c4e5010e02bc1d7863b106d02362b0808d03bd022e08d8003024e00fc1d780ed087d0146053801d1079003e0458007010e02bc0458007010e0ebc05b82d50936034c007861700a21f140dd80a280a3022c003808701a6185c107805106520c8408d812705bd02de00380870116003c0698617015e0ebc05b81bb00a21f140b8820f12f2206205bc08b000e021c00780af040e1bcc06986170c5601440b0400f801e022c01ec061007a049c05b4061800e021c069861700a220f401f80a706de018205bc007010e00fc1d7881916321f12007c007010e022c057808b000e021c00782d509360afc0bf8253075e02dc41b400f800e021c05783af001e20dc0bf8253016f001c04380d30c2e014408d800301ee0fac09387011032310402c890300e102be41e803f0eba214405381ad01330dbc001400f800e021c069859d001e0ebc41b83eb01321f14107892c8133001c04380d30c2e0264051c05102c90266003808701a6185c04c862b02a2014600e821500a10266254848907d6180420e80a107fe20fc29a84d909ce18ec02c408b811601641b483750052000a045c04f06d2022c00b80990146266441240a386ea000c0458369009e005c04d809986ea000c3e8811d0f85022e1b483750006022c047c80b01ee1064191408b97d6013a03dc41917e60c82033c6f312b61322029cbf9090101461118058808f15ac2f08576800f001c004c375009e08541b48300800f011c004849b063e01ec071808b0326182424f85eb009a07c4050863300920304028829306aa019c003806900a5001e01f800701c1019e3e280690fa101462cc80670ad215f433580510e9e20f41df883e80a303bc389819880130144023800914fe25cc00a800b0026032c3e483e307ca01ec28c849f0a662b2c04c89470b62200c04740998946022c4f7408f801201443e4800b002a004c1f286e30b261c643b689468117181c047862e80f7011c0d94051808e14340d94047808e14e424f8051018213c40298069007e0dbc09380618c6e000a029c83d01e20ca4107821502e61f12028c047093e014c37180c30b32014411285330a7201340bc862f059e102c10a832104b6))) (q (ReplayFast.packedGroup 6 0x36a000c00300460004187806714f600460018093020d00060018001004600540088018802b000c000800500460bec004859d0ad2000c3258023000a20dc41f806b0b8613a403c85eb01f616141fe82250bee09da009c00300460024423400b806e1f02002c005089e002a006c0ed035e0082005c061001e2f9400586370f1d002e089800f000a00340018be5042a192c00588eb065225e45dd804717121904323830f06260c543a683db0bce202c4a18013008602343b0401381e6004c025400b80061674005400d8006008c0078215000a192c42288330e9e0034012801d16ea0c841948459008e190418980f30892004e347851d0a12028a006c59d0b660032007c0c70006008c06d400d8006008c3e281bb17d61ffc03881d5069e239c04e8819186a1712002c8a3015a000c01680c7108d000e002804f0005001e0208038800b00140038003002201da002c005001a01541b48002801b000c0078056800b003400d87db1146001c00183c1000a26e44e9887b115a051403581a9048a17dc02240078006001c02980c6801b020410a83611245001e603800d0416000c002801b0056001c002820b00560382006c00302262fac00680150f81003600280030026007c08980c7001a26e45f58017101500363e58beb0019007e0098003000a03f443d4013980e00140018013003600a40178031041600ac003c01f1142029c0034031881e082c2ce8005005628bc3a3805e805f000c0098113002a0312014cc070fb628bc40a88bf002b001c053801e800f0d3405486b3002a001c050401b818e000a009c029000601ac1a88017060e170c07580a70c55000e041803f002620dc42388330e9e000c02c80050a1e01f2009c03f0006016401980050026020c00d87830a1e0854523401b980e211c2d585e50106143c5a383e70b1a274c41f4013807e000c02c80130c6e1e0a009c0330226006c0268013006a021c0cf82dc803700fc423859d0006016410a803304a6103c3a78005003601c44e9805e804b2f9402f4003800600fc02c808311321e0a001c059007e085401988330e9e01a400280830006211401285e514f220dc0358c07010a2b0c2bb81a907ce0fc41f9856d0b1a20fc01787ff069e075413d8075012d00be49180e900b5000e0418059007e0854019825317d61ffc03884c5000620dc2048c3d0061000e019834f007e0164035806d018601cc024807b0182029c0018141005d01ee02c8033016602d40174073802602cc2d4406d847a3094172403f807e01a601982530102006e5f58058801b201400d84c50019006600c883680b3016400240678f060c3c06f405981122f94041403981e216ac01c40038196000c0504019803220fa019c05900661f1401fc03f000901663ed803380ce00cc04d8082806700cc002803f01320162033c083160a022202ccb19105d00ce06d8005041e020c015c0f70d49001600480048053301c08940258b56044a003c12118a900160038113000a113c01240058056094c002881517d6009601580070052020c03480590066019c1a7800d098a12b43278ccf0b5a17a40448bef084203dc36e850b11b22bb410286eb0e9a173461980a5004a038a033c0830116022407b88d9024e1ff2019c03301121c0440a401b8812006c018405d83e200341a780ce8067094c0024029800e044c014844f108d00a604180330f06022409380288067079c0158253011203dc04587ff00e212b426083eb106e13ac035803303922f7a019c34f01ae0254019403183aa0392015c02b0062001c089844f0fb500ae018802b010603dc46c81270f8500c60158b05010500ae003808900ee1f6c018802a80af05744174031841625e404c882e80571f6c107897902ee20ba012c1110d95007e05480c0803b122c039401586160f62009c04d01810046005804d018202ec17c80b7014202a40578087000e013c06383cf07a6004c0dd80110a86007403f80670c5e134c26b80bf02a600a400a401d894218ba008c0130376002c02680c107a60f3c063804f01760be405b80a101f2021c28c80a9015e0dec0588409003a004412680aa803b001c09884ed021601ec30a8015029e2fec06a40158ef626643c040138016013406080bb0029002e00f814d06d2013c063800b1782004c01288ff003900960a682ed004a03d402e402580ae1bca00ec00700fe103404740138016007c0a68013002b0be43154013802a2a1c005801f029a0174005801f029a09140038369018e023c1a183d50c55002e0638369003e001c103821f003a129c24e80a10016091407a824f150e00541a4808e8017007410f801f094e028424e8207018e0da4003801300162a1c00a802b0a7a0092015c21f003e007425380a1093a081c009800b002a2a1c0638369000e138c012c08f0e3a31545894015833a0092009c01d043e007c25380a1093a081c0638369000e00c400a801302c614140ce80dc802b001c00f814d06d2031c103801d094e127410f80a10172005422e802b0122244c11f806c802b01fc3e480150e3a1c0439a40b9849602e43e48701154d02e61258103011e048c29e84e08063034c06a824b0aca023a015c0a109de14f4080812c803b087c0638369003e0534003801d0c6602e405083d5005603fc0188b130207092c274808e80ff29cc58c87188057) (q (ReplayFast.packedGroup 4 0xe00a800b0006004c00886170046002441980070179002e00180130c9600442d5800f0a1e027c59180e70046018c07b89d3063612fc4f586430a4a2c14005832b03062e0c2ea867715aa03243a6801700e201ba00bc0cd06961dea005c0130b56003c58280110006192c28780f713d6149426183e7097e190c18d89d31372018c04f8b2301ce01045c185d50cee03241cb877f0016201200ac0130b56083c08c8017007a005200bc31501d20c9200ac0110026000c2d5870b004e2b0c0be83f101a1004600980050112002400180230106005400b80ef01ee236c00180230f8a20cc041864b000a1ffc038834f1366240c41b83f300d601740ad8241007609ec0fd81a9064a00445364017802a000c011874f1066020c2d980f7041e2a24077883709d6248c3ff83250c8a0c4c18a82110aee237434e85df0dea142c5f7883f080204945bd8250802b000c011800500de3104093881880231904189831515260adc3024001800a0004006c04f010500060018023000a000402787c4800300044dc800e80030004002800300460bec0098113002a005c008800d00c9005e002800300de00340444015800a013c0018005106e1ffc038806b0b860d3c29080790b9209ec2f5859d044a03640284001800a000c0118013022600044dc80651372) (ReplayFast.packedGroup 1 0x4002800c800300440018001160a003a001c0110016000c19580f1001e143c552890d0c06291c1f98b3f0b41))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292555 : (runProg 6 (evenMask 217) (s2292555,get4 s2292555 0) p2292555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h44 h50 h64 h94 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u122 (R u94 Z3197 94) 122) 126)
  have u118 := (R u126 (R u122 (R u94 Z3202 94) 122) 126)
  have u110 := (R u126 (R u122 (R u94 Z3203 94) 122) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292555 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z869 26),Z1787,Z2836⟩,⟨⟨(R Z298 u69 69),(R Z4115 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R (R Z489 u90 90) u106 106),Z1223,(R Z2299 u173 173),Z3689⟩,⟨(R u7 Z713 7),Z1556,Z2613,Z3944⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z915 u90 90) u114 114),(R (R Z1843 u44 44) u164 164),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4136 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 Z1104 94),Z2053,Z3351⟩,⟨Z525,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2388,Z3816⟩,⟨Z758,Z1583,(R u50 Z2651 50),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z368 71),Z4164,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1167 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3430⟩,⟨Z574,(R (R Z1389 u89 89) u123 123),Z2427,Z3900⟩,⟨Z780,Z1606,Z2683,Z3982⟩⟩,⟨⟨⟨Z181,Z4095,Z181,Z181⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1901 101),(R u57 Z3117 57)⟩,⟨(R u26 Z443 26),Z1196,(R Z2221 u123 123),Z3551⟩,⟨Z637,(R (R Z1472 u30 30) u157 157),(R (R Z2482 u110 110) u128 128),Z3923⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),(R u50 Z2760 50),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,Z1813,Z2843⟩,⟨⟨(R u7 Z314 7),Z4119,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1070 u69 69),Z2011,(R (R Z3263 u123 123) u125 125)⟩,⟨Z493,Z1227,Z2333,Z3704⟩,⟨(R u7 Z723 7),Z1560,(R Z2619 u179 179),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1851,(R (R Z2906 u118 118) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4142,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1132 7),Z2057,Z3373⟩,⟨Z535,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2401,Z3824⟩,⟨Z765,Z1588,Z2657,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4078,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u37 Z1880 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z387,(R u71 Z1174 71),Z2188,Z3471⟩,⟨Z581,(R (R Z1393 u89 89) u123 123),Z2435,Z3906⟩,⟨Z791,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2697 u114 114) u124 124),Z3986⟩⟩,⟨⟨⟨Z186,Z4101,Z186,Z186⟩,Z1001,(R u37 Z1910 37),(R Z3129 u62 62)⟩,⟨(R u26 Z450 26),Z1201,Z2258,Z3613⟩,⟨(R Z651 u69 69),(R u126 (R u94 Z1530 94) 126),(R u57 (R u50 Z2490 50) 57),Z3929⟩,⟨(R u1 Z821 1),(R u50 Z1724 50),(R Z2777 u62 62),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z880 50),Z1819,Z2855⟩,⟨⟨(R u71 Z319 71),Z4125,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,Z2028,Z3320⟩,⟨Z505,(R u57 (R u26 Z1242 26) 57),Z2344,Z3746⟩,⟨(R u71 Z739 71),Z1566,(R (R Z2642 u113 113) u123 123),Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,Z928,Z1859,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z342 7),Z4148,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1141 7),(R u57 Z2074 57),Z3385⟩,⟨Z545,Z1358,Z2409,Z3867⟩,⟨Z772,Z1592,(R u50 Z2661 50),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4085 u106 106),Z141,Z141⟩,Z969,(R u101 Z1889 101),(R u57 Z3003 57)⟩,⟨(R u1 Z396 1),Z1183,(R (R Z2195 u44 44) u171 171),Z3503⟩,⟨Z596,Z1437,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3910⟩,⟨Z797,(R u94 Z1634 94),(R u37 Z2708 37),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z264,(R Z4105 u106 106),Z264,Z264⟩,Z1009,(R Z1931 u166 166),Z3227⟩,⟨(R u26 Z456 26),Z1209,(R (R Z2273 u106 106) u124 124),Z3647⟩,⟨(R Z674 u142 142),(R u94 Z1540 94),(R u57 Z2503 57),(R Z3933 u124 124)⟩,⟨(R Z833 u145 145),(R u50 Z1729 50),Z2813,Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4050,Z35,Z35⟩,Z891,Z1830,Z2862⟩,⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1098 u30 30) u150 150),Z2034,Z3324⟩,⟨Z515,(R u57 Z1250 57),Z2382,Z3756⟩,⟨(R u71 Z746 71),Z1572,Z2647,(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,Z940,Z1867,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z362 71),Z4158,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),Z2126,Z3412⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1365 u28 28) u155 155),Z2418,Z3896⟩,⟨Z776,Z1598,Z2665,Z3976⟩⟩,⟨⟨⟨Z162,Z4089,Z162,Z162⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1895 101),(R u57 Z3013 57)⟩,⟨(R u1 Z405 1),Z1191,(R (R Z2217 u105 105) u123 123),Z3545⟩,⟨(R Z621 u5 5),(R (R Z1468 u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3918⟩,⟨Z802,(R Z1657 u128 128),(R u37 Z2716 37),Z3995⟩⟩,⟨⟨⟨Z287,Z4110,Z287,Z287⟩,Z1020,(R u37 (R u7 Z1962 7) 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u26 Z460 26),Z1217,(R u37 Z2284 37),Z3663⟩,⟨(R u94 Z695 94),(R u94 (R Z1547 u90 90) 94),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3939⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1759 u106 106) u114 114),Z2829,(R Z4014 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z871 50),Z1788,Z2837⟩,⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R (R Z490 u90 90) u106 106),Z1224,(R u101 Z2317 101),Z3690⟩,⟨(R u7 Z714 7),Z1557,(R Z2615 u179 179),Z3945⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z916 u90 90) u114 114),(R (R Z1844 u44 44) u164 164),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z334,(R (R Z4137 u106 106) u124 124),Z334,Z334⟩,(R u94 Z1119 94),Z2054,Z3352⟩,⟨Z526,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2389,Z3820⟩,⟨Z761,Z1584,Z2652,Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R u37 Z1874 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z369 71),(R Z4166 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1169 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3443⟩,⟨Z576,(R (R Z1390 u89 89) u123 123),Z2430,Z3901⟩,⟨Z785,Z1614,Z2692,Z3983⟩⟩,⟨⟨⟨Z182,Z4096,Z182,Z182⟩,Z997,(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57)⟩,⟨Z444,Z1197,(R (R Z2222 u105 105) u123 123),Z3609⟩,⟨Z638,(R u94 Z1475 94),(R (R Z2484 u110 110) u128 128),Z3924⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R u50 Z2765 50),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4041 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z877 50),Z1814,Z2847⟩,⟨⟨(R u7 Z315 7),Z4122,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1072 u69 69),Z2022,Z3317⟩,⟨Z496,Z1228,Z2336,Z3742⟩,⟨(R u7 Z725 7),Z1562,(R Z2620 u179 179),Z3949⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,Z922,Z1852,(R (R Z2907 u118 118) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4143,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2061,Z3375⟩,⟨Z538,Z1341,Z2404,Z3825⟩,⟨Z768,Z1589,(R u50 Z2658 50),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R u37 Z1883 37),(R u57 Z3000 57)⟩,⟨(R u1 Z389 1),(R u71 Z1175 71),(R (R Z2191 u44 44) u171 171),Z3472⟩,⟨Z593,Z1425,Z2437,Z3907⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2699 u114 114) u124 124),Z3987⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,Z1002,(R u37 Z1911 37),Z3211⟩,⟨(R u26 Z452 26),Z1202,Z2267,Z3632⟩,⟨Z652,(R u94 Z1534 94),(R u57 (R u50 Z2493 50) 57),Z3930⟩,⟨(R u1 Z823 1),(R u50 Z1726 50),Z2806,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z881 26),Z1822,Z2856⟩,⟨⟨(R u71 Z320 71),(R Z4126 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1077,Z2029,Z3321⟩,⟨Z509,(R u57 (R u26 Z1244 26) 57),Z2347,Z3749⟩,⟨(R u71 Z740 71),Z1568,(R Z2643 u113 113),Z3953⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4065,(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,Z1861,(R (R Z2911 u118 118) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4149,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1143 7),(R u57 Z2076 57),Z3386⟩,⟨Z546,(R (R Z1362 u28 28) u155 155),Z2411,Z3868⟩,⟨Z773,Z1594,(R u50 Z2662 50),Z3972⟩⟩,⟨⟨⟨Z156,(R Z4086 u106 106),Z156,Z156⟩,Z970,(R u101 Z1890 101),(R u57 Z3010 57)⟩,⟨(R u1 Z398 1),Z1184,Z2201,Z3505⟩,⟨Z597,(R (R Z1443 u90 90) u124 124),(R (R Z2457 u44 44) u176 176),Z3913⟩,⟨Z799,(R u94 Z1635 94),(R u37 Z2710 37),Z3991⟩⟩,⟨⟨⟨Z267,Z4106,Z267,Z267⟩,Z1017,(R u101 Z1932 101),Z3231⟩,⟨(R u26 Z457 26),Z1212,(R (R Z2275 u106 106) u124 124),Z3649⟩,⟨(R (R Z678 u30 30) u142 142),(R u126 (R u94 Z1541 94) 126),(R u50 Z2560 50),(R Z3934 u124 124)⟩,⟨(R u65 Z840 65),(R u50 Z1732 50),Z2815,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4051,(R u1 Z36 1),(R u1 Z36 1)⟩,Z902,Z1831,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z330 71),(R Z4132 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1100 u30 30) u150 150),Z2048,Z3325⟩,⟨Z519,(R u57 Z1251 57),Z2383,Z3757⟩,⟨(R u71 Z748 71),Z1574,(R u50 Z2648 50),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,Z1868,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z363 71),(R Z4159 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1149 7),Z2135,Z3424⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1366 u28 28) u155 155),Z2420,Z3897⟩,⟨Z777,Z1600,Z2667,(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z163,Z4090,Z163,Z163⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1896 101),(R u57 Z3014 57)⟩,⟨(R u65 Z424 65),Z1193,(R Z2218 u105 105),Z3547⟩,⟨(R Z625 u5 5),(R (R Z1469 u30 30) u157 157),Z2466,Z3919⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z4111 u124 124),Z289,Z289⟩,Z1021,(R u37 (R u7 Z1971 7) 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z462,Z1219,(R u37 Z2287 37),Z3665⟩,⟨(R Z700 u110 110),Z1553,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3940⟩,⟨Z864,(R (R Z1763 u106 106) u114 114),Z2830,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 (R u26 Z873 26) 50),Z1791,Z2839⟩,⟨⟨(R u7 Z305 7),Z4117,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R (R Z491 u90 90) u106 106),Z1225,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3691⟩,⟨(R u7 Z719 7),Z1558,(R Z2616 u179 179),Z3946⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4056 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,Z1847,Z2891⟩,⟨⟨(R u7 Z336 7),(R Z4139 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1125 u118 118),Z2055,Z3359⟩,⟨Z529,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2392,Z3821⟩,⟨Z762,Z1585,Z2655,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4075,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R u37 Z1876 37),(R u57 Z2927 57)⟩,⟨(R u71 Z370 71),(R u71 Z1171 71),Z2170,Z3445⟩,⟨Z577,(R (R Z1391 u89 89) u123 123),Z2432,Z3902⟩,⟨Z788,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2694 u114 114) u124 124),Z3984⟩⟩,⟨⟨⟨Z184,(R Z4097 u124 124),Z184,Z184⟩,Z999,(R u37 Z1906 37),(R u57 Z3123 57)⟩,⟨(R u26 Z446 26),Z1199,Z2254,Z3610⟩,⟨(R Z647 u69 69),(R (R Z1499 u89 89) u125 125),(R (R Z2485 u110 110) u128 128),Z3925⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),(R u50 Z2766 50),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z878 26),Z1817,Z2850⟩,⟨⟨(R u7 Z316 7),Z4123,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1074 u69 69),Z2025,Z3318⟩,⟨Z499,Z1229,Z2340,Z3743⟩,⟨(R u71 Z733 71),Z1563,Z2639,Z3950⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4061,(R u65 Z63 65),(R u65 Z63 65)⟩,Z924,Z1854,(R Z2908 u118 118)⟩,⟨⟨(R u7 Z340 7),(R Z4144 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),(R u57 Z2067 57),Z3382⟩,⟨Z540,Z1353,Z2406,Z3854⟩,⟨Z770,Z1590,(R u50 Z2659 50),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,(R u37 Z1885 37),(R u57 Z3001 57)⟩,⟨(R u1 Z392 1),Z1177,(R (R Z2193 u44 44) u171 171),Z3500⟩,⟨Z594,Z1426,Z2439,Z3908⟩,⟨Z795,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2700,Z3988⟩⟩,⟨⟨⟨Z188,Z4103,Z188,Z188⟩,Z1004,(R u37 Z1913 37),Z3225⟩,⟨Z453,Z1205,(R (R Z2270 u106 106) u124 124),Z3644⟩,⟨Z653,(R u126 (R u94 Z1535 94) 126),(R u57 (R u50 Z2497 50) 57),Z3931⟩,⟨(R u1 Z825 1),Z1727,Z2808,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4047 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 (R u26 Z882 26) 50),Z1825,Z2858⟩,⟨⟨(R u71 Z321 71),(R Z4127 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1088,Z2031,Z3322⟩,⟨Z512,(R u57 (R u26 Z1245 26) 57),(R Z2353 u62 62),Z3752⟩,⟨(R u71 Z742 71),Z1569,(R (R Z2644 u113 113) u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,Z1865,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z344 7),(R Z4150 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),(R u57 Z2080 57),Z3388⟩,⟨Z547,(R (R Z1363 u28 28) u155 155),Z2414,Z3870⟩,⟨Z774,Z1595,(R u50 Z2663 50),Z3973⟩⟩,⟨⟨⟨Z157,Z4087,Z157,Z157⟩,Z971,(R u101 Z1891 101),(R u57 Z3011 57)⟩,⟨(R u1 Z401 1),Z1186,Z2203,Z3519⟩,⟨Z598,(R (R Z1446 u90 90) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3915⟩,⟨Z800,(R u94 Z1643 94),(R u37 Z2712 37),Z3992⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4107,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1018,(R (R Z1957 u110 110) u118 118),(R (R Z3232 u64 64) u191 191)⟩,⟨Z458,Z1213,(R u37 Z2278 37),Z3651⟩,⟨(R u94 Z681 94),(R u126 (R u94 Z1542 94) 126),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3937⟩,⟨(R u65 Z843 65),Z1734,Z2817,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z912 u90 90) u114 114),(R (R Z1839 u44 44) u164 164),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z331 71),(R Z4133 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1101 u30 30) u150 150),Z2049,Z3327⟩,⟨Z522,(R u57 Z1253 57),Z2385,Z3810⟩,⟨(R u71 Z749 71),Z1579,(R u50 Z2649 50),Z3960⟩⟩,⟨⟨⟨Z87,(R Z4070 u106 106),Z87,Z87⟩,Z945,Z1869,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z365 71),Z4161,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3425⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1384,Z2421,Z3898⟩,⟨Z778,Z1603,Z2679,Z3979⟩⟩,⟨⟨⟨Z164,Z4093,Z164,Z164⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1898 101),(R u57 Z3015 57)⟩,⟨(R (R Z436 u89 89) u105 105),Z1194,(R (R Z2219 u105 105) u123 123),Z3548⟩,⟨Z626,(R (R Z1470 u30 30) u157 157),Z2468,(R Z3921 u106 106)⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3998⟩⟩,⟨⟨⟨Z290,Z4113,Z290,Z290⟩,Z1022,(R u37 (R u7 Z1973 7) 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z467,Z1220,(R u37 Z2290 37),Z3666⟩,⟨(R u7 Z707 7),Z1554,Z2594,Z3941⟩,⟨Z865,Z1765,Z2833,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z875 26),Z1799,Z2841⟩,⟨⟨(R u7 Z306 7),Z4118,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z492 u90 90) u106 106),Z1226,Z2330,Z3696⟩,⟨(R u7 Z722 7),Z1559,(R Z2618 u179 179),Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,Z1849,Z2892⟩,⟨⟨(R u7 Z337 7),Z4140,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1129,Z2056,Z3372⟩,⟨Z531,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2394,Z3823⟩,⟨Z764,Z1586,Z2656,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4076 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,(R u37 Z1879 37),(R u57 Z2928 57)⟩,⟨Z386,(R u71 Z1172 71),Z2185,Z3469⟩,⟨Z579,(R Z1392 u123 123),Z2434,Z3905⟩,⟨Z790,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2695 u114 114) u124 124),Z3985⟩⟩,⟨⟨⟨Z185,(R Z4098 u124 124),Z185,Z185⟩,Z1000,(R u37 Z1907 37),(R u57 Z3124 57)⟩,⟨Z447,Z1200,Z2256,Z3612⟩,⟨(R Z649 u69 69),(R u94 Z1529 94),(R (R Z2487 u110 110) u128 128),Z3926⟩,⟨(R u1 Z819 1),Z1712,(R u50 Z2772 50),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 (R u26 Z879 26) 50),Z1818,Z2853⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4124,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),Z2026,Z3319⟩,⟨Z503,(R u57 (R u26 Z1239 26) 57),Z2342,Z3745⟩,⟨(R u71 Z736 71),Z1564,(R (R Z2641 u113 113) u123 123),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4062 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1858,(R (R Z2909 u118 118) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4146,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),(R u57 Z2070 57),Z3384⟩,⟨Z541,Z1355,Z2408,Z3866⟩,⟨Z771,Z1591,(R u50 Z2660 50),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u37 (R Z1888 u5 5) 37),(R u57 Z3002 57)⟩,⟨(R u1 Z395 1),Z1182,(R (R Z2194 u44 44) u171 171),Z3501⟩,⟨Z595,Z1428,Z2444,Z3909⟩,⟨Z796,(R u94 Z1633 94),(R u37 Z2703 37),Z3989⟩⟩,⟨⟨⟨Z261,Z4104,Z261,Z261⟩,Z1005,(R u37 Z1915 37),Z3226⟩,⟨(R u26 Z454 26),Z1206,(R (R Z2272 u106 106) u124 124),Z3645⟩,⟨(R (R Z673 u30 30) u142 142),(R u126 (R u94 Z1536 94) 126),(R u57 Z2499 57),Z3932⟩,⟨(R u1 Z828 1),(R u50 Z1728 50),Z2811,(R Z4008 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 (R u26 Z884 26) 50),Z1828,Z2859⟩,⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1097 u30 30) u150 150),Z2033,Z3323⟩,⟨Z514,(R u57 Z1248 57),(R Z2354 u62 62),Z3754⟩,⟨(R u71 Z745 71),Z1571,(R (R Z2646 u113 113) u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,Z938,Z1866,(R u57 Z2920 57)⟩,⟨⟨(R Z360 u136 136),Z4152,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1146 7),Z2086,Z3390⟩,⟨Z557,(R (R Z1364 u28 28) u155 155),Z2415,Z3895⟩,⟨Z775,Z1597,Z2664,Z3975⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,Z982,(R u101 Z1892 101),(R u57 Z3012 57)⟩,⟨(R u1 Z402 1),Z1187,Z2214,Z3524⟩,⟨(R Z620 u5 5),Z1447,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩,⟨Z801,(R u94 Z1646 94),(R u37 Z2714 37),Z3994⟩⟩,⟨⟨⟨Z285,Z4109,Z285,Z285⟩,Z1019,Z1958,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u26 Z459 26),Z1215,(R u37 Z2281 37),Z3661⟩,⟨(R u94 Z692 94),(R u126 (R u94 Z1546 94) 126),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3938⟩,⟨(R u65 Z849 65),Z1751,Z2824,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z914 u90 90) u114 114),(R (R Z1842 u44 44) u164 164),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z332 71),(R Z4135 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1102 u30 30) u150 150),Z2051,Z3328⟩,⟨Z523,(R u57 Z1254 57),Z2386,Z3813⟩,⟨(R u71 Z751 71),Z1580,(R u50 Z2650 50),Z3961⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,Z947,Z1870,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z367 71),(R Z4162 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1165 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3427⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1388 u89 89),Z2424,Z3899⟩,⟨Z779,Z1605,Z2680,Z3980⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1899 101),(R u57 Z3116 57)⟩,⟨Z440,Z1195,(R (R Z2220 u105 105) u123 123),Z3550⟩,⟨Z635,(R (R Z1471 u30 30) u157 157),Z2479,(R Z3922 u106 106)⟩,⟨Z805,(R u37 (R u1 Z1677 1) 37),(R u50 Z2754 50),Z4000⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4114 u106 106),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),Z3257⟩,⟨Z477,Z1221,(R u37 Z2291 37),Z3670⟩,⟨(R u7 Z710 7),Z1555,Z2606,Z3943⟩,⟨(R u26 Z866 26),Z1773,Z2834,Z4035⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292555 ok2292555)
