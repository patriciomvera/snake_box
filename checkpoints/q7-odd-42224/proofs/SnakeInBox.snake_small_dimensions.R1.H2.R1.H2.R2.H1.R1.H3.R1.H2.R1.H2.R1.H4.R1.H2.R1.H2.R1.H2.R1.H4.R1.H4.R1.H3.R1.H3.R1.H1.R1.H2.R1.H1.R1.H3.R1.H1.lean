import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2456849 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 102265856147496) (lf 141839281831940) (lf 141839281831940)) (lf 26940786663461) (lf 1008921229187940496) (lf 68726792429645)) (node (node (lf 14026940553) (lf 131956697071716) (lf 14026940553) (lf 14026940553)) (lf 132504104607919) (lf 123709622509721) (lf 1007715)) (node (lf 119307280507017) (lf 69823350956091) (lf 69825364451415) (lf 68727664902236)) (node (lf 53330676293661) (lf 1630279) (lf 1892455) (lf 3326235))) (node (node (node (lf 11074183301) (lf 1884262) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 1744981) (lf 16980484325)) (node (lf 12013756563) (lf 12282388643) (lf 14832853147) (lf 2056419)) (node (lf 102814874558611) (lf 140200686117047) (lf 53332689952801) (lf 572024230805094462)) (node (lf 106113677861009) (lf 128106595147913) (lf 62129454243941) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280492531852) (lf 4353854988144777773078) (lf 132507192090799)) (node (lf 702645114753925252) (lf 855784546461073558) (lf 68725987057741) (lf 8523800679)) (node (lf 121506572230797) (lf 4362592289) (lf 1859683) (lf 141304358904001)) (node (lf 15235113123) (lf 5436448837) (lf 62129453998121) (lf 3211615))) (node (node (node (lf 148437157003280) (lf 139651399532616) (lf 148437157003280) (lf 148437157003280)) (lf 12819226795) (lf 53332287348761) (lf 508967238281003056)) (node (lf 118209782210711) (lf 4501284810151336230938) (lf 139103322218701) (lf 8389615675)) (node (lf 10805829783) (lf 55531042021381) (lf 486445941139456068) (lf 3350935)) (node (lf 56628540153895) (lf 53331750395977) (lf 7449960547) (lf 117657945423896)))) (node (node (node (node (lf 10872832132) (lf 126455112319016) (lf 10872832132) (lf 10872832132)) (lf 128104447402149) (lf 5839167571) (lf 139104396091627)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 119311307448473) (lf 811059)) (node (lf 972865490711134356) (lf 69823216705591) (lf 123710025195735) (lf 141304224719085)) (node (lf 88521357631641) (lf 179227241136199) (lf 4353900032388126785574) (lf 3309861))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 15772016811) (lf 396363501956268052) (lf 1957999)) (node (lf 46730922074131) (lf 1499191) (lf 14698569883) (lf 1859763)) (node (lf 120407194820755) (lf 105015911309471) (lf 436899747296051232) (lf 141304358887615)) (node (lf 8264866511433774596240) (lf 7969930299079227113608) (lf 7584161895) (lf 3227975))) (node (node (node (lf 900803498022609028) (lf 109964048269376) (lf 900803498022609028) (lf 900803498022609028)) (lf 1433647) (lf 8191327264458147414166) (lf 140203773485287)) (node (lf 47832447000599) (lf 1107989974220062870) (lf 68725718556701) (lf 7986798647)) (node (lf 990879889489084564) (lf 141300197630113) (lf 7181492323) (lf 141304224555201)) (node (lf 55528088969221) (lf 7315628109) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 11678236816) (lf 126458065109076) (lf 11678236816) (lf 11678236816)) (lf 16040583343) (lf 6510288981) (lf 141303419363565)) (node (lf 1253401) (lf 855786745484361882) (lf 139103053717661) (lf 8255135803)) (node (lf 12819095707) (lf 125907840344261) (lf 130307766132963) (lf 3162383)) (node (lf 127004935774371) (lf 62127843385361) (lf 15906726059) (lf 92369446043676)))) (node (node (node (node (lf 4630683653) (lf 1490998) (lf 4630683653) (lf 4630683653)) (lf 128104984289445) (lf 5839151123) (lf 16980484331)) (node (lf 3422724115) (lf 132504104607913) (lf 1008925627905540248) (lf 2056437)) (node (lf 1269787) (lf 69823216672799) (lf 140202833862815) (lf 1153060609606910172)) (node (lf 123705863954585) (lf 15436792007) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 9003002018649834406084) (lf 62129856897071)) (node (lf 10182728842672787832836) (lf 4353710854812276670486) (lf 53332555817045) (lf 16980549845)) (node (lf 981886983952621714) (lf 140200551833775) (lf 141302345474265) (lf 9445881521099733975230)) (node (lf 3422855203) (lf 8560262142083443753096) (lf 7047274537) (lf 3195211))) (node (node (node (lf 9731940485) (lf 138551351017536) (lf 9731940485) (lf 9731940485)) (lf 7449485359) (lf 9076798001593970114710) (lf 1080995317913796782)) (node (lf 87421443301523) (lf 450585) (lf 139103322218715) (lf 17114783927)) (node (lf 1302559) (lf 1153027620231053472) (lf 15772459235) (lf 1157563658807279808)) (node (lf 15369281699) (lf 14832738501) (lf 132506789388457) (lf 3252619))) (node (node (node (lf 5436088337) (lf 123159664394326) (lf 5436088337) (lf 5436088337)) (lf 62125695639569) (lf 6510288969) (lf 141303419314385)) (node (lf 1677893641) (lf 1126002723126591642) (lf 9298167940976811344028) (lf 16980598971)) (node (lf 14966841503) (lf 125907571875973) (lf 130307766132933) (lf 3293455)) (node (lf 100617059360931) (lf 132505178579145) (lf 9224444023324234498218) (lf 116558702215196)))) (node (node (node (node (lf 13221568645) (lf 1736788) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 14698602707) (lf 139104396091597)) (node (lf 12013707411) (lf 3959873587) (lf 4501428942933745877018) (lf 2056439)) (node (lf 10404368998033204142098) (lf 106115691405471) (lf 1144037465621479582) (lf 69827243663455)) (node (lf 123705863938201) (lf 3837319124235667931144) (lf 9076843046387410583718) (lf 3277117))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 15906201741) (lf 9003002017000365523092) (lf 13503521126143666995246)) (node (lf 86321931657349) (lf 105015642742935) (lf 68725718605853) (lf 1040503)) (node (lf 51131384569877) (lf 9371806279240076607646) (lf 8302034753247350751392) (lf 141304359002353)) (node (lf 15235063971) (lf 1925325) (lf 7047258153) (lf 3342667))) (node (node (node (lf 13758505101) (lf 125357748158536) (lf 13758505101) (lf 13758505101)) (lf 11879702695) (lf 5973401685) (lf 1974385)) (node (lf 118208171548823) (lf 1531963) (lf 139103053766813) (lf 2056315)) (node (lf 4228112407) (lf 46734412161093) (lf 15772442787) (lf 3252619)) (node (lf 15369281669) (lf 14832738445) (lf 1080992019110232232) (lf 1245208))) (node (node (node (lf 10805715085) (lf 138552827412566) (lf 10805715085) (lf 10805715085)) (lf 12953460911) (lf 123709622509781) (lf 9445818464107209818288)) (node (lf 84122774184073) (lf 68723839311901) (lf 69825498701915) (lf 16846250171)) (node (lf 53328528793625) (lf 125908377182341) (lf 8707908163813707907236) (lf 3227927)) (node (lf 1035923583082487970) (lf 123709085524113) (lf 68726792478821) (lf 138548935098396))))) (node (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 2751782949) (lf 1080978823225868432) (lf 13429734148749317144652)) (node (node (lf 11879587985) (lf 138553766936676) (lf 11879587985) (lf 11879587985)) (lf 12953460905) (lf 119311441666201) (lf 1007699)) (node (lf 88520954912905) (lf 69823350956087) (lf 69825364418591) (lf 68727664902204)) (node (lf 53328528744465) (lf 56630687899719) (lf 61029808365639) (lf 3178785))) (node (node (node (lf 13221666949) (lf 1966192) (lf 13221666949) (lf 13221666949)) (lf 58827831861283) (lf 46734814781461) (lf 15906676941)) (node (lf 14161240211) (lf 12282388627) (lf 14967070931) (lf 2056403)) (node (lf 120407060603027) (lf 140200686117039) (lf 436900847076180048) (lf 572024230804963390)) (node (lf 123705863905425) (lf 114912455598217) (lf 7047274597) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 131953878499386) (lf 110512261177481) (lf 110512261177481)) (lf 129754184630412) (lf 4353827965996922093590) (lf 140203907735783)) (node (lf 954846693886673028) (lf 1107989974220161190) (lf 53332555702301) (lf 8523800663)) (node (lf 121506840682637) (lf 292768064666468384) (lf 6913040483) (lf 141304358772929)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 5973401673) (lf 508967238280806448)) (node (lf 819742003801809042) (lf 4501284810151336165402) (lf 123709890863261) (lf 8523833451)) (node (lf 12819112095) (lf 11953868503918762827780) (lf 486445941139456036) (lf 3211529)) (node (lf 56628540203047) (lf 62128917192781) (lf 4501501009324950700074) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 131952670539816) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 6107603027) (lf 16175177963)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 123709622395033) (lf 679987)) (node (lf 972861642219094152) (lf 69823216705583) (lf 140202833862875) (lf 9445872513900345131228)) (node (lf 106113677910173) (lf 127008023060679) (lf 4353927054535982366758) (lf 3326245))) (node (node (node (lf 13745036271621) (lf 105565330604086) (lf 13745036271621) (lf 13745036271621)) (lf 12550758563) (lf 414379549934518292) (lf 62129856929895)) (node (lf 46731190509587) (lf 4228309015) (lf 16846119067) (lf 1728691)) (node (lf 120409073868947) (lf 140200551866551) (lf 123710025212113) (lf 140203773386943)) (node (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 62129454243913) (lf 3293511))) (node (node (node (lf 900812294115631236) (lf 116561118134336) (lf 900812294115631236) (lf 900812294115631236)) (lf 3288719403) (lf 9076798002144061571222) (lf 131407411994799)) (node (lf 47832447049751) (lf 4362526761) (lf 68725718491165) (lf 7986667575)) (node (lf 990879889489084556) (lf 106115624206496) (lf 6913024035) (lf 141303419248833)) (node (lf 1315073083908046852) (lf 14027432133) (lf 132506789404841) (lf 3309933))) (node (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 53332287332377) (lf 132507192107217)) (node (lf 2214797335) (lf 1126004372998078634) (lf 139103053652125) (lf 17114833147)) (node (lf 14966579355) (lf 112713432342661) (lf 128108474425541) (lf 3211535)) (node (lf 100617059377319) (lf 62128917192721) (lf 16846282987) (lf 1277980)))) (node (node (node (node (lf 4630814725) (lf 1523770) (lf 4630814725) (lf 4630814725)) (lf 128104447385737) (lf 14430150867) (lf 139104396091621)) (node (lf 5570207763) (lf 132503030800529) (lf 1008925627771322520) (lf 2007267)) (node (lf 32437539397651) (lf 96111964126363120197550110) (lf 140202699612375) (lf 1139548161054703836)) (node (lf 123708011454623) (lf 1646665) (lf 9076870068535266394310) (lf 3211569))) (node (node (node (lf 9740061028098951421956) (lf 138550679928886) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 129205167022243) (lf 8117540287063797563540) (lf 69826572574767)) (node (lf 86321931657363) (lf 105015642841255) (lf 68725987057755) (lf 16443547861)) (node (lf 1286173) (lf 140200551833759) (lf 123709890896033) (lf 9445881521099197104318)) (node (lf 3615787041520735256611) (lf 745549) (lf 7584161893) (lf 3244363))) (node (node (node (lf 112709673787525) (lf 116561655005256) (lf 112709673787525) (lf 112709673787525)) (lf 7449468971) (lf 1777753) (lf 1144046262788374702)) (node (lf 100615582834835) (lf 532521) (lf 123709890977949) (lf 16577781975)) (node (lf 4228128799) (lf 1153027620231053472) (lf 15369789603) (lf 3187075)) (node (lf 11342749829) (lf 15906480325) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 5436219409) (lf 125358687682646) (lf 5436219409) (lf 5436219409)) (lf 11215908654132681310224) (lf 53332287234073) (lf 9445818464107210014928)) (node (lf 2214797321) (lf 35738222026781) (lf 9298167940976408625308) (lf 17114816747)) (node (lf 8191210140627843104918) (lf 125908377247941) (lf 130307766132901) (lf 3326223)) (node (lf 127005875298467) (lf 132506252353741) (lf 1941613) (lf 117658213859356)))) (node (node (node (node (lf 10000375941) (lf 1753174) (lf 10000375941) (lf 10000375941)) (lf 1044928033423917192) (lf 14430134419) (lf 16980517101)) (node (lf 14161191059) (lf 3691405331) (lf 14967087323) (lf 2023651)) (node (lf 87421711769747) (lf 140200686117051) (lf 1144037465621446814) (lf 69827243663423)) (node (lf 106113677893777) (lf 3837319128084159971336) (lf 9076870068535266164902) (lf 3326269))) (node (node (node (lf 110511187370117) (lf 117660227125306) (lf 110511187370117) (lf 110511187370117)) (lf 15906152589) (lf 9003002018649834291348) (lf 13503584177088541573166)) (node (lf 117108525703317) (lf 135802505322663) (lf 53332555767885) (lf 974951)) (node (lf 88521223397525) (lf 1581121) (lf 9445746397716005191840) (lf 141304359002337)) (node (lf 11476983971) (lf 1925339) (lf 57731139051561) (lf 3178833))) (node (node (node (lf 10537246853) (lf 126457259802696) (lf 10537246853) (lf 10537246853)) (lf 12819243183) (lf 48934106603545) (lf 62129856946257)) (node (lf 118209782161559) (lf 34638710399019) (lf 123709890928845) (lf 8523849851)) (node (lf 6375596055) (lf 55530505183301) (lf 1053968771944571042) (lf 3260675)) (node (lf 1026913085091496068) (lf 15906480269) (lf 1080992018976014504) (lf 105563317338136))) (node (node (node (lf 11879456909) (lf 139652339056726) (lf 11879456909) (lf 11879456909)) (lf 16174686383) (lf 119311441764553) (lf 9445818464106941382832)) (node (lf 119307280507029) (lf 1423172670715281436) (lf 69825498701911) (lf 16846119099)) (node (lf 53330676293663) (lf 954875284611965060) (lf 9003056068993060733092) (lf 3277079)) (node (lf 1035927981531660455) (lf 132505178546321) (lf 68727060930661) (lf 139648446742556))))) (node (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 1080987069898653840) (lf 13429788191944845590604)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 11879653521) (lf 123709622493385) (lf 1007667)) (node (lf 119307817394313) (lf 69823350956079) (lf 12913153249393756520478) (lf 68727664771132)) (node (lf 53330676293649) (lf 179226167279687) (lf 4353927054535982596166) (lf 3326241))) (node (node (node (lf 13221798021) (lf 2064508) (lf 13221798021) (lf 13221798021)) (lf 11745452195) (lf 414379549934633028) (lf 16980484301)) (node (lf 7748434236364146507923) (lf 12550824099) (lf 16846151899) (lf 2056371)) (node (lf 120409073885339) (lf 140200686117023) (lf 436900847076180000) (lf 572024230268092478)) (node (lf 123708011454617) (lf 128107668971721) (lf 57731273498697) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 129753781928076) (lf 4353854988144777674774) (lf 132507192058031)) (node (lf 954848892909928580) (lf 1107989974220161174) (lf 68725987057693) (lf 8523800631)) (node (lf 121506572181645) (lf 141300197744817) (lf 7181475939) (lf 141304224686305)) (node (lf 1351717) (lf 6241755205) (lf 128108608659657) (lf 3318163))) (node (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 5973401625) (lf 508967238012370992)) (node (lf 963857191877664914) (lf 4501284809600976371738) (lf 139103053717709) (lf 8523833435)) (node (lf 14966595743) (lf 11953940561512800755716) (lf 468429893160960036) (lf 3326217)) (node (lf 10846928735012546469922) (lf 62128917192777) (lf 16040960235) (lf 131951596797976)))) (node (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 128104984289447) (lf 5704933395) (lf 139104127639781)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 16174686353) (lf 1008925627905638600) (lf 549504032302579762)) (node (lf 972865490711134344) (lf 69823216705567) (lf 140202833862871) (lf 1153060609606975724)) (node (lf 123705863954589) (lf 14362935495) (lf 131407277777063) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 116560447045686) (lf 40133852274697) (lf 40133852274697)) (lf 15771984035) (lf 121510330785989) (lf 69826572574827)) (node (lf 46731190542357) (lf 34638307680279) (lf 9224371956933029675162) (lf 9224480056518695862450)) (node (lf 981871590655615122) (lf 140200551866543) (lf 123710025212065) (lf 9445881521099734106334)) (node (lf 1335331) (lf 8560262138234951729288) (lf 62129454243881) (lf 3342663))) (node (node (node (lf 1207006483456303108) (lf 117660629778496) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 3288719399) (lf 9076770979996205891734) (lf 140203773452463)) (node (lf 10256632915856673923090) (lf 532535) (lf 105181121531399715726917660) (lf 17114783975)) (node (lf 990878240020267148) (lf 140750441922736) (lf 7181459491) (lf 1157564759124345056)) (node (lf 11342749859) (lf 14832771277) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 5435957257) (lf 138552693194836) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 5973385289) (lf 132507192107185)) (node (lf 18143619751945) (lf 1126004372998078618) (lf 9298167940976811344076) (lf 16980599019)) (node (lf 12819095703) (lf 125908377215173) (lf 130307497681093) (lf 3244303)) (node (lf 127005338443943) (lf 12396716465226405969936) (lf 16040943787) (lf 102265050841116)))) (node (node (node (node (lf 10000343173) (lf 1572928) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 14698586323) (lf 132507057823949)) (node (lf 10134659219) (lf 132504104607889) (lf 1794139) (lf 2007251)) (node (lf 50031738724379) (lf 106115691405495) (lf 140202699579551) (lf 1153060609204256988)) (node (lf 88521223381137) (lf 44535120453701) (lf 9076870068535266394278) (lf 3326257))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064422562) (lf 9003002018649834406036) (lf 69826438324327)) (node (lf 117108257235091) (lf 105015642841239) (lf 53332555816989) (lf 138554908639444)) (node (lf 18143888236565) (lf 9371810785588751483038) (lf 123709622460577) (lf 9445881518900173848766)) (node (lf 11208532131) (lf 181426532859980) (lf 62129454227497) (lf 3260747))) (node (node (node (lf 10537279629) (lf 117661166649416) (lf 10537279629) (lf 10537279629)) (lf 7449468967) (lf 53332287348821) (lf 1144046262788341934)) (node (lf 118207768879251) (lf 532505) (lf 139103053766869) (lf 16577781943)) (node (lf 6375612447) (lf 140750441808032) (lf 15772475619) (lf 3195139)) (node (lf 15369314469) (lf 13758931085) (lf 132506789159081) (lf 3219847))) (node (node (node (lf 2951695242168969035784) (lf 126458199326806) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11216124835161333678120) (lf 6510288921) (lf 9445818464107210014896)) (node (lf 3246771085906328846344) (lf 68723839311931) (lf 1826911) (lf 17114816731)) (node (lf 1318945) (lf 117111747289221) (lf 9003074085041039229124) (lf 3195157)) (node (lf 127005875364007) (lf 132505178579089) (lf 62129722712165) (lf 125354795368476)))) (node (node (node (node (lf 11074117765) (lf 1835104) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957384) (lf 14698569875) (lf 16175177933)) (node (lf 10403111059) (lf 3959840803) (lf 14832853203) (lf 2023635)) (node (lf 102815008792731) (lf 106115691372719) (lf 1843297) (lf 69826438225983)) (node (lf 123705863938193) (lf 3837319128084159954952) (lf 9076870067985174806694) (lf 3277119))) (node (node (node (lf 110512261111941) (lf 123157785346106) (lf 110512261111941) (lf 110512261111941)) (lf 96768433094796) (lf 1761367) (lf 132507192090855)) (node (lf 117108257235077) (lf 135802505322647) (lf 68725987057749) (lf 974935)) (node (lf 121506840682651) (lf 4362592317) (lf 9445746397715736690848) (lf 141304359002305)) (node (lf 15235080355) (lf 15705260236) (lf 7584161865) (lf 3342673))) (node (node (node (lf 13758603405) (lf 131954818023496) (lf 13758603405) (lf 13758603405)) (lf 16040468655) (lf 53332287348809) (lf 62129856716849)) (node (lf 100615985488019) (lf 2287666513556575436826) (lf 139103322218709) (lf 8389615723)) (node (lf 6375858207) (lf 55531042054213) (lf 1876069) (lf 3285391)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 10805715081) (lf 138553498501216) (lf 10805715081) (lf 10805715081)) (lf 106114751783081) (lf 119311441764505) (lf 9445818463007429755056)) (node (lf 88520954929289) (lf 1423205656265465884) (lf 53332690001951) (lf 2072701)) (node (lf 53328528777241) (lf 1026932878649892996) (lf 9003074083391570215076) (lf 3326231)) (node (lf 1035927981531652258) (lf 132506252353681) (lf 62129722662989) (lf 1376296))))) (node (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 1728595) (lf 132507057873125)) (node (node (lf 14027202705) (lf 131956831289446) (lf 14027202705) (lf 14027202705)) (lf 16174686377) (lf 123709622493337) (lf 811091)) (node (lf 720660063086346376) (lf 69823350956063) (lf 12913288357932669026334) (lf 68726725247036)) (node (lf 87045020344130017658339344) (lf 179227241021511) (lf 4353927054535982596134) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 2080894) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550791339) (lf 414379549934632980) (lf 9298240007368016167116)) (node (lf 1220629) (lf 12550824083) (lf 14967070875) (lf 1859795)) (node (lf 102815008776339) (lf 105015911309487) (lf 436900846807679008) (lf 572022031244836926)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 57731273498665) (lf 3211591))) (node (node (node (lf 756688309946753156) (lf 139650460008506) (lf 756688309946753156) (lf 756688309946753156)) (lf 129754184581260) (lf 9076798002144061571270) (lf 140203907735727)) (node (lf 1237015) (lf 1107986125593821334) (lf 68725718556749) (lf 7986798679)) (node (lf 720662262378037388) (lf 141300197744801) (lf 6778806307) (lf 141304224686273)) (node (lf 55528088969251) (lf 7315497029) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 53332287332425) (lf 508966138500743216)) (node (lf 963870386419851410) (lf 138001528610971) (lf 121510330736797) (lf 8523833403)) (node (lf 10671579287) (lf 117111747322053) (lf 486445941139210276) (lf 3178765)) (node (lf 100616656707747) (lf 53331750363153) (lf 15906726115) (lf 138548666662936)))) (node (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (lf 97318121808009) (lf 6107619411) (lf 15906726117)) (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 1008925627905638552) (lf 2023669)) (node (lf 972865490711117960) (lf 69823216672815) (lf 123710025162911) (lf 1153060609606975708)) (node (lf 106113677910169) (lf 15436677319) (lf 128108608413863) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 126456051843126) (lf 40134926016521) (lf 40134926016521)) (lf 15772115115) (lf 121510330671253) (lf 69826572574823)) (node (lf 46731190509573) (lf 34638307581975) (lf 1810525) (lf 16980549861)) (node (lf 981886983952629915) (lf 140200551866527) (lf 123710025113761) (lf 9445881521099734106302)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 7047274569) (lf 3162443))) (node (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 9076798002144061472918) (lf 1144046262788374758)) (node (lf 10256777031044749778962) (lf 450601) (lf 123709890978005) (lf 17114783959)) (node (lf 990879889489035404) (lf 140750441922720) (lf 15504023779) (lf 1157564758318907584)) (node (lf 125905424130211) (lf 15906513101) (lf 132506789388489) (lf 3309935))) (node (node (node (lf 3288604689) (lf 139652204838996) (lf 3288604689) (lf 3288604689)) (lf 62125695688745) (lf 5973385241) (lf 132507191877809)) (node (lf 2214797333) (lf 1126004372998013082) (lf 8265136760400524181660) (lf 16980599003)) (node (lf 14966579351) (lf 117111478853765) (lf 125909316706469) (lf 3260687)) (node (lf 127005875314855) (lf 123709085556937) (lf 15772442795) (lf 109961632350236)))) (node (node (node (node (lf 11074084997) (lf 1638472) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957412) (lf 14295916691) (lf 16175177957)) (node (lf 10403094675) (lf 1466419) (lf 6376104027) (lf 2007219)) (node (lf 10404224882845128286226) (lf 106115691405487) (lf 1008928926708973726) (lf 2089087)) (node (lf 106113677893785) (lf 3837319128084159971396) (lf 8781695141208057757862) (lf 3244349))) (node (node (node (lf 92918464454789) (lf 109963645616186) (lf 92918464454789) (lf 92918464454789)) (lf 11476967565) (lf 9002984002601856041108) (lf 69826438291503)) (node (lf 117108525670547) (lf 100617327796375) (lf 68725718605909) (lf 2023543)) (node (lf 33537319477269) (lf 9371810785588483047582) (lf 141302345375905) (lf 9408965512754617893054)) (node (lf 11476967587) (lf 1794253) (lf 7047258185) (lf 3293515))) (node (node (node (lf 112710479126669) (lf 123158724870216) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 48934106603593) (lf 1144045712696983726)) (node (lf 100615985504407) (lf 335897) (lf 121510733455517) (lf 16577650871)) (node (lf 2080595991) (lf 1613893) (lf 15504007331) (lf 3227907)) (node (lf 125905424130181) (lf 15906611405) (lf 1080992019110461640) (lf 92369177608216))) (node (node (node (lf 9731940489) (lf 131955757547606) (lf 9731940489) (lf 9731940489)) (lf 11879702697) (lf 5973286937) (lf 8892402629997261095088)) (node (lf 88520954929301) (lf 68723570860061) (lf 53332690034775) (lf 17114816699)) (node (lf 53328528793629) (lf 125907840311429) (lf 9003074085041039229092) (lf 3211543)) (node (lf 819750800968704162) (lf 132506252353737) (lf 68727060930667) (lf 131951865233436)))) (node (node (node (node (lf 13221601413) (lf 1867876) (lf 13221601413) (lf 13221601413)) (lf 1044931881915941000) (lf 981902380739747986) (lf 139104127590605)) (node (lf 14161207443) (lf 12550856883) (lf 16846135515) (lf 2023603)) (node (lf 120407194837147) (lf 106115691372703) (lf 53332690051153) (lf 572024230805094494)) (node (lf 123708011454621) (lf 128107132035271) (lf 1908841) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 125356808634426) (lf 92919001391241) (lf 92919001391241)) (lf 129754184630436) (lf 4353854988144777773126) (lf 140203907735787)) (node (lf 117108525670533) (lf 135801968320663) (lf 53332555767837) (lf 974903)) (node (lf 121506572230805) (lf 4362592305) (lf 9445746396616225063072) (lf 141304358904033)) (node (lf 12013887651) (lf 1679437) (lf 7584161833) (lf 3277149))) (node (node (node (lf 918820095555379332) (lf 138551887888456) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 6510288983) (lf 508967238281003088)) (node (lf 118209782145171) (lf 4501284810151336230954) (lf 123709890928797) (lf 8389615707)) (node (lf 10805829787) (lf 55531042086981) (lf 59930162520101) (lf 3293443)) (node (lf 56628003282983) (lf 1712209) (lf 7449976939) (lf 116558433779736))) (node (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 132503030849705) (lf 123709622509769) (lf 1007735)) (node (lf 119307817394327) (lf 1564735) (lf 69825498701855) (lf 68726792364093)) (node (lf 53328528777233) (lf 1026937276964839556) (lf 9003074085041038983332) (lf 3195163)) (node (lf 1384489) (lf 1080987069898653896) (lf 68727060930637) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p2456849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5c33c4a478c2e15fa522c69f05d521c614183548fa7140c28088cc8847108c21247838c52197a3b4c061030e1da43e98782889f185c0ea857e8893112434e844e8f3b1e74030476f8f9a1dba177c1c50be6091a174c2ef0d4a0ba23f1c46908de1f8a423c46908b221c224fc49f09420bb241ec83d108e13ec41d4a438c3a19e2520c1d3043d28fe1bf83b0947b102422c8424947705b405244238d0e108c2b24a3981aa112a2bcc1d50a9e15e251bc4af143528d616282c301ae248a519ca27058528c60f582c2945f17941de4a2d85fe18a43904a2b893a126c2234a29818e110245ec6291179289e18f831d00d123ce14788f28bd71b4439987310d4a17ac16181ef0ca12896198833300d1288e06d810c8e6b00fc04447338e6a1a643994a218d1e1cb250fc7050d0610922bfc57f0d2615e2279c409088513c627983b709e1287601e898894371b6c3824a1985220d4a50bc6af03ae15da50ac1cd045608f2509c22b03852846347869303da19142ca4a0f85262836021821c89ef103c27b843e94171b6c39147a58fa21e92504c0450439281e30c870a940b113422784190a31280e141834c940301f400a8103009127fe35884e9087210cc209849093fb1b844fdc4c50e091ee63dc83b493f31a7421849f789d210d24fac41308f610d247cc2c7058a099447c443b8d5610da219c4330d2a10ea4f9c699058527c6204845713df0d7421449ed808a0eb24f5c683084d27a60ee82c693cf0d744e548cb83ce232a4f2c3830b11278e144827900d1226e139889b00c127860be852893bf11cc4e7476b8ed601824eec38313b7150c2c2416b82d604c24ecc1ef0585275e25f842693ab102421349d387aa15f24e8c5c30aed273e1f28528939b037c16347b38f660ed24e5c5430ac1272606d844c934702744d149c7897e270a4e2c5650d0e10a24e1c467138123961ae88e493830d7421549bf85fe0b0a4dec357085526ee375882693731a8434885d30aed26de06d82c4936b171c2bb49b3852219f24d8c0fd042926be2ea867c935b079c16147b586e615f23aec3b50eba1ed24d5c1dd0b1126a602e8246934f1a8c348836708f610c24d2c25f037608d24d1c1670261228635786a10aa2228438549a186e215ea4b9c54f0b8e25ca4cfc97d03ae086c2bb857b07a600641bd48b1832222c24cec0db058d266e2a786d3071617142cc49998b8e085a4cbc6c3132b1b6c49f4993925e1c341e88930930313544c04991853e0c54176498f894204b24c6c1a1051e0d4a3cec76f0f9a1e724c5c5fb0e0526260eb821a930f05944c2c08300d1260e1b984309303105421c497f8a9e0db42e2857a92fb1acc0eb83790af525ee06c844a92f3182433949778c7a15542c9497581ae01a24b9c1cf0aed09fe13f806892e3181c4b7c5510ae925b605e843692d700ec1b783ac92d30d5c473496786421cba4b2c295050201a23d7c08304ba01a23a9c7530f5e0ed24b1c0db071611324b0c62f09f619fa4afc5430ac525761c885cd0719256e36d870292b31794329826904c60baa497c7110e1e182430c892e8bc3177c2f085608e4f05ac25385188e4b1024220406d873201b41cb467f8e4e19fc392494384ce097410e47158506250a388c7110d221c524abc94b00d2255608e832905d9252e113894a92a70db42ba49518c5e197a4a7c6a10e2525361c584508f631ec41da494b864e0baa4a4c6d10589251e196832f00d1251637886f70e99250e0e68214928308ac178490d853e0474194890c86330c5c18c493f89f61c8a48fc163123d24f613b806892771b5c40d49398d1e1c3a49bc32b058924d60f58327058124ce353843492631bb4497c6ef077924b6481881e92570c8c1928068925308740da821e924f12f42944925862a0b12491c1eb00d1248614381d5043d247e1308068923b073c10d491b8c4215da48cc6130aed245e1e983d10e1524560f7821a92271bac385491187161b4c226490f8dc21c12486c2c512171a6417649098d66241e1b6857a920b079c15082c69207150c2d1856486330c64034490183d623de47b831d11ff1a7c16448fd83ce0a8416048fb84b623e60b1806891ef0c7416048f584fa07ac10e48f384fa01a2478c61b0e1923be20a843491db0ebc1d683cb06fd23ae38687150dda228a474c6b30d4e154c46b843691cf1164472c4090851238e1c585988eff1f543bf48e185060a1c42748df8d5e188438648dd891202d408548db897e11a421548d987ee0eba46bc0b50011235620b80a491a70a4433a48d18ab21ab2467c3090e45233603083b50ed61f543d848cb85860b1c0b680e49193104c22648c7897e23160c085249187153c2e385949183059c04e80e2917f13ec29248bd89ea1c7a45dc4e90e2522e62328854916f104c22348b5816a105c21a48b389921c12458c1a300d122be25787008ee71eb43b0c0610ec21dca456c18f034201a2455c4c50a4922a60dd81fc914f0d5c21448a58c2e15da3acc247048606dc11a475780021d643ab48a389aa13941de48a189a213841de489f80020ed43ab87d10f652276370870291371da43e987909133172c0f7821c912f078c3188586912b12d427b852490af215c22f847110a9215e438846310ad2196431845f10c9224e1b684309123224443f85a9110122462d985a3110d) (ReplayFast.packedGroup 6 0xb125c2c9e306992e0e20d86d701be0a8c22682c703de0e3a5c0c3e50a4d2dfe226844702de02540714b7d94e21a042c24a0589ea149a224c449089a2814355817114b12d9e5b3857493d30a5c4f44b758dc62dd25bdc409087d2bce2fa8af296f3104c2184b778c5e29c433f86e315712dd637288cc96e713ec55c8aad06b60e5a5b8c6870b092dbe05e84370032042a5b6c4d508692dae372871e96d30dbc4b64ab387d62aca5b3c02506f52d961f285c10cc92d8e37784d50e1d2d8627d852296bf1a0c59c4b5d83362d6e147835496b3184c38689930d4215d25abc1d103b200225aac54f0b312d4e355843496a326ec58649198ba224625a7c489086d0bd617a8812969b043408581950189298e3d3838485270a94531427f852609fa492c29f124926fe0ee89be96970e145a4c7750f651dce2c3858503be1dcc1c24b4782c2038a5a2c43500460df25a1c7ab07a22a9a4baca2705860b140fa897496831b5c06d88c8846708cc0e14b3f8542290e1518008851b0a341fa8a42967b1acc1b6857b16771a4c353843696731b0c27d871e95af1b0c21f8ad70e3d2cde13381f6966b1584343842493ab037c20d891088b7116c4ea4b3386122b3a100c62f0d8219841008586966304540aa4b2f85160d52596c0a711cd2cae2648a7e8c83190433c4b298dc20bdc4594b278a8a1582592c6870b112c8e3d985470ead2c8625e8a1a8f971b542ab81f30b290b961b081c913890a6614c82e48c070c2439042e586120b921dac603076a1f2a58fc40b08492c7623b8852963718b439049498642252258cc4c70bfe1c0237fc5f30dfe26f42be4b178a9e17142bb48a7814e229a58acb070ff92c4e0da82c2929b1b4c4a64aed86aa2bb41a74b118aa615f257bcae515ee17f43b84b0f87be14e2586c6af0c261c2a580c61b16012c2e35e87249613186c4114b0785ae1f62582c17f0a512b1e3338ac707d61daa266c499084e1efc2664b0387da14a2580c62111010d963d283648fa30a743e8836495ff0f8c25d85228f7f109c1e28428899b1d743df84cc8a0b12642824afd904e1cf440a4afb8c421abc38944998816125c2134155881612c427c849882a7054c0aa872295bf1b9c27f8ade958f199c33083e3158d2be6373830b0c661c8257bcae50ace0d7c3b8494f929e15f257ac5f30e152bce2fe87b295e30c0439147838be61e0a577c30115992bb618f896495d70bfc1a54ae98c5e1b0438f4ae7812e030a572c5f50a8a158a571c40b0962109a570c62d0bea198256fc30d0e452b761b485c50ae9016602c875895b71bb4306871295b30d541a7831f13c52b5e1c086290b252b5630f860d07792b4e3738301127d2b462f2865093af11ac05689d6959f1b9c49f4acd8dce29c2565c4b109761ee2564c3e707c22ae2563c62d0ee12b161ab8ac387020e5a49fc6c3127d29c63608a7095831d6c3ba8386957f150c2c44abd82d205c42564abb8c361c4255cc4f909fe233255bc711156b189430883bc95670f8c4664ab18be6199a557c7c30a092ab63b98388955717943294aa98af615dc1e9837a954f1a443518434954b19242aa85f092671a4c499493d850a24f2551c29f045607340f381c30d360b1c16180d7064e01a401f828504291f1605a80d30f8a041c49a8aa1807e01a254ec315153e0d2c13c89e301ae2a7254fc28306952a7614f82c1058a1a6436a82eb045607e2530c22b14c20ef245cc3f901111f863f088b90fb91f8623184770fc12a6e23a84710fb92a66224844b0da60e3a54bc6b30aa21ab254ac2a7054a0022549c04107f60222449c6b311252a465478a5504860f5421c4a8f87ae0f4c21c4a8d823a0ca41744a8b853e0cac544c6f705d5242e01b80888f6f09e414487b68fab1a7c48547d18a8e1a323e6c6b30af91f16153841701a2049c05247b7863201a408e82e88f630a9417847ab8d221a8c21b459b8d2e1aac21c45978b2e1a6c2cd412b825600223d4c2430c160ef23cfc471139d19a613486688f371e7c3cd47958f3e1e523c7c79f0f1d1e2e3cf878a8f0b1e7c3c247818f3e1e023bec79f0ef91d963cf8764876b1f141da40618f8a0182000c7c500011e8e3e287aa8e531f3439447798fa21de23bac7d10f511dc63ea87b08eab1f543aa476d8faa1e8a3afc7d50ee90ed63db83b480c31dc4030475b8eda0182000c75f00011ca63ad80008cd31ca42f286690ca5255e14f8956950f11644ea48978d92225a507c5d5141d15e62e3857892d712244b54a118b46257a4a5c29f129524d614f89349243174449049818b9628424bfc6b312fd22a6358898090cb097c4544847908e2192542c3210e820d4a541c62f1503150c2c34a7f93d61c1253ec4c9143529ee369838b0b2527b61c589ec8edf1dbc03043138e42198413783128f3b103434643138e3e19840ae82710f3a0c4a53cc69b0d1e15f23aac755000129de27a8a0a94eb00dc10a4a738db629aa538c62f0e4129be2dc85bf110129b6116823e94d712f43804a698dc229a247dc08311f529a625e870494cf154c0e14a6581be0b1213dc28d04f601a2531c22b05d5298637c82ea94bf08b40e14a5d89ea1c8a52dc4f5088d296636b80e10589295e352873094ab0f5c1ec824294a7036c2244a51808a043a527c29f0df2293611782ea94971b6c3804a49879a)) (q (ReplayFast.packedGroup 6 0x3ae23a851d01d203ac3f5817d01e21ac41ee881f06ea12bc07986d90e250f7635885d30352254c35088a30e2503ce07986b10d72147432c84af096a1c4c4a289311026269c40d84fb16722b7c57c8baf0a4d0dd629284f509f6206c36b847b116e0e041c58b89104106a61b685d312dd03ce35888ea81e3147432c8717104a1d3436d84c50e0a0bdc409828317f903ae38b80eb01df19643a68b9d035103ae35884e90e261a8c34c8931134e0d9c4658439016f02fc02cc0b70011014e16a881508ea0b5c3fe8c390a3a196438b80e9072603bc40c805302ea05e40be80f3030603ac3f580590b0230cc40d86d718062e442f981a90d6213a407887130bae1bb44988017050601743ac41a98cb21d3443840f18d6613a4389893106e627fc4a780bf016e23fa02cc3930cb21c5c41081ef0daa300c4098059103e1acc2e3854f0352005c555859480b31b9c2de83e50d722be41ce839b06b62ab427d8b390882103c5cb405387ca11d428e86590e2e014c412874d0a5213143f58c3516ba289a029c0e908ea014c41086d503de0f9428e86590d6203c42f982830a5212bc38987110d4a251437689310586289c18e805883531b540f785c70a9e2d544b9899f071a273400440f18b7a11d4078838107ca0e6c1cb85290a4e197c01683c509f213fc5cb40f190421b540f785bd07ca2d5440f85270cbe13fc314862d0c6616745b986a900d628ca029c5bd07ca0e4c6198053103503861bc857d129e1544451405388261b5c2c0838f0c5e14a429389510cca13d42f9826d185a114407084af0a3a03c43f584c5104a1ac438986d9126229c417f89ad069600240d4837500a602141ee40f18b02196438b8c0310262b3417f89ad06960d340048bb30e9a02fc00b89ff06f2175a077c5bd07ca0e4c23a82d70ffa30e428e80e90842124c078881b0dae03bc2c08951071e17cc5c189270a52149c41284af09ea111c35186950e252e0e1f284750b7a30e416b87fd05aa205428e839301d2108424980f1103603bc317866504da1b5c0ba817d0fd6300c575c81315d62b32078c4750d7213ec39280eb170103be41086d503de0f941c9843d170630441c083890f4e2d5440f835d01de0e7425d84b101e21dc42fa842896ab171c5aa4c1187360e5c014835d103e171c60848f58c1a1c32239c2ff159d03be23980ef0a510ade35582b708a1005e47a81eb04fa311c00b8216987b0c543788c3c988f019402488f4988b289c52c8068988701fc024821a98830a7c0f58327058530fe2188435004602540044c3d853e26445f282c4987713ac3884c3985a2204261bc4af098a10e405b87ea986b0d341a7827d176530ce2d5862f17a530c605689c6957f169455f48cb800e232a617cbe501ba146c2564c2d8836037c2284c2b87ce149a4f2c5a50a862792614c4fb127e1a0c21f4c27858e05b41614c2580460dea077c0ef1385308e15180e4984310dc21a83d106f9307e0be84c50a5130760f583310585306e10b80170439232e15088ca806f0a1401b8a40935b0a844d64b25964a110a60cc3fb0755305e01e837107552f9604e8be4982b0a3c5134c13858608740218a2698232f5410d4c03853e0c5416181eb0506300a607c62f0bf6168433048bd871629ec45e8446981b18bc59c43058d820c1431b87208cc717cc3314c0b807a30260eb821e880b0f3c2024c078db629c2602c5fb12b5300e5d9834a98030bfc4b0426b869609ac5d94bff86122b325fec31506992fee19186470e5d2fe62fd8bf78a8616842b14bf58d8613ec39282ab127d197632e858697e717ec5254bf18d822a0a5f5c2a317d52fbe2fd8a6a97d7289c5f5806897db150c2d0858697d703741624be9808a087a5f3c043043d264e357861313261c34350857c97cb059c0724be3854207cc1634be1809604325efc109002a04325eec58f071d2f6e264845a97b30a840044bd78006001c0ed407f842e01fc10d49cd854627325eac1d711ff073c00442c191fe0b025e9c3830d8613ec2c286810e3d057e0af898493a7098413281c287b70f6c4e9441d883a025c2564a6d8c1629b24f5c9eb0e012f4636e85f90e0510a621486870ac12c8e1f285228a8b151459142c9851e09f4513806901ae0b225e7c0d311b92f3606d86d708fa23225e5c5fb0e0d2e9627a88aa897312e45d24139895e1c4209bc137027214a25e4c4b509f2148a4bac6d512e92f1e3d08362978b035c0864bc3821e05840854bc184a209342c34bbf8b862ef62a78bbb8d5e15d25dcc247047a182c11a4bb383362eca5dbc63d0aaa29ea5dac63d0aaa16524d4c28713512ece0c5806896b3153c4cd8b3714f5295e3578b5892cf1b444b383210da20d3c1a68a570f5d2d061c58b4092a71acc4a94bb1870610fa5d7c62d15652eb61c184448f831f042834bab8d12162244fc5f9038e227a5d4c38309e52e9e3178842974b1b7c3824ba38e0a1c0c1e484b30f652e8617f817506952e7e0ba810694af05840b28a56973b066c0c58b85944e2e125cdcb870ac10c1e18388cc973317dc36e8702972f18cc31688cc972b0054010821a97270064012821a97230f942d58950971f17a411a4b8d82fa22aa5c5c1dd0b151de604680cc882310443bc80cc97131684360862f13b52a0e2d08a8293bb1b0c31789dc970f1a043804a5794ae) (q (ReplayFast.packedGroup 6 0x125c1698889039a1ff2444c497000a25041158337054a091455a888f0d720b4c40682011106047444482e905e218bc17f86d90e41125e24b822b066e0a9442886f105d60bc40b4820114df30b44014497800a250411583370f6e090c55a88248277300c4128005128208ac19b8c0b0f52208c002894104560cdc609813b11061ff41528c0b0f522a442ab8bfb0386071412185f314de04cc40f83c5104e2a2461643c5985a1ae436d82ff05b20cec525895b05f6282c3908799092e18b45e383c50eb9302e115813b110630d25fdc13b11060cdc3fe822b036a07cc11e87b7059720441658814952308ac09d82930d461a440028941133e220c3fe8bfb152202ec58a4bfb8f6e30b219bc0051282017419b899e910707a4509413b845600144a08bfb133e0ba402e811d027620c610087fc8b77071460e4201927a285209dc82117f60a4c34886a1000a25044cf87b5103e2fec14986f7104e0a945fd82930d221a840028941133e1ed4601805d04560ba408e85bb0276220c412869904020b0c0da823d04da09ec60788228403150c2d88c0b04f620c45fc85fb0401302e121823d0be607142b1488384560ba408e89e3069516ee02e84e70d461a445478439152209141ab836704f607142dd8c0b1106240c4444c0b903e240c5e3888697f70cdc6018005128208ac6098bfb047a1ea40e28821103e208c5fc882497f72fec1158c3498071ac46014bfb866e285414288fb04b6302c5fd4c358f6e30be3fe8c2d85a62052614c7010d021b6c2b18884983b201c406880b17f22022418c84f059620c260bc80b101e301c4044c1383a2251c1224c11854a08ac17582f102d20cdc002894104f61ea23dac1d10c461ed25fdc22b000a25040a587b109ce0ef24a3c60f17f50cde115800512820a9402e8055077a0c644a385590f621be40b48957066e274c134823b0be1302e0b48068980700144a086f109d2300655a87128f53090c30e87a897f7188c1de4bf5904629c44104be584b62f922d0c5a117ea21fc2d6888097eb169c2da88868b43201c40585a110112f963db83368b831ec41de45bb8b7616d42e088588b7722042dd885c978f17ec2b34bc186de02fc21b4bbf8e1a0f5c3874941824a1bec54a894095130c6c5444aab8d4a2aaa5dbc3790b352ebe33d83cf0ce92e762db842986ba11b421442578e46095c38f4b8380c21f3a118c31704620baa5bbc355069e0a5449547b18df21ec25b9c6070aed28e620d8a3896e313043834a13854a155c0e68a1296bb16cc3324b598d6213543854a618d2629824b1c6d712c508ce2ac8232917b1b4c45e42018b5a08025aac6c318512d2e22a8bf49663119c57f45f58d8e17d2202c1d70809038635780e094c31a9c61f499f854a2982290c521133d258e241896293fb0bdc4fe49dd8b4227724d4c61d13512c2e2e28b58929f1abc4a746e98dd22cc2077c28501dd06a635981a8856f1a7c15b49e78b4a279a56ec5d3182d2b6e2e98c0a95571d045fd4aa58da230724e4c6d7139127462a789d092331abc48c4233854a08ca0aac6e502a929d62a78adc948b116458549cd8dae2732519c6d71859287616b87fc93ff17245db49d78c262efa4cdc6af15b525ce3798aa492df1d1c55d48b980aa22e24a2c1bb03f1241e11382ea91ff1a3c34d8aa881cf2f0c07348eb80fa012a471c22f05e122be34c8a448f8f0db421b47a38c221c32283c7c70a0d1e3640b8c331035100e1e584028b5716ac1c185f596e2110a28fc69b0d1e15da202c5d306e2305c202857e896b07bc36a8b54883b0a3c5f343dd8c42091a078c315053e0b0a077c1d314e903ae36b8be480a70b5c3fe8c3905aa1ae440a8053102e0f7407885f301d62064077881f0bfa17d414184b509f60dd440d8b890dae20840f785cd083a238a25ac71f0cfe1b6434186e705fe275c409834b0fd6252c5d9437589f613e45a540ef8be603ac40c83dd0d7211d428e86590e2e03a42e9851f104216a425a81dd03ce161c2c585410d021a1c1c08b390e3e275c40d84f50fd61b5c61680ef142e0022078c81707ba1ae423a86590e2e03a41ba881f0a3e20842d480f1103212d432f866103ba0f8c1f585870d02152438f8721049e2ae225ac6b9096a1b5c40d84fb0e4a031c60082c081e303a407880ea896b14842e9878d096a0024147827d17d51e364d681cf00fe289a290c5d31439147e2e981ef0daa153c4cd8595119612d4147827d144e194c5f582c30bca2f5434b8576896b174c6058a4318250dd640b83dd0b660dd440c866104da12d441081ef0daa1734609851b98362cfa25ac5b30d72197c1f583e30cc20aa42a18bed0b0a28445e081dd035e2ddc0f282ff0f1a0b043d18061018e0e1427f8724883b1aa434d81ef0b9a304a1eec62f07ba208434d86a903de173420e43758d7216cc21088170cbe0f8c1ba871f0d021b8c37285630ac21d4c0098bc686eb148428f837487bb18a4317882103de1b542e6859481e317cc35985d306da0f7441286db01e2241c4be81cf0012105c61b8700883b0b0c60a8c1281e31b6c35380f108f622bc44943dd86da147438b8ad509aa1bbc20a88a9112611ec1ee869b01e230f4207c6e710250f7620a889308f6174c359890712fa073c004841d185e146c18f8165058203ce102834a81e3206c2a78c0d1041) (ReplayFast.packedGroup 6 0xbe450d47ed8fe62b4c3f64c6587a23192636cc6d0e1d31be569881a98db1c4c635c61b0e9d31a628c845097c71b545f1442386ba108c4e14c6785ea2092632c9d70c260dec01289d098c7231c3fc4c6183de1b542e585990d520b1c6138101186d125e2cc85970aaa125a2d0c8730b421fd262fc0ff18b131760598c5b8172002262cc19511f11c9e20d80df014a1c9c5194c1d8aae30725f2cbe5104d315e1cc806d0065315601c821496df036c23e8b6f0011148634b86a903de148459f4c53804615ea628c0810ced25b6359896c91ef22b40fa88f6989f07bc6018b3f058d31360f782c092db0de44b64c4b83de0b22624c2950cf9311e0f782c90439310e1bc81d90f99249606d8924987f0354085491b8d5e075448d4aa18212043c06c8aa0987b06540344c3784fe226261ac64d174130a6310857c983b07cc2cc4c17944a28d248ec1e71239013e0eb804f004d06ae03281aa952f2a5c1b94855982e11542338854982f218c22e8852806b00d40874c118082302a607c04100d1302e0ca810e980700e40f782c1058e146c5ca8bfb91f6041a290c5c70a412fde01c8bdf021623ec01082149117222c36086c310e92c762378b1c974316744ae859496e3172c321859692cf1cf4375896696270a441a64b058c1a15f228dc1ef0a35220658288810b6e2172582c5bd0b662162572c3730af50fb61f6852286e70dcc1de4a918aa61ab2546c3730c4615fa49bc29f126d2a2e04a80c0942318641f88672911728444454a898a9e07542bd4a8383ba285617f82c094231b1c43d49d3836a07da4dbc6a7085a15f2452c1d50a9e229245cc4131171267e2a7861712a5257e2e3895e92e710c4011843492bf153c5ea85211885255e04080870439129625286ac92830d1c16248b988f6224a2dac5b50ac5222603e8046910f008c1d448318e9e1c42417c36d0865203e3108872878714941e1852690170a7c16348098dae0a7c4db480787d62c123c4c197153d0006000878903951ede2ff8b70899717fc26587068f63078454147a987d605fc29340eb858603ac160464f832e0d2a2e0c17d0a4916ee3418ae88b4313ec463441f837607da1e2c0c708890e8606982c686c31a042c343378dae26da197c35d143d0b9e347870c859713ec49f8ba10a4909ae0e28a10848b1b5c45b420184d219520fdcc27188201a2061c1b911061ff40dc80c315120b2a0dcc32f045606e4545833706c22a3417383b90c9e07ec0028941182608041d0822b000a250419b8c1303722a2c546820106c20b9c2d0826b04da208c0e282450be62084330862f104d0e8637e8c2d183909ae115833706c206e454682e704d60bfc1498699054a2c4c11e42e784f61874121426b845606e4545832f05ce208a0fdc31503f506e61b08005128208ac19b8c1303721edc121823d0be618740e2881f10462fdc41041fb84560cdc3db823d036a09aa0dcc361065e00144a0822b066e304c16583a1037223ec61781cd0402091408e8a90837308ac50a8243047a18740dc81fb10150e861658361065e1bf4002894104560cdc609829305d21bdc08e820110061ffc40783030742090c11e861d0b750e8613d8c1686c300144a0822b066e0ef44cf85590f621be408e8361048617c43db827b04b60e841e2865515160b2a1e2c361045600144a083bd0f6204740618972874308ac0028941077a1ec408e833710610d8619b822b000a25041de87b1023a08041978c1307420f1420f880710061edc544823d06c2202220fc33704560e8420f81c5047a1edc40a441f874220541e2800512820cdc115899f065e304c5448315103e0b3c5fc882e878b0e840028941077a182c2f9833704561ec408e82011826220442787b7151208f42d08887038a257a1d0c00512820ef419b822b0f620474100839f85a61ff20fdc807101207ec1b0c1c517f107ee17f822b054a070c4e981fb1516305a173c821180e209a09dc5b503920d845e340c384562a34061827b000a250419b8c13054a155c0f981c3038a1b545458883065e04cc40f88230ffa209c2fd85b5078a0b0a061c2a5045607cc36a8a8b110600144a083371826090c3d480c30bb60b9c3e540c3800a250411582a50aae07cc19b87a904861b54545832f0dfa04ec60986b501860e2c2ce82e792b2222413482c281870e7c1d082a50456155c36a8a8d02760cdc0028941000e107c3568ae5064e0b9c034814d032a030a1d0c22b000a250452a813d0b810e7e115833704861b540f98557065e1bf409d800512820e7c52a8bfb077a1be42f289570f96167460183a11171300e002894104560cdc60988830f520e7c52a83bd048617942ed87ca873f00144a0822b054a155c0f983370f52090c36a8a8d151604ec003814b029e030c572832705ce01a44ac87cb0b3a0b1c06d80f9071a0e7c0444ae58daa07cc1614a8991061ff460182a504560cdc0028941182604ec19787b7047a071412185f315120cec16c8133103e206441385b51852256c25b84c705f61e64572875c980700144a0822b0f6e0cdc3d4882297f729542764be58d86206a4b9c22b066e090c0028941077a267c4b98be495230f5c0a54a5b97122ba41c08a5a91131be437b8652892f0974329432f865e20943788c1110450cbe24b82a504561bdc1758337065e08045448c2e892f)))) (q (q (ReplayFast.packedGroup 6 0x26a606d8c6d120a316a027c045191e174c48e8009135202e41c88bc3009d323e06980b3021526a662e8c6c90ff04041c78449135221cc43f885909f6117c646c5af07060bba4d4cc2f0202317c31089a90e9e32324d4c1d50ba224844d48a4700720dea646c8df0e221bb437784eb07790f162a885f085df0f1417749bf8c5e2fb44df896098d70fec1d7444981b6112262fc6b1017613a462f8aa718d505660ac844098db1b5c06d844918c6042c636838e85e70bcc40941bd853e1b5c06d8413101600240de8c1899070b4c4024c6d80762cfa03ec29f02160424640807d00d1318e36b80db0216042403e88f898bf1ac42748aa70e25306637886b10d59300e03985268f8f1acc3e34bd98dae1aac14f844b102613d45784bad8a86168c2c441018202209a5d3c1cd173f24f410a4b558f1a208a0d5c16303560cd2541c2f30fd516862d088668e4f00e40bd827703a610160f582148203040440e404f86e2013c202827f15b50406080881485df10fc34186870e462a0c2c4417b807202e42078107031201a2080c17b0202114c39382ef018e036c132c2651042205c5d6881a947b31bc514890d8176103c49a890d065201a2486c40f121a3242514c30710411fd613288410fea1c8c1808837175a20ea3fac6830dce110441d472789122062177c17b05de13ec393881a85df0404410817b08a60bbc3938307902e1fac40d83830b5e06045e986350c6e2d5427b8c2b07860c1a393c47d10310bbe080838f02f630bc177848d0176103c6378935121a01a2207c03f032a041a177c6d708fa241462e8c8f053e2bc441c417b820220840bd82ef09061c9c40d84fb1806317c61780450906103c3fa8a29020e06240ca8c9105fe0aec47d8ba7043928a60228c5d03ce23f417f8ba7039a086a3fac045126a1fd462e810710eb062461e47f5926a079c47e82ff065201a45078a29141618bc446440f920a1fd2177c17b084230bc080838f091a1b5c06d890505de13d42288a330d56002420787278fd6209417c84bf1435103e05c8c8e85df30bc210848d0dae036c482845302f604041c7887505de1c9c64684bd097e103c3fc472785461c9a177c0db17b23254177487590120bfc41eca0b10490bbe5058c6282f705ec06382ef09060e5663d881a868331ec43a426589f6206a0bdc2ef0906040422982a901d2099440d882102f60d040c2c395103505ee20484fb072a05ec0c284410e4619fc31b8c82872b13ec1ca426584ca30bc17780450906114c51e82ff0602306441d883d081231b425784270a4a029c5cf4c19858224346488195192e041a51ec26505de120c1c9810108a6306443a8a3d095e31b260cc2ef09063064637cc6f1025306661782ef008a30640838265090624d44868c93192f1a6434f82bb05da04fc6364c93903601a45078961104530661328c2f05de011424181950312324415d87ed174e30623f6c93500d109961778483185e04042298265053e317c40d84fb118e1fb262fc2a1054630bc0228c5f18b6041a62fc29f185e01142418101032a06246488c5f10420bfc5d3c5d5174e13ec41e8aef10ed324649182c098bf0a7c1598c19866a096c10e4ba78baa1c8c33f86e7174d09962418391008a114c16282c705fe079c13287f51036208427d8c5f020e029c46387ed065201a44b088e70fee0d5c2ea8c1898bf13ec0ba8395872a14923facc5f18ba041a177c421091a036c36b8101185e114c64882ef014e324c14f87f5192b0c044094c93884204046178c9105de029c24680db0dae114c16282ff0feb0e3c3fa8395084d1fd6203868314ba1142177c101185e3244210848d01b61b5c1c7845305de1aac15182a108a213d46468395897e1faa177cc2f0842123406d86d7058a0b1c13281e703ba04041c787271922114c0048039020e05d40b188f911f60cd403580790de2208440b85af072a12bc25f8c870fea0d7448182ef13cd0e56292852909ea13e427f83e108a2101c21283950b12162c2a4863711993246210848d01b632445ecc0b301722f6436b82c703ce0022648c421091a036c36b838f191e1aac15182a1053e114427a840f801200e40838195031201a40f582c105fe103c391484190822bc63738af0991b14940ba8c8c991f036c36b82c718be1c9c0f38c8d820e00e40044c8b8c2e09ec1234945853e0bac161825f128932263bd80cc990f1abc389870f0c261d3a642cad310251fbe1c187ee98db1a3c34c8c6c98d731ac3874c8396ea1dbc3df877b0ef1320619382c104be0baa63fc61907792c463108b1098fb09a45d04c7b89f62912601c0c7148928a6390867f0db613ec43c4101902a20746178a29104e1fac0c08101102631bc0c081ef0daa114c06d847d090627345f18819102e002425f8c030b96273c411410183de1b54229829f1016309c06d8101186e206c41184fb18f2122463b4c799702205a509c1ef0daa0bcc4098a13053e202c0fd80d317f703bc0044a29985e209c0f786d508a62fec40d84fb15a631cc40986831452202a63bc81918eb13ec5228ad3018e202c4094bfb83de036c4e68c4d17c62fec0044c7389f607bc36a893f0e3e0bfc31482c30d522e825fdc1d3017200e45fd8214985705fc6154b7b89f62dea51ec4fb127e2d5451e85230dc61b941c383c1169131c641287eb098a) (q (ReplayFast.packedGroup 6 0x1a2582c39f14fa0b0406b80f9173d29f636d8a7d016622cc3f54a7d873e079c00480b914fa1faa57ac4571751276636a89d885a70b4c3eb4af18e2e0cec02789f6803f007c1bd4a5583b2322a524c6170cf9290e20d80df089528f62fc87009453180438049f785aa1f624edca5507b229241318758937f13ac4df47bd8c321c421f6c76115721ef41f649bf8c3e1c4a4d4cb0d18ca275a4acc611045e08fa4aac35f085524ce25d83e30a5124562a88576921b189438944cd8d061b8c26648ed8dca13e439147e388ea1f8c3ef48dd817a23a243fc62f16f921a650b837a90b7154458248578d6210545b64847859a2042420cb4516f1178e31a85e2906f168c4ed47f588d216dc211404f902a0b34027451f83aa147a027c04f1021112605a844888bb13ec22e8b2288870bac22182f08ef3155c1528c18827b18bc09e475f972e2dd439045bb8cfe1c8c3728b96819f102420680ce8b4300ec013444382d204b20f0c1e115010c1e1c0858885eb23b401283ac857f007c1be42658b32164c0da8b36846701bc60141b98d1a1c6c2c340b19842009421b404f809e209a046c4090706110c21f8427084a056c04680110ef202c43af8776830b1abc588413d8b0e1a04574404f809e2072080c5bb0881013e40a804f185e040409e830718e2061436a82f5018e06e42d0881a830b211c40d8185018e16820c2c1ef0daa31345f182c717ee290a09ec04f18e2013c0c2813d0373117c40d413d809e0614617810103721a3c34e8265017610d421b84af09ae04f401c804518420dcc41b80c701a60afc3fa8009039e08ca41bc90d147a319c27d8a1b10f104f634e868f017610d4647810b1786043c06382bd057e04f43ea87f517822e9c0044265809e06146178101106e00fc0228c6f04ca031c49a806903120ca408488fd18b920de0278185103613ec41b80c7148a206241bc04f030a06e408089bf18dd06e60278185185e04040dc82f5018e035c41b803f008a01a462087f4906f0bd406b80bb021e06540348c4118dd0bd605d810b0212103c01c8b3f11f106e640d84fb104220644128c8d1642205c17a8045188206e441b8c5d01ae30440344837920a31740854185985e040436b818518e120c646e8448809f013c40a4449817a00221a0c6b113ed013e1a08449009d168627d84410d0631ca2b7c5c717aa2452224c101185e0c1c40d84fb0fd606045098449053e2bc4409444983de1b541638c270586034c2248039007e0024034855718f9112636a81ef05860bfc613845f186e208c63c85cd043a09b41a14341820230bc027830706821b5418381ef0d261a5c3488ba1184e0b0c1348069066a00fc0ca8c37021e256432988310bda04fc178434183de1b541a080bb09d227dc49986ab1742309c161826900d200fc605434183de1b5463b881a860f07bc03ec6d501b62734626890517ee0022027c04f0d5e1ac43478697020201f440f8c5f1042168c2a180db08920b1c1c089aa80fb013c358868f185e04040c28847103613ec1c886b10d1e2b4c03e8045060e031c06b8a45088220e43418c4100d221a45748c6b10d50c1e347869718b2043203ecad3035613ec35886910d2e0c1c434884110b60d041ae80c712aa2cb403e43078d1e1a5c35886910b4630f417780c707060b1441b8329064e01a40bd807d007e02cc5a641ab8d5e207a0c2cc6d016626a2027c1850356013c36b83910d3230bc080856f09f6117c41087eb060e150c2d18181008a149c29283df095e0ebc1d485d506ae1d3c57a85608adf24ec02741bd808a15ba0c2c1ab009e1b5c1c88c2f020206140de8045103e15be1b685d3075906f636b887e830b06ac02786d7072230bc08088470b4206f402285d3075a24741b8800901a604340ba8185103106f640d84fb108e28a20d5c04f0d3a04044fb81ab037a1b5c410881b18de13ec36b8847185e011434c869f18b6255406382bf148a11043418ae910d6175413f821c837b1b5c2b741ab809e06f40808c2f008a323c34e89f70dae1a6434d885715a61a6c61781ab107e174c48d41ab89f604046178045191e1a6c62d80c7057a29143ea8867024a174c56a81aa837b0404027869d13ee1b5c42a8821102e206c2d781bc93ef02ec4fb4c5b985e040408681950d321a7c4aa87ec987b2914222838310a526fe34c869f12aa04346408c3c90af21cc64384d909d60ef4306870d0e9e17440d5ca17123a0022027cc2f0202013c42b804518b606ac1c8882110361fac27d845f030231bc293829f07be26fc1d78c758baa208a635c5d518d5317e40d84fb108e20645d6c8c70fd506ae6178c5b01b6040442b8045021a06ac0ee804f08920e045d688208357202c0d582c098b730bc42b80450202323c4d48c5f008a323c40d881909f631d452281e703d6031c4c3c17b0011215e0278101071e11242b7c821102e206c42b85a3037b0e0c27d82ee809f30bc080804f18b606f41c8881f008a174c48e83af075a0dc40048b3f01a6043404288f8837b0404636881f008a036c0868987035623ec2b78adb11ba06f24c3c04501b6043416282c10d562cfc0f5844b130e2b6a2b7c5d3008a036c086829f0de2202447c88fb010a2b6c10f83b1018a15bc04d86ac98b704041c7844910ff206c183c4fb1042215c183404f985e040443f804f103d) (ReplayFast.packedGroup 6 0x30d2169c2d310060b5c3ed42d385aa0b4a027c1a3115a013a52bc6bd070616bc2c4463b970618ea48ac60f1229290e3528736947f0a8c532499d86e62672514c1ef16e1285e0e7821693db1ecc36f8ba28ac72e1c2b145b58d0216d20d5c1ab104927a60568bda87630ec44ae83a892ab12ec4aa48c780860eaa44fc1c70ea921f62d485868ca313d446345ed8bda098c32847f98816109a271c7f909c621f22b2c8bf0a8a159444f856091c71be447149d1838a240a00fc3d5003d26fe5b38576936f173c52b499f90420e2c40d48bf896e2c7a03ec8190d7201f2230c461117d10c6218836786ce0ef24cec6150ae91bee37d86ac926f15242c2492d83ba2fc202cc0590869249615f843280b325cc02c491b8e3a161a48bc55116e5239615f837d07a6090246ec36d0ba6242446e8b3c91b30de405e84329167153c2e189d10aea0fcc458c02500111ca63948c88806b02f401a45ef808a00e461041c18bde07042ad40fb8d7203ea457c1af00010cfe2e3833e8847119c21146c98daa311a2d5c6d50b55078636481e090d3115443448a58da2305a423c5cd108d22863a38a56830b07440c248878dae2492302c6b30c0904f6360813c90ff1b0443f488188262dba2d5c5c7189d169e36385aa83c3169c0f048698d862dea42dc6d51895211e24189ec8f631b043d848098e822dda048c2a301210cf6363833c8fc712245b447c98d8e27923dac47b16811dde34a89b68d1b170c45246638b8e2a22309c5c3133d18162a987b48a6f1b5c52145038a3a1f8a22bc6af10b5107e368893687e71b5460e42bf87aa0afa1e4c25f083d0cfe2a7891a860b00fc10a42f98d5e26fa177c0c709e5096e3e4860483f7131c51441b78dae267208dc60f077903ee16a807c81bb175413f808d03d6085a048c0dd02360292046c5d504fe2f9c034407d908e06dc578871708421f641cf808d03de01f440b848b0b9a011410e809101a6035c2b780fb01b6096a07dc045043a09fc24586128123313447d810c80fb07bc07d807d01f611b41c981ef0daa2bc440d838d081212d440f835d0b6e239405380910dce204c14f8c4103f622c40d8c03f021d03ee236839303de1b54578848110360e3420484b518c2207c440835d11ca02443738813053e202c0fd80d301de29f2048c1ff0e4218a45d085410d1a159404881b1001e0002046c39f0fb206dc578882101f61b5c1c8808d102e122c0228457104618bc2d48a710d021b9c2c381dd10260cfc5518327110d023607d86d7103611642048821073e06dc5788421072616bc1c18c8d10fe0bbc41183050e4218d404688250a6e207c1ae89e7084a0f24457408d904206dc2d780fb0dae206c22c838305de1c8431a830510fe208c2798c8d0a061404347869b073e0aa417c808d098e22bc1ae881f0ba21dda07dc39f0fb206dc57880fb102e122c02283f301b604340c881a31162324447c81eb099b2fdc59f43f3808a2bc424588210a3a108440d839108b2115c411862f14e2301c37388130cfe31044438663000e001405380c50266133207dc821073e1f640db8af1072611b42d7838f01f60fcc40d80db13922f64482841b001222cc16343f387262bc42108409070621fc17784f310461c840638629120a236440f85d110121fac17c83f29013066462e810881f716bc2368393073e1f640db8af10842120440d8409070621fc17784f310461c84063862911b2207c2e880fb07e720943a28b01125a228450b83f30ce503ee57887d90902206c2368c8d0a0216bc1c182ef073e0aa417c87eb011a066407d84c71011184e4a186530cc601a41dc8b9507f228fa12dc04503de173410e86d517421f2c354800905862e5412d86628a6f1a64347869b0e8a1744309892d122e21a2177c6810a6e0bba496c6af0e8a174430988a10ae90fce1f9837a91b3150c55f89e90d1922ce0f588b117bd22be03687d28eef0d5c1ac857b0ee222bc0e7877690130e7c3ec82a9036e0bbc27987210a06031c31a8905020e1dc401c87778eee002404580cc81f703ec05c80b3120a002238cc6db0e41198e24588b10212043c06b8c0e8a6f1c642c244578baa236217cc2f911650cf62048457176106de1818811067a06dc3ec433f8582034c1cf881315462c44180c1d3001106de180881305fe0a7c1cf8809160a0b0c36a83910582035c06980c70d321a3c40d833f15e220844128459036e2c3440b848b008a043c522871d1622071449683df0a6e14cc1fb870b0cc6208a496c3af0752174c1ab892c961b32342d783830e3a17d20dbc0c7073e2bc405380f701f603e40db8215043609fc2cf88230c5e2914543866509ea12bc5874b0585fe0c04409839f1012206c57881dd03ce07bc0f58391110e208440b845915e9221e458839f091601145e2810f021a01a404a83f9110e002257acc8d0b5e0e0c38e858a867b0c0c408830110260bfc3ec839f160a0cf416080d3115e29f65518008915f074c1cf41b7804200240db88ae867b2c143ec830110260bfc1cf880910360cf457881ef03d6081c4588a7d15e92c163ec830110260bfc1cf880910360cf45788b051622079c0f781eb11622c34004803915eb041c08780c709162bd2588c2c101ae034c1cf8813154624f462a800895eb208457a8816961b0a7c06982c5020e1a7401f80a5024e))) (q (ReplayFast.packedGroup 6 0x14f440e45398a72207229dc53b103914fe29f881c8347068c40e41a7834e20720c6c18d103906460c8881c8327064c40e45098a122072269c4d310391346268881c899f133c40e41a5834a207223cc47910391206240881c88ff11fc40e448b89162072299c533103914d629a881c87fb0ff440e452f8a5e20721fcc3f910390fde1fb881c8a5b14b440e452b8a562072287c50f10391446288881c8a17142c40e450d8a1a207226dc4db10391386270881c87df0fbc40e473f8e7e207226fc4df103906660cc881c833b067440e474b8e962072298c5311039121e243881c89bb137440e47458e8a207239dc73b10391d0e3a1881c833f067c40e47498e922072242c485103925e631e897898c31abc30f8a7498bf1d1c1488b2c98b71a8c37686ef08613166369838b0b31315635981d51061313e1488a0887c30f84260852891d30db424488e88b6b17ec2da8700922b02645ab891490131d044044c0385ee1c124d8c8ad03d626c448047f998061fe2626c6d307162dfa625c0d3083d311e2ea8be887430a8c1d04c3d8daa03c24dac1e9136926862e989a0836306840d8480990120d340d0892a917b173445e4c37834225d261ac5cd008a1b22514ca29176a01141c64a0f83de0a445078a27167923761b686b311ba06f40e781d7072200242098c29816a10da60ec54f0d592c8606b8b2098130c245384bfd98122cde0c7896491330e2c59b447b88f622620afc6f117fa0c544c8834f04fa057a218c6b1114610c260cc6ed0aaa18f42f84c178b961d1c14886090c7a19d260ac8ad0219281e3a38a069823155c36a82a10d590586253838f1799038e071816d02c20d42605c31905d93026576834d063a22b2601cb3d007e289a5faca2706a52636190898c97cf12bc4b748f58d5e23d25f1c34511e62e2e06b82c0942b18bc2d4838317162852516c34b05da047447947cb83e61f2c51682c2930b0d3c12c816113092f865558b2d031e278a5edc28f0e69030e003822b0185110e20986d30d59030e06184428c9f193c0754bd984b207da24fc49f07792f1659f80db17bd054e27f81530a492f0623d844696831b5c4e480db090231a2463c5d507f6231a50ac3830b5e18bc2d380c7142a21fa2c0c5cb0daa07bc2cc42018b0208020e0c581038117b62c085ec90432d044104a6594ca2082418c831104126d64da8820967b2cf44104ad18b022b42514ca29104125de4bb8820916722cc41049d993b2208225ac4b510410cfe19f88208ef31de441049a99352208224bc497104125162c089448adf15bc410426584ca20823dac7b51041284e5098820977b2f8c410485b90b62082461c8c31041148629088208a37146c410468d8d1a20825dacc371041222e2c0888a9747313441048f791ee2082331c66310410fce1f98820908f211c41046c98d9220822d5c5ab1041184e309882092bf257c410494d929a20825d0c58117e9220e4418820917b22f4410496392c6208253dca7b10412e7e5de882096172c2c41049ff93fe208258bcbb51041275e4eb882095af2b5c410497592ea20824eac9d5104129d653a882093332c5c41047cb8f9620824c0c981104115e62bc882092ff25fc41049119332208244cc911104107d60fa882083db07b441045918b2220822c7c58f104107a60f4882083e707cc410438b87162082322c645104116362c688208c9b193441046498c92208231ec63d1041192e32588208aaf155c41041ef83de2082366c6cd10411b4e36988208b97172c41045c78b8e20822e6c5cd10411b5636a88208b8b171441045c98b922082432c58110c907e62c081f883fb16040fe459d8b3a20822cbc597104116562ca88208b33166441045938b262082448c5811121190e32188208ab716042ad45558aaa20822a7c54f10410e462c083908caf160432b45d78b02175a1c7c581071d1fe644c88208b87170c41045d98b02176225bc4b70ff12e1e0c1852897071a6434788f18e8e23c204bc09702d52df617b889c931f011406d8a23120222b232ac6f1153a252c45642018776110c35485f1040219541748067131d2dee0ec857c95130c5414f82ea82ef0f945e4845d09f6130c2938c2b02ee2e5c544866496ef07546144b47915a03fc48041bd891206f2511c48314452aae1aa834f05120c62542c2a5062a2d1c4c8498d85221d0454286d1131a22b455588a496e700e46044a1783ce285a5b8c41308fa10d245dc6b111752dbe2fd89ea92271ce44894b6d8dbe12cc38048cf8dce233a5b4c4c917e5278625f89e096cf0d5460a834e969b132454343058542079c18288a4968f079c07546158176053a303c6070c2a0ef25a2c7470e192d062e4863d0ce926d602285cd043520c62a789b4894f011423e86d701b62414418810a82d7129c0b54b3d8b96146c4ec4b37883603542264b2d86aa0d340d0831896432f7c5f049f98d1e27e258fc0f7012a2d1a588c82505ee1faa080c6c30201180e31881df0b1509c6373860284c31cbc13085f084df09c413788cc947b1b7451e4b0f87f619ea586c4fb08891f5607587d4960b1a4434b8317120d264e1d583df0cc924de3a389928c5718ac49b425386160b7c12987208133025c04c88e295e3110421f80cb15812a2638f867f049e2dd253ec1e7174d29262e88a4881cf039c0854a6583da) (q (ReplayFast.packedGroup 6 0x39c3ec87fd132a209440a84fb072624fc37386e50dc6204c62f882310d20e1c3d38aff0ee1039e07384fb0d7e2064358883c81cf0b3416782d1055220643ec87fd102a03fc073881704630b3440a82cf0ffa0b443ec84fb08be1afc5998997127e19fc40988250db21a0c62f84411046032c22e85bd07ca05dc5c08633095e1da438982331561039e21e80450912039c05e8009020b07a438a40ff94ba209416887d9016a105c1668815059e1ff435f84fb020a03fc1298817068210e411883d30e261b6449f4341895e139426a845d077a305c4114253808a12240874231816a105c00184350872122419f837c820b02d420b800309d2065c1a086150872052424483d50246094c1be40ff816a105c00188ad031e09f40f680ff046210d421c871309120414547837d0b8e0872118c4e509aa1c8c1de86e710260a9c11840ff816a105c35286ef0de224c40978b4301fe029252ec6bf132901c6038852294631d2c0d28352846713ec119484f8e922d9c427819311e60d32510c29114421d2c1a64a218e96213a4f3c75d155d1f0e3ae87c291a71d2c469465b83de30f2327c3150c9e264231dc5d31211178636b8a271462311229ac74b0a69096612c81fc84ab1d2c597406d8706150c1ae833d09e61f242c289e700da0e5c0ad82550bc2196c31d4a059446036c02788f893af013c03449b9899210aa4d7c2550c75266e06980b3081e024403449378d621374385456f8b56034c2b7419d833a01a229ec1930a1e14f2462c4f50a1a11c446249198dae134424d84191456114406d849291cf118c27d8af091b7069c1aa484f944e069c5b3484b850e26ba415c3df14091e96123823f00f2247a3aac3b70776189a394c2f712b509ee13d86788dd3064c0d380688a6b0ff429a8bf48d9f175462745d98d9e1434398457595560d340d383188ae713442a6c4e107790f6e0318b20877f036c0d2810d178a0104513833685f31acc48b8ae485bf10542678892853b104c369838b178217246354253805e266c17c83bc84470d8c3d287b28367288438640578c52164a017c057036600bc11181d51005088e02b8c2c836726ec2b9813781f6206202bc6ef0dda0ef431083db1376015c2ec81ff0ae600bc34c86a510320b3c40881370366031c06d839483670b1c162831d109504de58385d880af17640ff86210dde1bc435286af105624c41df83db14ea205c09b87eb09d62c544ba819700ae213c0a741378de2204c4dd86b90ae6206456f84690c4200bc0e286eb0dde1b6434c86a30d4a1a8435784bf05ae1ba43ec897500d6018c0d08575015602bc09b81b30d160a74212875506ae1dac4eb8af9104504de09b83e510461d1c56c41b384a61dac46687550446153416f81b303ba1ca22bac4bf11b62a1c1ab85751035213e031819b162a052c0598130905700c42ec4575905615d2425c1b503f11ca617f83090586204230fc4b503de27341c645d98ffa075401743e9944e0b121edc74918b50dde16887fe861b069c513402f8ae61bbc37683bd0d5e1a8456a857d06d215dc1ed861f13760ddc2e185c710461ff40178031859e2042017c6f110261ae440b88190b3e2be43fe846d06ae1b6434c86a30bb2206c017884b0e520fa41868399005200c43ec848118c90c361c08aad08a20c3452e47298d321a8c1cb839d070200c422684810fb100be57c8adf07ca0e5c1ce802f1559176640b88190d7211b437786ed077a0f441ab86f10d321a9447380a70bb21ca43f545d9902e167c37786ed077a0f440bb87490e210dde37786ed077a1abc3508ad50afa0da440b8573103226ec2bb846d06ee1bc4409861f0db21a6435289370bb1212e06d8b068bb3205c4118ba10bb20bfc1848811135a0b1450a800901be206a394cc3b029a053c4d1894082af055c394482b836e163c5a0461f8c3e29bc30f8573137603ec641461f95de1a8448c857313761bbc37686f10db21a6435783bd1096213c30f857d137220c41bb8849105611b453882ff142a26b44268a3f00112bbe35089190ae626ec37786ed0de21abc07d83bd107221ac30f8aef106120ae41a884f181220aa2b9c6ef0dda1a8435783730ae62b542be457398ee1ff463985731262139438886af0dda1bbc1b98c790d4610e44dd8c2d0e921d1c4118c7d001202d402987d898fb1bb43778373030931e637786ed0d4600841de84e5087131de35786ed0dde0dcc3508b7698e71bb437783730d4218845dd4c6d826603025fecbfd15d912ae1fc83a8894b19b463644a389461292254c4a909561ab253fc469097a29fa638c48114a531be1fc81a70a7931b6288873298d70fdc2428509071627fc1b383a698d306940844c65834a0432420c4131081254e2e2854f12a5316e2708710989f0fdc33e4bb18d721c7a57ac6c115e92bc63608c8c942b1b0450a46cb8d962bc2129c6e704a526761db899c91bb122446e4431890a10c2586c6c7176118560cb86148c0716b430146c38d862c325edc5d5189d22662418898919f06845ed42718d8a09c240ec6c5119d1d362428c5a809f0194027444f8ba2113a28ec51d0e99123628e848c89271474249448f8a3a123a277c51d09dd13b628e84ec89231474248474f8a3a1d3a3a8c51d0ea1100628e840087ff14741ff45198a3a146228bc51d0a2d13c628e84f08a7b) (ReplayFast.packedGroup 6 0xd1215ec1e718ba0c5419082ff01ee209c40986e714e2208c5108747162229a441240f3803607ac45680f28423084440c84730036074c15e4473803606d449488f3079f0c7c5c542bd89ee0022108c01b0422074c15e8bcf0a4d0af600d8211131e17542e981d30412218c4358867057a006c0e280f717f221b432a81cd107200244b380d310de11cc16042bd803608440e981a502fe034c25342118036082410880f7057a0f3c2b4852703ae008400e85d7072a263406d886f10c6239c0d28a31021e289c29a87348ad303dc15180d3139a0b044a4886305fe0c54437883911ce1b9c5108a7110d5156e0ea85d6879f0f3c27b85278012145e0e6801a8a0f2c944d785f4857b006c42984f70a0e00240eb82bc8a0f006c0e782bc89ef034c05a8394857b006c10884f70d1e1a74283839501620af45a3834a8a0f008405a84a689ef006c10483a109e70f3c253c1cd0011128e5678486879f074c00d43cd920230521cac901115a041a103c01b040e00fc51382c0868b16a41a243619046174440f411587061b1c5928b0d14ae162c0ad86810c620b843b081150a0d0d16317836114e105fe022848b0219006e00d8b6702fe26c2164c463070616bc35d8b24841b0ae41a540e7807e0ad200dc01b01ce07ac456820d021a00fc10582b5944e0d2a106c0e703d622b406b82b911e60d2a073cbe3056a085200dcb4708a603dc00d84810e861d2c24584870e92039c1a582ff144e0c5401f8215043e079c15c859f020e029c1ca82bb18ba0834429886b142a21ba106cb4d041a1fec43f87f6857721dc43d8acd107508365a687ee81cf006c3a4848709161d2c3a18481168e114c16480f711e60a3c5f1834501ae28d40ee820d0416041c253869b0d1e029c0738c5311fd039e07b839509ee149c5a689f109e6221200dcb470592145c00d88f3051e2f8c06b85e103ce082c08384490919006e07380f70a2e0e3c5a382c90696289c18f8321007e147410a821f03ce0ae415d85d7020e00bc357801b0012026c35685690ad6253c05a848d12322d0200dc0230036242c1ff83cf079a253a073c51701ee2d1c164829101ce20243a38a27063e00fc10a821f03ce0ae415d85d10ce2041c39a801b11ae0e3c24686b50012026c5198b410776156c25145178a2e0a44623451781ee263c1c88489008a2d1c22982c90aee09b4479828f17c60d1406b88a5146a07740f3820d020e1a6c34780a70a2e21dc43d886318ba16a431787f3132612fc4de4517814e03dc19d85170b52224443589690af5145e28b851c8aef263c02280f7168e0cec1a58be9042a0c842cf85d303ba147429385178a2e2bf2293c8770a4e21ea29fc51710ee149e5f888728a2f13ec09e882289e703dc35d8383142a13cc3fb80c712020b1447e817b0d3a266c00444f790ba21645f888608987126c28b44a7866e114c4a482c10a3a0774243886f10da214c43588630db62bd453842c985920a0c10a89b105660d2a1cac88d111e217c50a88788603008c59f42c98d3e0ad410582c8856b00fc51389b1069503de0f7885b01ee085401c803f04272cfc4ba40f790b603dc01f82130a3625d207bc1cd03de03dc36a82c701a60c0207bc2a1054603dc0d08395056a041c201c02100110e5607b81a110b60d2a07bc85b0daa25d451386a90d2e1aac15182a1174622c406b80db00d229941a580db018e1b242cf885b0ff230d40d2819701ee2d1c21b882317ca209c42a83950fe2214c0bb886287ab074c10a43d38866100c040810e837b011425381bd072215ba1c3c41700110d062ab81e918b10c4624283f70a7d0c0e3a58a188557122c528427d8f721e6c17d423380e21da42924231859e2032073c2910695032e073882501960c0c40a830910260bfc27d845f0e2e0b3c16887fd0fb208c44118291069605d40cb88ab0fd508c632c851d165a0d3c0bfc27d115904064118b011689039e16787fd01960c0c40a845f09f6032c17f830306120b44167810102fe039c1a0417f8fb61f5c1c387e48203117c35f82ab05a20404065830f06220c0c17f84fb0e2e1964118823300e20fac25785270cce05d42f983d3153e032c181830908be13ec35f82ab06220c3c08082d104620fac293817f0466199c2f986650e360b3c40087e90de222ec5a5880487a71d3c38843878e8e0a441a8817517ce1492155c2cf05a2032c18483030d7e0aaa1a0c801106a210c3a38b1285570aac27d845f148a11144098381070e16f42d980fe855f075c4d0407180e21492156c54f0aed08c627d823115821b2c27b8b5f0c5a2e5c55983c30a46130c3b4423189f605dc3b48b808373177c31c410185a20b3c11881010812032c184830309f61afc5228869055a0abc1a081b90b3e168c1c388351086228441f43418d02160c59c4101819613ec22f81010b520abc09e423181960c0c18484fb08be08c44098341070f1f643fe80e710290d065f882af020108c640987fd087a0e443ec881501fe317c6198822819724fc36d80cb104903fe40c87d90ffa205c0de881e8197032c16882cf059a1f643fe88151666258440980e798be208a065c0ff102e1afc16682cf05a2039c3ec87fd132a209440a84fb1696291459986d90196204c62f8823166211742dd84bf00d61fac1188319032e1a5c51640ff8d7e117c16682cf05a2))))) (q (q (q (ReplayFast.packedGroup 6 0x26b40488008810f035c06980c7020610f408980450ba615bc48e83910012075c04389230435044e35e843d071a205c5d484b4819b20643688c7b104d024608186bd0072206422a800b018e03a403e88270da22a94352872509ea1cdc027c25d07a9002e00588fd058207ac02787eb012221d462e8112809f040c0058ba30d8e10f416081dd11fa033440c8455025200fc0b08113009e042c04186d1058a1a9415180091032123456d881f0b46150c2c386290ca21cda094c12902c3029c0668819097e040c54388188253002c64880cd02062e8c36382c103ba23f421e811302ca083436888a50d521a5c35282a30e6e0024314803902161234157881f0b462a02089c103087a044a066c10300162e8c36388fd019a002415180b5058a1b44413804f024e3212027c03f009e041a066c1810206002c5d186c70582077401c80bd020e042c2298489102e16bc06686d1058a1a940948c9100f2055c4f2881e82af0de40eb802682531b442d7810307061b1c0b287370c52162a066c103112a2e8c3638827009e13ec5e98c91078630ac31b863502a22332005c12903d6079c00580cd012204cc179841f02c2000c0b840918fd6082c0bd80b700d2002420b8090819b002c09481e703d6040c21e80cd0fd621d462e81138212041c022848c819b0bcc20f820c801704a40f781e7020605a420f8a251026082c00588190812115425f80cd084a29a44128543103e15040d5835716ed033609481e702d22894105800b103212fc0c081ef03ba040c40c84550812289401f86c7087a0e4417f8a57102e0d0c212852906ae0f7c46383ab1046167c32e400b8252079c0b48a25041600fc20f881303de077417f810301d20aa40668009001602f40858489102e0b240ca811302ae152c52b419594ae1a2434082e0819b04a40f38169144a082c0c08133007e01ac20f88130666040c0f782b303ba0bfc07482a9011602d446a8bcf02160444097881708a61284164819509fa03343bd876f0686092c16e868505c506565e78817076e02d438b819511562094454873916a2081a0cacb81104505a6081812903de1b1c15981eb003608340b48171820604a40f786c703ce07ac0048195007202f419489d7020d04a60818129064e0cc40b841298252006c0db800905460e8435b86d1041a05a605a88d502d201a419a804f0f8906de0818905177a1adc368820d104e06541948069007e013c086848911ce205a0cac10302e332144134161820610f454187eb1026284c20f8aa30652222c0048069009e1f14106412982c22fdc01c82ff020610f45f2820d104e02f40838163009e01a419384a31025040e074881b0422040c23e807d104e206c06d86d70206120c094838f03de24144e6800904ee05860778a24825305c440d812902c105c640d80db0dae2414004881b01b606540bd8170832b206c081847d04ee0844074833100fa209a0b8c81b02c3040c23e88190fd6206c0818483102e0ad425f8211103603ec06d86d702c21144462882682c3206c081847d0d56106c36b80db120a00240db81eb02f6101c2418453056a09dc17f8211041e205c0b081810fd505861a1826d10321fac25f89cf084a0d7440f836116e5040e081881b057a06dc0f7816102e21b5c06d88f9032a0ad4108890500120cdc51c410390360af40db81ef02e2318c08181dd04ee23ec010821f0b3e0df45298381071e2b6c35d85890a86207a1bec17110360af40db81ef02c21b5c06d88f9032a0ad4108833789ea20642348bac857b09dc40d80db056613320b8c2771036036c0868bdf008a00fc59f81b703d607bc0b88068856b09dc40d86d701b6120415a8b3f036e07ac0f782bb11f201a40bf817182e20e3c52942bb807e068c08642b59036120413b86d701b62f7c5fb81a3056623e213bc81b0dae036c19b86ab04ee120459f844b17be143c0d18c9084ef206c06d8ba3058207ac0ee83370d561b5c51f8211120a0ad42a186bb0b4616241c089c9056e114c27a82771036036c5d1816110310ad615d881708e20ad215dc81b066e1a5c3548b3f055e207a15ac2111036036c5d18161058207ac19b86d7147e24141c782b709ea206413bc9871759083e107821180362052107c6d701b624141078a8302521c9c004420f90261b5c06d841f101607bc0b0820d826e209a105c7eb18ba103a103c00306fa2f3c1bf408795b6021c56e4129854606dc20d81eb1335049e1518935024e01a405283290d3a0b12093c1270fd903f613b840481ef00e452040f38b3e16a42d785a310ba216449081d5007e00e4073800905462294430801b109203dc06982a3007e02d446a80f3058a324434d812905f103ce01f80f302d2248c10b40f781f6214a079c0d3054600e413f820b184e05a434e88ff016a0292073c287142d006e00d80f3041e081c07e80e681e7006c07980f701b61b5c4e68395120a100a07bc0f700360f3406984f281ef03cc1e788f3043a03dc00d8211041a122c2ad420d842203cc28b820d01a60b0418a82ff054625245a380f70676208c5b382bb0a3a258457e421181e608442108bdb091a2882106cb4701e60f3c479821d0422108407b801b00120ad40eb82bd074a1234102c3fd0bad03ce00d81eb040a22b410680f2857b007448540f383d622b4108839501e60af45b343458d76) (q (ReplayFast.packedGroup 6 0x30e43ec41d7819620420e1c863019620b208ac115062a0a7c51641bd8dda23d20dbc8110357032c40d41958872065421941a383da0852079c6d701e50656209849080e70c3c039419183da28220c0c47f0a1a1764637892a82f7064c3d7834c82e3196447085d50ce905a653088bc82cb104c23c843482c3121416f415b8cbe094444d4157947a1c0430087b882a31a5c5a940578be615c42b680570cbd01ce33080730cbd04be14d879c82531d2c0d2835481cf00bc073411b8e960d3c08d834c806f10242458065008200dc453810e824f26141a6411b8326259208aca89053e0d245d9825f0c9d01460f785cd00a1044e3a586ce81f31d2c0cf84df062101ce039889a81e70a8454840f18b9a0d02077c5530c750166274805881cf1abc60e40cd8db63032048c40908aa13ec56b408d890e31a2043c6e906a501f61a5834d0a3a1ba203dc973151610d2036c29f0faa03c2028c31f144e23cc506404f895212b201cc287188d00de0348c0f034612ac086838105dd002e005806d0072013c01b82ba809f00e400581a3007e01b403d81031032102440f84530916205c01b8107014e27ba01bc03f00c629f449e81a301a6024400481ef006e014406680888073021c074807b00fa209c368800b114a289435282a305421cbc39880090a2200e403481eb009d021e03680e900f601f44138819103e002c39f873b104620942d985fb010e229414f881318ce2272043c5fb020610f401f8285010e2f1c2b081c50a8607bc10a4087807e0d5c1ae881709160fe41d8407b80f602f405a8009010e04a404640cd87f20812046c08700f602f405a80090016121c086819114f9021e03d80bd016a002415081ad00da207c081843d055207fc0148045007e03e440b88a5177a2f9441385430b4a0e0c2318af10a022afc2c283990c6e18d41ad81e50f1e1ee203dc00b090e01ec01f808700d2035c0c88108810f01ec01c80450016121c03681eb010e002420b83a10d1e17ba043c067127a07ac15081cd044a070c4728b3a80f7002c243810b1786034c04681d30016121c5e1810f034603f4034406d801601b40eb807b1032121c4b688d9082a1ddc26d811a80f701ec0818459010d01ee03d810300da00e42b786c7001603342cf85d3102e0e0c23180f3103203bc20480fb02a2064408380a7067a18ac07340f3890e02f408540ef80f603342e988170206118c03680390ade0e0c2cf86c70016206420480fb0226209c19e862b02b6039c05381070346289464840e78f7e12643b887c0819b01b40018161127a01b401c81d7043607ac03d86590ade002c0318191020e02f401188190afe03ec56888270a2203ba03dc06d03ae00e4001855d0016208c1b08161019a035c0c88bdf020e121c011820d0afe1cfc19984a480db157403d80d301ae01b44118361019901b60368103087a03ec40c81bd071a205c04184b480f701b42ae8103087a03a40ff85ab072201ec07d80ff0107118c50a407b80da01ec2ae800b10460d840738009054604dc24386b3016a105c46a8109086a049c0cc8191099e04ba03dc00b0576121c09b406d8016040c41386d100da07740f381ef00120a8c0698c4b114a0b14409806b007e068c15d820b05fe05fc229848705e6205c0798819081201ec490882280f70e0c35e8bab022901b641386d10742002415081571209002e081843d0016031c06980d700da020c0de838d102e12d416481dd02d217445aa882700f6002415081578122229203dc103087a00e405e837903ae055c10a807b00d2229412e81650b3505a6081843d071a12d40668b55104e05a40048039131105a615081cf00fe22920b0cb73142e0022066c27f01ce2dcc00440838206117c00580d7018e020c413816100d200fc0b480cd0daa07bc5da821d092e0e0436141698206020c41384fb08be1af400580c708822b4c341881316721c8c14f82ff02d105860818083104e13ec22f86bd0016035c06980c702c21104569868310262ce414f832702d32764473862f18ea205a0b0c103087a05840228039071a205c00488e707e505860f5893d0439020e036800b01ae034c081843d0da2020c0b08069144a22940f589ad0d2e1aac0048039017a2e4c4a1843902cb130c07741618106002c06681ef0121033640f810300da002c069843d0722033440b87c903ba0242066c03f091225ac1d7800903ce255a041c81f020601b400580d701a610f44ae80cd008a12242e68161010600d404641618da2289445289ad0d2e1aac3f18008810712240228083010a0ea41ab836f120600240e28304819b040c22f86bd0b3e1c5c40f800b01ae031c21e8817019a208c514827f0f920e0c0ee85f5088a18a427a84fd01de01ac01f8507042a177c13540ef8da2289452188a4819b040c368800b01ae10f432c85d703de024403488a50d522992048c0d701a600fc077808d94fa0022036c00b01a6024403682b902c22fea036c09100ca03a4005881902061154043807d104e207c35e80c7019a034c00d89ad001201b4411872509ea17ac3a886eb0e6e18a407781dd17da07ba036c09100ca03a4005881902061154043807d104e207c35e80d7087a28a41c885a300da205c463802501190586048803f001604a606b8a7c812303a4005810300fa209c06380cd01ae034c0348a2503d6) (ReplayFast.packedGroup 6 0x17602e87ea87330a7c37d439589ae1faa05ec6d5071622644b186950832181c4594035817a00d4087897500321a5c21d43838d66136c4c141f583ea16521bec37116f50d9e40f8429102d0d0e056881883671d140d984d11575083609b8a6e83671d141a181b3077a15cc3de41b38366209c3a283b90c12083407d434386ce0d0a1b7c4810d2a1a3c287897a86cf0a2c30487450e220d5437485330c810d0e1de84e112dd098605689c0836706cc3a2861b0ae61c420d9c6eb0e8a18fc30481b30c1218fc3a2851104f6144430486eb0e8a14ac1fe891300d21a4c3478260868300c43fe433d927a074c11e40fb903203ec40a433785a21f5a102c0d3040906660cc87ea817702ec3f54335805e2bea199c371108d03c636980f086631b540f785cd00a20b0c141851a84a312d41c6843d02060942112c4df0fd507c60f8822514cd0cbe1898748833f067c3f5432985ee243a104c247041219da02bc3571586015a116c22d18250c9e17f8c0686270f94238839c86231ae457c413d850604f2078c0f111320022187c6dd0bee29aa0acc1a51539018e37e870f0e1a13443088158806f018c01b430595b222b418e827906990c0605e896d0fc610dc05882bf048d0bce54e829f186d087610e8b2d052a0c62177c61d077908761a78b37165905a60b4821c85db174448b42e38b720d74236856481571034055842685bf17ec5cd41e7862a25120aac46d065d04d62ac8a5e80cf019c0c78aa0822f1b4c44c838b0b9a03c44b5800880871b5c15089ad03ce178418f8043174d023e20584f90dca0ecc35c871f0c6605540a9825f15c6067416f80710a4a1d6c3b6877f002204d404787570fa2045a16fc4711645096e3a9825a821b1b8c58d405980b21f62067c40b019e1df43dc4095821a025408742dd90f221cc426880f0d5e00bc3a4870c85b320641b68161128e1f3216ac6b30d4e1f8c4744255834a0952164c76912650af62a1862f0d8a2e2444b8207070a1eb43ba879515e6197c33083eb04e5045608a8388857718943a3828b13b625ba15ac4fb0dce2ba2159cad90326069c5c2429d80a203e214dc48511250a3e35d8836850b0b543ec82cd073e002e005881083bf174428f413d8ba607545f440c18b5a18bc1f283eb07c6081c142813d0cfe1c7c0ef86810d061b8c5ba85850ee2030453142858b5a18bc1f283eb07c613ec27f87730a922ae41ba860284ff0a2c33e42778516186c3d2834c84031c343478b1683fb1f1c417841507ae0ef20f0c02f11bd060633d8baf0802255c032808102d324a40fe416588aa0b2a0acc3bd09c2138a07cc52113b1030627e8158816f207c2db88168133036c3478697058a25245028041144d01ee25b87c30a0901ce2ae84790826296c574868f0dae27e427a816510822a641e58b1f0a71016623a807300b21d2416a881480b3114c23a8465103611bc40c8477102e01cc26e88b9103e09dc3588b7906ae1d34074870b0be601ec02c89cb0da501ee358874d09ba1c2c2f9881b1172207c13b8b7906ae272c4cf40598d6213745bc89f50e9a104c22388c916fe142403d83010862234402c407388ee205c237881908ca206c23a82d5102a01cc03ec8270e86060437986f5077a136c4d34073904a11bc40c84651036104c23b881708a601cc03e881f146e224a03ec073104a1b6c35c82d5102a11bc40c84651036104c23b881708ea114c13b807d0a863014411874b07ee14f44b2895b0be6044c33c87fd0c5207842c2871f10220e0427a86d7088d01f623a8465103611bc40c8477102e01cc41286db053a262c4114073904a1b6c16a881508de2064232881b082611dc40b847508a603a403988131622137c07c819f1172208c40f807d0da611ec1c584470a1e14244d1814b0292015402e80b7189a01a41de855703e6192c2ce407d9032104c3178a5b04e21b5c40840738e2e11bc40c84651036104c23b881708ea114c039881f0d660db40b08893086e137c26d83bd0df224544a3822f0132173c10085c480e70b5440a8465103611dc40b847508a609fc412882308ea119440d846f103211dc40b827705aa114c0608169104618bc40a828303fe20942fd86db0d721c5c38f8a7102ba0bfc03986d7188201f2039c073102105a62fd86db0d72104c23d8883149612bc0b440c1904a17ec23a8465103611bc40c8477102e09dc16c86db0d720b54209845301d21ff452584af050a1b4c1c5844709ea142439182ff051e293c06083ef07790a3e209847b189a2304553815105d903061c589d5149e0ef41b389a7075210cc1498015016e0302142c62f0f620c4a13fc74b07ee14f44b2857484ef168c14e826b8b66208a12fc25700e21daa12ec02f1351094630f81ef12bd092e3048c7e843713945034211816e1faa107c07104ae0fb20e0c4550849057e358870f0f46228a095c74910e104563ba8af281d71bc4107815f0e8e006c18a829f0de2264407581dd12ce196c448884f1512070408a853f104d045600d8315053e1bc44c880eb03d6057c08a8a85188a1b5c52c828f147e0d2c0968079025612a40e98709048d083e57d828303aa0f741ec829f062a256424f420d926224da105c479116d081e27c8b6a833b12c4212418d831a0672102c10911d6042a0e7c6b10d461bb43778367087103be0e780ee83cb))) (q (ReplayFast.packedGroup 6 0x11541d9859c878311541b943ad852a11dc1a943ab88fe11dc25a43a7877213b21bfc321094e0d4a1b5c05b0172053a03bc8f701660a8c083814f00ee25d212cc005172a09645b94333866603c20c8c19111590cde14f81eb0faa3102191c925029d0c060cd834a85cf140421942d38d6202ec42b8c0085770f0411142b98602308213fc42f184909a658e846d0fb9080640682cf106505a613484d902d207de01f81bb864a0c8c03441278e962ff208dc12702360b4a0b1c453064212da08dc2d702361ffa093c2cf066d038e23280a988aa0ef2042c747008e11fc23589bb0986021424d896e810b1d1c023847f08d626ec25a832512ca0c8c03480a9077a011c2358747137611fc25a832512ca0c8c0348609010a19e2054c61907ea19e2023c0a9008e0e2c0dd86ef0b9206cc3a3861b07921c4438684a10d2e1a3c60580e312ca06dc57688f9024e309a071c67506aa0d343228163144e0ce2023cb830152172413f86930b26191402388ad0e8e2cba023c61b0152172413f82bb04ba06ec34a86930b260b9c02387470366144c388850f095e0f7c28182010a51011e32283b70e8e26dc2e481b303ee001c002837f05720f24388804709360eb41d5848f0cde038c4a642b98cda19ac1aa88890755049e15c812685cf09fc34985810e8e2ff458a427f83761bbc478420182fa1f620ddc0a90b921d1c0dd836b0006080413f83bd07e2186450883c90e22143c32283d10756011c5fe81f705761c3435086990b310aee349868f0b3109fe376860905ce25da100c0a90b921d1c100859114220ef4304828b1041080605485c90e8e08020ddc0a90e8e172413f82010b9206ec2c8843114220ef213fc2bb0aae02a42e4874704fe165c2c981bb0d1e10c45df83bc84ff02a42e487470c7a09fa15dc6f10dda0aec1de436b84ba02a43a385c9001210041b5820184fe1bb4304820086d717243a3836b07e20ef431e8609051619d21b5c5c903661d1c4bc83bd0c320dac287867d0ce62f642c88bfd091e0e9a200c0a90e8e17244ff827f877a0fc430c827e84bb1d1c12e42778d622d8a054c74701520976358892f09ca1354498824b0e1902160428354815302a40d988170e8e2064200825d103e271c28985f3173902a63a388190846205c200825d016e06cc23384950e8e196413b83af0a2624bc2f98b010ffa1a4c347835d0b96159c5938561001e1a043438091084a12ec56585450f661d9405487750712315a13bc1b30e8e12fc3fe881f05221fd40e2827706a9108e40b84010e8e097440c850b084602b43a387d917fa00c2211c1b3103212fc4e1881e827304e42114513875e1c42288c19706a9142e1d7896e8803205c40c874704ba207c3a381b30a1618241dc863d02721fd40e2896f0516091c099867900aa1002287c5cb1365142e3a3825d0a15143627187108a1720641de8817103e092c1ecc1b30e8e1c4425783d90fea071414582468a131724587450780aa052a282c055029d140615f814e89bf02ec5b8444d872a23ba219c0bb044a10ca178c22b01860494178416f889a05bc26f402780b6009a27ec6290961102609088e2838310240e044f7807602e408744f38aaa1294261859d07d60e32278c05d048d13be305827a826704cc27740c582660312275c13309e1017e099805e825b04cc0964147828e1faa0a5c14b0fd505360a687ea89a7134c3f5418983121faa0c5c18b0fd5015602a87ea8287050c3f54145828a1faa02dc05b0fd504fe09f87ea817302e43f540bf817e1faa0cdc19b0fd5065e0cb87ea89d313a43f540b381661faa273c4e70fd5138e27587ea824b04943f5414182821faa08fc11f0fd5047608e87ea8247048c3f5412182421faa270c7170a390ce638b833889bf1c5c28c44d98e2e195a26bc7170ca5133639b882689871cb441344b78e62209a25ac72f104d12c63998826895b144441344a78e86209a252c649104d0cb61968826864b0c9441343238646209a251c513104d127e28a882689331934413431b8636209a190c321104d125e3238826892318fc413447f8c86209a23dc72b104d0cae195882688ef1d0441344738e7a209a235c6cd104d119637a882688ab1bcc41344538da2209a228c6f7104d097e0a9825e850f0a843e540c18d820302104c287041111161dc89da840b000c102440b8d7621f2189c5bd062509de3a38276833b102c0ce406d862a01b2220c46b13c10976357825c87770a1440a421b8d62086a116c3bb045907c60e881f085770ee415d40c3854a030a089c29102250efe24583be88770a1c52440178036005a1e2c6ed07890f0e2a883c283bf185c0ef44358da62262218c609183110a636b8a3e884f153438543c58c1a0f12081c103096a10f41c64205816a081220fc387185106360c687ea881f142c413440d8d62139448644058e76209a201c6b3077226721fdc86504810fe614385cb01ed0fce3598161090a0db42e78971077a2674353838287d714344134365897a287c5cc87b713da00441b24129852204a21eac06b06321e243f584bf100d0f3635289f2811f12c404741db83b608f45c782468797105424384cf08690c360358a0b021a1f4a0a7c14f0fd505260a487ea82371d2c576830d02350f261fd8c488787183c62143b3879217c21d8c879019620ca1d7c4d90fd5) (q (ReplayFast.packedGroup 6 0x1d1c09c84af038a10ac3ec83d9015a24c412583af02820d52023c8e108d2208c00e8815104a004c35c881f0c3625bc3a38047095e150c2d187d9102e05c4425862907be0a3c2c384230a520e140ba818302f21dd45b3875b03c6204200ec815104a186c00e40f180d2089c17440b784c6136200ec96f0e8e317c2228143140621c40d0891f0039008e423848301e2008c0c8408794f608e462c826709ad01d60cb8188807b0cdc196402d830600b41f38074804b207c2d180b701e2058c0128846802704b416b815f010e00f409680e900b20eec19d881f0ffa0474411817d098a1e7c1628012823b0eec23b8283010e00f40af89fd031e204a01ec12d05ae0eec0af812d02ce196407486fd0ffa0a0c61c8453064204741d68a9f0316066c0348c9103d605ec4e6800900b6074c19e824701fa17a43aa803d1402189c4d183d70299059e0d18822825b057c1dd8087103e04b40ff87d902ce0d0422989fd102611440f3416783fe071c025c197095e12f4135881900aa016c05d81bb02920d2c4f181670212041c244804a838f068c41185b9067616d40e281c9038e0a9a0d1c47703450a9e2fd8b6d147a1c0413e8bcb05be1b8440c835710260bec05d835f0f2e1e643ab875d01160d6c00482c3102d09ae25784bd029e02ec40c412d84d604b43ec418f86360d32096c15f0dfa0eec04387fd05060c041bb881306362a7c456818f0486089c54a82a705d2074c263812c86ef057c4fe8086860311dc5f089fd102509ae1dd808704d60c0423b83770fb10e8e18d8a9e86ef065c3fe8819153e02ec0c481bb00ba0ffc02a88ce84d7207c0af83bb0676021c25e826b060211dc41185fb04f909ae1dd881f0b4616dc1358377102d0c061d1830105061f5a1d1c301032e0e8a1d6c3211359079e0f382f282c717345f4415f82c6057c412430388d61554252859482bf0eec23989bb02bd058e412881906060eb40438503077626ec23984bf03ca1f640b184f50b810eb61dd8473060a0d042398871140606840dd4303860620921bbc47f05160f32181c30307750d5655a850d07790c0e239830105120c0c4f141a385160c02058c47d016217bc033810f11e6068c4564191808a17340c8810e865b062c1f642238642088a0c8cbc311e60642181c1bb0316088a180c34d06aa066c0dd411d863611442298c4113220a7c08e844b11e60c02125c92f0e1a0ebc125428185020d4a177c5ef0162087a15dc49704a70c8422988ad075a07e4034422388e60d3a0c4c0bb04a5056e234835d033a2cd425d83ea823f062408f814880170b3400540138bf62db42d984751736158c51e801304460aec1f1818302f2056c33342c380b6168215dcb6d0a5228f415d8b9a85830154549417b8586308c1604087810e0eec28089bb094e0d3c0bd84b1096a14b449c428d894e0a341f884fc85d7141c573814e84d709ac40f4087810e0eec253832c834f0a0c27e4087877606ec25381a7010d025e02a8507012e053a0bdc17b069d0a362538451060612dc34f82ea810f13cc04382d71019021e27983bb094e142c272882305160a3417784b1092e021a177c37707750a361dd84e510460a2c253828d06a2103c25684a70dd214bc24b827b09de0bba146c40f095a129c0dd847b07fa0a3427783bc89cb0eec40f84e50bf616cc25384ed09fa143c5be880089cb207c1dd85fb06362004370870305ee13921bbc32106ed143e253857489db129c276450b85ae13ca280c3bb094e0c940dd89e311b50b160568b6e83f3035c1e781f905420b12279c4f30fb113f60cf835089e70eec219c4a7034a10ca278cb29102513b613689e30cc212b427e414588a20512272c3bb033e129c21944d58c521332120c9a50481131e3aa823e89430d742db8b35117e131c1f5432b86560a4a13ec27d0e0d126e25285f0892b11ac22a84f287d70d742db8b9d0ace1584593800f0a8e1d4c3c381ca86bf114411a427d97361c0451e835f0dbe1b8413e43cd88ee17242848baf0755064e00d8315153e0cdc37441138be6044a072c0e505060dfa072c321094e006c22981930dd207ac48082c3079a0a8c0b183eb01c90c0e0cf831b060510ce1aa83a3869e0c944f142f1844a121c05d843305ce043c0848149074602740b5853885cf089424380bb05cd0b2625b8351095a278a152c33b05fe289c03582c90ebd08e62f385e514f508d615282f084531894278414b824a141c0a5831904720ba2002c005046a0cf20a2c31b096d050e141851082830a2c34a869714da08fc1238229028605140a0805500b601a41a88a3b0011123e3778b5888cf065c0a78107028e0ebc4d142eb88a212c417584b70bda11aa02ec4e700ba053a225cc0b023a01a2218c41f085b0bdc4fd441f95b2062c0cd8b8487db066c034432d869a0d3c13c86e8834f069c5ad424388a20cb4483401d848608fc00e805e85b310541de425785b21ff412b8a71104620944cb82850252205216ccb0704ae20945388823059e265c40881271859095e49f81b31741083e40c836d05aa1acc0b082d903a2251c621841f001103fe231845901fd06e60a9820e80c3054c20988c9089613d438f825700e201841f687cf07260e3c0dc442388be2d82200cbd310350fd62168379167e2a5a1d5c46b0376038c1d543f1895a23ca1e4c46b094a) (ReplayFast.packedGroup 6 0xe241ad8b488067079401888110016004c065800d0176065c00580130ffa206c03a814308fa104c2708aa1130202c2006c0010016004c40280cf02861964270400180021084019800d001630b400e403380161084000800d003a00cc41180510e8e2ff4583403388420034005800100620072006c00d0026014c005400d8fb2004c2108137102a0034019801b0ff900363ec8013084204dc40a8033001a014432a881300261ae440f800b08d216cc56f8af9023212fc40380ab011e1dac44f8af680b7068447c40338fb2004c2108137102a00c4009800b1022032c04b800b08d2004c40f800d097e023c05583e5138e00cc3fa80af0a8618bc457840a80a30004412400d8026108409b88150fb2004c35c881f001611a42d9800d0cb2107c2708197153a204c56f8af90dce00042108137011e0a941a5826d0512278c13c8ae1158e0f3c55985f30bfa07745ae87b917e21e6c36a81f312ea0bf45f582970d2e1a94004871300b602e425781470a46044438e82e0801b004c2108137102a00c4009800b10221ae400686e715f22b7c138881d061229c431684f90fb2004c00580cb012e2acc019c81f001611a42d9835d02b604541cb400d8fb200c43fe8283032e204c54f8319007e015404483df00261ae440f800b08d216cc17f810d07aa2044028895515c61dc43b1809706ba0e744e2800d0065025e009800b0196207c2d98421026e0af4011c7fd1036008c40b40518062065c009800b1022032c0288659014e025c00180df0292138c1d783bd10262a5420440df8242204a04bc19700161ff4409881b05062a7c04b83170632016c0e9890b01ee2a8411483a507fd025e37882350011014632c80010026108409b800b10a213843f38833028608c2000c051160e0002028c00103fe004c210813700a229ba000c0130db61084005881f17de0002028c00b097a004c36d881f17de1c14028809705ee208c5fe821d059e20a204bc41f00610146009881f00161b6c25e8705149618042fc85f30dfa1384145803102ca014417b808b9036221c40940518016004c23486b90db612f40a9881f17de03a42108137032e0d2c17f8a2711da01ac02a81570ea6091c3c287bb038a061c3fa8b028017002c40c8051185a014416b87d90016014404b82cf10220acc3a58823103e049c2fd85b9002604dc13e84af00a2025c167881105661d2c411881f024e17ec00986db033e16e40ff86b90276037c0fd86d5006e176c40b8367050e0b8c053808b029e016c0044037833e122c1df84f71036116401b821280a3004c0058137102a025c0cf811b02260acc3a588230ffa004c36d8a9f05fe29c40958051102d044e08d8097033e07941a08a9f0252208c0958113102d04ae40f85fb08da1282089c04502fe0aac245809502da02e40048113174d046e04b819f0236049e15987491049046e08d83408227004c40f81dd17e207a206fc013103e18bc5fc820317d9025e04b800b1031025e0938b070016025c093812b01be208c2648013025e292c08987fc825f132440f82690fb2098440b412b812e049c3ec8c39143a213c4124127812e004c09381ff02561b6c264834102b2300c409412d8c5209ea095c12703fe025c1a088250e920c12093c127012e037c411874b17c213c2093c097034a046c3fe4119815e0b9206fc01316d2207a04bc013001603ea046c6b9061618dc38c400b801630b404b808d034a089424380bb00e60bc204bc00b03fe0d0404b808d024e208a04bc0df103e025c2fd80130e52204a06fc08d02b200c4005408d960e002e00587fc810302d4069808c80e72a9c11a81188017037c03980810256002c40a412b834a0aac0228013103e1124082892d0e2904660a7814900b6048400440738776037c040881f0232121c09585fb034a004c4ad82f7153e01cc4098319110611240d8412b834a046e0958824810327dc0408815012f20943a484dd04ee2ada040c0df03ca207c00985fb0db620540c98a4b1316204c25782f7033e2a7c17f8a2714e2015404b81ef0236053c23c82110a72020438a411b8fb20bdc168819f10221b5454f88cb144e08442824073902e207c2fd8013149612bc36d89dd00e6206a06fc0df073e046c06f882304aa200a08dc0df1046046c3eb411983320b9a06fc3bb104604a44118a2103c9033e0008818812710a451982ff14ed00063fe8823025a0a2c00e84bd08d2004c36d86b9103e04dc00080cf07260d743fa8155092629ac0e285f30bf21804123823f02a6270c212819d03820884049800f080e055c3b887810f161e6c3ec881b0396097c61881ad09ea046417d805b15320a6400480df1021033e00e812d0002208c0128817051617543ec80cf141e2042067c4bd08d2004c36d86b9103e29ac2f985f90c0206e41ba828f0c5218dc33b8ab907be2e1a012c2d10fb10006096801d097a11a400986db10461ae440f80e90036009440b85b706ba1fd4535855f0bf2180440881530382270c212819d025e003c34580cf02ae1dc400087650f4e097c0d78c570562246c1c4402580360a2c00986b9103e17540228bdb0072204407b892903ba032c004881b086a120c0128543060e0bd2096c0fb0025007600e8818823b28ac023c16f088d007600981370ffa208c4708047003a2054412881f06ba16dc234861b12de)))) (q (q (ReplayFast.packedGroup 6 0x13d426a8b64801b0004359800f00720bcc40988250daa153c01e8487034a00340408035071a00240e882a103e607c409a84d70b3900f637084e1086100e600086d50a9e1acc2e184030c26185c1c68c4311662cfc4bb80b501a6235425483bc805b00043598194803b0004359829f08a200b4195801d0d5900b600086b3082a0e62015c0010d662c54011c001053a0942005c82518721f64408800b00270b3440a400b800200ac019800b090e06942538039002600b401186ab12da2a544098b7d065217cc25781510a76112420781d10079008e000846b0a9e1acc0118947188600f40e883870d5a0e0c054403d8002153c359857d055a0dcc1e48bdd092900e600085c703aa0a0c10f81f706a5002e0008033102e11ac2a7800b0ffa004c41185bf08e20f9401c86a5009a02ec0cb803d00ba07440ec8009014205240a38395047608dc24d83bc809b000435289fd098a204c2918a95063613d46218783099900f600087fd0026208c2df8033102e11ac2a786b30176065c02e803d128e0ef42be8ac5079100f6000819701760e5408f8bb70b3605244f18057024608fc0df800880730004235854f0d6600e44fe881308a20c6c3568293082a007201cc001006611ac2a786b30176065c02e8039071a038c35680010a9e10544a383c9077900e600080bb0a9e1acc209847d088610dc22683c0806700044a9897f0912183c0e8844903f9002e00086b303fe04f43468817104611c4005402b902200ac1a0402d8002069424386b3017608940a488b500e605ac1e98538805700042a786b30b8e25f40ea8c550506251c488821f03da07a401f88ad00d2112400480d102120f2c23e81aa804700043598465081e133c20a804e803b251c20b8c430011004e000854f0b86100c235847f08ee0eac07185950b26130c03282950a12274c1c684a305f1004618d828c801b00040b0894712a5002e00086b30ffa205c62a86630b7a0f9402b40078aba00061428089102a0034000800b00260074412865504ba204c411800700220ad440d40118026207c5e683811711001e00e882504ba208c003865510261ac440f801b0ffa16e400580130d72003c40d845f002205dc40b401d903e002c00986b9000e1b6c262801d0046206c22f84fb11ce292c06685f90c0206e2011c00b000e10f44fe808a803b001c00580130db60bcc21688128023002c00986b915be0aa407480070726208c40d831108be13ec3d48013001613ec560875b0d86104421f400f803611f43da80db040a2ef4440400d902a00c40008013001620443fe800d01960a0c00788250d6209740088013104618bc000800b0196206c23e84130ffa207c15e839304e22e442eb82ef102617cc00e844880230004009800b0196003c412825d10461ac440d84130ffa1ae40038023022e1b4c058847107ca11243bc8105102600a45e48309021a0142007c00110361ff40058013103e001c262800f00222fcc411401188fa002c0088471102e01145ed8039036a074c2248c3f0011004632c80070016131400986db08fa104c141881f1496286c2f985f90c020bdc0088813072600742248067036201a458282b8803b08ac0e6823e801f001c00584c500261b6c000881b0ffa207c01184710e0a292c17b85fb0bf21804409800f1045004640f85430016004c35c881703722f6c1ba89aa801f11f400580130d720fe444186d300120354030400d903e16dc2d1800b0026075c01140018002206440a800b00261f64006805304ba208a006c00b03ca1f6423a800702fa004c41284c505ae1ff402988231496286c2f982f710260a7c18a865b00da307c2308a9f149e0cdc1ef881b09b2311403c8208800f0eec00382d7001a004c003800b00a61bf4005801d104613a44b7400d904a000440c800705ae003400986db000e002c23a86b9103e03a43fe8283083e1384019803d10262b7c0468075001e292c165860110361b5c00888cd00d6060c0388a270a522a7c21489ad1592062c004881703a60372008c00b002613e4476852505fe05d454f400f80261ae440f8007001611d43fe80e9007a204c03a808d15be196419d800109661304466875300d6060c3b387910f42289c13a8a9f03163244063800f009a00b440b836313a20372007c02b01ea0044007890280eb207c2a180130db61ae42fc8bd10c6a178c16d8718807b0c5401e8a9e8067107c14180130d721b540f78b3d0b960a1c60d8a27068e146c108800900aa051c04e82c6801b20441688007812e1f64006800b0026107c0cb801b153a00cc05d84e105160d2c18e8a27063e01540a78147072a04c4001800703b500ce0068197153a107c00980330d820cec000800b10da20e4270828b06960bfc513806b00aa2a4c4298471011a2b7c38c8a0b0ed218d41f08ab8801b1f640068001011d00360f28033001a004c00580311022032c05d81970016004c3fe881b00ea11f4209838f021e17bc191868f0239003600087df105a0b3c0064033800200cc3ec808f811e2062019c03301121f640058013083e065c00d80bb05e61384145834b063a289c18f8055029e051c1ca89a302622ef45eb8bb8806700cc04bc0890fb2023e35884e9032e02ec0a7808f057e22a421c86a31801023e05d84e90912073c169408980022062028c00b07ca11c440f839b0626) (q (ReplayFast.packedGroup 6 0xcc06f81510caa037406a816d042604bc4588055008202cc233403d821a00cc36a800b01be0544033812902da036459f80e6800704a427183af02a202bc0a686d50016000c15183bd06f6039c050809f0146026c1638941028e163401e4037899227ac0368b2a804b00140158027004a30ba013c103008a045a012c02b000a0094412800b10320bcc2784025800a0094026802b004e00940028321032e006c36a800b06960a244f18975079e0f6c352848d093e13342c882b6804b009c0158005104a009401b8823032e013c40d86db0016206435c8b1905e6204c188806906960bfc1868a2680d3107c0cb801b0daa09e414489e312ea2fac1ed82a1001214c41b5404f81b612045de8bdf010e042201bc74b083d009635c802700162064412802b000a1b6c53585f300ea209436d800b1032065c36a80df01960244143881b01b6221c14580250696057c513831d0012015415180b3083602940918077074e1d62013c02b000a00dc013404d894e107a013c0d3009a0c840cb86d506960a244ba8beb05420024027803b0172057c0134037904a1ae401580050016206401b802b000a01a432c807589c2107a034c00b10321b6c06986d501be208c05e8091103500ae01583ba809b1b5406f849903e900ae026802b000901360028b1501f204440f78105144e01d403f402b86622c52002c02b000a01a40a78405005e00cc0a8804d0e1613442134069805601a4002408b812a0312031c749005e00cc03140698016053c10680678e920532012c00b01960a2c009c03500cd00161a0802508d600140058819104a204401580691652204c00986e9017d00961a08005104a002c09b8815103213240128a4b0be6030a012c811027a0092026c0df094a115402b804c810f02cc004404d876604d2002c005068100463a583f7051600d433e4005877600ac04384a70286021c076802b0022129c034818d00160d3c06183250376013402b8055000a0ef426982ea810f03c4076802b01c207940cf81050016037c043828302b6050c54f866901ee0334054808b03da164c19c836f0719038601580ed0186038409340ed81da0eea078c00b01f503b601581e5033e122c022809509ee00240e689b481c3134c07840d9893a04ca057c02f00661c4c019800b01be03741e880ae805700ac1dd40d1805e00cc5df802f0066047c38783af077900ae1a0802b00d2079445681050506056c54f81f7043d01a6235849901e900ae09d802a808f10ac076832e807b08dc0b54019805e00cc38687130016037c01e801f07a20dec13f812100320d2402389e2805700ac1dd404781b2041a015c069024e06dc0f280690056011c1a08087801604140ad82830292049410b801f07720902023c6d309060e2c0438695008d00ae034802b0682030e005815b050606140a4402b810e1a4406180d102b60a0c0a4823f005608bc1de408781c2060a034c14b0be60794005803509c201a40e18a73076101a60058419068204140ad82830286085c07b821f09d607b4043803f115a1a440348abd06a5052e0a581b6824b04f4092414b83ca0edc0a54125801604920a5c00b068205ec092c1050506052407b837a81e304940a5819b03160c640784087806a002c06f810502b6021c054406780ce061600f824683071b4c06f80d30716099406a40e182b60382044c00d09d2137a005c00b0112002c09dc14f068103d60f680f4826b12540698302817f129c228831b05910226017800d017e022415081f3025e04d416c8c10817f037c0a8813b0daa0e1c00482a301cd00b602580bf005905fe239814c82fb11c440b400184b2000207fc3f50001001e00380fe82f70ccc0004179841e00020bbc383000105c61e1800082df0fcc00040f381e600020b6c37d000105ae1e28000817b02f40004167800e0d92081c10300010596176800082c708b4000416183e200020afc1d90001056e0ea8000827b04f40004157800e0b720aac2d5000105463108000829f0cfc000414d83c200020a4c579000105060ef80008277310c0004139951a0002098c00704b504be0e8800082570a6c0004129866a000207cc0f90001049e4a3800081df03bc000412187ba0002073c0e70001047e0de8000805f00bc000411b82c20002080c007020104660038360822f15bc0004115855e0002089c8dd0001044630f8000821b318400041058b8e000207ac8c300010386418800081bf153c00040dd973e000206ac9990001034e2e2800081a32c2c00040cf905e0002066c9110001032e2e18000818f2eec00040b588760002058c44f000102be4df80008157295400040a995520002050c457000102760c28000812f25b4000408f91720002046c1a90001022e47f800081131814000408181c2000203cc909000101d65ea800080e72b6c000407196ae0002036c6ff000101ae00383b480cf291c000406594f20002030c7cd00010176490800080af183c00040518b9e0002027c37100010136311800080970de4000403d8afa000201cc551000100d630b800080671abc000402b86d20002011c36d0001003e2e98000801b1acc000400b8776002c01580010d66003c40d8023104a1b5417988130072208c00683210066205c2318035090e06941bf83db13c500d63fe83e513fa02ec0cb804b00ba0d2c29180e304da) (ReplayFast.packedGroup 6 0x2a6c00281e508a6002c41288230fb211dc4fe8b8d102613d40a2400b800a079419080011536208c23b803505160d440ba832d092e19e441584b08013002c00840058012001400780030d8218bc23482070002205c5c880130fb2000c31785a90002205c1f2866504da04a42578b230a5213fc0ba806f00321954575401980060cec4088341059e2a7c44d82ff049a0d12009c0030be6000440b83e50b5211a401780330dfa11040688713095e138c1d78529077a011c2ee83590261003e00780098012001400186c10c5e081c2d4846900020cec41288170db612f458c8719061e0f940a987710cca249c3c9824f04de01bc1394009800a002400940178006000441181190522056c0588035042e007c1fd400980061b0441284bd0002292c2f9842110460e3c14580110682008c049888710262ca40cb834b144e0c7418f8055015600240b18758802700140f280130cb213842348018802700142108b15002300040098822800b206400b8011000a000c000838f179a000c000878d001d001600b8011162a000c075802f0066000440b88130b5e1b9c002865907ca1e3420980f31742254417f85f3085200240e98080800b000c0008817005e208c08c8b090e8e25bc14880050cea123c07f86290dae100200bc8190022005c0018001071e2f34011c003102e239c40d4017962a00040118823002e004e148801280470004008801b1536196427080198002209440b87d907ca307c20f40178002004400d882302320a4400b8003001a056c058805d006a0594025804909b23142008c01103ca20640db83410006104c23e8097011200bc000838f02a204a4206828302b60474090806500be10bc0d840118682004440c401382b6208c08c80128023000c00088251022205c2d780110cb218bc1f2804d09c21994409826d165a0792008c00102fa1b6c0db882302320a4400880f70032131452585f302b604e4123805d007e017a00cc00308fa03a42098001102e16bc00686c1067602ec0cb84df089a10dc0878aa1095e139c1de8357005209240a985dd073a2b2411940118006208c1488119000205f400687d90022307c1ef803502b619dc11f8165016d004641181190017000c1488001006a02c40ad8247009608fc02a886500920862000c00100ce00040bf80110032009400180230036000440c87fd001611a401e8175032e12fc0608528804700040aa80230066054404e816d070e11245a7400b8caa002a012c02500330004033800102fe1f6402980118002003e01780330201002e001881b056a204a002c02f0e8e186c10d80c7091e002a000c825002200140d28019004e000440c8a9d09e10006001848b0682003c02282ab0002022a013c421000a122c0bc40218006132436d8a7115d2292c0ae85f70bfe02b423789e900f500460028011002b07940728b148023005400c80270022008400a8005003210f400186db180e292c2fb85ff15d205743ec805910320d0c03d40278fb2206c4f488188023001400888228043005400c84c91031005600180370722001408d8019004e005425784db077a038c194881302e20c6c54a8a4c802b001425384850236008c00c812b13f2033c35386a3082e31b400a802109560ea403081bb07de28bc25a4027800600dc1c88005004e05bc08d8019007212bc26d80030db6208c1de82cf0e0a29c440882f705fe293c4094039890a046c011812b019e105c636801507520fbc0b883bc804f001408d80190072136c0134039890a003409580cf0d4e105c63681150ff900de002848502de046c209817700fa009c00186db011e12bc0118823077a0b3c5258ae9007220442f984f50a6e01c40304027877a1ff402b808c800b0014412401d80060c84229845112890016013800500320e4c01b801d00760bdc40d881308be0a7c54e8175115a22ac27d82428077131440d881908be29fc4fd8707143e059c36e86df078e01aa00ec0230912055400e82f710262a7414f88ad02c2252c22487aa803b131450d845313f61b8400e8812806f0d0409e8004804f2094002802700061aec2418019027a0d0401e86d701b602640d088f90d522cfc01d810b014e008440c8469006d009e2418413012e009c01e86d701b62cfc02d40278006044c1a04005904a2c5400c8027000a20643ec84c50686116c40d4027962a0794007828302b6010c039841d00120a8c2f04019904a000c0138019009e16c4245801100a20efc20f84a70db6000c20f84a7033e208c40d862f04ae0bfc574834b09ea09b44f1866501ae0f7c0848173027e14e2028c81100320b3c027c13d0ff901365ff800280230144008404180060c8400d825308ee0a0201ec6d701b6288c2418041178a0fa2013c019027a0d040018019027a065c20f802709c2114c190802b869609e40fc89e2804f065c145834b0582289a012c13d068100660f28b15001e0a0c0ad8217083a07ac513832d153d002e01c83bc800b0794077800f0506056c039821700f2107400481eb0d362faa001c003000a00ac0138c2e800700140158025000600f409484af02fe05440578067010a1b5400588191046205c23483e508ba206c06d80190a462ef40af84f5001228cc2c783a0800700140158025009a065c1118063000604a42578151010a208c40b845d00e2006440d404d81a6))) (q (ReplayFast.packedGroup 4 0x4004843d0fc2002e00188230002205c00587fc801b000c36d862f0d761c6457484b91732132c006400f864e2a7a006c15d13cd002e2d7874b016202d41ab83df073a00a402e400980060014006881b001219643fe8067104a1b6c00781a500162e82007c003000a019c41286db00020e3c3ec8ae9004213d440c8479048a0792006c81b0012018c41286db033e000c3fe8a7100170bfc54f400980061ff4411829103660464000838f006a02c40a0815b11a60d5c31480090016006c518801702d200340b2400b904a1b6c02c87d9176213d41058819068626e2004c74b016a0ff408c8143034e289c0044005800a05fc00780050016006400840138026000a00cc00308a60c84412801d102627f4009c1970055004658a800b80160004007801b153600141908825102e1f641f28c1f02b60a0c1a5817503360cb44ef892701fa12bc40c802d0091003e002817f0016001441281e50682000440b83e508e2003c26283290a52204c0ba83a2801f000c141815b032e2a7c0dd803f00aa0854432823c8017002c002817e80170014005800f00060c84000801b104a205c411847108ee010415d84b102ea2e940cb400f904600140058341000611dc00081190522003c0c084971159003e0018477000204641488353030212440b4400b8002) (q (ReplayFast.packedGroup 3 0x2054002800108660004002801480030014003800b001a000c004862f03fe1aec000838f0676019c42f820102b2211437380830e3e055c27a8c708013019c44680030516019c35d82cf1066056451888450dce0022006c00b000e001400786db03fe000440b834102b2204c00882f70006020c0064011800607fc1a08001102e29c417f80831276004a007c0030db61aec411828b00620024518400b960e001a004c0350e960bfc18f8a270e420ff40964007800a002400881a500ce001c00187fd001e2092003c0e9000600041c78007001500460048011000618bc000843d0fc2205c3ec85a70192020c4084011800a) (ReplayFast.packedGroup 0 0x50a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456849 : (runProg 6 (evenMask 217) (s2456849,get4 s2456849 0) p2456849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h28 h58 h60 h64 h90 h94 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u86 := (R (R (R Z3999 u22 22) u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456849 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3983,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z971,(R Z2059 u103 103),Z2770⟩,⟨⟨(R u71 Z367 71),Z4154,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1217,Z2256,(R u57 Z2923 57)⟩,⟨Z581,Z1557,Z2394,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z774,Z1765,Z2594,Z3449⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4029 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z2117,(R u86 Z2797 86)⟩,⟨(R u65 Z430 65),(R u121 Z1276 121),(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨Z631,Z1586,Z2444,(R (R Z3233 u64 64) u191 191)⟩,⟨Z801,Z1854,Z2648,Z3632⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,(R u86 Z1125 86),(R Z2193 u171 171),Z2836⟩,⟨(R Z487 u90 90),(R Z1388 u92 92),Z2343,(R u57 Z3010 57)⟩,⟨Z687,(R u28 Z1612 28),Z2488,Z3299⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),Z2666,Z3752⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4113,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1169 71),Z2230,(R (R Z2881 u64 64) u184 184)⟩,⟨Z538,(R Z1470 u157 157),Z2369,(R u57 Z3112 57)⟩,⟨(R u71 Z736 71),Z1732,(R (R Z2562 u58 58) u178 178),Z3328⟩,⟨Z926,Z2022,(R u37 Z2712 37),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3994,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1000,(R u57 Z2067 57),Z2781⟩,⟨⟨Z386,Z4160,Z386,Z386⟩,(R u86 Z1222 86),Z2264,(R u57 Z2927 57)⟩,⟨(R Z595 u92 92),Z1566,Z2409,Z3195⟩,⟨Z785,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2618 u179 179),Z3495⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R u86 Z1053 86),(R (R Z2141 u58 58) u170 170),Z2806⟩,⟨Z444,Z1341,(R u101 Z2320 101),(R u121 Z2943 121)⟩,⟨Z638,Z1591,(R (R Z2461 u64 64) u176 176),Z3246⟩,⟨Z806,Z1866,(R u60 Z2652 60),Z3645⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4067,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1129,Z2218,Z2843⟩,⟨Z503,(R Z1392 u92 92),Z2348,(R u57 Z3014 57)⟩,⟨(R Z701 u94 94),Z1652,(R u57 Z2499 57),Z3306⟩,⟨Z880,(R u37 Z1913 37),Z2679,Z3810⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4135,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1175 71),(R u60 Z2235 60),Z2887⟩,⟨Z546,(R Z1494 u94 94),Z2374,(R u57 Z3124 57)⟩,⟨(R u71 Z745 71),Z1750,Z2568,Z3382⟩,⟨Z947,Z2030,(R u101 Z2736 101),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4017 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1009,(R u57 Z2080 57),(R u86 Z2788 86)⟩,⟨(R u1 Z395 1),Z1226,(R Z2274 u124 124),(R u121 Z2931 121)⟩,⟨Z599,Z1572,Z2418,(R Z3208 u94 94)⟩,⟨Z791,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2639,Z3545⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,Z1064,Z2164,Z2813⟩,⟨(R Z461 u26 26),(R Z1367 u155 155),Z2330,(R u121 Z2978 121)⟩,⟨(R Z651 u69 69),Z1597,Z2473,Z3260⟩,⟨(R u1 Z819 1),Z1870,(R u60 Z2656 60),Z3663⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4077,(R u86 Z285 86),(R u86 Z285 86)⟩,(R u7 Z1139 7),Z2222,(R Z2855 u103 103)⟩,⟨Z520,(R u60 (R u28 Z1404 28) 60),Z2358,(R u121 Z3038 121)⟩,⟨Z705,(R Z1656 u94 94),(R u121 Z2519 121),(R Z3316 u124 124)⟩,⟨(R u86 Z897 86),(R u101 Z1936 101),Z2686,Z3854⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4140,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1201,(R u60 Z2240 60),Z2902⟩,⟨(R u28 Z560 28),(R Z1498 u94 94),Z2378,(R u121 Z3138 121)⟩,⟨(R u71 Z751 71),Z1754,Z2579,Z3388⟩,⟨Z954,Z2049,Z2748,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4025 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,(R u121 Z2102 121),Z2793⟩,⟨(R u65 Z421 65),(R u57 Z1248 57),(R Z2299 u173 173),(R u121 Z2935 121)⟩,⟨(R Z621 u5 5),Z1582,(R Z2432 u103 103),Z3225⟩,⟨Z797,(R Z1842 u164 164),Z2644,Z3602⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,(R u86 Z1112 86),Z2168,(R Z2829 u39 39)⟩,⟨Z477,Z1384,Z2339,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z671,Z1605,Z2483,Z3292⟩,⟨(R u65 Z847 65),(R u101 Z1892 101),(R u60 Z2662 60),Z3670⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4108,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u71 Z1161 71),(R u60 Z2226 60),Z2859⟩,⟨Z526,Z1447,Z2365,Z3105⟩,⟨(R u7 Z722 7),Z1723,(R u121 Z2532 121),Z3322⟩,⟨(R u86 Z909 86),(R u101 Z1940 101),(R Z2698 u124 124),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4145,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u86 Z1210 86),Z2250,Z2909⟩,⟨Z574,Z1516,Z2385,(R u121 Z3149 121)⟩,⟨Z765,Z1758,Z2590,Z3425⟩,⟨(R Z966 u67 67),Z2055,Z2758,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z972 28),(R Z2060 u103 103),(R Z2776 u22 22)⟩,⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u86 Z1219 86),Z2258,(R u57 Z2924 57)⟩,⟨Z583,Z1560,Z2401,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z776,Z1773,Z2606,Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4030 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,Z2126,(R u86 Z2798 86)⟩,⟨(R u65 Z431 65),(R u121 Z1277 121),(R u101 Z2313 101),(R u121 Z2940 121)⟩,⟨Z632,Z1588,(R (R Z2456 u64 64) u176 176),(R (R Z3234 u64 64) u191 191)⟩,⟨Z802,Z1857,(R u60 Z2649 60),Z3633⟩⟩,⟨⟨⟨Z186,Z4061,Z186,Z186⟩,(R (R u86 Z1126 86) u94 94),(R Z2194 u171 171),Z2837⟩,⟨(R Z490 u90 90),(R Z1389 u92 92),Z2344,(R u57 Z3011 57)⟩,⟨Z693,(R (R Z1630 u64 64) u160 160),(R u57 Z2490 57),Z3300⟩,⟨Z859,(R u37 Z1907 37),Z2674,Z3754⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4132,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R u60 Z2231 60),(R (R Z2883 u64 64) u184 184)⟩,⟨(R Z540 u67 67),(R Z1471 u157 157),Z2370,(R u57 Z3116 57)⟩,⟨(R u71 Z739 71),(R Z1734 u33 33),(R (R Z2563 u58 58) u178 178),Z3352⟩,⟨Z935,Z2025,(R Z2722 u181 181),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,Z1002,(R u57 Z2070 57),(R u86 Z2783 86)⟩,⟨⟨Z387,Z4161,Z387,Z387⟩,(R u86 Z1223 86),Z2267,(R u57 Z2928 57)⟩,⟨(R Z596 u92 92),Z1568,Z2411,Z3205⟩,⟨Z787,Z1799,(R Z2619 u179 179),Z3496⟩⟩,⟨⟨⟨Z152,Z4035,Z152,Z152⟩,(R u86 Z1054 86),(R (R Z2143 u58 58) u170 170),Z2807⟩,⟨Z447,(R u28 Z1347 28),(R u101 Z2322 101),(R u121 Z2944 121)⟩,⟨Z644,Z1592,Z2463,Z3257⟩,⟨Z808,Z1867,Z2653,Z3649⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4070,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u7 Z1132 7),Z2219,Z2845⟩,⟨Z512,(R u28 Z1399 28),Z2349,(R u57 Z3015 57)⟩,⟨(R Z702 u94 94),(R (R Z1653 u92 92) u94 94),(R u57 Z2503 57),Z3310⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1932 101),Z2680,Z3816⟩⟩,⟨⟨⟨Z334,Z4136,Z334,Z334⟩,Z1177,Z2236,Z2888⟩,⟨(R u28 Z552 28),(R Z1495 u94 94),Z2375,(R u121 Z3132 121)⟩,⟨(R u71 Z746 71),Z1751,Z2570,Z3384⟩,⟨Z948,Z2031,(R u101 Z2740 101),(R (R Z3962 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4018 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1012,(R u121 Z2093 121),Z2790⟩,⟨(R u1 Z396 1),Z1227,(R Z2275 u124 124),(R u121 Z2932 121)⟩,⟨Z605,Z1574,Z2420,(R Z3209 u94 94)⟩,⟨Z794,Z1818,Z2641,Z3546⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4048,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1067,Z2165,Z2815⟩,⟨Z467,Z1378,Z2332,(R u121 Z2980 121)⟩,⟨Z652,Z1598,Z2476,Z3261⟩,⟨(R Z833 u145 145),(R u37 Z1875 37),(R u60 Z2658 60),Z3665⟩⟩,⟨⟨⟨Z286,Z4105,Z286,Z286⟩,(R u7 Z1145 7),Z2223,(R Z2856 u103 103)⟩,⟨Z522,(R u60 (R u28 Z1412 28) 60),Z2359,(R u121 Z3039 121)⟩,⟨(R u7 Z713 7),(R Z1657 u92 92),(R u121 Z2523 121),Z3318⟩,⟨(R u86 Z902 86),(R u101 Z1937 101),Z2689,Z3866⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4141,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1203 u22 22),Z2241,Z2906⟩,⟨(R u28 Z563 28),Z1503,Z2381,(R u121 Z3142 121)⟩,⟨Z754,Z1755,Z2580,Z3390⟩,⟨Z958,Z2051,Z2753,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1020 u92 92),(R u121 Z2106 121),(R u86 Z2794 86)⟩,⟨(R u65 Z422 65),(R u57 Z1251 57),(R u101 Z2304 101),(R u121 Z2936 121)⟩,⟨Z626,Z1583,(R Z2433 u103 103),Z3226⟩,⟨Z798,(R Z1843 u164 164),Z2645,Z3604⟩⟩,⟨⟨⟨Z182,Z4057,Z182,Z182⟩,(R u86 Z1121 86),Z2169,(R Z2830 u39 39)⟩,⟨Z479,Z1385,Z2340,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z679,Z1606,Z2484,Z3293⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),Z2663,Z3689⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4109,(R u86 Z290 86),(R u86 Z290 86)⟩,(R u71 Z1163 71),Z2227,Z2862⟩,⟨Z529,Z1449,Z2366,(R u57 Z3106 57)⟩,⟨(R u7 Z723 7),Z1724,(R Z2537 u97 97),Z3323⟩,⟨(R Z914 u90 90),(R u101 Z1941 101),(R Z2699 u124 124),Z3945⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4146,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u86 Z1212 86),Z2251,Z2910⟩,⟨Z576,(R (R Z1521 u22 22) u26 26),Z2388,(R u121 Z3150 121)⟩,⟨Z768,(R Z1760 u97 97),Z2591,Z3427⟩,⟨(R Z968 u67 67),Z2056,Z2764,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z997,(R Z2061 u103 103),(R Z2778 u22 22)⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u86 Z1220 86),Z2260,(R u57 Z2925 57)⟩,⟨Z590,Z1562,(R Z2404 u39 39),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z778,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2615 u179 179),Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4032 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u86 Z1050 86),(R (R Z2138 u58 58) u170 170),(R u86 Z2799 86)⟩,⟨Z436,(R u121 Z1279 121),(R u101 Z2316 101),(R u121 Z2941 121)⟩,⟨Z635,Z1589,(R (R Z2458 u64 64) u176 176),(R (R Z3235 u64 64) u191 191)⟩,⟨Z803,Z1861,Z2650,Z3635⟩⟩,⟨⟨⟨Z187,Z4063,Z187,Z187⟩,(R (R u86 Z1127 86) u94 94),(R Z2195 u171 171),Z2839⟩,⟨(R Z491 u90 90),(R Z1390 u92 92),Z2345,(R u57 Z3012 57)⟩,⟨Z696,Z1641,(R u57 Z2493 57),Z3304⟩,⟨Z864,(R u37 Z1910 37),Z2676,Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4133,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R u60 Z2233 60),(R (R Z2884 u64 64) u184 184)⟩,⟨(R Z541 u67 67),(R Z1473 u157 157),Z2372,(R u57 Z3117 57)⟩,⟨(R u71 Z740 71),(R Z1735 u33 33),(R (R Z2565 u58 58) u178 178),Z3359⟩,⟨(R Z938 u3 3),Z2028,(R u101 Z2729 101),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1003,(R u57 Z2074 57),Z2784⟩,⟨⟨(R u1 Z389 1),Z4163,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u86 Z1224 86),(R Z2270 u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z597 u92 92),Z1569,Z2414,(R Z3206 u94 94)⟩,⟨Z788,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2627,Z3505⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,(R u86 Z1056 86),Z2148,Z2808⟩,⟨Z453,Z1353,Z2325,(R u121 Z2945 121)⟩,⟨(R Z647 u69 69),Z1594,Z2465,Z3258⟩,⟨Z811,Z1868,Z2654,Z3651⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4071,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u7 Z1135 7),Z2220,Z2850⟩,⟨(R Z514 u3 3),(R u60 (R u28 Z1401 28) 60),Z2353,(R u121 Z3036 121)⟩,⟨(R Z703 u94 94),(R (R Z1654 u92 92) u94 94),(R u57 Z2506 57),(R Z3311 u124 124)⟩,⟨(R u86 Z891 86),(R u101 Z1933 101),Z2683,Z3823⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4138,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,(R u60 Z2237 60),Z2889⟩,⟨Z557,(R Z1496 u94 94),Z2376,(R u121 Z3136 121)⟩,⟨(R u71 Z748 71),Z1752,Z2573,Z3385⟩,⟨Z950,(R Z2034 u39 39),(R u101 Z2742 101),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4019 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1017 u92 92),(R u121 Z2096 121),Z2791⟩,⟨(R u65 Z415 65),Z1228,Z2276,(R u121 Z2933 121)⟩,⟨Z609,Z1580,Z2427,(R Z3210 u94 94)⟩,⟨Z795,Z1819,Z2642,Z3551⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R Z1075 u69 69),Z2166,Z2817⟩,⟨Z470,Z1379,Z2333,(R (R Z2998 u90 90) u124 124)⟩,⟨Z653,Z1603,Z2479,Z3262⟩,⟨(R u65 Z840 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2660,Z3666⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4106,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u7 Z1148 7),Z2224,(R Z2857 u103 103)⟩,⟨Z523,(R u60 (R u28 Z1413 28) 60),Z2361,(R u121 Z3040 121)⟩,⟨(R u7 Z714 7),(R (R Z1658 u92 92) u94 94),(R u121 Z2525 121),Z3319⟩,⟨(R u86 Z903 86),(R u101 Z1938 101),Z2692,Z3868⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4142,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1204 u22 22),(R u60 Z2242 60),Z2907⟩,⟨(R Z568 u140 140),Z1504,Z2382,(R u121 Z3143 121)⟩,⟨Z758,Z1756,Z2588,Z3413⟩,⟨Z961,Z2053,Z2754,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z4027 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1021 u92 92),(R u121 Z2109 121),(R u86 Z2795 86)⟩,⟨(R u65 Z424 65),(R u57 Z1253 57),(R u101 Z2307 101),(R u121 Z2937 121)⟩,⟨Z628,Z1584,Z2435,Z3231⟩,⟨Z799,(R Z1844 u164 164),Z2646,Z3610⟩⟩,⟨⟨⟨Z183,Z4058,Z183,Z183⟩,(R (R u86 Z1123 86) u94 94),Z2170,Z2833⟩,⟨Z481,Z1386,Z2341,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z682,(R u28 Z1607 28),Z2486,Z3294⟩,⟨(R u65 Z853 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2664 60),Z3696⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4110,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u71 Z1165 71),Z2228,Z2869⟩,⟨Z531,(R Z1468 u157 157),Z2367,(R u57 Z3110 57)⟩,⟨(R u7 Z725 7),Z1726,Z2541,Z3324⟩,⟨Z917,Z1957,Z2700,Z3948⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4151,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1213,Z2253,Z2911⟩,⟨Z577,(R (R Z1526 u22 22) u26 26),Z2389,Z3158⟩,⟨Z771,(R Z1761 u97 97),Z2592,Z3430⟩,⟨(R Z969 u67 67),Z2057,Z2765,(R (R Z3981 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z2064,Z2780⟩,⟨⟨(R u71 Z370 71),Z4158,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u86 Z1221 86),Z2262,(R u57 Z2926 57)⟩,⟨(R Z593 u92 92),Z1563,(R Z2406 u39 39),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z779,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2616 u179 179),Z3488⟩⟩,⟨⟨⟨Z87,(R (R Z4033 u26 26) u90 90),Z87,Z87⟩,(R u86 Z1051 86),(R (R Z2140 u58 58) u170 170),Z2800⟩,⟨Z440,(R u121 Z1280 121),(R u101 Z2317 101),(R u121 Z2942 121)⟩,⟨Z637,Z1590,(R (R Z2460 u64 64) u176 176),(R (R Z3236 u64 64) u191 191)⟩,⟨Z804,Z1865,Z2651,Z3644⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4064,(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R u86 Z1128 86) u94 94),Z2217,Z2841⟩,⟨Z493,(R Z1391 u92 92),Z2346,(R u57 Z3013 57)⟩,⟨(R Z699 u94 94),Z1642,(R u57 Z2497 57),Z3305⟩,⟨Z868,(R u37 Z1911 37),Z2677,Z3757⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4134,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),Z2234,(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z545 u67 67),Z1489,Z2373,(R u57 Z3118 57)⟩,⟨(R u71 Z742 71),Z1749,(R (R Z2567 u58 58) u178 178),Z3372⟩,⟨Z945,Z2029,(R u101 Z2732 101),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1008,(R u57 Z2076 57),(R u86 Z2786 86)⟩,⟨⟨(R u1 Z392 1),Z4167,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1225,(R Z2272 u124 124),(R u121 Z2930 121)⟩,⟨(R Z598 u92 92),Z1571,Z2415,(R Z3207 u94 94)⟩,⟨Z790,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2630,Z3506⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,(R u86 Z1058 86),Z2161,Z2811⟩,⟨Z458,Z1358,Z2329,(R u121 Z2977 121)⟩,⟨(R Z649 u69 69),Z1595,Z2470,Z3259⟩,⟨(R u1 Z814 1),Z1869,(R u60 Z2655 60),Z3661⟩⟩,⟨⟨⟨Z284,Z4075,Z284,Z284⟩,(R u7 Z1137 7),Z2221,(R Z2853 u103 103)⟩,⟨(R Z515 u3 3),(R u60 (R u28 Z1403 28) 60),Z2356,(R u121 Z3037 121)⟩,⟨(R Z704 u94 94),(R (R Z1655 u92 92) u94 94),(R u121 Z2516 121),(R Z3315 u124 124)⟩,⟨Z894,(R u101 Z1934 101),Z2685,Z3824⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4139,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1189,(R u60 Z2239 60),Z2895⟩,⟨(R u28 Z558 28),(R Z1497 u94 94),Z2377,(R u121 Z3137 121)⟩,⟨(R u71 Z749 71),Z1753,Z2577,Z3386⟩,⟨Z952,Z2048,(R u101 Z2745 101),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4022 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1018 u92 92),(R u121 Z2100 121),(R u86 Z2792 86)⟩,⟨(R u65 Z418 65),Z1235,(R u37 Z2278 37),(R u121 Z2934 121)⟩,⟨(R Z620 u5 5),Z1581,(R Z2430 u103 103),Z3211⟩,⟨Z796,(R Z1839 u164 164),Z2643,Z3601⟩⟩,⟨⟨⟨Z179,Z4053,Z179,Z179⟩,(R u86 Z1108 86),Z2167,Z2824⟩,⟨Z473,Z1381,Z2335,Z2999⟩,⟨Z664,Z1604,Z2481,Z3263⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),(R u60 Z2661 60),Z3668⟩⟩,⟨⟨⟨Z288,Z4107,Z288,Z288⟩,(R u7 Z1149 7),Z2225,(R Z2858 u103 103)⟩,⟨Z525,(R u60 (R u28 Z1414 28) 60),Z2362,(R u121 Z3041 121)⟩,⟨(R u7 Z716 7),Z1712,(R u121 Z2529 121),Z3321⟩,⟨Z906,(R u101 Z1939 101),(R Z2694 u124 124),Z3940⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4143,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u86 Z1209 86),(R u60 Z2243 60),Z2908⟩,⟨Z573,Z1510,Z2383,(R u121 Z3144 121)⟩,⟨Z762,Z1757,Z2589,Z3424⟩,⟨(R Z964 u67 67),Z2054,Z2755,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z4028 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1022 u92 92),(R Z2112 u97 97),Z2796⟩,⟨(R u65 Z428 65),(R u121 Z1274 121),(R u101 Z2310 101),(R u121 Z2938 121)⟩,⟨Z629,Z1585,Z2437,(R (R Z3232 u64 64) u191 191)⟩,⟨Z800,Z1850,Z2647,Z3613⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,(R (R u86 Z1124 86) u94 94),(R Z2191 u171 171),Z2834⟩,⟨Z484,Z1387,Z2342,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z685,(R u28 Z1611 28),Z2487,Z3298⟩,⟨(R u65 Z854 65),Z1905,(R u60 Z2665 60),Z3746⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4112,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),(R u60 Z2229 60),(R (R Z2880 u64 64) u184 184)⟩,⟨Z535,(R Z1469 u157 157),Z2368,(R u57 Z3111 57)⟩,⟨(R u71 Z733 71),Z1729,Z2548,Z3325⟩,⟨Z924,Z2011,(R u37 Z2703 37),Z3951⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1215,Z2254,(R u57 Z2919 57)⟩,⟨Z579,Z1553,Z2392,Z3178⟩,⟨Z773,(R Z1763 u97 97),Z2593,Z3443⟩,⟨Z970,(R Z2058 u103 103),Z2767,Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456849 ok2456849)
