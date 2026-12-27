import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2295253 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 819267) (lf 286725) (lf 286725)) (lf 58827831861283) (lf 123709622509781) (lf 3178813)) (node (lf 1187975) (lf 1499283) (lf 12986944728738600452128) (lf 3441009)) (node (lf 18143619768341) (lf 11806208975238779568176) (lf 139104127393965) (lf 10201194520)) (node (lf 123708011454621) (lf 1053962173398220994) (lf 3195139) (lf 105565196386356))) (node (node (node (lf 78582687194285503361908741) (lf 126457259802696) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 136903761928345) (lf 3408201)) (node (lf 10805715085) (lf 31339772813353) (lf 1612349146718330918) (lf 3473791)) (node (lf 972865490711117960) (lf 1613893) (lf 62129856716849) (lf 10469531676)) (node (lf 55528088969251) (lf 909391) (lf 3244303) (lf 12214362166))) (node (node (node (lf 1368199) (lf 2031695) (lf 1368199) (lf 1368199)) (lf 35737416622125) (lf 139103322218715) (lf 3473751)) (node (lf 46730922074117) (lf 35738222026781) (lf 57731139051561) (lf 12886007872)) (node (lf 990879889489084564) (lf 98531217821735768159698950) (lf 827477) (lf 105564391079976)) (node (lf 30239321546787) (lf 51132995510293) (lf 3277083) (lf 12482895930))) (node (node (node (lf 7379454313395251101828) (lf 138552827412566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 9298167940976408625308) (lf 3375461)) (node (lf 1237015) (lf 4362592311) (lf 130857723322538) (lf 16107044871)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 25636487262) (lf 102266124582956)) (node (lf 26940786647049) (lf 122060287959238) (lf 3391789) (lf 117660629778496)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107044931) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 136904298930391) (lf 3350935)) (node (lf 1433735) (lf 33538661720085) (lf 141302345474209) (lf 3539313)) (node (lf 18143619751945) (lf 11806208974138999439392) (lf 7584211051) (lf 123155503644696)) (node (lf 8264866511433774596240) (lf 5167947789) (lf 3293443) (lf 12080242740))) (node (node (node (lf 10000375941) (lf 14227767375) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 1558297154291458074) (lf 3195211)) (node (lf 14027202705) (lf 31339772715033) (lf 127558852591782) (lf 10201653272)) (node (lf 50031738724379) (lf 46734143692805) (lf 13577312605488510992432) (lf 116558702215196)) (node (lf 29139809902597) (lf 1958095) (lf 3408145) (lf 116560447045686))) (node (node (node (lf 22541666164741) (lf 117661971955796) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 139103322218709) (lf 3277149)) (node (lf 99516339626131) (lf 35738221977645) (lf 132506789404873) (lf 13422878792)) (node (lf 6375596059) (lf 1646665) (lf 140754200363224) (lf 11274936360)) (node (lf 56628540153895) (lf 121510599237781) (lf 3227943) (lf 123157785346106))) (node (node (node (lf 42334217707533) (lf 16644833376) (lf 42334217707533) (lf 42334217707533)) (lf 132504104607917) (lf 6510338135) (lf 3457383)) (node (lf 47830836387863) (lf 4228341815) (lf 62129722662989) (lf 16912449543)) (node (lf 53328528777241) (lf 745551) (lf 210014103650366) (lf 109962706092076)) (node (lf 89464347826474012186542088) (lf 122060220711062) (lf 3375413) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 90673421238059478307602444) (lf 123709622493385) (lf 3473729)) (node (lf 927837191354318982) (lf 1396149973103861798) (lf 9445746397715736690848) (lf 3219847)) (node (lf 84628054252196339615170568) (lf 140750441922720) (lf 7449960495) (lf 16644243480)) (node (lf 1335331) (lf 14832738501) (lf 3482023) (lf 123157382692916))) (node (node (node (lf 13221666949) (lf 15033172047) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 1810525) (lf 3440973)) (node (lf 10403111059) (lf 35737953443865) (lf 62129454243941) (lf 11275395112)) (node (lf 1286173) (lf 117111747322053) (lf 141303419347177) (lf 126454307012636)) (node (lf 55528357404677) (lf 62128917192781) (lf 3375385) (lf 126456051843126))) (node (node (node (lf 40133852274697) (lf 131955623329876) (lf 40133852274697) (lf 40133852274697)) (lf 62125695672337) (lf 139103053717709) (lf 3342687)) (node (lf 117108525703317) (lf 68723839311917) (lf 136905372803241) (lf 14228185172)) (node (lf 10805829783) (lf 99135754527523827993837576) (lf 140754200363224) (lf 123156577386536)) (node (lf 88859811084653856798556166) (lf 120960574849172) (lf 3424553) (lf 16644522042))) (node (node (node (lf 95118293049477) (lf 2031716) (lf 95118293049477) (lf 95118293049477)) (lf 8855234388183685070992) (lf 105784551419033653416149022) (lf 3391851)) (node (lf 118207768879251) (lf 4228309023) (lf 68726792429613) (lf 94568200896536)) (node (lf 53330676293657) (lf 1695949) (lf 141304224686305) (lf 123156845821996)) (node (lf 8560081976655523119240) (lf 48934106603545) (lf 3408183) (lf 13423370312)))) (node (node (node (node (lf 873787397950718084) (lf 116561655005256) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062946280693907620) (lf 119311307448473) (lf 3178821)) (node (lf 3288473609) (lf 1396149973036613654) (lf 13134568226422339960868) (lf 3359103)) (node (lf 720660063086346376) (lf 565315) (lf 1080995317913600174) (lf 98966515908636)) (node (lf 11208532131) (lf 1695823) (lf 3227913) (lf 16644472884))) (node (node (node (lf 319495) (lf 15435874383) (lf 319495) (lf 319495)) (lf 16040452263) (lf 53332555767837) (lf 3391829)) (node (lf 15944596496389) (lf 1414164371814563866) (lf 62129454243881) (lf 12214255623)) (node (lf 88521223348365) (lf 1630279) (lf 9445818464107209818288) (lf 94569274638376)) (node (lf 99517145063557) (lf 62128917192721) (lf 3490073) (lf 105565599039546))) (node (node (node (lf 92919001325701) (lf 14362116182) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446929) (lf 9298167940976811344076) (lf 3473761)) (node (lf 99516339626117) (lf 95509714830349899516968988) (lf 7449960491) (lf 15033491552)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 17181941980) (lf 16644374568)) (node (lf 8486322024707295297670) (lf 1540282755513507862) (lf 3195179) (lf 109964048269376))) (node (node (node (lf 647185) (lf 138553901154406) (lf 647185) (lf 647185)) (lf 1482915) (lf 53332690051105) (lf 3309935)) (node (lf 6715326495144419672198) (lf 106115691372703) (lf 139104127639725) (lf 105563317338136)) (node (lf 123708011454623) (lf 1925327) (lf 141303956250817) (lf 16644407340)) (node (lf 1400875) (lf 53332287332425) (lf 3522871) (lf 14362001475))))) (node (node (node (node (node (lf 286739) (lf 1597540) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 119311441764553) (lf 3195197)) (node (lf 1302673) (lf 1532067) (lf 12986944728738332016672) (lf 3457393)) (node (lf 13745439023113) (lf 11806208975238779568160) (lf 1080994218401956012) (lf 13892780056)) (node (lf 106113677861009) (lf 5436448837) (lf 3227907) (lf 12080144436))) (node (node (node (lf 10000343173) (lf 131954818023496) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 8265118743802991411352) (lf 3424585)) (node (lf 10805715081) (lf 31339772813337) (lf 1612345848116068390) (lf 3506559)) (node (lf 1269787) (lf 46734412161093) (lf 62129722499121) (lf 13087506460)) (node (lf 29140078370853) (lf 1712335) (lf 3260687) (lf 13087719478))) (node (node (node (lf 1630343) (lf 2031823) (lf 1630343) (lf 1630343)) (lf 35737416622121) (lf 139103053766869) (lf 3490135)) (node (lf 46732801155093) (lf 68723839311931) (lf 62129453998121) (lf 1105987)) (node (lf 990879889489084556) (lf 127008023060679) (lf 827445) (lf 11274838056)) (node (lf 56627600613411) (lf 6241820693) (lf 3326235) (lf 13893058618))) (node (node (node (lf 1155085) (lf 15033204832) (lf 1155085) (lf 1155085)) (lf 106114751766697) (lf 1826911) (lf 3391845)) (node (lf 30238247673875) (lf 4362592303) (lf 1941613) (lf 16107233392)) (node (lf 53328528793625) (lf 647245) (lf 25636487230) (lf 105564659515436)) (node (lf 89462576903014139050622984) (lf 122060287959190) (lf 3522861) (lf 123158187999296)))) (node (node (node (node (lf 1106053) (lf 16107724912) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 136903762043081) (lf 3375425)) (node (lf 1433759) (lf 11363464596172608667668) (lf 141302345441441) (lf 3252619)) (node (lf 48930482233353) (lf 141300197744817) (lf 7584211047) (lf 10201366552)) (node (lf 8265006124671624773784) (lf 100344827939109294114897932) (lf 3350935) (lf 13893009460))) (node (node (node (lf 11074117765) (lf 14228774996) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 14967087323) (lf 3244363)) (node (lf 1812111379) (lf 35737953542185) (lf 1071984270166769830) (lf 10469212167)) (node (lf 10404368998033204142098) (lf 55530236715013) (lf 111225344864161882050265136) (lf 117658213859356)) (node (lf 55528894308389) (lf 1712209) (lf 3457297) (lf 117659958689846))) (node (node (node (lf 40133852209157) (lf 123159530176596) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672361) (lf 123709890928797) (lf 3211615)) (node (lf 117108525670547) (lf 35738221977629) (lf 136904835915977) (lf 1695751)) (node (lf 6375596055) (lf 57729796874309) (lf 17181909224) (lf 13892911144)) (node (lf 56628540137507) (lf 120960776315076) (lf 3260711) (lf 12483067962))) (node (node (node (lf 24740957888517) (lf 138553498501216) (lf 24740957888517) (lf 24740957888517)) (lf 106114751733905) (lf 6510338079) (lf 3506535)) (node (lf 47832447000599) (lf 4228341807) (lf 62129722662957) (lf 16912539772)) (node (lf 53330676293661) (lf 876623) (lf 141304224751857) (lf 13892943916)) (node (lf 89464347826477860678582280) (lf 1777753) (lf 3391797) (lf 16644571200)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 97318390243469) (lf 136904298930389) (lf 3506497)) (node (lf 1187857) (lf 1396149973103861782) (lf 9445746396616225063072) (lf 3391869)) (node (lf 84628054252200188107210760) (lf 1153027620231053472) (lf 7449927727) (lf 138548666662936)) (node (lf 2617548835) (lf 15906480325) (lf 3514795) (lf 12080414772))) (node (node (node (lf 13221798021) (lf 15034081376) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 53332555817045) (lf 3178833)) (node (lf 1269907) (lf 1531963) (lf 57731273498697) (lf 11543830572)) (node (lf 51129237020685) (lf 117111478853765) (lf 132507057856689) (lf 131951865233436)) (node (lf 99517145063587) (lf 62128917192777) (lf 3408153) (lf 131953610063926))) (node (node (node (lf 40134926082057) (lf 16644735060) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 121510330736797) (lf 3375457)) (node (lf 99516071190661) (lf 68723839311901) (lf 136904835670185) (lf 14362001415)) (node (lf 12819112095) (lf 99135754527527676485877768) (lf 2072701) (lf 11275108392)) (node (lf 127004935774371) (lf 990910679573102740) (lf 3457321) (lf 138550948364346))) (node (node (node (lf 139271) (lf 16912449636) (lf 139271) (lf 139271)) (lf 8855301943827497287824) (lf 1008928926708908190) (lf 3457387)) (node (lf 118208171548823) (lf 106115691405487) (lf 59930162339885) (lf 98966247473176)) (node (lf 53330676293649) (lf 1679555) (lf 141304224686273) (lf 11543543852)) (node (lf 1044928033423917192) (lf 53332287348809) (lf 3424567) (lf 1695811)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (lf 1062944631225090188) (lf 136903762026649) (lf 3227975)) (node (lf 5435957257) (lf 12819292327) (lf 1892455) (lf 3383707)) (node (lf 972865490711134356) (lf 581699) (lf 1974385) (lf 100066027552796)) (node (lf 1351843) (lf 663631) (lf 3178765) (lf 138550545711156))) (node (node (node (lf 581639) (lf 15436734566) (lf 581639) (lf 581639)) (lf 16040583343) (lf 53332555702301) (lf 3473749)) (node (lf 29139004497941) (lf 104466155389082) (lf 57731273269289) (lf 12214919222)) (node (lf 121506840682645) (lf 56630687899719) (lf 1024101) (lf 98967321215016)) (node (lf 99517413499013) (lf 101553901283135817486237712) (lf 3522841) (lf 12482797626))) (node (node (node (lf 110511187370117) (lf 126458199326806) (lf 110511187370117) (lf 110511187370117)) (lf 91882494582086001678942224) (lf 8265136760400524181660) (lf 3490145)) (node (lf 117110136348821) (lf 1564735) (lf 1630363545496281130) (lf 819207)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 16980476124) (lf 138549740404776)) (node (lf 1384489) (lf 1540279456911376406) (lf 3260715) (lf 12885549120))) (node (node (node (lf 647199) (lf 16644964464) (lf 647199) (lf 647199)) (lf 1482899) (lf 53332689952801) (lf 3342703)) (node (lf 7895918115861830975622) (lf 860289795624386718) (lf 139104396091597) (lf 10201096216)) (node (lf 88521223381137) (lf 1794243) (lf 141303956119745) (lf 138550008840236)) (node (lf 32438747504683) (lf 53332287332377) (lf 3359035) (lf 14362894422))))) (node (node (node (node (node (lf 548883) (lf 15435874371) (lf 548883) (lf 548883)) (lf 102816082665643) (lf 136903762043093) (lf 3244349)) (node (lf 1433745) (lf 1532051) (lf 12986944727638820388896) (lf 3482023)) (node (lf 18143619768329) (lf 11806208975238779502624) (lf 1135037413930401964) (lf 116558433779736)) (node (lf 123708011454617) (lf 6241787981) (lf 3252619) (lf 13087703092))) (node (node (node (lf 11074084997) (lf 16644636744) (lf 11074084997) (lf 11074084997)) (lf 3154468903) (lf 6376104027) (lf 3457353)) (node (lf 14026940553) (lf 35737953558569) (lf 130857454854342) (lf 3539327)) (node (lf 32437673631771) (lf 55530505183301) (lf 62129454063665) (lf 109961632350236)) (node (lf 24741763391493) (lf 1695943) (lf 3293455) (lf 109963377180726))) (node (node (node (lf 1122313) (lf 16912449615) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 121510733455517) (lf 3539287)) (node (lf 99516071190675) (lf 33539064438813) (lf 13282160193960349040712) (lf 1597575)) (node (lf 990879889489035404) (lf 7896134315035445444742) (lf 696373) (lf 13087604776)) (node (lf 30239724216359) (lf 12544200349672429617172) (lf 3375389) (lf 116560715481146))) (node (node (node (lf 24740152582149) (lf 126458870415456) (lf 24740152582149) (lf 24740152582149)) (lf 132503030833321) (lf 53332690034775) (lf 3359079)) (node (lf 47830433718291) (lf 4362592287) (lf 62129722712165) (lf 2031623)) (node (lf 53330676293663) (lf 630851) (lf 25636356158) (lf 11543273516)) (node (lf 89464347826477860678582308) (lf 118761685827734) (lf 3178801) (lf 12885721152)))) (node (node (node (node (lf 1204357) (lf 2031683) (lf 1204357) (lf 1204357)) (lf 59926403915789) (lf 119311441666201) (lf 3408193)) (node (lf 1695903) (lf 12148048020) (lf 9445746397716005191888) (lf 3449251)) (node (lf 84628054144109948558278664) (lf 141300197744801) (lf 7584210991) (lf 126454038577176)) (node (lf 8265006124671624741008) (lf 14027432133) (lf 3424517) (lf 116560312827956))) (node (node (node (lf 13221601413) (lf 14362001487) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 14832853147) (lf 3260747)) (node (lf 1812127763) (lf 35737953542169) (lf 130857387475110) (lf 10470088732)) (node (lf 981871590655615122) (lf 46734412128261) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 55528088969221) (lf 53331750395977) (lf 3490065) (lf 123157516910646))) (node (node (node (lf 40134925950981) (lf 14227898452) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605713) (lf 139103322218701) (lf 3277151)) (node (lf 117110136283283) (lf 68723839311925) (lf 136904835915945) (lf 1695879)) (node (lf 6375858207) (lf 44535120437257) (lf 17181909208) (lf 116559507521576)) (node (lf 56628540203047) (lf 120960776315028) (lf 3326247) (lf 126456320278586))) (node (node (node (lf 42334217674757) (lf 15435874404) (lf 42334217674757) (lf 42334217674757)) (lf 132504104607913) (lf 6376087639) (lf 3539303)) (node (lf 47832446984211) (lf 4228341791) (lf 68727060930605) (lf 85772107743256)) (node (lf 35736342700049) (lf 876611) (lf 141304224751841) (lf 116559775957036)) (node (lf 89464347826477860678565896) (lf 53332287348821) (lf 3473717) (lf 138551351017536)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 130303739076749) (lf 123709622493337) (lf 3522881)) (node (lf 5435957261) (lf 1396146674501730326) (lf 59930162274341) (lf 3416479)) (node (lf 84628054252200188107194376) (lf 140750441808032) (lf 110620845065368920025317422) (lf 92369446043676)) (node (lf 2885984291) (lf 13758931085) (lf 3547567) (lf 126455917625396))) (node (node (node (lf 73735) (lf 819279) (lf 73735) (lf 73735)) (lf 12819226795) (lf 53332555816989) (lf 3211601)) (node (lf 1220629) (lf 1414164371881812010) (lf 57731273498665) (lf 12080021511)) (node (lf 85837127663781805736280084) (lf 918844288368394372) (lf 141303419347121) (lf 16644276252)) (node (lf 99517413499043) (lf 53331750363153) (lf 3424537) (lf 16644489270))) (node (node (node (lf 79791760605864921497911300) (lf 138552693194836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446953) (lf 139103053717661) (lf 3408225)) (node (lf 117108257235077) (lf 33538661785629) (lf 1080992019110232232) (lf 14362402902)) (node (lf 14966595743) (lf 99135754527527676485861384) (lf 1711436585126035516) (lf 126455112319016)) (node (lf 127005875314855) (lf 1761367) (lf 3506473) (lf 12885450816))) (node (node (node (lf 253969) (lf 131956831289446) (lf 253969) (lf 253969)) (lf 1499317) (lf 1843297) (lf 3260783)) (node (lf 118209782161559) (lf 106115691405471) (lf 139104396091627) (lf 100065759117336)) (node (lf 106113677910173) (lf 1794253) (lf 141304224555201) (lf 126455380754476)) (node (lf 1044931881915957384) (lf 53332287348761) (lf 3473719) (lf 14227767363)))) (node (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 1062946280693858444) (lf 136904298930377) (lf 3342663)) (node (lf 5436219409) (lf 104465886920854) (lf 61029808136231) (lf 3408255)) (node (lf 972861642219094152) (lf 1614019) (lf 62129856946257) (lf 102265050841116)) (node (lf 1351717) (lf 647239) (lf 3162383) (lf 102266795671606))) (node (node (node (lf 1122439) (lf 16107044943) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 68725987057693) (lf 3359063)) (node (lf 46731190542357) (lf 35738222026805) (lf 62129454227529) (lf 12483354682)) (node (lf 121506572181645) (lf 98530627489893313900199942) (lf 1024085) (lf 100066832859176)) (node (lf 774711505958748292) (lf 8855446076609906966672) (lf 3195163) (lf 13087752250))) (node (node (node (lf 110512261243017) (lf 131955757547606) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783085) (lf 9298167940976811344028) (lf 3514795)) (node (lf 117110136283269) (lf 35738356244535) (lf 16040960235) (lf 1106020)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 140754468831452) (lf 98967589650476)) (node (lf 26940786663433) (lf 12617996333166656798742) (lf 3309867) (lf 13893107776))) (node (node (node (lf 647215) (lf 138554572243056) (lf 647215) (lf 647215)) (lf 1532087) (lf 12986944728738600517712) (lf 3375473)) (node (lf 7896026205551422750854) (lf 1581121) (lf 139104396091565) (lf 13087473688)) (node (lf 106113677893785) (lf 1925315) (lf 1157563658807279808) (lf 100067638165556)) (node (lf 32438613270563) (lf 48933972287513) (lf 3391803) (lf 15033172035))))) (node (node (node (node (node (lf 548899) (lf 15436636262) (lf 548899) (lf 548899)) (lf 129204227498147) (lf 119311441764505) (lf 3277117)) (node (lf 1302663) (lf 1482805) (lf 123709890961569) (lf 3506545)) (node (lf 48929945346057) (lf 11806208975238511067168) (lf 1957999) (lf 117657945423896)) (node (lf 123708011454609) (lf 5436448781) (lf 3285391) (lf 109963242962996))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 6376087579) (lf 3490121)) (node (lf 11879587985) (lf 35737953558553) (lf 130857454854310) (lf 10200743943)) (node (lf 32437539397651) (lf 55531042054213) (lf 13577312605488510992464) (lf 13892812828)) (node (lf 55528357437477) (lf 1827023) (lf 3326223) (lf 13893025846))) (node (node (node (lf 13745036271621) (lf 16913129596) (lf 13745036271621) (lf 13745036271621)) (lf 35737416605737) (lf 139103053766813) (lf 3359067)) (node (lf 117108257235091) (lf 68723570860077) (lf 136905372803303) (lf 13422362631)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 141303956185305) (lf 109962437656616)) (node (lf 56628003282983) (lf 121510599237829) (lf 3391773) (lf 117660227125306))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 6510338139) (lf 3424615)) (node (lf 30238650343447) (lf 34638576148527) (lf 68727060930661) (lf 2031751)) (node (lf 35736342732825) (lf 745549) (lf 210014103650366) (lf 13087637548)) (node (lf 89464347790445215167578120) (lf 999917878962077846) (lf 3309873) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 2031811) (lf 1597573) (lf 1597573)) (lf 90673421238059478307651620) (lf 136903762043033) (lf 3440961)) (node (lf 1695919) (lf 1499191) (lf 9445746397716005191840) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 140750441922736) (lf 7449960551) (lf 131951596797976)) (node (lf 8265006124671490523280) (lf 14832771277) (lf 3449251) (lf 117659824472116))) (node (node (node (lf 11074183301) (lf 14362992726) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 122060556427418) (lf 3342667)) (node (lf 10134659219) (lf 31339638497305) (lf 1908841) (lf 11274616839)) (node (lf 981886983952621714) (lf 97926681079912863791333380) (lf 13577312604388730732592) (lf 10469802012)) (node (lf 55528894341157) (lf 62127843418185) (lf 3211543) (lf 12214632502))) (node (node (node (lf 22541666230281) (lf 126458065109076) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 139103322218653) (lf 3318163)) (node (lf 99516339658901) (lf 35738221912093) (lf 136905372803273) (lf 14227767303)) (node (lf 10805829787) (lf 99135754527527676485877828) (lf 16712007896) (lf 117659019165736)) (node (lf 88858040197222780681601030) (lf 118761551593620) (lf 3375401) (lf 131953878499386))) (node (node (node (lf 9887797112474236461060) (lf 16107044964) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132504104607889) (lf 6376054815) (lf 3211625)) (node (lf 84023517438318590189256710) (lf 4228309039) (lf 62129722466349) (lf 92369177608216)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 141304224751809) (lf 117659287601196)) (node (lf 792726454291169416) (lf 48934106603593) (lf 3359031) (lf 13422362691)))) (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 792728653582860428) (lf 136903762026697) (lf 3547567)) (node (lf 2214731785) (lf 11437260579666835849238) (lf 6778560549) (lf 3473789)) (node (lf 88520954912905) (lf 1597507) (lf 132507192090855) (lf 94568469331996)) (node (lf 2886000675) (lf 15906611405) (lf 3383707) (lf 131953475846196))) (node (node (node (lf 188423) (lf 1695844) (lf 188423) (lf 188423)) (lf 12819226791) (lf 53332555767885) (lf 3375445)) (node (lf 46730922074131) (lf 1414164371881811994) (lf 62129454243913) (lf 12080701492)) (node (lf 85837127663781805736230924) (lf 954875284410613892) (lf 132506789224625) (lf 138548935098396)) (node (lf 99517413531813) (lf 62127843385361) (lf 3473689) (lf 138550679928886))) (node (node (node (lf 92918464454789) (lf 123159664394326) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 139103053652125) (lf 3440993)) (node (lf 117110136316053) (lf 68723570745373) (lf 1117024664621220008) (lf 15033171975)) (node (lf 10671579287) (lf 128106595147973) (lf 17181941996) (lf 131952670539816)) (node (lf 6715398561535624495238) (lf 1540282755513507910) (lf 3522857) (lf 13087801408))) (node (node (node (lf 385041) (lf 16644882534) (lf 385041) (lf 385041)) (lf 1532085) (lf 53332690051161) (lf 3285391)) (node (lf 118209782210711) (lf 106115691372719) (lf 132507057873069) (lf 102264782405656)) (node (lf 106113677910169) (lf 1794255) (lf 141303956250849) (lf 131952938975276)) (node (lf 1044931881915941000) (lf 48934106505241) (lf 3506487) (lf 14228676692)))) (node (node (node (node (lf 2483200005) (lf 13422592072) (lf 2483200005) (lf 2483200005)) (lf 3288719403) (lf 136904298930329) (lf 3375433)) (node (lf 82209907429036952849055752) (lf 35737953558581) (lf 1612349146718330950) (lf 3441023)) (node (lf 972865490711134344) (lf 1630403) (lf 62129856913457) (lf 105563585773596)) (node (lf 24741763391523) (lf 778319) (lf 3211535) (lf 105565330604086))) (node (node (node (lf 1237127) (lf 16107823216) (lf 1237127) (lf 1237127)) (lf 26941189365801) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 29138736029701) (lf 35738222026797) (lf 62129454227497) (lf 12885426183)) (node (lf 720662262378037388) (lf 98531217785703672605851654) (lf 1024053) (lf 102265856147496)) (node (lf 1368103) (lf 1744981) (lf 3244315) (lf 109963645616186))) (node (node (node (lf 7379382255801213173892) (lf 16644751446) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 9298167940976811278492) (lf 3539297)) (node (lf 7822122132367603810436) (lf 4362592315) (lf 15906726059) (lf 15436144742)) (node (lf 1318945) (lf 8560262142083443769480) (lf 7449862207) (lf 100067101294636)) (node (lf 57727649128487) (lf 119311441649815) (lf 3326251) (lf 116561118134336))) (node (node (node (lf 9961593105864873607174) (lf 16913465468) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499299) (lf 12986944728738600517664) (lf 3408241)) (node (lf 1253401) (lf 96716463925156082222497824) (lf 132507057627309) (lf 109961363914776)) (node (lf 106113677893777) (lf 1925339) (lf 1157561459784024256) (lf 102266661453876)) (node (lf 58827831877675) (lf 53332287234073) (lf 3522875) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p2295253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f430f458f81d605a41ec847f0b1e18fa08bc263061d017e0518023022e017a4dcc5ef0225240626889008c5f18bc1b749b78a9e1534267857c936b06ac25f81ec936725b418449b188060f324d7c443085d26b61da83529357195c242435d8842134c02e835c93530a9c16e82ff134f22844ce49a5899e10742a849a381ce038c44b45ed88c60fa22e9c5ed0ba52686204854c933f15e444e499d81d60a4a4cdc33b09452666133825d012117962f2807e932f0ffc4c14973882615ec2a645bb87fe25ca2dac68d0b6916562ca85ba8b3f167c03f45eb851617ac08a488d8676127a2cbc59701d622324cac4cb0a9116462c885d29327225418249918ade152a44dc89b03d9174634685d0931f02f44b9498d91ce12124c5c56b113926260f683071137226c2e84987876605c41aa8307130b226c3114983876612124c0c2c1130118ae315836e9303059c18148e391c625da4bfc5d30d0a16da4bec4210a9d25ee25f804503d925e61fd8171021d04be058812e92ef0fe419383c492e705a44b9497587fa25ce029811492e3107c2a6462d857e0c022c3c36f0b0e18b24b7c1c505ce0a42097c157025d16e632e85b892db226c2da496b8a5a0d3c2838339095925a6104821a92cf130c1d9835292cb07241484963806e00e414a4961896a07240f2495f88860f4231ec69b0c7904b6216812c92bb0b84180495b81aa0f3a130c26f04c20242118c0a7046202424acc50b08d2159a443c6910b01063e12c83b90a5d062e28584b9110d02660c58083031d025e04c8097060d255e428857110952556174829292a7142c29349518e0a253e2a0870a8c5318a41b7490f921e1bca4a6c9070611252e20b854e929303442c5c45507990bd62c5862e85e70bcc17a494788d21592464c6e7101e23224a2c5450f51250e2678548928314f4389493f83ea06640fb493d89a6153a49dc8711273150c3cc4937926a1e3429e879a926b151429f885492672494498c78d125f15043c9490b92161d4a496c50b094124ae3ad89298a761d4a2e3c6950b8d249e2a28704924b150c2a2884c92470d0c1f249218a8221c248fc787123b150c40f491b863a0c7c1ae49198a8621c217ac2f50121245e2a287de8bdb16442f6491587460e941af425f84be0242331c6950cc50e3627e8556866f0d7c1ae838d066d163e2c7865692271cec488c5430ea5243e2a1870a921b16bc2dec6910b79178634a85e091c7121431cc8e30c71242e2a0874c9213150c37949078516222c30645d98b5e1a442ec490588421542481c41709a624062b585508fef1fdc00c48ff883a15b42a848fd8da220ac04847bd8f7a1af400c45db8b8219dc2ed426d84da07d247dc7810f3615bc3cc45cb8cee172a451c1c91145231e16e88a491272364329419b833620642a0881e9113227c2e7419b9196164c40d819b114e1bfa2c9c4050a99066e07f827b0d92205c3f883d5068a09d42c987d903360374463419b84f6232c36488170fe20a34444819b103e00642a5854d0a7600cc209882707a2155c449845509ba13d426a84ad03ae0214045823703120c422c9c2750b261e922fcc5f907b21654322459381d60a9c17082930bee164c32188fb07d6104c1ec8469103923ee465854c91f30ba42b248f7821e17be2f7869b0b6123d603f836f0b3e1a4431448f191e217ba479c321079d23c62cb860b060523be22583cc91db104c47448eb88aa1562474c4490799232e46588270a76207a451c8a30601239e309865b8cba196a472c41b0a9d238e34a86548d271554349867e91c314a42b088ab91b219f234cc8ab0d3122ee23486158c2a22ec2b246678d1a199a46fc5950bf1237609182b691b705ac18248d98d361a6246ac2b1060d232e40f88250a8220642a187870fe2235446586fe91ab106c06b83cd079e114419a88cf80660a32465c81f104a15bc3ec856d103a15ac41185411032150c3c386c90fe205c446788d50f4a0b8415388cb0b2e182c183824f0ed209ec13c81b70032235e06e828c91970a9c17085ef11960a4c20280eb1035235640f854311a709d43c348d18cce1a3434f48cf903e20942b787d90ada20740b8856b1046150c3c3874704aa0ac446788d1060d233e40f88250ade1f642b6881d0a8220642a187870c16165c34c88cf080a206c234856511a30b8446648cf8c16165c40f88250ade1f643a382b10a861e1c46588cd84ea1e92465c6990bde0b84149856501c203ac23183e31035232613d88c784f20062462c157016203e2461c5970c7a0f62460c50b0a5122fe234847e917b059c18448bb8b2a1a9245cc4550ab522d623488b4916f0a9c17088b581d6159414988b38d3e17ce34685f2916310142a748af8d3e22b6346863e91571a6c30545eb8bd61a542d948a98c3a169e03f858b0b4d1a4e34a8692914f106c2a646658d361992452c2a5048e072417f88a385222286305889f8d3617ba44ec4d10a95226e346860e913304dc09a806b024e049444bc00900fe1604348859e8b0b00242c1c5850b0522562ca86149127110c228838091231a5431c488f80120dbc2c1868b0c5522362f7829291171a542f545e58b3a1a3c2f24889836606e400c437d86fa0062443c1c9094110ee1d8843b0909221621a846508fd220e3e8877910f60afc16e824f0601220614f82a70de5) (ReplayFast.packedGroup 6 0x16b430785d10c16236444f83fb07e20ff416e88c70ece041c42f88770686201c36283e6900f118c2b2410787e2041c43086d510f1041e1f883fb12aa038408387f70a9215b442b892310c91fde25784cb03da069c4364767904a209c40e88210ada124c3eb85490756208c2578767103d1fc615282a70ddd1f064078717057e1c7219bc7f1066e1c5c38e87350dda1c5412382dd0602182c44f899d12ca1cac36a8730866f0cdc3ddc5410ea50cde19b86f10e261bdc37d86a70e021c4412382dd0602182c3088613113e160c46c85ad0cb62594358870d0f0a1f5c384870f087205ac21d848508fe0ad423584670ac60ee426c88f4866f02f40b387bb0ef21d8416e89810c16183c44f85b5133a259408a876f0eea01142658343066d1eee0b380bd048e0c2430785b5021e0384075869b0fa2217c463892310ed1a6e1708167017a091c184860f0b6a04540278049021e182c2c1889f0d36204442287d30fee201a34dc0bd02ce091c184860f0b6a043c08a804f0092182c44f869b0fee1f043dd86b1131d1a6e0b380bd048e0c2430785b5022a013c024810f0c26196c30688910c16227c46386b10fee039c07188130d3615b42a484cb107220144c74813817a10e424283c507360c644c747f18fe21c5c38e87350dda1c543928737048e0afc16e80530602182c307889f0ba2259439887d70e66130c0f681a70e5d1fc63f8880f85820b3c3b047f18fe21ce439f87490e861d1c37782dd130202f40b3860b0c1e160c2da810f022a012c0288807101707f415a4807931e07ec15a47f190061c4c3f88710900702f40b387ff8ffe0b743b087bf048e014c184896d02291ffe181860b0c1e227c2da810f022a0124029804f0fde20543fdc6b1131e1fde0e082908fe31bc437b86ff048e0b74180860b0c22184c44f85ad0cb6259438687850e1210e43eb816b090a0ecc38747d78ad61e8e26385488f0b15b42498549075612bc263870b0e1e1d9e275852e8e8b1acc3c647238ade1bf62ae899106220c54299822f845e0bec375c08304e11b0e1f582c5055220a43fa82dd1302059c123860b0c1e184c4d4889f0b6a174442486b10816102440c884b00a616ec08980b90dd61b0c4c746eb80ce0ed42ce46d98ade1532366c2c505520b744c08167048e182c30788a51352227c2e8884f10921b3440c86d592aa1b4607089d08d9b014c1ff884b0ada1524257884d0d93069c0f646b384f61aca362c0e112a91b0e0e0819f03c51ace13c868c8d5b0aa441487f500a6045408986ad0172263a358c1c505211ab6033859d07560edc1da884b12ae124a0abc7490e86225a058c157016203f234dc7fd10621b5c44b46958242046420380fc8d231c540d5872e8d1f005434640198dc60062345c6d90d151a1637586848d071aa434146778dce19da33ac6bb0ce919ce36086728ce31adc338468d8da21fda334c6d50cd1197636f865c8c9f1ab432746478dba191a321c6b10c8518c635986308c131b2430443818d9a0e0218fc043063d0c5e3618316868b0e941a24347874a0d1a1a0c39d06810cfe1ce833e867b0e7419e434186360d0219fc31b067d0cf618d833c87031b141c04017802e0e02007c00f0701005600a83808033202c00c468b8ffe0062342c81300311a0e37e80188cef203c00c46758f460062339c7d7003119c63c280188cd31fec00c465d900e0062327c7230031191e40180188c871d1400c46318ece0062304c7f100310dee1bd8018863f0c7c00c4317862e00621b9c37300310c7618e80188b9b18242e645c38c12170a03fc64f00fd002632780088c5319dc33a45c98d16172230dc68b0c35185e34886288b031a442c046038d22180a2c6c68f0b19175e30b85d68bc7185c2f140218d1a0082311c68d0c45169634a85a48bfb1a542fe459d8cba1672313c65d0c85189632e862689b71a1426d45a18d0a16822d6c6850d0516ae34286688b531a1431244298d3610a226dc67309b5169633884da8853191c214438b8c620e2a04fc5a9013d16862d5809e8b3b16b404f407f8b4a01fa2c6c59d00fd16262d0807e8043163401040098b12002244cc2c51131263e01b89a292370fe44c748c7857e231a19bc91b066d274e1f8888693a3102c491496989f225a20e7c039039d074601c81d087770e6c1dd432f86320cba28ac3a10a2911c61cf847080ab00d402a434180760d0219fc03b067d0cf601d833c81df00dc07749a58aee2692118c3a90461018601e8060877b0e8c1de40fb807e03ea07ec03f01f903e601f80f883af01040eb41d980820762239c3a708e50cd618e83348a330ea428c4345863e0d121a3c31f068d017e01e805e918b00fc46249cf86861292443c0eb07b1168e2d1807e8b5f03bc00488870b5d273609181428b03160400445ff864e0d422fdc1c903d1177e30b85fe8b071a6c2fd436f825600242c185be85eb080c1b782f50bbd11be23183e0800704ac001820288db11bc23688f49397021404182fa93930d0c1f345a38cee168a4e3c1ab0ee527163e484690f8d03c607883e293870ea41d284aa871f141c2b1435987220e3c1ac49c185f20bdc04841af835e068c3a949bf84d6097a278c4f109da21ba230c3b30a5d1176230837508b926f607083e29377038423183e288cb11941eb45998d16166231fc34f07ae)) (q (ReplayFast.packedGroup 6 0x204a17ac20b0f8a1fd441488550e520b7416081671302156430586130ada15ac44f858311b2196c425885108760ad414882b70ac6089c26c81c102520bd22ecc7f10dfa1764465c8c90f3117663f8820b11961c4c37b86ed05ba0b042ac856d0ad61c24387825512ba182c44f858311b2255414882b7056a158c2b281c50382049c09284d9040611a42ec80ee91971fc4465871d0fa602f40b385590ada15ac3e487cf07f610e41708255060e182c306860f0c26199444885b50cb6062c1e285bb022a121423f87cd06421efc02283ab138a0d0c1ad49db802e00543de48cb8fe20b7446587370ab215b42b5872d0e6605c41fd8255060e182c307889f11b2188c4ce896512aa1594395873101c2118c4e883e70e4a0ce402989669357005c00a864e91970b743f880bd02ce2604305860f113e16d44ce896512ea153444c86d590c221e436a8826917f04540878049009e1fea44cc0bd02ce0b744c0860f0b6a25d4305889f133a2594309865b0c1a22442b688cb10260fec42b86d510c9204e05e8115021e01240278813087212141e2839b06321fea409c7fd10621fea37ec7c50e0a2154429872905ba2604305860f113e2364311899d12ca212442787d710a215642b6884b12aa1594070846313a20f9c40c83390d1f014c1ff8966841b005c347419f8e8a08340cf873f0e7a1c543ad87590dfa1c8c3a046fd8dde02f41f587f105ba059c4c0860b0c1a183c309889f112216d432d899d022a1d3c20584090e8e1d4421c8485069a0f120cfc20d0e8a067c3bc877b0de21d7c2d987230ec516ce1548717017a1d841f587c105ba200c4c0841d0816183c3b8876f0b6a03ac4bc419f841a1d140cf87b50f6e1bd43ce871b0b661c8c3cf45b3858a02f41f582b1048e059c184860f0c2616d432d811500a61e9420e840b0f5a204c3d5419f841a1d144a787450d56067c490434b838a276a0cfc899033e0b1438f87370ade1bf20cfc89907d6067c45f856f13aa1c7c21c834b05cf102c4ef87e0833f226415483eb0e6e1ba44088845017a067c20e840b10d6218421c816901d6043c2d885b313d2227c2e382e713ce0a5245fc89907d61bf40cf841d081622fc4d5843913bf11a42c746fd8dfa1c7a44cc7b90e461f4a0cfc2a907d6226446388270dd2204442287ed0af615e4435887d0986067a44cc0bd05520fac4ef88270dd2204442280530a9612bc0cf886b081227bc430419f80a602f4154843902d216ec2d885b30b6e227c2e38591026e067c033889893bf02f41f589df0dfa27b24f7c0eb022127b607582a90fb227ae029811093bf0fac45f840913561bf41a5c169087202f415486bf0faa1f6c3ec80530b7616c42d985b70b6a227c2e388910b22195c09b83c5090a019c1a5819f113325bc44c49ab8dfa1f8a45fc6fd0fc11aae15483eb0f82091c2e2880d10821f4439a82dd017a059c180860b0c1e16d408a89dd021d171612387c107d6171420e840b0d561c74396872b02e226a2355c247055202f40b383090c16183c2da8115021e03ac3e387f9105a0b744ee45c5848e1f0415483eb10061c7435587210e4a0b7402983010c16183c44f858311b216d44ce872b08121cb40b887ff022602dc06080e7066f0ad415b856503fa109c1b7420d8e8a0cdc45f85c5135608343da87b70db21e7a106c2a9041a0fec4ef87eb10fe21a42ba855893c7005c00a867693bf15344ea87ed0af621aa4eac56f0ada1f8a4d5c7410eb61b643ac45c58ef21dec36c8762841b171410648bf8e261be436c87108b8b17143e882c50e6917164d582c513a9083645f89e30fd6203443f86e510821f4439a80bd0ab215d42b9886910f60ba421c8169049627a4087811501c203ac4ee89df10be17142e786530cfa12bc09b847f08c60f9c1a188770392142c0f2820d0a5127a62d885b3113e171c14886b113cf04dc0e08067113127960fd889693c715344eb89e18ade255a4ecc11113b203ac3f049df85d201141b0889f13ba25521b0c6370ca60f14242832107560d824eec04f0092227c3fd49db8382263a4ecc2e90222045407085b1113e25944e887e693af150443949578a821f923fbc4af03d607243fb48bf92ae1fac412887f0e6a02f42ac85750ae621a445f887a92af255c4eac71f0db21cda4d5c7b90db21f4a4abc0bd12ae209c3f6854d0af615e443588bf10f9268e2fb862707b5255e2a688c7817a15bc2b6856b0fb21f8c3f488bf887205a42dd83b30b6a26aa088c1110b62227c4aa48a5849614ba18dc52f0ba21a0211fc0530b9e187c0cf835306aa0c6c1ce8329131e071411f81ea833f07040cf81e890730e744548340866f1d1419b8492902710e445f44938a821eba19bc7c10fe20cdc24987170e3a1cd437687150e6e091c16e83fd07f60c04392872d0c1615b444f854912ca132c39844938fe21d9c39c873f0dde1d6c3ac82dd13020ff41fd86110e8e1d442d6856d0a92124c25784cf0ea60eac3ab84eb101f093c29747678ece1de43bd87610de20b744c083fd07f6182c3b48771113e15b43c2c9650a92132c3ba4767848e1d9c38986f70e220b74180860b0c22227c2d689650e1a1e1438483f907da1bfc36a87068ecf091c0b383fd07f60c2430785d1020e1f443e987bf0f9215b42a484cb0f961f340d38960820f091c0b383090c22) (q (ReplayFast.packedGroup 6 0x2dc0608075866e01d42ec416d88161522038c07110a9058602982550986261a0a5c32710e5051e2b182b9044e136403f86790a2901c616e87130fe201c439b8167017a2604305860f113e16d44ce896512ea1b52038c071016603240a340b3828202cc0a3c2790d0903be2d485b680031fc4077814700021f1437b85590ada15ac3e487cf02e20b8412a818a8003000437989f100e301c406c8144809b130c1d9804d06520d52000c2dd0fe215642b6856b0002006c0388145016a03643c187890f1a1e443cb817107f60954183860b0c1e227c2da85d9009e0452000c56b0ada0b740008547029605c40b68255060e182c44f814b02e20b740b68255060e1d144ce8965052206fc0b0416d8f2e09e413d801882c3182c307861311b216d4311865b0ac6141c0b083c102da102c253885a82db129c4104161894e21d20a5c79104f2042e13d868a821309ec34640018ad615b4105814b05ba17c42fa85f7113e17cc2fe88910b2216a42dc86270c161a7c0ee82dd02620a3c2b185650742118c000817107f611a42358467060e094c12182550f2e2174370807f0b4617742e080ab057213641018191003203240a088c507c502ae09580ab01c6043a000c3a105ba1b5c3fe886704aa14342858509060e05840b6858d00fe168c2d386190bba193430e800108e218bc1f880eb07b60cfc02984c306460ebc1aa400186ce109421382b9040600040e0819503c60794029810b021212fc19783c483bb212c4fc885082970b744b2899d0ad615b44aa829112c6038407381c5029607f4247817107f60c1c129825503be077441c883d1012217443a834b13a203044118115065216dc2d48350891f0b7414881c512aa039c070896312ca26743fe883110ae219443389d104aa2074183805307fa130c0b681010bb2168c41c83290c9a0d4430f862111b222442b283c5084a11c20fec56b0c16183c30888d90c4616b42b1856508c607f4233855b07f60e84271848f04aa14241f187f910b212fc297818f0b670ec447a448f90ba21d443789d107ce208c19c8053098217fa0fec56d07c6215a0a5c84b10a22124427817104aa274418388190c16183c02983ff11b2188c2b2896708c60ce41f341478fe2051c38e87c50dee059c2ac856d0ad61f243e783fb05c2095437e8306828f03bc3f882dd028e1bec35386ed05ea0b0400d85590ada15ac384870f04aa2574305889f0b0623644aa8291056e15940a580ad038211a42d7414781de15642b5856d05ba082c3f882f5003601dc44c872d0e6605c412a83070c16183c309889f0b6a188c32d899d12ca25541e0872b0e6203844e8872480ef0b7436787f510521ca416089810c16227c2c188d912aa176414882b50ac6038c03b81c109b2002600485dd040503be077814703fa123c3bf41fd83fa123c37941fd83fa1d74247c0d9028a00ac14641fd8fe2050e16e862d0c1623642c1889f028618420a3c7f10f82051c38e87610f8a1bdc0b386ab017a1d9c0cfc69b0ffd051e077801b0fe2067c4a8856d0f82051c38b876d13be16cc3b34147891e0b742b5856d13f6182c44f8965133a23642c187c1056a25544b181fd01c2038c07385bd1132051c42489d1109d067e077801b0fe2254416e87c1033e1c5c3b68167130216cc05e87670c161ffc44f8784891f17143618728833f0b74316860b11b2160c44f87c1056a25544b185630aca07f407180e70742118c2de819f0b8a1b0a0cfc2dd0c5a182c44f89650c1e1744123848f0a92051c26587f7100a27720a3c16705ba18b430587c1113e1ac430785b50c26051c0cf83fb100516f63908336833f091c39488190d9a1ab20a3c7c110961cb4083880281df067c3f880ef0ec21f1437b82e1048e15642b6856b0f921f3c0b8818a81df04c43f882dd0b7a1bc437d86a70c5a182c44f88d9028e15b4077414785ba18b430588d90b06227c15f81310aba138c4f9895513ea02b40a381a5066d16f63f885bc921b15ac46ec4c70a9516f616e85590ada15ac4fd860b0c1e1844309889f0b0623642da86230cb616f40a1876911ba1dc43bb86d182e20f020a1c2dd0d6225944ce895512c6158c2b280e301ce050a325c015002e18c2077c70912aa15944f9814b08d2119c056812b121a03ba314c9d10f0d062e183860b0c1e184c44f86650b6a188c32d818b0f9a0f043df899d05261b443e343c187f6014c26183b312ea0d541e084848b7b0b744b2899d12aa258c14885630aca038407180e7038a050c3b789d10ee9050e1d08131048e0afc4f982b50246109c0ff81430256018c2e085bd0c52168c3258515009e05b42d083b908e127ee31687710eee27e60b88255060d27de2a0877293eb091c15f89f30602048c30681430bc2018c10849f3848e0afc18082b70bfa183246ec2dd0eda212c40c8247057e05c41ff83010ffe182c05a858311ba0502465c89f12c918b6123862c833f0a3c0cf42e78ade275421c83eb05520b9c46347fb92ca22240f245d985d20aa43fd895485eb1fc42ec88cb05ea1bcc4f8c27913cf09ec34142f587d60bd44f387370fa602f4160816705ba0c0c305860f113e16d44ce897510c227b6205882693cf279c3bf827913d309ec3de49e787d615642b689df0e3209e413d864e93bf0b740b389810dfb182c306860f0c26227c44885b50cb6) (ReplayFast.packedGroup 6 0x1e9c00b800f002a19d211fc2b104aa05c411f8306842b15ac10a82e78a8221ba10ac215045d0b661fd897904670f6431e85b0845f15043e54215800208544f040f781ee11cc1f040ab815614b2113c65b0d0d08564a782550926085413a856d0f221e3c16f84690c2a089a10ac21504ea09543ca850b05be158c34c8226842b09542b68215045e08cc11fc6130cb6183c31185b505621b42119c07511a508be16f8227856215b41838171042b09d43c84203928e1eaa0fec56103bf22bc1eb41dd886610dc317414b85be0c0434c800281670ed41d6806c81571a1c32d848480eb102c010c4cb0a9d000e28585628003000403a88550e261f4c43f80210a8a000a04fc5890c360cfa032c6230d01000e3cd80650fa60ba4154884510221ba404f886b07f6000c43e80ab0be217dc2f988910b721a7c03485650ac6152c26384cf10e621e441385130a1e25dc21b806c81570aa44b288dd10f1027e2a682a907d6102420e8861104e03ac4f540038a361f4c3f6828f0006082c18a822f0621000e1fd82e90552211440886e9000626744aa82910a9a218407181c10816152c4138873095e014c0a583b306aa187c31085a911b22244055856508f225da010c54510fe23ec0108065816a02f41468737016600ac0a240218fda0aa4174857910fa01dc2bd886b07f6211440886e9013e07744ce896512aa0a44430887901c2038c0e089d1104e130c1d981df11b215942b184670a12008403284ef00d9077e1fd82a90b6201a411f41dd8496211440886e90bea17dc2f985ad0b721a7c03485650ac611a4284886100da13bc1d8852f095e130c4f6854e813f1fb42bd886b07f60ba42bc887d0552211440886e9000626744b289550522218443c80e101c607044e8882700a6052c26183b306aa187c31085a911b22244055856508f20f12001c2a905d201dc1fd85f7113e17cc2dc809f0d3e01a42b2846b0b1a01fc2d186010bba170416c800280eb000403a87b900521f420d4c00f13b5069626584a680eb01d40a4419f89fa15720cac00f13c5064603f85a30bba1704101812b05710526490885280db119c23588f480d3013c0b7811480430aa44aa80e307f601942ec81a500410196125804f02de0ee408a85b70b4201a4032888e80430aa44aa80e70bb2169c024862f076210dc036832d00420e2a083c053098607b204fc43902d20aa403b83fb0b6218dc3298149087611fc24285f308ce1a7c2b1850908d60ee447a4075800201d4083809e831701240f44107820e15620b1c24900ce08420a1c76b0eee13ec0a1414987f611d415481691025050e007864a8283005432341078ade245a04fc09f01de0a3c3914105802e0054007867081df255c3ef40ab87660fec32c85b70d4212144ba8563086610dc0608509111d027e174820b0ab215bc3ef82a90ade27542b587d50fb60fec3f48107020a064415480770fb61f5435f871f015626744b289550fc21f9c07089d10fb2014c1d980ef04ae050c4ba80b5028205140918063056e17f404f41438b6216dc2c185a1056e018c4e640ef80a60aa44aa80e707f6176441c80c101dd02ae1fd85f10bee17cc0a185fd0b721a7c2e082b70aca052421380aa820b0aa403b87db0d7e05a40b1816f0b4601fc2d385c10bba1874001899d12ca25543f083410fce0384071810513a21f644b3861f0b06236415b8565084e04aa001c5f10be617f434f82b7056a15942b1842709b2000a083c2a90ade15ac3f4807713aa0fec3ed87d50d7e041c0c582d90323231c05e82e7087227640228049009e176444f85f306c21a7c26585630a161f9a0c5c2a900ee0fec3ed87d50d7e1814303861b028626744b2895505221f841a087e701c2038c0e0858513a2012406087d901df04540778966828717dc2f9865b0d3e15942b1846b08ce14242d18587077210dc242410782d2058c0b782d90c06167a03bc1c50a1a0a44459856280eb1be4014c56f0ab1000600088530a8a00043e882dd0e22214c3f880290ef20afc316860b0c1e227c46c85b5133a259442f887702861aac39a8167017a041c3ff810f0686038440383e68053000443f87990fa20b74147871110a61fc413c807505ea1cd40dd8167017a2604146860b0c1e1844014889f0b6a16b42ad899d12ca25d427184fd10be21dc412887b10e20d0c12a84bf0a52141c25681d7045a08cc10b407584f201c41468145042a156a038c0d9019219da000c001126a01c42a287c480e31fc415e82dd00e2249c03b85450d9e1fd4414876d0c5a068c305828b113e160c46c80bb017e01d203bc2dd0bd2222c44f860d133a2594316830306021dbc3ba817104aa1dc40c5877680e30af43f8820b124e01c40c885450e5202ec14581a900ed064616e85e91116227c306899d12ca260418183010e561cc40b882550e5a1ccc0c5c4090fad01c63f8892704160b7415e81310ab215b42b5854503ba182c44f858311b2255414882b5056e15942b180e301ce07140e084d9084e04ac2ed820280031fc400088550e261f4c3cd80710ef60afc0c587370d56059c05e8107033d062e098818b0e2501d64aa80e300e9062e16e862d0c16227c4ce88d9031625544f9856501c6039c213812b08e2170c328418b85ba18b4305889f0c1e16d446c8583057e21540b883fb108a20443748855117e)))) (q (q (ReplayFast.packedGroup 6 0x28de2588518946710145194a358d321b5a519ca1b0a9e13341a38a22946308cc0894a2f8af6154244bc1c50382225a516c15d01f1221e07583f7110d28ae46f899c945305c44a381130b2a1a92513c23703ad28962b2889308fd288e20289df07ca02bc0ae83cd085611ca1edc0eb06760f6a277c4ef0ac5160605b80c10b010196297806506a923be06d88ee944323640014a1f881e153231fc3270c7d287620b8942940f05fc0ba89c1140d286e269894a9433143428488f4942f23642b2496d860625b40894a15804600bc0f94a13876612dc4a944ab899a12aa31dc63b06a92846205893c941f0c8c1a749db8962276a496c4b112592236285888c941b11d42be4a0b8d3e1592504c2d1060114c62ac85310ab5281e4cc830e940b0ecc24148f791ee0a4a057c3e507c2057405780f89367159c45589b2940714842b148e78ba216d408a828903d9166e473848280df16342cd806e91c30b8c286824511c2159a500c2e1052127fe1a7849f0cca187a4fec2e3048a0c1a4fdc0e1052527e6333869f0005077e19d81de93eb03541e78027023927ce22183cc92b70ccc4ad45b3877216ca0b6c4cf02d9230e1fa86d71186182a482c4cf120927c6269854a93db13342a549eb91ce0c1a4e2c3070d3225624d9c3b3098614b24d5c3b311c52656275852892ff110c2ac48ed882e2652471c3f9090923560b888d49063127c335862707ad09ae05e81690872238a12fc26b106227040ba825f061d09ae0bf826b0629233e12389c691470a9412a82e1114522de158825502ce26cc4b147d3882615322afc3ff056205c412a80530766130c08a85b70b6a16b430786570a5a0c1c2af84828f7b15ac2a541a983521f2c2a185410efe1f1406680dd04f21ef2117c169021d06a60d4822f0f891f4619d89aa8f9b259445083068f8f189c33547bf854a0b8440142ff8c1e0bfa35ec4490ada156231ec4c100a607b44bf8112878f13bc4c341a98f96150c3bf863d0e7e14ec3e983c707a21f0c4af845103521af413d827906fa1c760dc828c8c7b1f2c2a1877f13d61f441e383cf08361bdc20b87bf00a61f2c29d87d307a223b43e484550e3a05a420287c707d603ac154863c878f1f443e5853b0fa623b42a1877f0f860f1c20b8331079a110c22a81a90e3a09d43ce893d0e7e1f3436c87b88f9b1f240b582e1116e0a943e78255060e182c44f896500421f3245bc56b13d10f1e3e585430efe0f1c1e68391119e0cd20b0c3ff02c119662d48658878f1f443e5853b0fa623b41e387d1080a1f1c20d86f70f96150c3bf853b0fa615bc3dc89c5116e27ae13a879c878f0f1c3e5853b0ab21f4a4f4c4f50aad249e2b58558910f0cec493463d822616c431e88869137226c18448878f8e271444342cd85860b324c9c15f1325278e182852f13c316b430849df880a0f8248bc99d122e274a2a4c5770a92131c267834693bb0b84149435b86420d6a4edc50b093d22a6250849f038e22a419e49d987960f344e6c031066902e602480b90229039607480e5112d271e0d3896192c2232c2e749ab8976072415289a3894619b446f89648ec3158445585268d7f16d432b42cd859a0b44169877f0ec21c7435f81bb036a27a24c3c4690ac125e61548898847308e40eb4963856202f40b38974924f268c14a49178c4e17da470c8ab0a59234e13d8630918f1c6c06c8674918b0e6c1ce865100ca0d4a31dc5a90c7522f612a88bc917f0aa4158879e91330ba445a488b91662672418c9c10621204e3c384cb0f292046174880392ca22cc0014429825210a230cc0d901921a32178c61705e2186447a46bf851a09ec13c86be8fff0ba42b147f78a22158a3eac72d01920364345478584f619d23b3c9630d711b6e41a88010db623d22ffc3150bfe0c423a2c12b056d1c8e148834b05251bf602481ad03d9064e0f6819303d51ba64238017001e005434246d782e20c0a36ac2df04aa0af4180420d90560832368c4fd0a021b3641f8017001e005400c414190de20dc27d8017001e0502361c4fd10dd167e12582550ec50bc617882ef0b3d1afe06c87bc8d630b04356c16b06051aae06480d90d051a6e219847e8cf300dc01a81128ca30e6c1d0852c87070e141c183c48c9b0e6c1cf84828c9725940a346378b72045230ec16f0c3910a62198467085118861d0839f0ac11876027825707721672176c46b05d90bae17586198a1a158a000c0011215180e3a586028c0f25542f789788c0b03642e5c1bb05190b66075846905b10b7616e83030c16227c2c188d912aa0a4415a82b70c0215942b180e301ce08a40cb8427025607442e585c08c07003c00b80150c85180616f8002800300042f445ff85f209822f4c9d710a902ae0b48439076602aa2eec41d0041176e2618460800300040a445c58a1615822dec52d08f6159a2d0c50909ca14a2176c2ed0ac9129e25c850b11c10e3e1c784a68a33142c00184ef915614a2247c23b0a31085631780e90b4d000600082150f5211e613a893288e30b7c316420d801e0832212c2df130108562a2821487830c5418882f913310ebe00789aa8717068c4e340f781ee0f92172c2e305ca16221b3c60b11b20cba1b0c5410e5d085610a8558867f13a429743378f1e0cbe16f8946820b1e2c082432d8e4a09e40648608865305c40b3872c85eb) (q (ReplayFast.packedGroup 6 0x10c1ef829d04fe0c7c567829b00ae2702567c8b114fa2b362a087de9597278c1a486a915960d1453c4acb9576278c5608ac98a8621b2560c4b7157f150c42c434580860d1255dc6a913c6125c39d8abb0d6e0d2423a89cd12652af62a0878c95771adc1a4878f068a12dc3ca8a79899a07542544497892e0abc15887811322294a24bca8f092d149e2348a04892f0abc15888fb0d52278c3c0879b15761e543c9854d0f161adc261805307660ffc29385071466125c16d8a7904961d741e085590aae281c1cb84f90e32041413584430f1929e61d980650a5e0c9c33e878d11b210144a3878e892f1e4c51984c307660d2453c8065092e0c9c3c6449794f21e4c519852f0d12175c2a686b7080a0d1425681bf092e079a293c54d055e278c261805307660ffc293867d0d0223643118355064e1e3420289870f1d2aee0ed83490a362a4624d84d494f308f4187452789860ecc2938a3389c6155a4f1c9e3146629e420b893294f3278c53c873b05622a442a64a97877e24ca53cc2af122128ce3a382af0f0d278e07f830b123d097e2b7825e939b22c420284cd068e03de4ef80f711030dd42158a39139a0f2a354c0ff13c6220418586a9157922063cc82a30f691aa607f88811466264454786a8946728cc1518a758a861eba519c9e3099a2aec25b8a7501fe11d435b8a331265278e4f1877d05521cea4f1c2a3055e1cf2354cac10f35144e360830b1102144c53c86a913da2afc5618ac9150e0ffc1d984b7152e164c4f1826b155a0a9c13c827b159619ca564c5410fa6278a25bc4b70a1620c2354cac311022b240dc86c114f20c2c289827703521aa4266854f07d614ec49a856d150e0ecc565826b11ae278a565c58f15951aa655f86a906160d1c28986c114f212f44408acd0f3e180435186a10cb616ac29d888d0f6e2a5c2b68aad150e288c0b483ff0766278c21c8484959b2afc3608a790d520c2c1a38513097a0a9c17480030d4216ac4468a970a761fb42b68a2315992b264408ac9159e09e43394acf84f62202566c54113c52b26153878584f21e1253cc7b3054e1fa2360c99f113a15ac3608a79159224d2565c71b054e1c7a564c53b158529e613a86c1133e22742b58a8f14f12b1e512846910b12b161da81730909293e01983d0933712cc4cd46c1913a15ac52741df87e611a40ef89468d770c94195888e8d531b0435d82a70d5128de3848413146d297e23483d69103297c44086f895871f9415387ae95831c4c15187b695671cbc06c8ab2957f1f9c15387b0957b1e94151878695771e5415187b0952f1f8415387aa950f1eb415387e28c770c9c1d9863b12ed278e3d482a70fbd114e0b883b313c511162298445001d0e461e783cd07220cd253cca790f3524d63db82a70fd9144e3ec82a70f490fc63c882ad0fc50c2e1f8830b0f260fc42898a1b126a1504543430b87e2144c49a8a1b0a8a2a1a14dc29b061607d249ac9f109a6264450d851307e224d429e8a96926b24d43c64a9789a6264454b879a950f2a1c3c64ab58f2a0ab43f34a7d8f260ab43f243c78962142c1e3451387e2243a0e7c197039d0b8e17185130ac50fc61f88a7c946f150438249e789ce28da4eac28d036606e44f343f184ea0fc44ea8a1b150528be29d864693ab14f41f845e984f6163c13c868a8b1f036438e43f187e228442698ab51436152c49e8a2f151a10744ea85e913ae26443f084690b1e1c7c146827b04f203643394ab985d2251a55ac4d30f3e26443db43f1854e0fc450d8aa184ea1ea21f8ca1115420fc455a4ab78a761eda55ac93d083a29521f8c27507e12ace32380c90e5d0fc6234817107e20a9c5568439144a2ac616f8aaf84ee06a2556c27b04f219d4463871c95570b9c4284aa9846e0c3a553c53b10dd2a96435856b10cd2a8e4248aa18a82216254fc53d10e52a7642a856b10a12a6e2a0884a953314f44264a97855a286c2a28a8c952b2a542bc856f10f92a563f4856b0fd92a4e2bb857b0fd12a4647d8a8f8a7e14ec3c94a8d8fbe15bc42a4a8b879a0f2c066831c951314ec43145e9877e17a40dc81b30ade09ec33949d593aa21aa543c2ad0fbd2a1629e8a838a762132540c4930f5129fe2a2877c94fb286c4a8493f927e0762440c8810de929ee21c8a2494f30ab43f64a7781d60ba414c88b3128d29d63d582a30f1d299e29e878c94bf297c533879e94bf0ab452f4a738a761f92538c8610a7a21222c7c4390b1d29be3db853d0f5129b629d887885330ba414c4a6b89621282517c3eb14d228bc3ef86f907e21f82534ca6914d6212c1fa884894d70fec1f8885694d31c1438483ed0e0d299e3c082a30df129963db8a638a761eba530c53b0e15297e440877c8e8b17043a240bf82e20ac417d404b817e012c08a411f80c2047a52ec11b0046047a52dc2a10e820a7c39e42a185560a843cf4a5984fe0c7a52bc84b14ab15044314a538f26294629d879a949f1c2c29d8712949b1f94525c53b0fd91c9e29d8736875f1c9c1d74a49899a153a418c33b07e611a44184a47908613ec27a819485f7014c1ff8114811b023404782fa948b0b1415b4435886a119c23f4a43876611f2520c0f5080e0f9251fc4e30862157251ec12102a204720bfc45709f6156a0bac17f02e9273e28b89ce82eb05d40484a3b8c161b5a51cc4050799) (ReplayFast.packedGroup 6 0xe6410487168993118c2b34031879600c41e641f5888611440ca40a5814a02a40fa442b899a1d4a1acc9cf09920d0c1f0835908560652250c4cb12950f6e19c83e487b315642268441122e06521d7c87f10d6102443043a98aee15321d3c56b0e650e96429873508aa21fa1c2c47f070a120a1d1c40b13910e6622a844308a20eba1b8c2df057a0c0a046c8431622211c1d183a7011a20cc2b68b051056104c1b840e987b628ac322408d8e96023441d883701d21c0c0e78b1881d3023441d85bd0f4e20bc1fa80eb01d1073e26688e481d31ab4046883b0b7a1e9c3a583a5075212ac0df882f011e13dc14c87c2811f11a42fc408d905e1d2c04684b7102e134c047894b1055023e35687dd011a20bc25b8817122a1c0c0b8874b0616142c234808f0fe61b2c1cc83ed115e274c4ac89c70d4a1a8c35084e3112a189c32d85ab060e27f41ec848308fe027429280e9086616242d985c909b6073c25049d3811a1ab43ee882f096e205c48a8703115e1e9c16f827d0f85271e04686ad0fba20bc25b8817122a1c0c1f6817108d22c4442389590d46196c23f84310ab522be23482e113a622bc4ac49158e96134c2108914938715b44d0482f938e20ba3b5c76b060d1ab61d283a713c22c44423856f0e9627b441d808d106e270c2698817096e1ab441949c39622264442344f78f4e1f7450084f692ef15bc2ab44e98ada1532272c259048a1394274806c8f1706e441f474b811e1d2a333c33b07ad16f6047874b03aa13344e1408f811e210a246c1c91259023e5848275091a2c44423856d106602343c587dd04aa1e9c15282e1011e20ec25c81c90a1620dc53586670d3e16f2047c1db074a023c1d4827903ae12b241fc0d305191e2e246856f162514164d388d4891b2c1c28283a3074e104c2468449162514162828703107e1e9c4bb878b1066271c58a882e938f0e941d389c6962b25e455749e1905e271e4ef8b06907f25dc13a878a8f7b229c499476b93c214b2356c973163114ce2bc85568a0b20dc4538b18811b2c4c421808d107e15ac2ab44f784ee1e2a1bcc2cb0d590dde0e48296811b0234421437188921232046c837162e20fc1bc837106ee141427b8533011a09d458a408d898e20ec0468b150ad61dac3de8247061e1f72046c08d04ee2c523dec7a70ed61ef43ee82a5138d1ef62b5830f04ee023227bc37906e21ef42824377907e0ddc36884f6963b15e42a544f78a7613da58bc83f06ee2c5c3688b1109ed2c5e58b874a922b017448a4a01853e280258bc37906e22c5c2824b1b85b6251a58bcb17107d2c662a0882a962f262c42149a982ce26a24e3c2e1138d2c562a1878a9627211c588c53b106d2c3e22b8447002d2c363c08b0b8a861f92584c78b12ef150c41b46398c7225da583c82b160b150441b4b038ada2c06227855895ff15043b64afd8a82213a570cae10a861aa224bc86d092e218a57dc41d08120d12150c2a10f020a943be446f8cca23644ed85c5067211ba4eec89f11b2277457cc9bb0ac91a062a088548b7b183c34085bd060d2bde438853b10fd2bd643685430f292bce29f887c95e314fc3cb4aef8f2e095439d4ab7953a0b8455b4aed8ea209544334aeb820e0ecc18d4ae9951221aa573c51b15a612f43a949c584aa2712572c7e30fd21f6425b87e692a7140427c80169157000c455895295c7218c570c5430f212b7e3cb80030f29080e10187ac95bb14fc3c94adb95b62b7443684b910dd2b7625a84bf10e92b6e3a9875709621d5256cca8f15af1e6c56ac54310e52b4e56984bf0986207a569c86f0982208a568c53f0fd9253605d816712992b3e207842106890e5e2ab83970ab12b2e174829085eb110c22882f4918f04c424987a904f6036c2b0878500661ebc1e88455156d15861468279118d08ae2b2822b0ac105be0b7804f02252b06223855882ff155c0bf844709ea0bd255dc53b153b0b843d749a38c2a1b5a473c851153a250a374c43d02d611a41f98a2485ff174417f46d5836a06ec34246c9839212d44d14445879a11141c844ff89821b2207cc1130bde0a5a006c3e1015e05741c8800d01f113de27f84f70dd1145e10484f70a2e138216ec2a705b918ee1fc863a82c30ac40b0462185561b52178c62105e11c8e154872291870abc47343fd88d2230a055c3fd01551aee18c86ba8c7712f431d40b3873e02ca50cc3a1143116ce1cd85b291ef0a8c47b48978072225a072c03701c911b61cf846c8f9b0a943e64607854e181a036c39f00d92ad60ed800085b30a9c16c41578d5e055a446c4b111190f6e1f783da8a93010c2a44a3d8ae61562443c2a9110d144e07f8512907300ec41c41438da2050a4e7c4c9139d186606d86188d57033c35546d189f21b42361c6c30ee506564218194868f010c1a349e38ad60e324e6c0e102be046a07eca3d01f923ce05a88f2922f13e42ab422f81d60fd411748f191e20a4245ec4d10aee1542443c1c9110d1aa63c384b70f1d125e40f84b710b10f7e307830685370ac445e426b88d2245a02bc05712321e6402bc4971576244402b8abb13c60d2435484751582249420289cd04bf00fc02183e480af015c56589e306921aa423a86df156a2734427886d10761b7c1d983ff0a7a09ac43c825f0e61015e5658abb055a1aa426681d513da270c2a782810952))) (q (ReplayFast.packedGroup 6 0xc1c2b1815f02e611ec28481650d6a1e0c3c988f5097e0cfa0b2c0cf051a048413c83e1004a0c7a08dc2a508c60b8431640ed815a0022030c86f13c61dca026c14913820a94170823911c206a42b286a511be25544b280e1009a151404f80cf02360a3413d811d02f609e401280610cba132c4be409f8f2a1f5c3cb404d854a0b842b286a511be2554070896512de29fc35186270c4a225412a8621060e057c0b2817302361e0c3c484c30f1e0fb452f80ed009a027a261c795098627441fc87868237033c08d44c384aa1e0c3c48795098618a2470c2771265130e15282e10986275c1d989b302ca05cc47085090b4e07744de8a42938303d44e087a89327033c14682770f0a05fc0d4879d037600943d985650ebe048412a86a5057e264a4e0c0f5092505fe2b5817f0ab126f650b86528bcf0724565407f813a01fc50185e704b51e9e2f98a0a8c5b26f4149409b8136121211cc62d083608e443446e988861e9a11cc62d08361fac316841b0eb203d411c862d077e101c20c841b14b21ed417089c110be2094374887e938303d4316841b080e08e41df8a590f6a28241f589c110be0b84537c8bb13d71ac455749d784aa27ac50249c185c205ac42f8469128e28943528431112a0c0c16589d68c5b18b452b454791422b2a0ccc28d0332151c2ac4301848e0b3c180462d8c5a03ba3e3c7c7094518b611c83eb01ea18b439e874d0e2a0b8421c816b0eb2103c58f874e8c5b08e41f580f50292103c210862d150229bc1708ac71092270440c4ac782d610e429e8b1f10c12a0652c853d0e6d18b6316840f07d62c4456382e115012b1e563884911762c9a563c16b087215045634b2782d60c1c58bc24704aa1db44f1885095df281c4f18aee96230d8452c4a7f806e00e414b493781ea1ed211cc239126e106c57b49378472034420d893714e31154146827907a200cc4f081bc926f08e420d893a8d3300b419a423994ae03bc07a8239121618b61528a808473242c0a480f501de103c34c82e10c5a24dc0678a71129621544a386a5112a08e43b6896b84f60a3413c81bb0d19245613b82cc8c5b1a641708421081e24cc067827b051a09dc13c81a91546245419786a50d461a8444a88df0c4a16b43168acb12ca06fc0cd83eb13ee278c0dd8ad30c8e197400c832704aa0ecc4b546998f521a643ce854504ee1df234cc40f0f5604c453f827b0ac209dc3c281a903760cbc34c875e94ff29fc3d44a098fd60a943da49318376190a48ac4a50c1609dc46c832f0f89129613d828d04ee09e43e2868d0c5a06ec3b64239848e28220ccc4a9094a066411c46998d3218b2076c291052603b444b479d85c20b7c3ce483b872200cc1e7435b87560d6a07ac27501e90aae2a0868c81eb2454155893b14922b8c49d82ab122a20ec49888e5143603d42688ad8926324c441dc2ab1276245449988e5143603d42688543162103d607a827f018e20ea56ccb170f2922164428774855709d41558ae2957f150c43142ab84ea0aaa539ca73152927d619d83f307ad236e07089f50721204e1b0872885572c341558ad88fe7150c29f88728557244c48a877f12661fcc453856b11ca12bc155849b11b61e3c4098aef0f2e11a41f983b304fa0cdc35186a10cb616b4502852f02d6138c45c871891b724543bf89330fe6229c2b5827d03520b7c5958abe8557229c2b582ab0f2a1e3c577879708d209f40d4833705be1a94253889509c622e438c8b1311b50aae453856b055609f40d482df057a2c9c595c9470d4a22543108b298a8621ba593c85b16462172592c7310e6612dc3924b2384aa052a442c76f0ed212dc3bb477f84ea24ea19bc3370efd1f761c2888511e903d607a83e5023a1f741a34b2188e21dba58fc46914491f7602d87dc93af0b3c2ac855b13ae1d7258cc3990e511a6e233869a962f1aa43cb4b1385820af438c4b11892e21ba570c85915c22172587c1b303721a2a584c1b303721a32583c1b3037219a2582c56305c6143c0364a7b82d629ea535c69906e1296639a841b0e51290613e81a8940f281c520875d059e1c62520ca2d05961c5a516c2c9048e0c02515c1bb0d15281e1808303048e05ac38b409f873a027a500c8d9128e1fe2172c58905ca090c18349e18ab2156c4ebc4fd0afd274e0b2847e8e7f1cfc39d491584ea24524e7c08302a604640128060818b03140698676938f14ec43849c18dd221524dfc5410c8d26664a58953950621524a5c53d13ad245649d841b126522be16f836786ce1ac2423c1b3037219da263c54f0a9a131c2be484381b6162a41dc0f5080e29044fa831e906f1144417c00f002e20ba419c18302ee0242417c0150d0520ae0078015002e191a40bc4cd09a60d1a3f9c0f50fe51e8e2bb87a28fe729044fa87dc842f0ae40fc82168f4f11443d347dd850229623e1c00f002a005c33447a7802a003c00b868a8e9715641cb844303291cfe15e873e8e07156427c84470419075e0cc81d68d971b2c3a384b30ea91b2e26084b51041166e0b8859b0605003600683e48d5b28b41f0408d811a2c3a222c08d088917fe04689be8bf302344a945c9811a281a0bac08d02e90f0604683c08b7b02342ff400f811a003a00ac08d002914960468998802f023400b44f7811a2702130c08d04c10bce04682f28123023404844db88aa) (q (ReplayFast.packedGroup 6 0xd7c198808488e302a450889df07ca057423983bd86ea110c4ec40a5877a02944a943bd814a252a10fc4d10af902a640b854e814b087c02682cd126502161de8085015224fc052421f843e255a230c4eb0a3110a625e84eb0766203a10fc149009a087c1f683f90a8a10a413c827b0f1619a4508860888531e3c508878686031c94508872a843f087c1708149009a24cc13c827b0f160c7c180864f14f6118c2348669081e0f82180c27b04f2163c4df417388d6274a03fc307090a088c03f409d82e60c1c04e8484859b09e413d868d161220fa150c27904f61e2c33940c584f20314146827b108d0a16583828c84730e841cf8566843f013407a879f0f5224dc10f877d04ee2ab40d4879d047224043d98285049e1d7c0db883f0f090a16160843902d60c1430588d908520bb4261820284730fac2078a7b08d21eaa10fc0f51289074e0e984a882f705ac1678302813f09ec2b0404d809a2ba40bd804d043e1e4406b87e30ea203d43d68239013e09dc3e480d10ee2091c15282e110c611c40d3860b0c1e227c2e8896512aa219407087d7023a25ec43340d184f2034210fc04d157d05ee0268a5681ab1f54068c27b14560a3204fc869009b027c0268a4c818f1a8c31389f4809b0134063809f0e8208e406887e101aa1e0406b817b11ca132c08d417b81ea1e7c13b87b905d2154c3f387e502f62a542a6417b92b2234424640d5813e2c2a068c09f0472013406a8b0c818f1fac04fc0c7013e24aa063c09f01ea031c1528a64818f027c2d9804d047203d406380d114ca0b8410f817b05c20a1431687190e56035c4a382770d4a06a416688df12aa2734181428590c21e6c5378736843f03d453282e101de087c316824d8a761cba10fc79b13d61cda0bdc60b113e23644a38965098e216a068c239009a16cc04f80c714a603444db811b90760a32063c7f3013f16cc026823901ea027c39e82e1018e296c39d80d701aa09dc3a781a908d20cbc35286a3112a177c32d89490e2a05ac1608305056a0adc092811b0e7209e4146827b1261046e10f816b0d5e1d0c3a4824f03fe09343ab87dd0ad60fcc2a884cf0e8d031e07a809f0e7a0b840268239018e1d3c488873b04ee06a41b389490e29031e170894901aa1c5439d83790d6a182a04fc5b3047203d404f80c7054a0a843d5827708d206a43ce8993065e1c6c352816b05822254182825502f61eca063c09f0b66013411c80f5018e0a140d4879d09b6252408d830106ce1c6406b8279051a09ec0dd864e86031e3c06b8279051a09ec0dd86688237046c180832f06ce1a9438b889508e10c063b7872b10b6239412383010fae12bc265861110ba216440d85ad09d6118208dc1c912ca046c44f84690c162c8226dc7ab0efa11a41b389930e350a1613b878f0efa0b844a488bb0cad031e04f85b3009a08e43c482e1018e06a44a482850c160de4310872b0e6611a43eb811b03921cc2063c2e1050e2524142860b145a281c1bc80c6850b150c17088d9128e2162063c9e305c21cac399846904aa0a0c14283cd0062031c327428585060e6426d84f909c20a14283864f1366256c392478981ea29d2362c9e30f65120630588d90405027e026823901ea0354150809e81ab097c06b83cf051a09ec01982790639027e0268239129216cc07a80d50efa1c64170816b0cae182c309889f11b2232c32d8795013e18a43c383b3090228e401880c70ce20a0c0d485cb95f22552240c4310b96120232bc71902d62bbc18340d5809a08e44a485b301ea29d417086570d6a182c51683790e6203543eb81a90c421cca35ac2e113b9195e17081c912ca17d42f985ab0d3e159423189df0672128c25788b081ab252438b82830cae031c06a864e8caf0a0c51c83cf07320a14327802d006625a22d9c5b315ed18b60b582d3060516ce3ac893705c216cc48c804d047203d4504885f0f32252453787348b6716cc57b43e38d8a0f8a314c9fb124516ce3ac804d0472246407a8a0912921ed43cc873505c209dc0d486b101df182c44f88d9100e18b2026c04d01dd0e3e0df838e8a8f023c149404d809a242a178c2e107f20ecc4d586530cbe195c2c188d9112a188c15a80030ac60bac18284d904b20bc441c8a0e867f28642b1404d829208e402689c113320a9417085b308c611a42a38b27067e212230ac5431099151e2d9854502f6151c17384690a9e05ac17082a50872095418386130cb626ac30a881b0996216a30ac16b054a0b8412a83070c16227c2e5c4630c59151e15282e10392200c3cb82770352151c35845b3854a0b842d98615164d16ce0bd82e7054a0b840b582550c2a0c1a261c7a10d720c14305861311b2196c001856305d61ec428480750b66238c3d244a581a6172a026c04d102511ee2b58942809b01344a9804d1295046e3d38aca809b270417081490472013447081a902361a942b2832f08c6212449982a5019e129419fc8a10c59046e15282e1112a237c4b2884f0fae2144310878d019e1292078c559072e155c22384f5041901360a489c10472013423184690a8a23840d4811b01e221740bdc56b0a9903c615282e101e218b444f860b08e20594067828d0a9a09e42b5801903761dda0b2c75d13c61e5a08dc46915460a94170807704aa11ac233839f08c603c408d85f5113e17cc2d6860b0d3e) (ReplayFast.packedGroup 6 0x158c11482b707f6184c32d869b0c1e16d433c894705da08e406080b702560f0c2df85c1090a00d42c285a3076a00763a187f914221fba002c17107f60afc18186130cb61a6c30785b50cf2182c46c856305da08e42c182eb039e0074002806905ba2ab439e40059432168c0028744803b0fec0b882bf0606184c32d81cf049e183c2da86790c1a178406083c3003a1214037851d0421025e13c898b028e006201bc6130cb605c41fd8567006d012611c8722806b05c41fd8247060e184c32d860f0ba216d401a8049009e05bc0f18ac501c203ac0e483830ff21fbc4e8880480930fec2c381710182091c183860b0c1e184c44f88d90ba2196c11c81030d361c8c1b2836d0a821b6a003c7b302fe1c6a000c933156205241d88933010a001c218804901262abc03f800104f201862188559043e15ac064806080d305c4034825300e716d41ef40018566154c2c68001031a05540a7855900e615ac3bb407f887205c41fd8259060e182c30788d90b6a251c300856508c60f0c08a810f00d20144070807f0e8e1d541d1874e80e7156c21786d0809302141d889330292001c2188439086e10cc0248aaf005e156c2a086c2805f05c41fd8073012e05c41fd8553060e27f411e825504ea026c13c8aad006a027408586a50b2a237c08a8acb008a06fc0f7802f0321027639080c901b20c5a04dc2b300021abc39e87150e721d0c3a481390c0e039c07180c901b2042c2d186430d4a17040da85df0256085a039c17107f609d42c68073012f182c307858311b216d411c82ed0ac60bac33c833f0a1200140b9407382e20c1c4fe82550d5e1cf43a187490c0e039c0718279021623d42d185890d4a17042ef812b057208042c2801b04f6190a030c0d9003101261d8893302920f0c003c17107f6001c0248055012e03e404e40558c1e184c2da865b01360452024c3fb02e2007403980b504ea163414b804f04a60c1c30786130ba2196c56281c507760e0a00ec25907722634183400782e20fec003803504ea1ae2003c277035205c4286830707f628942358467073e001c02486530cbe195444f88d90b2a22442b18115078a088c00e83190b12166413a805503a6176426240558632007412a8a1906460152024c277000e06a40b8850d084a0c1c1fd8a2508d211ac1cf8463090a01240ed8275155a181c070807f0766018203fc58d04f20c042c7827b063e0cb4334840b07cd01261fd8171090a09dc00381a90a1a0c1c512846b073e09d403f80490e7a01860e982230442158c4598aca809305c428683fb144a11ac1cf8171060e090c2d185c1084a119c1fd85810c0e038c0958061009204542d8889f0b062364325407f82e20c1c1fd8a25073e095439e807f0c0e1a9434e80e30b2a22441228115003a0f120a3c0c90e65001e0d481710a1a109418383fb144a11ac233839f016a030405b82750b1a051c329889f0b0623642b18223000e168c12a85c10e7a055c0958acb032e0ae20a3c3fb02e2121413a80b7018206a42868a25048a018614b814702e20c1c2c0842508d6119c1cf824305ca168c2e0812b00c1051e3b289e31011018630d846908d60e7c2be88970be217d42f985fd0b561a7c0a38b05075a0cf425184b500c109162428307144a11ac233839f048a09540e785210a46169c0ab874300fe18bc34e82010b4914361fd8a2508d6119c1cf860b0c1e184c44f858311b216d432d85630cf200dc05a80bd018202dc28680070b1b09e414681b9032306dc469400784ea071456582290afa001c1b681908a1b158c512846b08ce0e7c28681cf0a12042c0b9c007032103e635f8114806f0fec242869b0c16183430788d9112216d40b94035806e00d401c80f88b0f05c42b345818e7a131612a81c4870707b40f181c9038216043378541098905ce1fd8679047204541e28383063205ca2bec1c50e460a5e39c89e30ead0716362875e820707140f18103052d0eee2a0880082e70d3408583ba80ff05cc03f43bb877618d431986170fee16322b3c46b1449151e28889d50ddd144615282750de913860d981b90d05136e20389d4887f1efc386440784f21aaa1d8c085129d0e9e284862a8217158c085856483e3182c307889f0b6a0a4408a81bf008a07c2150c0490229096e0758546818b184c32d860b11b20e14062847e841313e41048218843f10c421c83a70ab1074e2f2825a839f10dc1d88484821711ac50c40f588ae14042ad407f80fe158a062c0c5087e19242c385650ac611ac28885a2818b119c2b240a9899a074a042c04d010a03140548790818b021455f40a984f21e2c08540a58aa6219c55289e8810b013406282a1018a1e0456880c5014a013407a84070fc2087c20d81cf120202a40428ae4880f0294026840708e2087e3f580c5814a01340628af7114e087c47244c3922a0d76146827b04f206e434240c5814a013407a835d018a106c0e78901015211c40428ad901ae046a1bcc6b106ce182c42d8a2110b90d7e592872a818b0d7402680c50f310d76052804d01ea0a1c48c841b039e24040548471010a0d74170829f09860d7c1bc860b11b2251c170829f06f2182c46c890110b6000c42e435f883624040e78b2506bd130e20d8948891b0ad40d4435f883624040e78ae110b50d763d883318f661eac25b87a4810b106c02e84d306ba))))) (q (q (q (ReplayFast.packedGroup 6 0x215204cc27502fe1c1438886f505c20364377809914921c3453087131202136c13b870f0dda1bdc085870903c2078c383830b0441042e2b681730b261c2c37f81570e0d026606c86ef07d6104c20284170e121c1c37f846909b61bb40b582770dee22bc197807f0131036606c870d0216153c26582790446046a085ca610e260364386890d0e1e1bd415281db05c20fac2098405082e1c2438383450dfe11a44eb816b0dda036c22a819881b3298438986f50936042c2b5854d05c2101420b80d8844703740668682844312dc37f421f8aee1f4a01dc03b0072128a06ac89f0b06236456582b50ac608a426c80d50a2a173433d421b85620ab439d421780460a3206ac0d51595081e2018358840b0a7c47841dd855a0772100c3ed14bd07f61fa8a2883e70a9c28241e385be0de203bc2ef00ed0786202847082b7056c4e741dd8596253204fc571013d03c647580f0800b22fc00241d38832256a0e8c4490dd1073e1a48ae683832bec2a44191872a1a620c6c2750f0905fe01a892080c3222c00140358a82018401a886c80c300044a5856d13da0182074c5450f2500d654b85410002252c2b68061006a26840b98859103e025c38582750f5e2a74074417389a623fa073ca1901ce0a4a0b7caa710f9055e00188d11119018603087ba82ab21b4591886e80c3252c000814b00c1053e2b689710e15052e20e84e880c31514030412b8e662c8c398406180c200044a5856d0a8204aa030c06103361e1a030c0610002252c2b6854110de052c58085590aae0e5c3978441059e20ac27c87728297000445b8b030e5d051e13a87ae827b09dc3ce413989aa152a095c5570ab20e5c27a84411055042e387843f0de9040e23a83af075103e6416839d07420e7c0fe40df910e1eba06cc6ff0fa21c1a064c737019203e206ac2b5032e0742060c21d0436081413940ad8eb621f443c87bf0f6d01be29d886c806b248403782fd006a150453e403585fa00d4037409f8ab21104523855681330264360870e813b150443640998fe21bd204bc56d12e102360dd81b50ced01be49080618002253c20f84e91295008e4238758803b1c540dc864e800f001c0db81b3037218c2003c739037606d43214001800e00743a882fd077e24943c880850046018429e886b0002067443482fd0e1201bc10585e904ea0a3413b83290f821eb40d4827b1316037c433824f02960c0c432860b099a227c50a81bf159501be13a8a868047001c43482fd077e24940038791003a1d443b880850e1209e413b827501aa144c3ce853d004621aa00ec00710d2001c085801d034e218a034c89f11b20e3c565401d800e0efc4928791021606741468007077e24943c88277016a001c29e886b0ee20bf41df89250f22042c0ce82750f5a018404287090562076c0d4806f0262278c3ea886715da1efc432801d156a057c183860b0c1e227c2da8955133a25d4070806910ad01be15881db0e5a0ca403782c1130226a43e6860b0c1e215c432889f0b6a25544b180e100d3274440e4061877e249400380b70f21001e0038a96806f040c3cc402f81c60dba003c0071241007609e8447011a17e4103821a800f2ac429e810b033a0bf40428277035200dc00e806102e20fec003806904ea0a3413d8279013e02d4135860701c200bc06c8643063e19a404b83e91422118c304856500ff224c502402f803a0bf4042853d156209dc0d4803700c2001c085819d00d209d404f826b051a02d413c8171077e1c54180898b0e660b7415f8ab3013210c403f8433086e00ba04cc639135501a6003827b051a09e407c40618e261bbc26d86ed0d620d9c0b584390c261c1c32d8a1113161bfc4d5870e803b00dc17e8061054e0072030c03704ee06a455882fd010a1a9c37d85470dde101c18586c10dda1bfc38782c102d610e41fc8983144a159c329865f08d2119c13a88d9112a1bd42b183050a3e0bc201bc277025602b413a81a9000e0fec0b88ab10a7a042c0ce828d04f609e405a8561013a181c16c80c101c203e401b80d9063e19a41f483e508c6102c23f8609047e018201bc17107f6030432680b500d214f408582fd010a0efc04c80df156a006c21885d9006e18dc2fb40f981f21cda056c12b04ee06a4558810b033a0bf404282750dea1bec353828d04f609e435586830dda006c16086b106ce182c44f858311b20a444aa82b705da070405685ae82570bf404282b10a21040e08186f280e301c439a403787f601a40f0803711a9042e17e83bf0002252a060c17107f6194c32f889f11b222542ca88d50182094c02440c181820a82081c05705621e5c360873a81f30364342402384ea1eb4098877104ee06dc2c687c904f6262c06f886700461094305889f11b20a4400181bf10ca13340f940b785c2026e13a87ac80df278c57640018002295202ac1b903660062003c439017a0b7c0b883fb000e2602000c3b1126605240008035854e0ac400ec275000b144c39e400182920ec44998001156205c41fd8005017a10e40bd800780aa00da002c277035209d40b883fb057e0c0c309865b0d36183c2da86790c1623642b1894705da08e42c1889f000a001c4aa8acb056a0adc11481ff006a038c09581150b82170c2d1805500d2014400e81dc806b05c415f83030c16160c0028007056a227c565819711b2) (ReplayFast.packedGroup 6 0x9d43d9401f84e6018401380990352007c063891e82cb28d419740c7818e007c0b9851b02ca05c45714165843605941b8860b11b2150c42c832f10c5059610d8165057e094a0cfc9250f1905ce063801f1266112449340c7803e086c04c80c702360a6c0b9874f0ea21cfc1d984690b3505ce0398053054a0954310860b0c1e23642e8832f136a218a063c01f0d7a24ca039c8590a861e3a00fc0c7003e1d1c40d86bd103a25e4466401f818e0acc08d801f0ad601cc3a987490d5e1d0c3a7875102e211a41978a250d4a1a8c21888950c4e196c0cf8483070a1ce41da82bf060a090448687550d960cec418846507ba143c10a407380e615ac475407380a60ac408d832904ea01cc10f82c1115e25b407587ac80e71cac16089e305b1007e159811b003e1d3c3ab875108d20cbc0b8807e803f0acc08d80c70562014c569801f04ea01cc0ce8173131207b40b885cf10ae165c3d641738562091c12a8aed038a226442e4073877e036200fc05305620ca41728989060e01cc305860f0c2623642da85d10cb608e408a827503d6007c0b982d304060d2c07583b70b3a215c395813309090b9612a8aed10ba22bc39942d990b20b0c3b742d38eae21743d9873300a60fdc075816713722552159c6bd018f03fc16882b30236108c06342a1806a212a063c2a10fae00d4424884b109e11a4063832e85430ae401a874d1092212c15882a085a300d440c42c3848e0bfc27f42b9806a2142159c0350e9a212402983f716061d34158872902ce0b044b680eb1541031605d85ea8133238413b80c50ad60acc488856b0aae15644f184f5071602641cc42b3872e155c2ac84f508860412144c787103e1c940d58098818b238413b86bd0236086c1df855305121d1c3c388150fde1b1c40f881b104620745698255035611a40b888d503ba262402780c485130a6c48981cf04360a2422a855b09c60a941598171157d0ace0298255060e262430781ab1186114c43142a58f1e1e44150c46902e2275a144c05304aa073c10d8329060e262430786130b6a196c08a829f051202fa14fc78f0a4e1e4214dcb290f2d09ce16f827303510a5e44e885084bf22143b840cb84be032a141c56b165102fe0e7825500a60ca4184889b0c1e06ac34885b510c602ec05f40cb88aa0a0c065427395620b8413e826b8f5e09662a1877c84a71cec3c984c100a60662122c0270dae0c0c43481670e6a1004477424381ba033433b406180c22bda0ccc1a7033108fe170825a8237046c40e811b07ea206a002c2fd054e00120e0c46313bd048601a874c80c301840908ad481330b2c04c40cb81960f32090c53f00c1040e19083ca81330ab40b380bb120e0c0a030c04d004e03fc030879b0132101413a8121068e040c524875a8207009c07f804d013201843cd827502420d1c3db82fd126a101408184c683230ffc02985b50c4602fc47983508207009c170840507aa040c477887d0e6e09540b383070c162abc0a7c8d9113e172a077c6d50ef50266030882710e61e6c026802705fa218404c875b03821edc49a813d01d6053c43583fd098609e4077414f882622f4524887d02ae21e204cc061104e009c430879b009a0ac402981c10f6e053c04c886a829f209c430888710f203ac170805305620fdc209814f10fa0954039815f02ce1cdc06d844b028a06441e9407380e6044a0e0c06104ea1e6a0ccc247113503be13d80dd0d090186026802701fe14ec3c9806101de1d4c458881704ea0482077c04d00c2101440f802701fe0ac402982750f5e2a740908339068e03bc43183ff044221bc0cc82c305a20b4c0d487730e5e145c06d844481df009c158840511de0704397886f05a603bc14d4061922a2164013804d047e1d4c030886308d20bf413a8a9d1586268a030c85905fa104c45e8a4910de21b413a87af153a2b0c030423f922a207c01380530562216411f88630132051a11fc81f004e014c158885907ee104c11f872f01b6112c1e9819104ea1ebc54e80eb12da057c0a2423f8562059c13a87af153a03ac4b64229811e2672018c0311515088612a868f130a235210fc2b10e361c943968053013107f6241865906a5032e1e5803101960c720f1c0dd019a00620ccc171134626ec4b641738ff21e8404c87fc829f104c3d14121880a003207bc40501ed046e1ff83f710ad036614682790c31026617080eb03f9013601a8952804f0134013893a80bb00cc18e404d809a017417e808501b2053c439405d804e013402e854301310366013804d00ba14fc04cc7930a761e6c17e80850ada229a02ec05d006a185202ec02702fe1e3202cc41f01090136487802782fe0bf404c802710a6035c0428415009a23a443f404d938e009e04c82fd01b2009c02c80850836035c04b804d0eb5016617e80851252106c06b804d879a0134090848912e1013602e80590721009e04c80d904ea0bf40ed811b009a106c06b821f012e1edc43e87bf10f2177401388a682d713ac0d3860d0c1e184433185d10b5a12640f6834d0a5d046e0ed809905fa013404c80d904ea087c08d821f02d62a9a013c3cd079e0e44244802682d7035c55d89150836095453182a50a762574436860b0bba227c46d8292804f009c090411b922a09d455d8275154e042e451825513ce1eba06cc17f01320bf40428a83012e)) (q (ReplayFast.packedGroup 6 0x9d400280ad0942023a056c7510e9e1cf41fa823e811f00e4023800100c2000401c8417008e210c0138275000a026419480ad027a02dc05f885d10ea0fd4075808f06ed02fe12a87bf11aa269c42d40b78f561ecc4e287b0815b001442b80b715da1eb44d38306815321943df87ac807300e404dc275017d00e604c8001008e026c04f840b004e04841588553006a00e442587a911ce0b8412a88d50c16227c314409f8ad605b204dc027008e048404c82a1017e09d401a88490f520b8458b81f28133011c037c14b0001011e037804715ad01be54780478002013420b8047000217740008275134a01bc48a80ac80df02b44948aa7156e042c03740738efa1e543cb82e1144228ea030c56b143900e601a8038808f0bf44db402d8a360ab412a815503560774095401f8a7620d2004c53b0ee5000600f893b003e21c400f809f000209d43da83bf03b601cc04c886900c2209442086e5101a154c01382fd04ee06a4016877900120e944f0400985c20ffc0b882c1084a182c3078613113e160c46c86230cb6255456582b50aca158c21a80e3032e089426c809b0d7602cc004843b097a039c0238354805b09dc0d4801f013e000413a87b505c200b40ed8073013221a441288410dca203401382bf048a182c307861111b2188c2d685650852119c04d409f8002007c04c806105fa21c404f873501b629c204fc027003e0264434817100e61d6441280530982027c3bc82770352109430785b505f602d4146827b0119027e0cc82bf155d01ce03980268003007c04c800110a5026e46c85630aca227c1ff80d51596255425982e3093a143c0e580e30135026600f806102fe214c0168401089200be3738279006100b600f88711272007c412802710be0fdc0168869004e01cc13a823f0f6900b6030801f013e0184017844904ee06a416f801f10be009c03982750f6a267444f860b1302220c39a83d901b623bc24588c907a200b40a24073854e012e13a87b4806f091c0d38988805f052400fc061003e02a401789c303c100be04c801f03b609cc030802701da032c0d48157018e146c01b811b01e2058415e807302622afc0b886d70c16183c44f858311b228042da8767056e080c17685650096109c10280d512aa072c01741618f1e1e4444c877c818f00dc08d81db018e058415e807302622afc0b886d705ba12020abc037068a262c0638161057a055c36b860b11b21804197856310b6141c0ea84aa82af0d1440e885710c6055c53c886482c3046c3c3879102e20cdc449829e8197262c0b04073806e09ac03980eb04b6032c3964161806e046c13e80f102c22174433825b0f6503c607887a482c309f401b807315c605c42348a050ca623642cb820281e3046c40d825b103900de07f82fd055a00dc1f840ed81521af403040998152007c03086bd03c2018400f898b0131026e05986bb069d0266013806101521af407682770352026c04c40ed80c2007c05486bd04e6009c17e8277035203b440d881d04ea144c44c87a481db1af408d82fd04ea144c076849b02c2059445780f110b105960b882fd0a26076c55682dd11320afc39580db0b1903c61d98171115e0b044c0882d0ff21b4c3d5859b0c16184c078846711b2196c1a085630876186c1d3416185fa144c42b87ad0b2e182c4c085e90e5903b624b80ed036e09e413d828d01ba19a40ab865c81db125c12f84bd057e13ac127846108a62192054c0a9017d032e0b380bb11ed02a600f827300c2009c17e80cb1316059413b81a9006a213436788290fea212c428817107fe03b442782750a261ea40548339020603c439441038b1e1aca078c4bd07660ffc4c082c10c16183c2cd889f0b06236431184671596255415a8563069e038c0cb85090d7502a60b8898b10a2076c05480f10e520b7430c82bf0b1903c6266898100d2182a076c4bd0766142c00186a30d42196c2d68a051426139429640cb803e09cc030856d134227b41688035109221344278157052d02fe01a819e8073213c42887bf0f51007e01c89130072009c0308273003e270c01a874d04ee06a405f856b0b2502fe20288430e2a0b043a3875107fe05c43ab81cf0766026c4c0859b0c1e184c23186230cb60f844c183390862040c1a7409b84ea001201cc061007215ac00f859302d600e41398061004e0b442b5855709ea15644f1803500a60ac4426884b01e21db458c8171059e0b0a01cc027003e09cc030816b019606a401c829b02c2247c20280bf0b1602d42af8ae280732b4c1588173080a210c01c881d0e4a1ac43058275029e1e9201cc40510860ca415880530072219c39983ff05821ac44b6860f01c20f6c0c84039880a210c07f8039044209d419c8a2280730ac412a805306520c1c30785d103d600e443187fd0e5a0b04076809a819709dc0b084050b26032c14480bf05061e5a05fc3290562095418386130cb602fc1ff8221140a0ce40e040bf85621e4439682cb017d0586569816502c22aaa0b9cad302ca0ae40b0c053056205fc12a884d0d9e1fd442588d502e20ffc1d981610c2226244eb876b064a12542d6846b08ce063c50c416b803e270c03040ed856201dc12a805312ba182c307861102d6227c2c185d10b5a255415a82b70dfa064c2d080ec82cb05fc40c40c78f2e217443382bd02c9026642e88671132) (q (ReplayFast.packedGroup 6 0x65e2a088fc807b00f437141418936050204ec8dd013901a6034809c8327126c1af4191921a02720c7c42b0139060e4e4809c82ff069404e417b9492027203ac075013905ce476809c82e312ac04e416f93da02720b5c9230139059e1a1809c82cb133404e4161899602720adc49b03b1055e256809c82ab12a404e41518a761b720a7c0130016004409b812112e61b9a09bc0130022002c09b868c807b004c0058011007a04820a5c33b0f8e080201ec6e709a2010401e826c8273110c09c414380a617ea092c1250d6e150c36e413d802600440058120827311441c041378a821b72092c00b031904860008672823f0c54188826705e5027604e8af4818b0ffc02980c4813b027408f411d89da2292065c2e90a7a03c204ec86d10ee049404e88650fa62bf204ec11d10ea14ec43c812510ee02742a5854d133e133c3aa80cb0b262bf2065c2750f620aa4410847501fe216c21180cb11d61cc208ec12510ee027409082db04ea1ec428d811d0eaa0aa409c812b116a216a095c40b0a99047609b8afc813b1c34090827b10ee0274186856f0256047204ec70d04f604f443b809d028315342a5842109a90276090870d10ee0b6c28d809d01e104f613c878b0cb904ae13a813701ae0a3413c865d004a074c0ad8694824321b457e812b04ea1ec436f827b026e1d5409e828d024209e4436877500ba0f3c29d8879029e050c0a582a90281052e410815f0f6205442ea85b9029605020a8c86d0eaa13fc029814182821c320a7c23d04960c3c2b9887482971d54410805305520fac08980eb10b6101443b4143882e21da0a0c41b10ed04f613d80dd04f2197209bc27b04f2197409ac1b911ad04ae188886d024b29b42b78876823b047443c4123862a0c4417c85fe824306ec0da865c823f00043f3411d8a7a213a08dc0bf0fd502b621e80ac82170c54187818305e503f615b82b5024a049c4f240f181e203d42bc890510322374427854d12e2212c20781df109103ee52e811e81eb15e445340f190a2005c0b740ed910211ca00bc56f114d00561c08017001e005418e83ca81cf13cc10883890931038e12b81ea81ab0ba40a740bf94e602fa065c46901d60fdc02981691461030605d822e817f1fa444e80bf0fca030406587d9161a1d043f380850df21f8444382750f3d02fe3f484cf017d032e46e87e88183164c566409781d6025c2d8889f052902fe539854a816f144c45f8740810b1f940428a4a815b13b416b855481531864394409f888620da04dc23703dd025e05e822e810b025c042409986ea0dfc281408f80021de42b7876280e703f408e406f82a203ea035c4430c05018e07a87030aad0186202893d1162205c006404d89ce2132023c5ed140900e64f4874a805f212c2028856805b1b440a184f50eed00860a084f510dd001615380050f690006010800110e1009e01080470f6a0b8401382a711690006010802d00720efc2a9802f074a150c3cc80610042009c02387b505c200b401c802f089221a42a18799054e22d442f800105fa07d4026877909f2155c2bf820710ee1b5c305889f0b0613e40318265036e086410481f90919018e3da89650eb1013601c80010042009c02387b5054e0b84016802f089221a445a885f08060efc22a83290aa60e9421882cf02f618342e3804d026e02d41e78333119202ec3cc404d8042000401c83bf008e1ed401382a705c200b42248869116a217c2018553074a05ec305889f009a21dc420880d00ce01ac1488293039a072c4c7402f804224e401680390042000401380470f6a0a9c170802f10d222d442f84030ab6156417e857f0a6a14c452389e10ef20f3405a81711086033439a82cf02f6182c44f804d10ee233c3ac80230c1a171c30588d90aca07c42318477135e048c09a402f804200bc49c406185822aba017c03900020084208802e809b18a442f404780421dfa01cc021029100b657b8021804200b45088000806b2bc443e402d806a00b201bcadd10e500d60008417127a0082016c02d006a000401380ff00420c2c3d4884905c203ac026806f054229a4114402d8002008450d809a8043000401380ff008e026401c8021013e01845118339068600b439e82e10eae1d543a989f913b500b60008021004e03fc04c803900c2288c1a18339000a011c04f8417011e02a4458835707961154031803703522c4c016807280c71ecc1708062806f05c412a803705c22a743be871b03560772054c0270132011c01c8001082e00844218329013e018407f8a230686023c19c8005027a018c12a803711aa06a4305889f11b228842b287b108c60f8a031c86f0f661b2443a403795b60bf412a88d50c16183c3088613113e236451085d10b5a20143d8886d0dfa0124049804f0c3a063c01b898900c6138c3ba819d0181023e054886680c300840008047013e0264013807500c21d443aa875702e209d410d873b016e09f40d48a6b0005018601380990002011c010809f016e09d4571827d03520a6c12a88d50c1623643008ac915bd00860008039082e008400080470072105c013808f00c211ec04c821b015a02fc17082591539018601c80010942026400080470072018404780b7122602fe57180bf0535031e2a18796817f009c12a88d50c1623644a3800310b502de16f8a40811f000401c8099004e) (ReplayFast.packedGroup 6 0x1f403285bb015101962d885b711b216b447c80b30a5d012611e8287025a21443fa815f027205e439482750f520ba444c884902561534426881915a60fac02983b30a5e019433e86890d0e0cac44f88d90b2a196c024810f132e04cc30e410980021f7c13c8063061e0c5408480a1843a08640508153038104260dd810880c72a1442a822f0e0a140427c820d0ab2080427e82790212018c394816910a61564218885104ee1f140dd8275051a1ea405a854d07d60ba451284691092102c40c89970ca6197c46c85950006043c0b7874c845f09e4114410f8552043c08a80eb00a6212409588188453129408441cd82860712020c179030e01020e2c0010fbd050e30a812d838a2c74267881909a21d343c68579013a146c096830f062a0b6c0a980f10e0a09d43d489cb110e050c424819d00fa03640c4414383920aa40a18889052104b60e287c5163a2134268874d095e1e342bc809d0a3608f4134804d0eda069c0e68311025a0b6c3d480f101e61c120e6c23d02ee1c1413a80f30f51071613b878c838308d402041ab839607741a241a58552204201fc0010fd5007e00f803e8333007c44740e5803e03920b6c01f115103e600f872280f7074c03d40f385d2072415487fa8117022c375407981e604b2013c0010ec5007e013801f1089009e0d58079004e074c420807d83ba153203dc1f50ab901e60e2807b00021f6c01388410ade284403c407b8e92009c1ce884100f620f400087db0ade287c0958701102a1a3c30f88d9038a0e7c2e2407b90820714013856b02da01e640a854d0b2620d41f581c0804f01e441681c5034a009c03e883d1082134c07c4079838a01e40cc86650cfa009c03e883d0e922a4403d81cd0fb501ee41681c5034a01e40cc866b0c4e01ec414884103fb105c36c40f9896e2052013c82d034a210401389910fb501f642081a5105a03e4267881507e601f207cc8410ad601f41f5855080fb20b40e28079033219ac313839f073a0f5a03dc39f073a0fb41eb4079905a069403c882907da03e203cc1c506d60da41b1807d00f601e40fe883d09621b6a0fec841038a20d425984b5102a240c3a441a5908200040e2836b06d20d8c03e807b00f207f41f581cb03b2205441481a50db507f63ed81d30a9907161178229102a0e7c1ce839b108200043ed856f02de15344c8809d0e920fac257883d038a150441488a70e02014c46281fd047a057c18a41c587d60e7c1ce839b03b207740e2422f86d601e403e836306d201ec36d4229835621040b08990844b07c42ac403f858a00fa062c2af0189050e25d814280a30ffc02840c185460302110c2a31339087e2bc8904831311d40c4421b88ea117a10ac47508b5082623a8458840f11d4211420588ea11ca101c47508b900be248802e830f061c017417982f200ba100c441005d07e6243802e830b061401741f5889a00ba0f9c44f005d07c6224802e83d7107c01741e18ae200ba0efc57b005d0776204802e83b3104c0174181830200ba0eac56d005d074e2ba802e83a3104401741cd84aa19420e5c41d005d0716414863f105907060d28828835700043ed41a587420e741cd84b3064e27fa0ccc39d0742127a034c2e900d102be0b380ae832f08b40eb41758ba60a2a07bc1610a9d034613d80d708360a3413c805d079d029615485e6805f2a2401780010fc500be434886b0ade05d4434886b0ade15343848a57032e2afc3c8886910d60efc1e4841703a200bc13a80f701a209dc146881d0f5a1d443b881a9033a0294075824b0552041c4448954832f21a4014886a82eb218c2a6841b153503ce079815182ee013207bcabf0f220a3413d8b0e807f202c01f40f3825a0c3c17b815080eb102c237807481db265c32c868e801b003445888170b2603dc0008a92801b101445885930246205c00689df01e6000454980ec80a301444d64123880a22c440b83e4818f047c0858177024900d63e7812306fe00d40108277018d048e3f48123006b09dc01a415590f603c43874123824600a443d412388a2110c366400b8016048a08fc00b023d0176005805c8217002c0854031801600c20a8c00b1065053e00585fe827b002c2e44139801605d209bc00b078104b600585bc824b002c29240fd80160dea048c00b06f902260058372810f002c27b4081801608c2026c00b04c1010e00582f28083002c048403f858a03f201ec04d10a1004e35683e480230ba418f889f11b22b2c4aa8965133a06fc07081570cd20fa428384c8801704b437380130022002c01f814f0d1600f409b84d30c12191c0208125051e02240438081008612dc3348a23032d00fe009800b0022053c345812d007a1b9c09b84d30c12010401f840f096e19a201fc0130016004409686e7026e134c3048041007a053c3458043007e12dc1f28668826f004c008800b027a04b4373814f0d1600f40208089010e02044c886850272182425b8669116204da09cc0130022002c09686e7027a26443428089010e020450d81378a7a23f2020c12d0dce010c020816502a904b60098011001604b40a88684825b069409280130022002c09b81990cd21b9c321814f0d16021c0008673114e1a0c15488b512f20b6c0d48557005223ac09c812d09be0aea0d2c0130022002c37381510d0a15bc09e41998dce010c01f840507c9)))) (q (q (ReplayFast.packedGroup 6 0x3f410d80f880df0c5408f8311024a06a40ac808701a2164c03780f904f609e41058015051a001c0dd8683031a03964bc8668802b03741e4801480df036c0374093811203f410440879296002a037c28d042604fa02bc01b0f31013e17482b4803700043c0804f0f2e01dc02787970266006c49780f90f19006e00d878f009e1e5c09985931265006e04986f302820ffc2348667012605041ea804f0f2e04cc00087810de6015c268873b110e1df43c986410b56266c0df801b04de021c140829d00de0c4200dc0010f02050404986f3009e1e5c02b84d10e76221c3be87930c8216ac4cd833b0966127c283801b00a60ffc2d4835307560d4419088ad0d3e19142ca834907aa04cc2a682070a72039408680b50a761e6c27a84fb12be0412072c15f16360c4a049c793024e106c55e4057809e1e5c099854a809f013c3c98a8f026d006e0708783037e070c0e3829d050209fc04386710126006c072404f81f6015c02786f3114e299a02bc001009e1bcc47d87bc809f1e4c55e805702820ffc1d9834900021e0c1df816b0f1e1aa4234814f0efa03ec2a5816f0f2612bc39d8053151e1e6c073871902d2120c329865f11b216542eb822b0aca044c05c82db01c20a740df804f03d20684072414f82d61e3c02b80eb029d05ae07d8592829f03ec0a083ff06921e3c35484690f2608cc0a0816f0e76014c1ff811302d21c644758a5082831e4c0938787082e2af209cc269001104de09b879b044a2af207dca8f026d020e041817702ba03ea099c579026504de00088fa824f049c099c0010f0104a60758026824f1b64529410f8af2250a024c77d118e146c0c684a50f6a15bc06885590092155a00ec72f021e1c9c39a872f03b615bc13c801d02231504005410f8e5e150c38c41038a821ca200ec27b003a235c32740ff8ab2245c1cc4065858a2914405806481cf039c48c80e701fe00cc58586d9082e2472073c0ff0066039c07f84550f32036446480db149d039e081841701ce1f62081c8430db21e02019c03301ff214c2a980a9951a002c0cf40338066039c07f80a881c713ac18d8106815311543cc80a901c503fe019891901cf15bc4754033961a115406d83d10692036401988b907260cd2071c0db07a102be23180e1030500b605789f3005902ce19980dd079d02a606d8279051a09ec02e402d880600b2047c1d3044900b60b3816b005a0f8201ec41701ed00b60ae820480130024059402783920a52004c0270ee602a43ae80090e7209e42c68aff04f6037431840098012039c071871702d202a43ae87790ee6154c04780ff0206043c3b4805307fe00b42a681110eda101406e876f04ea0a3413b875f033a0aa4075863d047a0c3c18a89cb0079044621c80bd0c75043e3bc87730aa6023c57f8109882e1532081c0a90eba09ec13c8630805b1dcc2a9808f0aae1564016844315fd038e2a9808f11d6038a07cc1d90a99039e3bc80e7004e02843bc40e783b2038a004c0e30de20024453877880130024047c08f0ef5038e4fb876c816700243bd40a98a861dca011c27b04f2008c121828c814f12dc4374015812203f4044821b002902860ef854c80d713d4035409f89ea027a04ac27904f6193c0dd88d681171df4040c8c70e3501de2bc809c80db06b40c5404f809e038a009c27b0025002e005885280a308040fa820c807b054c0c4400b839a01b416d800b0e9a2a1442a885310a2213401e827b04ea09e42a68557072e1ea4346850300361374028870502822b3c513815680a3152c25f803d0eda092c0d387f5055225840b08819020e173c2ea889f0c4a267442480f9052201f402881bf0672055a036c2770f8a2134428800b0e9a12fc01e876d049600043ef8a8510aa214c275830f0622022c0af80a7010209c411682750a9a15642ab83970f5210c40fc850305d20dfc28c821502ae05fc0be8339103203b4382400b801609dc3e2400b80021f7c166885310a2213403b816f096200f43b684eb00da08f418782db001622ac1d9854b09a62062005c06d047a0c3c16d803d0eda0944081872902de12c427586cf0fea01f400588490f520254330849901422064195888d003e177c33640958e0a227c332899d111a0c2c40c406d82de142c01e876d02061ca416284b109d61b3c3fa80950a5619f4344867f11b2178c331820f0422039c0ff81fb00ce01b204ac16f0a1612c401e876d09d6025434485288143134c0e58550812b05bc285803d0eda040c39482c509d61b3c3fa85e3041e08440ff81fb070e025405088d900db02a403685c481531b3c3fa807d00c6212416d846d0ad1028628584b109d619f4294407780021f7c542885510a6040c3948851109a05bc258803d0eda13ac36787f5036215342a585590aae0e5c269850310320dfc10a807d00c607e442482db062a0cec11e89db0a1619b433285df0cfa007c1db852a8017021c0c3800a80cb049c094819880c70c3c1888179029d01261cb850306fe085201ec853039a0124031803d10a9018e51980498092071403180650e9a06dc08b826301420c52032c27904521c141548aa08093214c13b87c5050e1b3c3fa80010fbe04b413c885104521c14084823d04ba098c092874d009204dc18887a905b601dc408854b0a9a12bc0b083eb09de2064284805312d602d408880eb1092) (q (ReplayFast.packedGroup 6 0x15e42ac80130a36000405f8443004214ca00ac1a30029004e0098541005e146c00080bf028600c40208451147901062bc855900d6155a018c51b0002267c05f402f8a36000405f8579002622743ad40138a36000405f8579001e004c3898541013e1c12009c51b000202fc2bc80130b260132009c013005e146c00080bf0af2000c03b80310a96133c36387ef103609dc0d488cd096a069c0e482a902520ba407985f10bea09242fe859100da007a018c51b000202fc143802f0062000c14381db0a36000405f83bf04ea022c154807501ce1c9420b810e805f146c00080bf0a8615e4017859300631504096402f8a86006c13a851b000202fc03b83490af2003c020854102860e5c2ab855909ea110c17a88870f8500560b482d50189004629e8124801f146c00080bf133e146c008851b002a003a00cc0030035003e00c81a9005e00c4007851b0086032c4394043803206a4018800f0a36150417480f0803300c400c810b04de010a017c03101ea003c0188191143e00bc28d8125009a207c3a98859097607240a5404d8a360154018402f8a3604740f581850aa20c540c2804d0a6e020c01740558a820492018c51b0239006618881510215003e28d800f002b15e408e40138a86006a007c00f0036151428d811d114e050a008c21f0239003e453800b0a36000405f854100f21eba004c85901be1c2a003c0190ead000e003801300161504001800712a2003c13d827901a6191a001c009028e00240018279000e004c005800f00220a3c2a584d30029002600380130221000e00380130016150400880070026002c1fd803104f2003c05a854b156605a4001889d00ee09d402a4003800e004c005881f0022003c0188279156610e405a886f02d2265c32988d90a96000c0c780090552051a001ca9100060b6c08b4055903e1d4c3d78a9100a60aa409c8115061e16c416d88ca802b04ac0b08ab310b21d4c00a87ae8063001c009800b0a820482009c0070026071417e8a851519004e2a0853d024215bc439400f84f20a34060827b0c8e001c1554009932e1afc17d4007800e09e403780dd01820a32003c00901a215bc0c1827904f6164c009844308a2003c18f854d082e0f2413a80070ce9004e0148009801203040aa827b145e03ba004c277077e00440d482790026002406c827b01a20a3404a80dd044605a40188685031a0fac202843d05d228942348668802706a413c8001002202fc04280870a36283402a871f01b6163413a8741012e1e7c0d2889902e61f843ec840500260ffc02980d50672187c4b34055810e06a405f87ed010a10f40b4827b04ea19cc04b879f11321f84202801300c202cc19c874101da1f62020c7b70e26218444388268023065c02040078a9612bc13c828d04ee0674060827b0352001c04886830c1219a4154888700a6004404e85cf01ed010607c8111024209e4020828d04f603043234041832e01040e5854c8083065c03e804110b21d4c40f805501f2047c2a6405583d61532020c05500c605e418a804100be026a08fc1970016047c09b8940823f09d40cb800b023e221c249411f832e014c1f5800b016a05fc08f81a90926066615489ee82ff065c0d5804102fe0c3c11b823b02ad065e0ef81210002077c0ea8a4a812f02dc04340158552072404b4009802a002204cc20b013103fe07f8008812b0254004418b871a0022063c0c70011061e25280088307245c004411f823e0022046c08d0011045e08b80088303082c2cf417f84ba00220bcc263001105de10581bc82d71404004415f89fa00220aac1b5001103060dd800880ab06dc004401990f6003608e886f0a8200340d4812504ee1e5c17e803512ee2bca006c00d0f6621bc2a182750f2d003600c8733024a0ba40aa8aa7001a217417e8a9500aa1e5c11085ef0181015613c827b03c6015414640c1818203e200cc2fd00321e5c29f80e710f90036508800c803309ec13c858f003105664fc892c829f002c3c64127824e1f2a0a0c1590282053a0acc14f088625420a7c1590ab105060a08159072e155c41784f509ba1c4436c89510a96105c0a783c90b262a44146834502ae075c0cb8aa882b315bc388409f8ab2027c2ab414f84f209ec11184e1051905063858275121104f61258994827713ac45241378e2204dc00086f8826f1c2c51b86d88267072c087412784ee1e4a092c14310a1048600087e4823b000405f40fb8ae600e40a440f783d207b40df823d02ae123c187407584161d6c00087ed00ea164c2a680f901f6218203ac8730eb6000454a824b0fda077c07184eb097e209c086841701ee142c29480750cf90436430875b05fa209c20b854d01ee077c54a824b10e613ac1e340fb8012106c3898417104e21cc08687b704ea03ea071c1a70982038a086c1a70982221c154807710fa038e12583b301c504162a2801a81fb12dc07c40fb8fe6006a072c19b0a7e006a049c8171161022627686930239021e04286f880df09ec090401584f201bc0ef808704f600540dd8a2f0da9005613d83bf051a036400a408784f2080c13d8605012501be03780870112080c0fc854c811309e40c0827b02760a340dd8092810f01bc13c820b077e034413d8593010e060409e8277118e03640d48007037603943414087810e0f242a6408784f609e414681bb0112) (ReplayFast.packedGroup 6 0x832012c711104a0aa457540118136024c13b828d04f205dc012802b023201d4008842d025d00ce43f800910f900c63da80090f6500be3d9899d10b9009e00180770e2100560008005800a1faa006c00d002a00da006c121001a15bc438400d806221c4013884d0b262164017816f001a153420b84b7103d00c63a980150f2601cc38582af006206bc01c82fd10e20024437824b0a9a009c4268417103e041c0198174805f08940174039802a1e4c0188545007100c62ab8015030605ac415897f126500be4268027802a03a2010c5730315005643880970fca00840ef801510e603e454c402180421d4c00a8873000600c4013827b00920a34557827900ba0b1c1e883cf086200ba018c01510e60024437800300421d4c12584f1015a1a5c2d68031103e2a6401e84b91181009e00a806c80430054439827904f60254323828d01ba2a1200ac00910de025c3f280030ade00840138073013208f4125830f062a1d4c0a980a504f2028c00a827b0129005613a80148133026413c809f04f6025446b8646813f025c3f2856f013205bc039870b004e0084004886f001626444f8850b095e02ac40f4099804e008404b87e50ade000c00489770132027c04b87e500e625dc27187530e1600842b7800910de15640538275051a1ebc0ce82a913221b64257841715d6207a053c0970fca0f2436c409f8ab20e5c04f40278042025c3f2856f001221bc001827504f609e44c886d90aae1ebc559864709c60a3438e819d004a00ac3a9824b004e1c2c50f809b023202c40084027895e002443782a915d6207c205816110b20724075802703c9008604b87e50ade008404ec09d0ab1008604b87e500420b6c2b782250016005c385801d10b20024437827504ee264436c85590aae1ebc3e584af039607e4271881f062a08f40358519031d00862b7831100421b6204bc2fd024102560dc81b30c8d021e43d8871097a209202ac0950ab1010e04a8049136100b6201802c801f15cc00740138fd200fc3f64005949a2c344ab81c5017e002405381d500260d2400284b70fc210140218a910a9d001605381d5010e00143f082750f3e025c0574005810e029c0ea8013017e1f940018957038a10140bd80050e81004e4ab81c50fb200f44ab81c5082e029c0ea87e5000602fc004801300aa24f43a0405589d601541e34013817e142c4ab81c5082e000c3f0893d0e82004c04540a7814e02a43ec40af913209dc3dc40a992ae04240e240a78fca255c0e280bf014e164c07e87e0814f05bc3a080870006255c0e280bf014e001607182750009029e0ea80f88087255c0e280bf127a1f6425b87e10086048c0ae83bd0409009e2e7889f004d02960988188813f04c410a4011827e004204ec1f30021026e0be8010812b11540084093819e0042048c457002100ee01d816c811b12fc09d408b897e04f2044c0030119020e0008a8c800b00140414077800601da042c12503890036004800c810702dc3f5407f904a0024411407d8dca0024370407b8e2200243874079901a0024404401583ee07bc00a816480e7005c43840338176030c0198010805f21cc4388009082e21bc569802f103d016e33b805b00e501de0c388c880eb0514008406f91f202bc14c406d953221ca035c3ef00a602f40cc4063888e004202fc0cd01ba19a201fc03f03c208042ac403f801200fc0f089e90012291c03d819480b3150c02b405183e2014202ac24703021fa2024c0db002101063ac890b04ee06a449580010e82034437783bf0012001c073856f0022164c3a786d901f209d41f5841708d205a439e874700fe2ae2014c01710f5006e1748158802f006c2a080168037005c54f801b03d6002402c804110de000c207842107d615bc40f88590766029c234816f0ea6073c125802903520124329867d148628fc2974049850e236455c8275009100a62b789770052031c2718431049614bc113847c8083041400b401b802e14f400080850db221ca00bc0550036015402085430242005c43940558082013600080a88083010454140438126277a020c53f0037034400d403985920b5407380108063092c27685da805f0ecc044401d83be01f2008c0110e69005611b815a8023204c004801d00021c7c00a8011049a1cdc2c981fd03250076008836101f21ca200ac72f02060044397824d0e6e005438a80090e6600f439280f9003a229c00d86ed055e038c07f401d8022229c3768003050e03e401e87250e5e005438a80090e66038c15482750115004612687370ade004200ac01d0021004e237867c8023000438f400f80720026009853b0a36000405f80770012004c13a8a8e8013146c00080bf0af20054009851b000202fc2bc80090b262a12004c011001e0022008c0130a36000405f802f021e105c008402f81ca004a010c1f90ab1004e28d8001017e15e42a680130a36000405f81d9024a150428d8001017e15e42a68013005e207c28d8001017e01dc010800f03b2077423c8008805f146c0008133017d008628d8001017e15e400ac89d0ea5004e0098031002a262c3a94015802600bc018851b000202fc2bc80210e5e003c385812500ee010440f853302be005400d812704ea1ebc15480a50bde246a010cac10042155a020c51b000202fc2678b1c8063004c439402f802621cc28d8001017e))) (q (ReplayFast.packedGroup 5 0x940a0805303ce06fc0ab850704ea261c3d5402584ea0cc200ec01300220004002803700ae005c00d801d02821c4a00ec007001a0aa4071401b802200dc02b80090335004e006853b00020014008801303be03e4005401380ba01040088001000a0024006800709d6002c00984bd003a006c0b7856f003f09d43db401b8012017400880410016004c003800d09d6284c00d867d080a11ba00ec001000a004c1d98017051e01841a2801b02de15bc13b871310c206a42348a770ec206fc28381708037004c25b827904f6017c142401384f209ec09a860880170174008806d0015004603181490002001443f808f006e015c0258001000a00dc02b800d00122094003851b010e006c0d384eb0766092c297867f0cc6126419583250cfa23642c181db0dca2034012801104ee007c0d4400980c6004c0188001000a005c00483490066076c01d8035003a023c086403b806200f40094035800e003425f824b09d6142c045867d0d0e0f1c25385190cca118c0a689db00760ce403389df0c3a1c1a019c0310026105c02e893d008100c6006853b002600be00685410099002e041800a8027003429d805d00960174557828f00620004002887f0292023c00d802f0e2225e4009402f851e00c402e81490036035c13d8419005e09e402d4031800e0004002887f0292023c00d824b001a13ac285808b0cfa0f1c42f840308dd00be003800d09d6092c25f82e909de141c0d38167081a055c0df802f0b9e198433e81e709320234022835a805f227c46c806e80370524011805c802700b442f400980c6000400280090026074404780a110fd004e0008005001200340a4868103be0272004c007001a00a402e827501020024009803d155e01040e4801a80130004002805d005209d4040887f0012010c0ed885f00222c54388402992660a1c0a4806d0106053a009c4d304f2004c00089910009004e064835c801309e4038827b042d001e03180090002004c02e8033007e074c43d8007002e0074112807b10ba0214014827704ea06a42a68031039601ac03f40298012074c04e401f858a0ba402780650ffd0026006853b005201ec02a8169001a002400381a70002046c02e887b00fa01e4143803305ce2a544bb814f0b26138c01a885d07ea007c13a8030803f0b14003828f05520ba401785f10bee17842fe85b902c602e400f405580ba0024000800d0a7621ec143803305ce2a5402a814e805300a4004c00d001214ec01940098012000407d811a80cb1364032400f90f6003c429406d8a820032031c53b0019017601b8056808f0a3413d8088807303840808046806f150c006402b80c6) (q (ReplayFast.packedGroup 3 0x16c430f86530b76044c34783390071004613b81a9000e000c00a80210046076c26b8027055201a2004c27500b10016004800d00b2001400380108013002443f80070025002600580070012015c008c049008d00261438a8e800b154c036800710a6020c2ac818300110006003801100020014036885303be005c42a85590306014200bc06d1506004600a800d0a76001c0088013806e0062008c08f10fd002e006853b00510026048802a800f018c00080050022001c0ef854d03b200ba003c01d00ba002c00d801f001a004c00383b3011a1a242eb867d11b200440008005002e12fc12581a70012146c2b78593068a) (ReplayFast.packedGroup 2 0x800900190006005805d002a01b40038003004e008c3da82a90002018c43f800f10222aba000c00700061ed401380230002018c43f8005162a217a002c001002a001c001806d001e1ed40138023055200140b48077005a20941ff80530022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295253 : (runProg 6 (evenMask 217) (s2295253,get4 s2295253 0) p2295253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h58 h60 h63 h64 h89 h92 h94 h114 h122 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2295253 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4091 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1041,Z2250,Z3598⟩,⟨(R u71 Z319 71),(R u121 (R u89 Z1277 89) 121),(R Z2459 u64 64),Z3828⟩,⟨Z547,(R Z1628 u64 64),Z2799,Z3949⟩,⟨Z800,(R u101 (R Z1904 u69 69) 101),Z3319,Z4019⟩⟩,⟨⟨⟨Z61,Z4109,Z61,Z61⟩,(R u7 Z1135 7),Z2269,Z3653⟩,⟨(R u71 Z362 71),Z1396,(R (R Z2616 u49 49) u59 59),Z3884⟩,⟨(R Z598 u92 92),Z1712,Z2869,Z3966⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),Z3385,Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4126 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1184,Z2358,Z3721⟩,⟨Z455,Z1503,Z2663,Z3910⟩,⟨(R Z701 u94 94),Z1791,(R u58 (R u57 Z2954 57) 58),Z3984⟩,⟨Z919,Z2135,Z3446,Z4054⟩⟩,⟨⟨⟨Z190,Z4145,Z190,Z190⟩,Z1217,Z2381,Z3775⟩,⟨Z493,(R u63 Z1560 63),(R (R Z2748 u113 113) u125 125),Z3931⟩,⟨Z764,Z1870,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4001⟩,⟨Z982,(R (R Z2217 u105 105) u123 123),Z3528,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4095,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,Z2255,Z3613⟩,⟨(R u71 Z328 71),Z1305,Z2477,Z3832⟩,⟨Z557,(R Z1632 u64 64),(R u63 Z2808 63),Z3953⟩,⟨Z806,(R u37 Z1912 37),Z3325,Z4023⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1148 7),(R (R Z2299 u41 41) u61 61),Z3663⟩,⟨(R u71 Z370 71),Z1402,(R (R Z2644 u113 113) u123 123),Z3896⟩,⟨Z609,Z1727,(R Z2881 u64 64),Z3971⟩,⟨Z878,(R u101 (R u71 Z2000 71) 101),Z3393,Z4041⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,Z1194,Z2367,Z3746⟩,⟨Z472,Z1511,Z2679,Z3916⟩,⟨(R u7 Z720 7),Z1818,(R (R Z3099 u122 122) u123 123),Z3988⟩,⟨Z926,Z2156,Z3501,Z4058⟩⟩,⟨⟨⟨Z263,(R Z4150 u60 60),Z263,Z263⟩,Z1223,(R u63 Z2388 63),Z3789⟩,⟨Z500,(R u63 Z1566 63),Z2765,Z3935⟩,⟨Z771,(R u37 Z1879 37),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4005⟩,⟨Z994,(R (R Z2222 u105 105) u123 123),Z3563,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1102,Z2260,Z3617⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1363 u25 25) u59 59),Z2486,Z3868⟩,⟨Z570,(R (R Z1655 u92 92) u94 94),(R u63 Z2821 63),(R Z3957 u60 60)⟩,⟨Z811,(R u101 Z1936 101),Z3335,Z4027⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1165 71),Z2329,Z3674⟩,⟨(R u65 Z424 65),Z1411,Z2648,Z3900⟩,⟨Z652,Z1749,Z2896,Z3975⟩,⟨Z883,Z2025,Z3432,Z4045⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,Z1198,Z2372,Z3757⟩,⟨Z479,Z1515,Z2691,Z3922⟩,⟨(R u71 Z736 71),Z1842,(R (R Z3104 u92 92) u122 122),Z3992⟩,⟨Z940,(R (R Z2168 u105 105) u122 122),Z3510,(R Z4062 u60 60)⟩⟩,⟨⟨⟨Z290,(R (R Z4155 u60 60) u114 114),Z290,Z290⟩,Z1231,Z2404,Z3803⟩,⟨Z523,(R u63 Z1572 63),Z2771,Z3941⟩,⟨Z777,(R u101 Z1889 101),Z3304,Z4010⟩,⟨Z1019,Z2227,Z3574,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4105,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1124 u94 94),Z2264,Z3632⟩,⟨(R u7 Z340 7),(R (R Z1367 u25 25) u59 59),(R Z2564 u49 49),Z3880⟩,⟨(R Z593 u92 92),(R u37 (R u1 Z1666 1) 37),(R Z2856 u127 127),Z3962⟩,⟨(R u65 Z840 65),Z1958,Z3353,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),Z2342,Z3708⟩,⟨Z451,(R (R Z1473 u25 25) u61 61),Z2654,Z3905⟩,⟨Z689,Z1765,Z2909,Z3980⟩,⟨Z904,Z2031,Z3437,Z4050⟩⟩,⟨⟨⟨Z181,(R Z4141 u114 114),Z181,Z181⟩,Z1202,Z2376,Z3761⟩,⟨Z483,Z1526,(R u37 Z2716 37),Z3926⟩,⟨(R u71 Z745 71),Z1865,(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z3996 u60 60)⟩,⟨Z969,(R (R Z2193 u41 41) u59 59),Z3519,Z4067⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4160,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u89 Z1270 89) 121),Z2439,Z3824⟩,⟨Z540,Z1585,Z2788,Z3945⟩,⟨Z794,(R u101 Z1896 101),Z3308,(R Z4014 u60 60)⟩,⟨Z1023,Z2234,Z3579,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4092 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1046 u5 5),Z2251,Z3599⟩,⟨(R u71 Z320 71),(R u121 (R u89 Z1279 89) 121),(R Z2460 u64 64),Z3829⟩,⟨Z548,(R Z1629 u64 64),(R Z2802 u114 114),Z3950⟩,⟨Z801,(R u37 Z1906 37),Z3321,Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4110,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1139 7),Z2271,Z3654⟩,⟨(R u71 Z365 71),Z1397,(R (R Z2618 u49 49) u59 59),Z3885⟩,⟨Z599,Z1723,Z2875,Z3967⟩,⟨Z875,(R u101 (R u71 Z1988 71) 101),Z3386,Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4127 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1187,Z2361,Z3722⟩,⟨Z456,Z1504,Z2666,Z3913⟩,⟨(R Z702 u94 94),Z1799,(R u58 (R u57 Z2955 57) 58),Z3985⟩,⟨Z921,(R u58 Z2136 58),Z3449,Z4055⟩⟩,⟨⟨⟨Z247,(R Z4147 u114 114),Z247,Z247⟩,Z1219,Z2382,Z3776⟩,⟨Z496,(R u63 Z1562 63),Z2753,Z3932⟩,⟨Z765,(R u37 Z1873 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4002⟩,⟨Z991,(R (R Z2219 u105 105) u123 123),Z3534,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2257,Z3614⟩,⟨(R u71 Z330 71),(R Z1309 u25 25),Z2480,Z3854⟩,⟨Z564,Z1641,(R u63 Z2811 63),(R Z3954 u114 114)⟩,⟨Z807,Z1931,Z3328,Z4024⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1149 7),(R u101 Z2304 101),Z3665⟩,⟨(R u1 Z392 1),Z1405,(R Z2645 u123 123),Z3897⟩,⟨(R Z621 u5 5),Z1728,Z2882,Z3972⟩,⟨Z879,Z2011,Z3395,Z4042⟩⟩,⟨⟨⟨Z156,Z4133,Z156,Z156⟩,Z1195,Z2368,Z3752⟩,⟨Z473,Z1512,Z2681,Z3918⟩,⟨(R u7 Z723 7),Z1830,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3989⟩,⟨Z932,(R (R Z2164 u105 105) u122 122),Z3503,(R Z4059 u114 114)⟩⟩,⟨⟨⟨Z264,Z4151,Z264,Z264⟩,Z1225,(R u63 Z2392 63),Z3791⟩,⟨Z503,(R u63 Z1568 63),Z2766,Z3936⟩,⟨Z774,(R u37 Z1880 37),Z3301,Z4007⟩,⟨Z995,Z2223,Z3564,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1114,Z2261,Z3618⟩,⟨Z334,(R (R Z1364 u25 25) u59 59),Z2487,Z3874⟩,⟨Z571,(R Z1657 u92 92),(R u63 Z2824 63),Z3958⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),Z3337,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),Z2330,Z3689⟩,⟨(R u89 (R u65 Z430 65) 89),Z1447,Z2650,Z3902⟩,⟨Z670,Z1753,Z2898,Z3976⟩,⟨Z892,Z2028,Z3433,Z4046⟩⟩,⟨⟨⟨Z161,(R Z4137 u60 60),Z161,Z161⟩,Z1199,Z2373,Z3758⟩,⟨Z480,Z1516,Z2693,Z3923⟩,⟨(R u71 Z739 71),Z1843,Z3158,(R Z3993 u114 114)⟩,⟨Z947,(R Z2169 u122 122),Z3512,Z4063⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4156 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1233,(R Z2432 u127 127),Z3806⟩,⟨Z526,Z1581,Z2772,Z3942⟩,⟨Z778,(R u101 Z1890 101),Z3305,(R Z4011 u114 114)⟩,⟨(R Z1020 u92 92),Z2228,Z3575,Z4082⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,(R Z1127 u94 94),Z2265,Z3645⟩,⟨(R u7 Z341 7),(R u89 Z1378 89),Z2594,Z3881⟩,⟨(R Z595 u92 92),(R u37 (R u1 Z1672 1) 37),Z2859,Z3963⟩,⟨(R u89 (R u65 Z845 65) 89),(R u37 (R u7 Z1962 7) 37),Z3372,Z4032⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),Z2344,Z3712⟩,⟨Z452,(R (R Z1497 u94 94) u125 125),Z2657,Z3906⟩,⟨Z691,Z1773,(R u58 (R u57 Z2951 57) 58),Z3981⟩,⟨Z907,Z2034,Z3439,Z4051⟩⟩,⟨⟨⟨Z182,Z4142,Z182,Z182⟩,Z1205,Z2377,Z3762⟩,⟨Z485,Z1553,(R (R Z2722 u49 49) u61 61),(R Z3927 u114 114)⟩,⟨(R u71 Z748 71),Z1866,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3997⟩,⟨Z970,(R (R Z2194 u41 41) u59 59),Z3522,Z4068⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4162 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u89 Z1271 89) 121),Z2444,Z3825⟩,⟨Z541,(R Z1605 u127 127),Z2793,Z3946⟩,⟨Z795,(R u101 Z1898 101),Z3309,Z4015⟩,⟨Z1025,Z2236,Z3589,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4093,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1051,Z2252,Z3601⟩,⟨(R u71 Z321 71),(R u121 (R u89 Z1280 89) 121),(R Z2461 u64 64),Z3830⟩,⟨Z551,(R Z1630 u64 64),(R Z2804 u114 114),Z3951⟩,⟨Z803,(R u37 Z1907 37),Z3322,Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4111 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1141 7),(R u37 Z2278 37),Z3656⟩,⟨(R u71 Z367 71),Z1399,(R (R Z2641 u113 113) u123 123),Z3886⟩,⟨Z602,Z1724,Z2878,Z3968⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),Z3388,Z4038⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,Z1191,Z2362,Z3724⟩,⟨Z469,Z1508,(R Z2668 u60 60),Z3914⟩,⟨(R Z704 u94 94),Z1813,(R u58 (R u57 Z2956 57) 58),Z3986⟩,⟨Z922,(R Z2139 u41 41),Z3451,Z4056⟩⟩,⟨⟨⟨Z259,Z4148,Z259,Z259⟩,Z1221,Z2383,Z3784⟩,⟨Z497,(R u63 Z1563 63),Z2754,(R Z3933 u60 60)⟩,⟨Z768,(R u37 Z1874 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4003⟩,⟨Z992,(R (R Z2220 u105 105) u123 123),Z3545,(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4097 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1095,Z2258,Z3615⟩,⟨(R u71 Z331 71),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2482,Z3861⟩,⟨Z568,Z1642,(R u63 Z2815 63),Z3955⟩,⟨Z809,(R u101 Z1932 101),Z3332,Z4025⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),(R u101 Z2311 101),Z3666⟩,⟨(R u1 Z398 1),Z1406,(R (R Z2646 u113 113) u123 123),Z3898⟩,⟨(R Z647 u69 69),Z1730,(R Z2884 u64 64),Z3973⟩,⟨Z880,Z2022,Z3397,Z4043⟩⟩,⟨⟨⟨Z157,(R Z4134 u114 114),Z157,Z157⟩,Z1196,Z2369,Z3754⟩,⟨Z476,Z1513,Z2682,Z3920⟩,⟨(R u7 Z725 7),Z1831,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3990⟩,⟨Z935,(R (R Z2166 u105 105) u122 122),Z3506,Z4060⟩⟩,⟨⟨⟨Z266,(R Z4153 u114 114),Z266,Z266⟩,Z1226,(R u63 Z2394 63),Z3792⟩,⟨Z509,(R u63 Z1569 63),Z2768,Z3939⟩,⟨Z775,(R u37 Z1883 37),Z3302,Z4008⟩,⟨Z996,Z2224,Z3568,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1121,Z2262,Z3619⟩,⟨(R u7 Z338 7),(R (R Z1365 u25 25) u59 59),Z2560,Z3875⟩,⟨Z572,(R (R Z1658 u92 92) u94 94),Z2829,Z3960⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),Z3339,Z4029⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4120 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),Z2333,Z3690⟩,⟨Z440,(R (R Z1469 u25 25) u61 61),Z2651,Z3903⟩,⟨Z675,(R Z1761 u114 114),Z2900,(R Z3977 u60 60)⟩,⟨Z895,Z2029,Z3434,(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z164,Z4138,Z164,Z164⟩,Z1200,Z2374,Z3759⟩,⟨Z481,Z1517,(R Z2696 u114 114),Z3924⟩,⟨(R u71 Z740 71),Z1844,(R (R Z3182 u61 61) u64 64),Z3994⟩,⟨Z952,Z2170,Z3514,Z4065⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4158,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 (R u89 Z1265 89) 121),Z2435,Z3822⟩,⟨Z529,Z1582,Z2781,Z3943⟩,⟨Z787,(R u101 Z1891 101),Z3306,Z4012⟩,⟨(R Z1021 u92 92),Z2230,Z3577,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1128 u94 94),Z2266,Z3651⟩,⟨(R u7 Z344 7),(R (R Z1392 u92 92) u123 123),Z2613,Z3882⟩,⟨(R Z596 u92 92),(R u101 (R u65 Z1692 65) 101),Z2862,Z3964⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z3382,Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4124,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,Z2345,Z3716⟩,⟨Z453,Z1501,Z2659,Z3908⟩,⟨Z696,Z1787,(R u58 (R u57 Z2952 57) 58),Z3982⟩,⟨(R Z913 u114 114),Z2061,Z3443,Z4052⟩⟩,⟨⟨⟨Z187,Z4143,Z187,Z187⟩,Z1210,Z2378,Z3763⟩,⟨Z486,Z1554,(R u101 Z2729 101),(R Z3928 u114 114)⟩,⟨(R u71 Z749 71),Z1868,(R (R Z3210 u94 94) u122 122),Z3999⟩,⟨Z976,(R Z2195 u59 59),Z3524,Z4069⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 (R u89 Z1274 89) 121),(R Z2456 u64 64),Z3826⟩,⟨Z545,Z1606,Z2794,Z3947⟩,⟨Z796,(R u101 Z1899 101),(R Z3314 u127 127),Z4017⟩,⟨Z1028,Z2238,Z3591,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4094,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1056,Z2253,Z3602⟩,⟨(R u71 Z327 71),Z1288,Z2474,Z3831⟩,⟨Z555,(R Z1631 u64 64),Z2806,Z3952⟩,⟨Z804,(R u37 Z1909 37),Z3324,Z4022⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),(R u37 Z2291 37),Z3658⟩,⟨(R u71 Z368 71),Z1400,(R (R Z2642 u113 113) u123 123),Z3895⟩,⟨Z605,Z1726,(R Z2880 u64 64),Z3970⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),Z3390,Z4040⟩⟩,⟨⟨⟨Z152,Z4129,Z152,Z152⟩,Z1193,Z2365,Z3733⟩,⟨Z470,Z1509,Z2678,Z3915⟩,⟨(R u7 Z716 7),Z1814,Z3095,Z3987⟩,⟨Z924,Z2154,Z3452,Z4057⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,Z1222,(R u63 Z2385 63),Z3787⟩,⟨Z499,Z1564,Z2764,(R Z3934 u60 60)⟩,⟨Z770,(R u37 Z1875 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4004⟩,⟨Z993,(R Z2221 u123 123),Z3550,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4098 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1098,Z2259,Z3616⟩,⟨(R u71 Z332 71),Z1341,Z2484,Z3866⟩,⟨Z569,(R (R Z1654 u92 92) u94 94),(R u63 Z2817 63),Z3956⟩,⟨Z810,(R u101 Z1933 101),Z3333,Z4026⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1163 71),(R (R Z2325 u105 105) u125 125),Z3670⟩,⟨(R u65 Z415 65),Z1408,Z2647,Z3899⟩,⟨(R Z651 u69 69),Z1735,(R Z2885 u64 64),(R Z3974 u114 114)⟩,⟨Z882,Z2023,Z3424,(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,Z1197,Z2371,Z3756⟩,⟨Z478,Z1514,Z2690,Z3921⟩,⟨(R u71 Z733 71),Z1839,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3991⟩,⟨Z938,(R (R Z2167 u105 105) u122 122),Z3508,Z4061⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4154 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1228,(R u63 Z2401 63),Z3794⟩,⟨Z515,(R u63 Z1571 63),Z2769,Z3940⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),Z3303,Z4009⟩,⟨(R Z1017 u92 92),Z2225,Z3572,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1123 u94 94),Z2263,Z3620⟩,⟨(R u7 Z339 7),(R Z1366 u59 59),(R u58 Z2561 58),Z3877⟩,⟨Z583,Z1659,Z2833,Z3961⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),Z3341,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4121 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),Z2340,Z3707⟩,⟨Z444,(R (R Z1470 u25 25) u61 61),Z2653,Z3904⟩,⟨Z678,(R Z1763 u114 114),Z2904,Z3978⟩,⟨Z901,Z2030,Z3436,Z4048⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,Z1201,Z2375,Z3760⟩,⟨Z482,Z1520,(R Z2699 u114 114),Z3925⟩,⟨(R u71 Z742 71),Z1847,(R (R (R Z3206 u94 94) u122 122) u125 125),Z3995⟩,⟨Z964,(R (R Z2191 u41 41) u59 59),Z3515,Z4066⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4159 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 (R u89 Z1268 89) 121),Z2436,Z3823⟩,⟨Z538,Z1584,Z2783,Z3944⟩,⟨Z790,(R u101 Z1895 101),Z3307,Z4013⟩,⟨(R Z1022 u92 92),Z2232,Z3578,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4108 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1132 7),Z2268,Z3652⟩,⟨Z360,Z1395,(R (R Z2615 u49 49) u59 59),Z3883⟩,⟨(R Z597 u92 92),(R u101 (R u65 Z1698 65) 101),Z2866,Z3965⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z3384,Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4125,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1183,Z2354,Z3719⟩,⟨Z454,Z1502,Z2660,Z3909⟩,⟨(R Z699 u94 94),Z1788,(R u58 (R u57 Z2953 57) 58),Z3983⟩,⟨Z917,Z2117,Z3445,Z4053⟩⟩,⟨⟨⟨Z189,(R Z4144 u60 60),Z189,Z189⟩,Z1213,Z2379,Z3764⟩,⟨Z488,(R u63 Z1557 63),(R u101 Z2736 101),Z3930⟩,⟨Z758,Z1869,(R u63 Z3231 63),Z4000⟩,⟨Z977,Z2205,Z3525,Z4070⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4165 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 (R u89 Z1276 89) 121),(R Z2458 u64 64),Z3827⟩,⟨Z546,Z1627,Z2795,Z3948⟩,⟨Z798,(R u101 Z1901 101),(R Z3315 u127 127),Z4018⟩,⟨Z1032,Z2241,Z3596,Z4090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295253 ok2295253)
