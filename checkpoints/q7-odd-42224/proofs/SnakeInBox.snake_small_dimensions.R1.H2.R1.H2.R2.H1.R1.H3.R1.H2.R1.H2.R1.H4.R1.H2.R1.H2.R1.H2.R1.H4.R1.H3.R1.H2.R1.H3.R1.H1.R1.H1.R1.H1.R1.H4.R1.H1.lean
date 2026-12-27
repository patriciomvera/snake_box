import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (lf 8707655931444491223180) (lf 132505178579089) (lf 69826438324327)) (node (node (lf 11879456909) (lf 15301640199) (lf 11879456909) (lf 11879456909)) (lf 34638710399027) (lf 6376087635) (lf 2023655)) (node (node (lf 119859250970779) (lf 131952938975276) (lf 119859250970779) (lf 119859250970779)) (lf 17114341567) (lf 105785658228184424664121374) (lf 141304224555201)) (node (node (lf 123708011454621) (lf 138552693194836) (lf 123708011454621) (lf 123708011454621)) (lf 12101424440460528091144) (lf 1108016365720617126) (lf 3506467))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (lf 12819226791) (lf 51132995510293) (lf 9372022478413690945710)) (node (node (lf 1243008891927830546) (lf 123155503644696) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 1126003273486385306) (lf 68725987057755) (lf 16980599003)) (node (node (lf 8117414157133615939724) (lf 12885450816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738222010401) (lf 1585320401457348640) (lf 3350935)) (node (node (lf 24741763391523) (lf 139653278580836) (lf 24741763391523) (lf 24741763391523)) (lf 876623) (lf 7449976939) (lf 3359035))) (node (node (node (lf 10537279629) (lf 3375481) (lf 10537279629) (lf 10537279629)) (lf 132504104607919) (lf 1761367) (lf 1153054011731837104)) (node (node (lf 14429659287) (lf 123155772080156) (lf 14429659287) (lf 14429659287)) (lf 12953559227) (lf 105181121517887267174711324) (lf 141304224653533)) (node (node (lf 10671579287) (lf 15435874371) (lf 10671579287) (lf 10671579287)) (lf 680003) (lf 9445746396616225063072) (lf 3293455)) (node (lf 3825606697) (lf 6241755149) (lf 62129722712109) (lf 3178821))) (node (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (lf 104465954029718) (lf 119311441764505) (lf 2023635)) (node (node (lf 6789122479188201341064) (lf 15301640232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9298023808194401632412) (lf 139103053652125) (lf 140204578693311)) (node (node (lf 53330676293661) (lf 15033172047) (lf 53330676293661) (lf 53330676293661)) (lf 56630687899719) (lf 130307497681093) (lf 3162395)) (node (lf 128655344124075) (lf 1712335) (lf 139104396091621) (lf 3260753)))) (node (node (node (node (lf 1351817) (lf 3277151) (lf 1351817) (lf 1351817)) (lf 3288719403) (lf 132506252353681) (lf 110621361578709332299202606)) (node (node (lf 14027071633) (lf 17046683655) (lf 14027071633) (lf 14027071633)) (lf 67624193450027) (lf 14967087323) (lf 2056315)) (node (node (lf 85837127537679366701088780) (lf 12482797626) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819325087) (lf 140202833862871) (lf 1157564758318907584)) (node (node (lf 123708011454609) (lf 126458199326806) (lf 123708011454609) (lf 123708011454609)) (lf 119311039013061) (lf 6913040425) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622125) (lf 1531274456545656852) (lf 62129856716849)) (node (node (lf 14295441557) (lf 138548666662936) (lf 14295441557) (lf 14295441557)) (lf 35738222026781) (lf 68725718605853) (lf 17114816699)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 11806208975238779502624) (lf 123710025212113) (lf 3547567)) (node (node (lf 15369347237) (lf 138554572243056) (lf 15369347237) (lf 15369347237)) (lf 1925325) (lf 7449960491) (lf 3277117))) (node (node (node (lf 11611119757) (lf 3473785) (lf 11611119757) (lf 11611119757)) (lf 864788446912544912) (lf 12618104422856248573974) (lf 1153054011597390000)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 16980091067) (lf 139103053766869) (lf 1153060609606779068)) (node (node (lf 14966579351) (lf 13422420040) (lf 14966579351) (lf 14966579351)) (lf 11953940561512800755778) (lf 6778806307) (lf 3227925)) (node (lf 32438747504683) (lf 15906513101) (lf 68727060930637) (lf 3227975))) (node (node (node (lf 113261375897744) (lf 3506559) (lf 113261375897744) (lf 113261375897744)) (lf 135252682260630) (lf 123709622493385) (lf 137455464104146)) (node (node (lf 7969822190145161576584) (lf 17046683688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956091) (lf 9298167940976811278492) (lf 9445881521099733975230)) (node (node (lf 53330676293649) (lf 15436734566) (lf 53330676293649) (lf 53330676293649)) (lf 117661570236615) (lf 125909249589412) (lf 3326235)) (node (lf 59926672416805) (lf 1712209) (lf 139104396091565) (lf 3424597)))) (node (node (node (node (lf 1613965) (lf 3408225) (lf 1613965) (lf 1613965)) (lf 7449468971) (lf 6107603027) (lf 140203907735783)) (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550600218) (lf 14967070931) (lf 8389615675)) (node (node (lf 85837127663781805736230924) (lf 116560715481146) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9371810785588751483038) (lf 140202699579551) (lf 3195139)) (node (node (lf 8265006124671624773776) (lf 125359358771296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 972888033719779464) (lf 925797) (lf 3522861))) (node (node (node (lf 13490135177) (lf 3342703) (lf 13490135177) (lf 13490135177)) (lf 26941055115281) (lf 121510599237829) (lf 141303419363565)) (node (node (lf 1745045) (lf 102265050841116) (lf 1745045) (lf 1745045)) (lf 68723570860061) (lf 68725987057741) (lf 68727732019261)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 141300197744829) (lf 123709890896033) (lf 3178765)) (node (lf 15503581351) (lf 5436448837) (lf 16846266603) (lf 3309887))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (lf 12685090981) (lf 9076798002144061571270) (lf 974899)) (node (node (lf 10330428896601853558792) (lf 12885426216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953559213) (lf 139103322218709) (lf 14093884496544902529118)) (node (node (lf 35736342749213) (lf 125357748158536) (lf 35736342749213) (lf 35736342749213)) (lf 125908377215173) (lf 15772475619) (lf 3227927)) (node (lf 58827831894059) (lf 15906611405) (lf 68726792233005) (lf 3195211))) (node (node (node (lf 2214731785) (lf 327687) (lf 2214731785) (lf 2214731785)) (lf 4362543129) (lf 1008925627905638600) (lf 974935)) (node (node (lf 50031738724379) (lf 109962706092076) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705567) (lf 53332690034775) (lf 141304359002353)) (node (node (lf 106113677910169) (lf 16913129596) (lf 106113677910169) (lf 106113677910169)) (lf 44535120453701) (lf 61029808365639) (lf 3522845)) (node (lf 90673421238059478307651596) (lf 62128917192777) (lf 130307497500845) (lf 3408215)))) (node (node (node (node (lf 882795696851353736) (lf 3539297) (lf 882795696851353736) (lf 882795696851353736)) (lf 12819243183) (lf 14698602707) (lf 140203773485231)) (node (node (lf 15944596496403) (lf 10201194520) (lf 15944596496403) (lf 15944596496403)) (lf 138001260044443) (lf 16846119067) (lf 8255266875)) (node (node (lf 121508719763613) (lf 126456320278586) (lf 121508719763613) (lf 121508719763613)) (lf 35738356260897) (lf 1843297) (lf 3285391)) (node (node (lf 3422855203) (lf 139653010145376) (lf 3422855203) (lf 3422855203)) (lf 630851) (lf 925769) (lf 3178809))) (node (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446953) (lf 990910679573217428) (lf 141303419363505)) (node (node (lf 47830836387863) (lf 10469629980) (lf 47830836387863) (lf 47830836387863)) (lf 68723570745373) (lf 68725718556701) (lf 1711436586065559612)) (node (node (lf 10805829787) (lf 14227767363) (lf 10805829787) (lf 10805829787)) (lf 9445602264933327044768) (lf 8302034753247350751392) (lf 3162383)) (node (lf 2751782921) (lf 6241755205) (lf 15772442795) (lf 3440961))) (node (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (lf 12349374612) (lf 9076798002144061472918) (lf 679987)) (node (node (lf 119307817394327) (lf 1695784) (lf 119307817394327) (lf 119307817394327)) (lf 12684992669) (lf 139103322218653) (lf 14093884494345342271550)) (node (node (lf 18143888220177) (lf 139651399532616) (lf 18143888220177) (lf 18143888220177)) (lf 14295867589) (lf 7315693637) (lf 3408153)) (node (lf 102816082665643) (lf 663631) (lf 132507057873069) (lf 3342667))) (node (node (node (lf 5436088337) (lf 548871) (lf 5436088337) (lf 5436088337)) (lf 1515673) (lf 1008925627771322520) (lf 17114783975)) (node (node (lf 120409073885339) (lf 117659287601196) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405471) (lf 69825498701855) (lf 141304358904001)) (node (node (lf 106113677893785) (lf 123159530176596) (lf 106113677893785) (lf 106113677893785)) (lf 5436416069) (lf 1108016365720846534) (lf 3359011)) (node (lf 130303739125925) (lf 132505178579145) (lf 1957999) (lf 3359067))))) (node (node (node (node (node (lf 548883) (lf 3162463) (lf 548883) (lf 548883)) (lf 8707709976289488486540) (lf 132506252353737) (lf 69826438324271)) (node (node (lf 10805715081) (lf 15435874311) (lf 10805715081) (lf 10805715081)) (lf 67624193466427) (lf 6376087579) (lf 2023639)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (lf 140200686117039) (lf 105785658223678075989245982) (lf 141303419248833)) (node (node (lf 106113677861009) (lf 139652204838996) (lf 106113677861009) (lf 106113677861009)) (lf 114912455614661) (lf 9076870067985174806694) (lf 3522851))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 1531274456545771588) (lf 1974385)) (node (node (lf 10537345173) (lf 125354526933016) (lf 10537345173) (lf 10537345173)) (lf 1126004372998013082) (lf 53332555816989) (lf 16980598971)) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 96716463925156082222497824) (lf 1585320401457250336) (lf 3416479)) (node (node (lf 55528088969251) (lf 131956831289446) (lf 55528088969251) (lf 55528088969251)) (lf 876611) (lf 7315742819) (lf 3178813))) (node (node (node (lf 11611021453) (lf 3408249) (lf 11611021453) (lf 11611021453)) (lf 132504104607917) (lf 12618104422856248672326) (lf 1085498367919390896)) (node (node (lf 14429708439) (lf 125354795368476) (lf 14429708439) (lf 14429708439)) (lf 106115557187741) (lf 123709890978005) (lf 141304224522429)) (node (node (lf 12819095707) (lf 16107044931) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 1859683) (lf 3326223)) (node (lf 3288670217) (lf 7315496973) (lf 68726792478821) (lf 3195205))) (node (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 135252682408102) (lf 123709622509769) (lf 2056419)) (node (node (lf 7969714099905612644488) (lf 15435874344) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 9298167940976811344076) (lf 140203773386943)) (node (node (lf 35736342700049) (lf 15301640271) (lf 35736342700049) (lf 35736342700049)) (lf 98531217785703672605851654) (lf 130307497681061) (lf 3195163)) (node (lf 1417261) (lf 1695943) (lf 132507057823949) (lf 3342673)))) (node (node (node (node (lf 1613961) (lf 3318163) (lf 1613961) (lf 1613961)) (lf 4228259887) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 14027202705) (lf 85772107743256) (lf 14027202705) (lf 14027202705)) (lf 67624193450011) (lf 14832853203) (lf 8523849851)) (node (node (lf 85837127663781805736280084) (lf 109963645616186) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17114325179) (lf 123710025162911) (lf 1157563658807279808)) (node (node (lf 7084274890716363292816) (lf 131955757547606) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 972891882211819716) (lf 925799) (lf 3309867))) (node (node (node (lf 9740205152083120300038) (lf 3211631) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 35737416622121) (lf 121510599237843) (lf 7584194609)) (node (node (lf 1286293) (lf 139648178307096) (lf 1286293) (lf 1286293)) (lf 68723839311931) (lf 53332555767885) (lf 16846250171)) (node (node (lf 6375612447) (lf 117660629778496) (lf 6375612447) (lf 6375612447)) (lf 11806208975238511067168) (lf 141302345490653) (lf 3178761)) (node (node (lf 1876133) (lf 139654083887216) (lf 1876133) (lf 1876133)) (lf 1925339) (lf 109412288176133265261609002) (lf 3326269))) (node (node (node (lf 13758734477) (lf 3506553) (lf 13758734477) (lf 13758734477)) (lf 1080961229026328720) (lf 119311441748167) (lf 1007735)) (node (node (lf 18143619751945) (lf 139648446742556) (lf 18143619751945) (lf 18143619751945)) (lf 103916399599773) (lf 121510733455517) (lf 1139548160517701820)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (lf 117111747322053) (lf 7181459491) (lf 3277077)) (node (lf 32438613270563) (lf 14832738501) (lf 68727060930605) (lf 3260743))) (node (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 1515577) (lf 123709622493337) (lf 2023543)) (node (node (lf 7969822190145161560200) (lf 102266124582956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823350956079) (lf 9298154428528259072156) (lf 9445881521099197104318)) (node (node (lf 87046200935750735069642768) (lf 16107044943) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 126457663258823) (lf 1062975421309026468) (lf 3391773)) (node (lf 90671650296583557193433100) (lf 53331750395977) (lf 132507057627309) (lf 3490133)))) (node (node (node (node (lf 1351829) (lf 3440993) (lf 1351829) (lf 1351829)) (lf 7449600047) (lf 5704933395) (lf 132507192058031)) (node (node (lf 3422740499) (lf 105563317338136) (lf 3422740499) (lf 3422740499)) (lf 94905178115550791936065562) (lf 16846151899) (lf 8523833451)) (node (node (lf 88521223397525) (lf 117660227125306) (lf 88521223397525) (lf 88521223397525)) (lf 1581121) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 8265006124671624741008) (lf 126458870415456) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 972891882211819656) (lf 7584129065) (lf 3178801))) (node (node (node (lf 110511187435657) (lf 3408241) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 119311307415701) (lf 132507192107217)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (lf 35738221912093) (lf 68725987057693) (lf 68726792364093)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (lf 7121298999747529801888) (lf 123709622460577) (lf 3195149)) (node (lf 15436464295) (lf 6241787981) (lf 15906726059) (lf 3350935))) (node (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (lf 103366442385556) (lf 8191327264458147414166) (lf 1007699)) (node (node (lf 10330428900450345598984) (lf 548904) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12953559197) (lf 123709890928797) (lf 14093884496544902529086)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (lf 14295834821) (lf 128658297356515) (lf 3277079)) (node (lf 58827831861283) (lf 14832738445) (lf 110016382146554406048989228) (lf 3244363))) (node (node (node (lf 3288473609) (lf 11543085063) (lf 3288473609) (lf 3288473609)) (lf 3825541145) (lf 1008925627905638552) (lf 8523800679)) (node (node (lf 10404368998033204142098) (lf 11543371820) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11732696719070832476190) (lf 69825498701915) (lf 141304359002337)) (node (node (lf 123705863954585) (lf 17046683727) (lf 123705863954585) (lf 123705863954585)) (lf 4899528773) (lf 131407143526567) (lf 3178785)) (node (lf 90673421238057828838834188) (lf 53331750363153) (lf 139104127393965) (lf 3424599)))) (node (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (lf 11745452199) (lf 119861130461395) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 13892780056) (lf 46730922074131) (lf 46730922074131)) (lf 855787295844155546) (lf 9224371956933029675162) (lf 8255135803)) (node (node (lf 6936696433977169445004) (lf 131953878499386) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356228145) (lf 53332690051153) (lf 3293443)) (node (node (lf 3422871587) (lf 126459138850916) (lf 3422871587) (lf 3422871587)) (lf 745549) (lf 925737) (lf 3277113))) (node (node (node (lf 1207006483456327693) (lf 3391859) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 62126769446929) (lf 972894631594852500) (lf 141303419347121)) (node (node (lf 10256524826167014998022) (lf 13892812828) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11658630518499585654812) (lf 68725718491165) (lf 14020088513050138345532)) (node (node (lf 10805829783) (lf 14362001475) (lf 10805829783) (lf 10805829783)) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3211535)) (node (lf 26940786647049) (lf 7315497029) (lf 9224444023324234498218) (lf 3506497))) (node (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (lf 12617810068) (lf 9076798001593970114710) (lf 13651140118577370775602)) (node (node (lf 101715631349909) (lf 14227767336) (lf 101715631349909) (lf 101715631349909)) (lf 16980091053) (lf 139103053717709) (lf 141304358985919)) (node (node (lf 35736342732825) (lf 14227767375) (lf 35736342732825) (lf 35736342732825)) (lf 15369609413) (lf 6778560549) (lf 3424537)) (node (lf 129205167038635) (lf 647239) (lf 139104127639781) (lf 3178833))) (node (node (node (lf 5436219409) (lf 14227767303) (lf 5436219409) (lf 5436219409)) (lf 12953526425) (lf 1794139) (lf 17114783959)) (node (node (lf 120409073901723) (lf 123156845821996) (lf 120409073901723) (lf 120409073901723)) (lf 140200686117051) (lf 69825364451415) (lf 141304358772929)) (node (node (lf 123705863938201) (lf 125358553464916) (lf 123705863938201) (lf 123705863938201)) (lf 44535120437257) (lf 1108016365720846502) (lf 3391779)) (node (lf 130304812884133) (lf 114912724066449) (lf 69826572574827) (lf 3440987))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3211615) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8707709976289488437388) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 11879456905) (lf 16107044871) (lf 11879456905) (lf 11879456905)) (lf 33539064422427) (lf 6107586587) (lf 974905)) (node (node (lf 51129237069837) (lf 139649520484396) (lf 51129237069837) (lf 51129237069837)) (lf 140200686117023) (lf 123710025195735) (lf 1157564759124345024)) (node (node (lf 123705863905425) (lf 123159664394326) (lf 123705863905425) (lf 123705863905425)) (lf 119310502125765) (lf 843877) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (lf 16040583343) (lf 1531274456545771540) (lf 62129856946225)) (node (node (lf 1253525) (lf 126454038577176) (lf 1253525) (lf 1253525)) (lf 1548349) (lf 68725718605909) (lf 17114816747)) (node (node (lf 8117414157133615890572) (lf 12885549120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11806208975238779568176) (lf 1585320401323032608) (lf 3449251)) (node (node (lf 55528357437477) (lf 138553901154406) (lf 55528357437477) (lf 55528357437477)) (lf 12175328519692063703106) (lf 7315742763) (lf 3195197))) (node (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 12618104422856248672278) (lf 9445818464107209818288)) (node (node (lf 117658348617879) (lf 126454307012636) (lf 117658348617879) (lf 117658348617879)) (lf 12685107373) (lf 139103322218715) (lf 1153060609606910172)) (node (node (lf 14966579355) (lf 16912449603) (lf 14966579355) (lf 14966579355)) (lf 55531042054213) (lf 6913040483) (lf 3440913)) (node (lf 89462576903014139050622984) (lf 14027432133) (lf 68726792478765) (lf 3227973))) (node (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (lf 135252682408086) (lf 123709622509721) (lf 2056403)) (node (node (lf 7969822190145161576596) (lf 16107044904) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738356244527) (lf 8265136760400524181660) (lf 9445881521099734106334)) (node (node (lf 53328528744465) (lf 15302516836) (lf 53328528744465) (lf 53328528744465)) (lf 98531217821735768159698950) (lf 129757741859012) (lf 3244315)) (node (lf 26941055131661) (lf 1827023) (lf 132507057823917) (lf 3375445)))) (node (node (node (node (lf 1220749) (lf 3342687) (lf 1220749) (lf 1220749)) (lf 7449485359) (lf 1728595) (lf 140203907735787)) (node (node (lf 7674638256168252833928) (lf 10200875032) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550665770) (lf 16846135515) (lf 8389615723)) (node (node (lf 85837127663781805736280076) (lf 12482895930) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 17114325167) (lf 140202833862815) (lf 3162371)) (node (node (lf 8264866511433774596240) (lf 138552827412566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7969930299079227113608) (lf 843849) (lf 3391789))) (node (node (node (lf 10268844169) (lf 3285391) (lf 10268844169) (lf 10268844169)) (lf 62126769446959) (lf 121510330785989) (lf 7583965233)) (node (node (lf 14295474325) (lf 10469310492) (lf 14295474325) (lf 14295474325)) (lf 33539064438813) (lf 68725987057749) (lf 16846119099)) (node (node (lf 2080595991) (lf 123158187999296) (lf 2080595991) (lf 2080595991)) (lf 11806208974138999439392) (lf 123710025212065) (lf 3227913)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 128657491869900) (lf 16040960235) (lf 3211583))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (lf 3959840803) (lf 122610110881991) (lf 974947)) (node (node (lf 10330320810210796666888) (lf 11543085096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021037) (lf 139103053766813) (lf 1153060608667254972)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (lf 125907840344261) (lf 15504023779) (lf 3162391)) (node (lf 58826892337187) (lf 15906480325) (lf 68726792429645) (lf 3490121))) (node (node (node (lf 1140957193) (lf 10200743943) (lf 1140957193) (lf 1140957193)) (lf 35737953443865) (lf 119311307448473) (lf 1040503)) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (lf 69823350956063) (lf 9298167940976408625308) (lf 9445881518900173848766)) (node (node (lf 106113677910173) (lf 16107823216) (lf 106113677910173) (lf 106113677910173)) (lf 126458200178887) (lf 129757741613220) (lf 3440925)) (node (lf 90673421238059478307651620) (lf 62128917192781) (lf 139104127590605) (lf 3539285)))) (node (node (node (node (lf 1613973) (lf 3490145) (lf 1613973) (lf 1613973)) (lf 11879702699) (lf 14430150867) (lf 140203907735727)) (node (node (lf 82814444134824463330082835) (lf 10201096216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 94905178124557991190806554) (lf 14967070875) (lf 8523833435)) (node (node (lf 88521223348365) (lf 123157785346106) (lf 88521223348365) (lf 88521223348365)) (lf 35738356260921) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 8265006124671490523280) (lf 131956428636256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 972891882211803272) (lf 827465) (lf 3260721))) (node (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 121510330671253) (lf 132507192107185)) (node (node (lf 17044108140563) (lf 10469531676) (lf 17044108140563) (lf 17044108140563)) (lf 68723839311917) (lf 68725718556749) (lf 1711436586065690716)) (node (node (lf 6375596055) (lf 138551351017536) (lf 6375596055) (lf 6375596055)) (lf 9445602264933595545776) (lf 141302345441441) (lf 3260685)) (node (lf 26940786663433) (lf 7315529805) (lf 16040943843) (lf 3375425))) (node (node (node (lf 253959) (lf 3391869) (lf 253959) (lf 253959)) (lf 12617973924) (lf 9076798002144061571222) (lf 1007667)) (node (node (lf 10330428900450345582600) (lf 13422362664) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16980123837) (lf 139103322218701) (lf 14093884496544902398014)) (node (node (lf 53328528793625) (lf 131954818023496) (lf 53328528793625) (lf 53328528793625)) (lf 15369576645) (lf 1876069) (lf 3293463)) (node (lf 10994736874783114616866) (lf 15906480269) (lf 132507057873125) (lf 3260747))) (node (node (node (lf 5435957257) (lf 12482723847) (lf 5435957257) (lf 5435957257)) (lf 1405158271937216536) (lf 977398781112287384) (lf 8523800663)) (node (node (lf 10404369013426501148690) (lf 13892943916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953575611) (lf 69825498701911) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 17047347326) (lf 123708011454623) (lf 123708011454623)) (lf 5436416071) (lf 127008828350631) (lf 3211553)) (node (lf 90673421238059478307602444) (lf 62128917192721) (lf 8855504637150434525356) (lf 3490135)))) (node (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (lf 12819226795) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 1126004373065261226) (lf 1810525) (lf 17114833147)) (node (node (lf 8117288054694580748428) (lf 138550948364346) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356228129) (lf 53332690051105) (lf 3318163)) (node (node (lf 87650737709102135901454371) (lf 131956697071716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 876621) (lf 598057) (lf 3309881))) (node (node (node (lf 1207006484530069517) (lf 3424627) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 91882494582086001678942224) (lf 990909030104334484) (lf 132507057660081)) (node (node (lf 10256777031044682629126) (lf 116558702215196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11658900734477227884572) (lf 105180088500219139439820828) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 15033172035) (lf 12819112095) (lf 12819112095)) (lf 565315) (lf 9445746397716005126304) (lf 3244303)) (node (lf 3825541157) (lf 5167947789) (lf 1941613) (lf 3522881))) (node (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (lf 12819308711) (lf 123709622509781) (lf 2056439)) (node (node (lf 119309428007061) (lf 14362001448) (lf 119309428007061) (lf 119309428007061)) (lf 16980091037) (lf 121510330736797) (lf 141304358887647)) (node (node (lf 53328528777241) (lf 14228774996) (lf 53328528777241) (lf 53328528777241)) (lf 15369674949) (lf 59930162274341) (lf 3490073)) (node (lf 102266259734699) (lf 778319) (lf 130307900350637) (lf 3211601))) (node (node (node (lf 82209907429036952849055752) (lf 14362001415) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953526425) (lf 6376104027) (lf 2089207)) (node (node (lf 102265185861787) (lf 125355869110316) (lf 102265185861787) (lf 102265185861787)) (lf 12953575599) (lf 69825364418591) (lf 141304224686305)) (node (node (lf 106113677893777) (lf 126458065109076) (lf 106113677893777) (lf 106113677893777)) (lf 4899512329) (lf 1071983720075411622) (lf 3424547)) (node (lf 130303739076749) (lf 132506252353741) (lf 69826572574823) (lf 3490139))))) (node (node (node (node (node (lf 1220745) (lf 3244383) (lf 1220745) (lf 1220745)) (lf 1433647) (lf 132505178546321) (lf 110620845065368920025317422)) (node (node (lf 11879587985) (lf 16912449543) (lf 11879587985) (lf 11879587985)) (lf 34638576115739) (lf 104576584825608357357961242) (lf 25233899576)) (node (node (lf 85835946946058649289785356) (lf 105565599039546) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12819325103) (lf 140202833862875) (lf 1157564759124213952)) (node (node (lf 123708011454617) (lf 125358687682646) (lf 123708011454617) (lf 123708011454617)) (lf 110514274869385) (lf 6913040457) (lf 3522857))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 1531270608053633044) (lf 7584210993)) (node (node (lf 14295441557) (lf 131951596797976) (lf 14295441557) (lf 14295441557)) (lf 35738222026797) (lf 51133398294557) (lf 17114816731)) (node (node (lf 2214846487) (lf 13893107776) (lf 2214846487) (lf 2214846487)) (lf 11806208975238779568160) (lf 123710025212121) (lf 3514795)) (node (node (lf 1417381) (lf 139653412798566) (lf 1417381) (lf 1417381)) (lf 1794253) (lf 7449960547) (lf 3244349))) (node (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607889) (lf 12618104419007622332438) (lf 1153054011731607728)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (lf 12685107357) (lf 123709890977949) (lf 1153060609606910140)) (node (node (lf 12819095703) (lf 17046683715) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 7181475939) (lf 3391763)) (node (lf 1400875) (lf 14832771277) (lf 68727060930661) (lf 3342661))) (node (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 135252279607446) (lf 119311441666201) (lf 1859795)) (node (node (lf 7969822186296669536392) (lf 16912449576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738356244511) (lf 9298167940976811344028) (lf 9445881521099734106302)) (node (node (lf 53330676293657) (lf 15435874383) (lf 53330676293657) (lf 53330676293657)) (lf 127008023060679) (lf 129757741858980) (lf 3277083)) (node (lf 33538393350181) (lf 1958095) (lf 139104396091597) (lf 3391829)))) (node (node (node (node (lf 1351821) (lf 3375457) (lf 1351821) (lf 1351821)) (lf 4228243499) (lf 5839167571) (lf 132507192090799)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 94905178124558541550665754) (lf 14832853147) (lf 8389615707)) (node (node (lf 85837127663780156267462668) (lf 13893058618) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 17114325151) (lf 140202699612375) (lf 3187075)) (node (node (lf 8265006124671624773784) (lf 139652339056726) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 936859236700815496) (lf 843817) (lf 3457325))) (node (node (node (lf 13490069641) (lf 3309935) (lf 13490069641) (lf 13490069641)) (lf 35737416605737) (lf 121510330785941) (lf 13577312605488510795824)) (node (node (lf 14295474325) (lf 94568469331996) (lf 14295474325) (lf 14295474325)) (lf 68723570860077) (lf 53332555767837) (lf 2072701)) (node (node (lf 4228112411) (lf 125357211287616) (lf 4228112411) (lf 4228112411)) (lf 106115691421873) (lf 141302345474265) (lf 3326217)) (node (lf 10847144907794660253702) (lf 1679437) (lf 15906726115) (lf 3277119))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (lf 3959840787) (lf 122609976533143) (lf 974931)) (node (node (lf 10330428900450345598996) (lf 12482723880) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 139100906021021) (lf 123709890928845) (lf 2089087)) (node (node (lf 18144022470681) (lf 123158724870216) (lf 18144022470681) (lf 18144022470681)) (lf 13758963909) (lf 15772459235) (lf 3211543)) (node (lf 58827831877675) (lf 13758931085) (lf 68726792429613) (lf 3162443))) (node (node (node (lf 5435957261) (lf 10469212167) (lf 5435957261) (lf 5435957261)) (lf 4362543145) (lf 123709622395033) (lf 974951)) (node (node (lf 32437673631771) (lf 11543273516) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705583) (lf 1826911) (lf 9408965512754617893054)) (node (node (lf 123705863954589) (lf 16912449615) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 1892455) (lf 3490077)) (node (lf 90673421184014633310388236) (lf 53331750395921) (lf 139104127590573) (lf 3359063)))) (node (node (node (node (lf 1613989) (lf 3514795) (lf 1613989) (lf 1613989)) (lf 11879702695) (lf 14698586323) (lf 140203773485287)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 105016045559979) (lf 14698569883) (lf 8523833403)) (node (node (lf 121506840682637) (lf 125356808634426) (lf 121506840682637) (lf 121506840682637)) (lf 35738356260913) (lf 9371950412022486253726) (lf 3260675)) (node (node (lf 2885984291) (lf 138553498501216) (lf 2885984291) (lf 2885984291)) (lf 647245) (lf 827433) (lf 3309873))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (lf 35737416572945) (lf 990910679573217476) (lf 141303419363537)) (node (node (lf 47830433718291) (lf 109961632350236) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311901) (lf 51132995575837) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 139650862661696) (lf 6375858207) (lf 6375858207)) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 3326221)) (node (lf 3825541159) (lf 5436448781) (lf 16040943787) (lf 3408193))) (node (node (node (lf 385031) (lf 3416479) (lf 385031) (lf 385031)) (lf 12617973908) (lf 9076770979996205891734) (lf 811091)) (node (node (lf 119307280507029) (lf 647208) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472877) (lf 123709890863261) (lf 14093884496544365527102)) (node (node (lf 53330676293663) (lf 138551887888456) (lf 53330676293663) (lf 53330676293663)) (lf 125908377247941) (lf 6778806341) (lf 3375385)) (node (lf 10994736881380318609451) (lf 8707854109071898083468) (lf 139104396091627) (lf 3293515))) (node (node (node (lf 3288604689) (lf 12885426183) (lf 3288604689) (lf 3288604689)) (lf 1581241) (lf 1008925627905540248) (lf 7986798679)) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (lf 106115691405487) (lf 53332690001951) (lf 141304358904033)) (node (node (lf 88521223381137) (lf 117661971955796) (lf 88521223381137) (lf 88521223381137)) (lf 44535120453641) (lf 131407143297191) (lf 3277089)) (node (lf 103915728511147) (lf 101553901283135817486237712) (lf 9298226494919463764140) (lf 3539287)))) (node (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (lf 16040452267) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 1126004373065261210) (lf 53332555817045) (lf 16980599019)) (node (node (lf 8117414157133615939732) (lf 139650460008506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356162593) (lf 1585320401457348688) (lf 3326211)) (node (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (lf 745551) (lf 1925227) (lf 3326265))) (node (node (node (lf 1207006484530167821) (lf 3252619) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 132503030849709) (lf 990910679573102740) (lf 1153054011731837136)) (node (node (lf 10671562903) (lf 117658213859356) (lf 10671562903) (lf 10671562903)) (lf 11658900736126696652828) (lf 105181121531399715726917660) (lf 139105067180221)) (node (node (lf 14966595743) (lf 15301640259) (lf 14966595743) (lf 14966595743)) (lf 581699) (lf 9445746397715736690848) (lf 3260687)) (node (lf 2751766537) (lf 7315628109) (lf 68727060930667) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3539325) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12416508055) (lf 119311441764553) (lf 2023651)) (node (node (lf 119309428072601) (lf 15033172008) (lf 119309428072601) (lf 119309428072601)) (lf 139100905906333) (lf 139103053717661) (lf 140204578824415)) (node (node (lf 35736342732817) (lf 14362001487) (lf 35736342732817) (lf 35736342732817)) (lf 1630279) (lf 13134568224772871192612) (lf 3522841)) (node (lf 128654538801323) (lf 909391) (lf 139104127639725) (lf 3244369))) (node (node (node (lf 10805715085) (lf 15033171975) (lf 10805715085) (lf 10805715085)) (lf 1531963) (lf 6241869907) (lf 16577781975)) (node (node (lf 119857371906203) (lf 126455380754476) (lf 119857371906203) (lf 119857371906203)) (lf 12953575583) (lf 105784551419033653416149022) (lf 141304224686273)) (node (node (lf 123705863938193) (lf 131955623329876) (lf 123705863938193) (lf 123705863938193)) (lf 5436416009) (lf 1108012517094375590) (lf 3457315)) (node (lf 8707709976289488486564) (lf 123709085556881) (lf 69826572574767) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c4e6832c8547077c1514b65836609a25b1c41508be10e24dbc4d308d210fa42dc26704ca088442d485590aa26dc3434b6196b62b0435c4b5f855626f252aca5510892d76169825296b712b42124b598ca610925abc6bb16ab2b0421247938f26017a5a9c15d0a492d4616882548ebf296c3ae475b908e1d6a394c7290ebd1cee39d805e801b0fe4006843c969f02bc12b4b4d815e232a06ec665086e037421e4b4b829a0cb25a4c0ab04ad2a4e34e88e915262d1e2cb89a0968b0fdc59dc05f0fb6213c39c4a938d3a2cec4ac89751526198c2f68b20968709ac50a4a1385aa284c5a0c27704a9284e13b82d514252cfe0d5856a967b06a412d4b3b8d3a2ce62ce88e89657027c59543f187e2149259bc2d514292cd61548b328fa71f4c1d24b3382b60c9a4f9c9f30fcd2cc60b380ce965f0d145294b2d81820992595c15d164d2ca61a18428964f00a406a4b258cde269a591c04d02492c861a68564963f13bc29e400d869e00341eb4b1d854e0c923eac8010e330e9438c87d496370134102434b8cca0d2c22f843683c3086c0f04b198282040258bc0cf10962c5640b875c9387198c2a789c30d892c4e2a68b1186aa15a24e6c9cd0eb527b60b989ec961f0304133457f8a9a19fc2bf4195832a1b1c1e58a92961b059c51886b6960b132458247ef90c61fba585c2c104a92c2602f82f30e7e20b43d749b993721ada583c13f010e01a21abc357086d2c1620b843c95630b545584b038a9a298a580c67d0dd12bfe30886790c8e2b64182850d0dd92bf63068af895f70e2c005c00b07252be62eb863e95ef19b43434af58c1615442bc4af3817e01a2578c5070dc92bbe0a6832695db105c21b4aeb8baa153c2b24ae595d22b944634ae98b3622b2572cae1116e2b943434ae7814e10ea572c66b0cda19bc33888cb118a22fc30883670af21534571c8c30b2e22b2570c59d11592b7e180857915bb198c3734a758d3a29d256dc2d50d912b66123824100d12b5e203806895ab179c1d647cf86921f3c42787c08e1f1c3c3e783a495a703041b3845695a317f427a86d6959f21443884495853e12543774acd8d161ada0cac6cd0d92175c2f38a90831f063c0308194959701cc038832a9593103c22246d98cb2109a36bc6d90c961b5a563c69705192b1632886550da92b0e4bf86fd12f12b0642c87e9908e1fa255fc6fd14ad2af620684549577195435c4ab98ede01a455bc0f706120a7a3b7c1d90edd2ad61a885649567198c3654ab18dea28ca557c36708b52ab62e7878e95571f441d24aa9858a0a7a3b7c30705391c9e393876e954f0a9c48e4aa5932e0ad447d4723865a29bc3db864f0e461f9c2134aa38cfa0992537ca6f0d0d2a8649785e112652a7e3798a9d8a1219ec3744a9b8cca115217cc6a30d5226b217bc2f705f12a6627a86d4950f0a7c150813d150d2a5e16786c8952b0c2c1324a938d3e2a4635083ac951f19c44bb4a8d880611bc2a04a8b8ce21a1a544c303060a01a2543c21d00d12a162a68564950706a42f78566950319bc33888e306ce23723b5c8570ed529fe33e830f04c929f61e683cb0d8929ee3378671114a0d9c44f4a7985b6095253bc69d0d8929d630886e694e71a0c22a47cb905a1f2a538c3670cfe115a537c9cf065929b634585cf0d6d29ae34886b894d3194c35c4a678aee1bba532c2650cba0a7a3c7c1f50f1e1ada531c3510ad129861808a5f8cfa1b9a52ec72710950be617c806894b7205c42e4a598432216e09e80688ee31ca43b8478f90b620dc3c7481b90ae206a17dc2fb053d295e2f486c68eab105c21c471d8e3a1d5252ac5250e4b1c944094a53881e109a528c67b08a9293e4e7832a8aff0d9c2bf4a4d895e10a2525c74f0ec721443b1478d90ae1e32524c5ef0d8d1e264288788948f2714421481d908e2072522c8d1030e237a521c27d11a127ee2ed89fa8e9b213c3a64a419436203a51fc14501fd28f605482569477017c1d2873b147321443e84a3789a610e251ac4df0d9128ce34e86c6946327641964a2f8a421eec40ac817102928b62908a2b90aa215c4084a29882a115a513c0b104b128960d4825493f30a9412a486193f22182511c35d0879288625781610a41287e0d58258943b06ac12a4a1b90c6218250cc26d0655285e1528a1584aa284e009825694231a8c3344a0f908e2112506c35d0ad5282e27a8520941308bc503c15b0659281627786d09407105422a4a0189be1b2a4ffc86713fb211c3f949fb8bda0eb24fcc8630f6927de26b84c7075927d620a845093e7215c3ac49f1814a09624f7c4b90d7127b60c28068907320e432d472b80be00ac39c884f0e5527ae057825a93d30b1c12d4743808a0812390c05f0e421d0a4f3c4b30a4127961a1842693c717940d4856693c31c9c3f549df83c2080a4edc16713b527764ec832693b70c9c35c89d98f6e275e42b885493ab102429e49d3883203f607e849a93a30c9c4e7c845139b211c3dc49cb800a017c38888510e751c5600287138e2a1c4a3dec7290f79272626484db0759271e1878068938b215c3f349c3898a13541d649c1800a0e94389883f0fa526fe16a86c6937b1a4435b49bb8cfa1b924dcc855136f215c42147938e72213c3c949b582fe05bc03449b38b2e23524d8c4cd09c20eb2251c4a309e214824d7c351086d) (ReplayFast.packedGroup 6 0x30de2a68c02986b0ba459a4c3385ba1b22618c0b304d1249e49383ac985f240447a85e10c921b14331869f0d4215941e283ac985b007400d80d0985717bc3658663180530a617582ed0e35309e1fb870f0fb5309634b82e91531308e0b3815b1181308640a8520983f1edc60ec9c51831306e3f787569833027c2578424982f06ac2b44c158d2e2a62609c54d0acd30461528256962306ac5884c0f84ca08840d94c0d86aa1592605c49f181312ac3ec4c0787e60fac5fb4c058ade06ca601c1ab0acd2a6633a8a989803069c53c4bff8e361f241b14bfd812e027c46482d3024a003c5ae4bfb85ae2fe62f486cc97ef13cc27c8a3a97eb00940b280d497e702ac12d4bf180920492118c231006e07d25f7c8f515aa24025f6c41308492e6624180f28dbb243c5cc445788a6115c36e8bec8b531a5c3698295042216a402f882f0c0d2fb6333857897c702ac0924b9f87da28ea5ccc6c90d9a1a7c35085f3075904860808120963b08bc58e4b7d901e13bc2904ab9955622bc15388b095570aa415988ea90c7018412548578cf2185c2bc48519322213e2cb88de908f235c46989ca907f199421c483d927a258443f89ca907708b42df8a3a8e870b2c3a148378d162104426884314361ef44eb8b77064e0c9435c812b08fa13fc03b880d8e422032416c6170aa216ea414c0bf1047098413288218d0206ca40fc6ad0935205e22984550cfe0daa405c54f0cd1200e1e883cd08791ff618586a905390bee35482fa8ff7151c41c45c791c2171c47245818cca10ea2bec57d0cbe16023d9c2cb15710db61f1836c86d30f8c1b4436b87c60daa1b2c3db06c90d8e1ed836286cb0cfc1b24363867e0d8a38fc7b30e3d1eae3d987aa8f3f1ecc3cf47858f661e123b4c7b30ed11cde3d987368e5f1ecc39743a590160e9202fc80b00bd001640580048e2f20b438b47e1905a1f8239ac82d0e691d4641f87508e9320fc3a447c9907e1f223fcc85115551c4642887108feb214441147c390a21f0a3d2c8510f491cce42887328e73213c39c47d7909e20a23b0c84f0ec11efe4278802833b1efc0ce47878f7e1e1a3c8c7bf0f21196e423865a8e8b211c3a2478190ae1e023bfc8570efd1cf642b873c812b215c04a477b902e1dea3e6c8170fe91e0e40b87cc8e8320dc3a045ab90c616aa3bec8630ef91d1e43187468cb720f432d47819076196a2d5c81f0b551dfe41085aa890f1fec243477d8ff2121a3bdc7fd090d0e963eb83a4833b1e0c0ce47798f0206723a3c77903391d163be819c8e831dfc0ce473d8ef6067204ac747012901f63a2807c80bf1d0402f47398e72017a38dc73d00bd001638d80048e2f1c5c002471f8e3e0012422c845173d2bfe37d8afe8fa30f7c3e844958d5a1252395c01b0e552bf646c8b9893ef243c4fb49b38de22bf2304c3df0c1106be2ca89b28177007405d401f803e06ba1fbc3d907ed0d2619e83488c0f0f7c303450387ba140a27fc3dd09fd14061ee85008057006c015436580420d921b1c02106c502f600e80bc960f0f9c5be440b86162f8a1f2c3e5160d0f861f0840a8c3b0f9c30e451587ca145230fc3e70c3d145e1f285168a270f94289462187ce18825bdc21f16f52fae18086f906712fa65ac86b897cf19fc5f2c3670af11cfe39f805e959f0014567874e97c719f435486ee947313fc1d28a3910091c46388800497c3165c5efc59b13392f6e2568bda8f43218c3d04a59810e29625eec68b0cda2f6e42a86b494cf299c1344bd98a122f5e20184630a6d20e64318838847f091411f806897ab0d0c211471381e6001438987648fa30e9430387d110a220aa3caca1b10811dde3ca882d0eed2f4e34180c304c92f463ac80ce979f123424486e8979b0f441e9820297972d5435c4bc985962f1e3558bc583b60a725e1c60d0dcd2f061e383d10c892efe2f2856c977b1aac2d9829c977703fc14f4bb989fa13ec51d4bb78df2184432047738ee6017a1b8c51f06e2110a3b9c739109e1dca5dac6170dcd11662cd88dc88a7114c330845897671a2c35c4bb18cfe0d9c22c47cf8f9e0e9239fc82d0e7d2b763088add0fe52ebe1e884e2975b1234247829e9757245448f84f512252ea62f5864493ef27dc4584ba78c22191a275c10309d52e9630685d90c892a6e33d850908c62a6c3744b9388062e4a5b9c40f16e61a1a5d1c40f08492e8604b80e4973f191c32483d10b5a0eb25cec48b09121142592c66d164928162fc8a0497370bfc17e8068973327dc4564b95972a16742c688e2972f1bec446889b0b3a163c44b88a508062bfa5cac8d50b1e254a5c9c58f0c7e184449849c7861a271a5c8c0c101d1296e3f788408ddb215435e46eb8dda1974375484587ce0f8432347eb8fd6296c35e47e7908a210c423885710b21f9c5c7c6b90ca6108a5c6c40f088d2e2e2e785cb13392e2600480e089db0eac27144e789da0e9c2734b878d1619b45c2c8550d712e0e2a687f29703194442a8aba96ff02cc277845496fb15342a7862096f716dc0ef4b7990b21ad25bbc68b0da91c36427870d00091f1641f87c48e5b20fc3964b7586161b9a5b9ca4708451fce33c86110af11c9629087250fe52dc632e85e70d892dbe004825896db10f421f841508ed2dae3488a5d89661ae23ecc7d907491d763ae8a5d0d0d2da6162825a96cf)) (q (ReplayFast.packedGroup 6 0x163c48b89190bc230ec2a68b2115221b2a63bc02502c60352621c91f0de215c62cd891a80b301642b888930dfe02d22b8c5710cda09bc174859b114e1a1c42687bd1892223c37e88a10e7a30f4445473d8552058419344bf877212fa2b8c8ab0de202d62cd88a680b309cc02c8097013e02d4621866d0d0e21343de8c6f0b3615c412d8c7718921cf263bcc730dfa069c4804c73834e23ea638c8fb03522642637c15503fa31261748b1c9887312416e8c429893230437988ca816b02d4624809f03fa025c0cb8c43116531a610686d298b7127c2904c498cda1a5c13986871082286c6308c5f109a1ca43de809b05d2059c6128c6f065608ac3efc7610e7e1d4c0e187d7817a034a3b0c01d0036034a05ac0b50ec11efe0cf825a83fb0b5416e88b2832f09dc12b40b59526027c04b827302ce166c2cb81fd016a08bc0aa8196816b0cb43db87b90f1a283c57282dd024a1b2c12d80350b7a067c0fa80b483fb0a94153819784b602d60aa86cb016a31dc3788900816b06a40fe8125118501660cb80590ef22a4c139816517ea1d6458a89c50f76212c34385970b36193c63c8c19046e2b9419682dd0169016602c87798b361c3614a89ab0dfa266214ac6f30de22652142c3b3076210a20aac2db05ba22ba02cca9304e601643f687bd0e52165c2cd8c7902ce03540e1832d054a02d615380b480b31f7c6418c49052a1944325864d0c9e19bc2138c1907721efc3b087df00b102d63658c770de2240404ac5ef13390166139815505ce166c02c80551526316c2ce8ae50b2e0b741a486cb0f821f0c2de87d70e1e1f7430483f7016a1d5c3ac8b150eb616ac3dd881303a60c9c291870d050a04d404a40b582aa015459880d518da02d40df81b90a461c3440a81d30ef1316e0aa884d0f7a1ca41958c09838603523efc9730de2166c4b547bf852a193c1dc84270ce231243b0859b0f7e222437888848f7f059c13987bf162a1d6c3dd88130b3a1f7a3dfc16704e62c9c06a8597038631fc1a482e50f821f0c19587bf0fba1eec28183f7102a148a3efcc5b0e721cfc3ed880907ee140c29142959892320c13986871082213442587a10f7a1ca440a8c2d1812016c0aa8b27019e04cc09a80b5025a148c29084ab0ec20cac11c83f70fbe1f7438a87f9049a1a640e98294981309cc343884d0f7a1d840b38c0918b708ac615c2e5065530261398687109620540b387ff109a1ca45938b31185a21042cd87a28fff0f641ee85228f47059c6248c830e721cec39f871b0f821f6c40487530ffe0ee43d186990ff11ffe207841301791e8e6248c83084e0ee43fc83f70692148c2a38503107202dc12687148ec3166c63c419784e619b434b86871082213442187a114361ef439489c518c230b46388c83032e0ba436a86d318de2cd4635859b0ec21d9430286030f4613fc40287630ff20ee432c841318e50ee621283b9084d1e8e641840f14a610941dc84bf8e32200425f476598d61ce439f87ff101213fc2078a53084a0ee425f476185d231bc6418a1b18e230b4634419784e619b4343884d0e52065c5fa859b0ec1065e2cd81970ec315c439ec92d0dfa24ca2b8c7010dfe26520cbc2730cda1a1c42189c51906210450d884d0e5231c4616869718c2212c40a87a11892065c59380cf057e0bbc3698c150422180c2b882950cb2093412784250e3e30222b8cc491906024405e874f0ec61fe407984ab149a0ec429242bf99061a5c50d8c610e76316c50d8c610e361f2439f875318921fbc15f80bd081e13d422188390da215c41b142bf8e76320c000841318ca109c41c83470a8e1fe20cbc2730cda1a1c42189c51892320c4208a1b109a1ca46388c2d0d2e31843c887a102ba065c17786d50da6147430282110c06083421484250cb2104c2d4828d01e61d943b387610e321e8c1de83bb057e1c540d081ee832f09cc3368687108627146418841143621343948c71185a1a5c630873b18b609cc33686871082286c426872918e21a5c6308c2d0e7e1d4c39d87630e721e8c0ae8843138a312464187a1190e195c207841301e602f40688711032e284c45982dd0b2e06e4497873d1856072c4764c879892320c50d8c61084a20e4255851d0ff2169c368477d882203c42538c6b0ef9321663584fe99070d0419e84269903054c173832698ff30b439c8c7d8f820d2263dc22b05ca0c9263ccc79126e1bc44994c798dea1bfc4d54c77920a268463ac5ef0d9531ce07985a898e31a5c6318c47019d31be11b8163065531b60a98135019d31ae208847d084931a617483130d2e286c63087a10d9e14640b38c2516621c24593832b0c4608ac39f8753017a000412784130122319441c85450b51319e208849f09e61df20cbc24d0342065c15f8292959f103c2098acf0179311e34b8135188d319639c873b0f821c442098425084e0ee41a44c63825204ac36a4c6187be0f743684c5f8d2e13e46234c5d8d2e0bbc2ff86d298b70934127871095672acc2b54c5991b20eb262bc2dd17e131560d3825298a70ba436a4c5185fe2b62627c0ab1191313629186290dad312e05980ce9893104424f8424988f0bc436a4c4584ee2852621c25b1883003c0924c3f813e12bc60c810b0a42103407684ef09352f8e0268be2987b0b6c0558bf098771a7c2ed86ca9873096c2a680150ad1) (ReplayFast.packedGroup 6 0x231c16c89009963230416c88fa995f329c6558caf120a32444654caf8dee231c656cc91120132ae6388ca99946096a653c99d13221bdc4d047d58cda0ba436944bd8faa12f2551c3011545329616982d1115d328e05588c0993b12d42e486b4943b09dc50e4c9b87b20f7428f4c5d86820cf42114b29964e0d2421446b38b7a1acc594856a98af069c12d4c4383520b645f94c1f985a320c51d4aaf91e621cc4778a3a93cb025c4f2497192c624fc4408a3a857f016444688e712e20afa37ac013032d0afe02c88cf11b6223447382bf0dea239460f8af7109a210c42587bd0ee2271440a8aae983f30f446888e9152631bc36486c511c20a9416e85e70bae16144568c5911c6056c30886790dca1b9c287850705c6237446f8327081e307a37ac5990b22162c46a88e111c6153454188cd0dea234416a8adb0d9a30ec35085ed18b11bd611a82a70dea0ba457b89cf06491bd64748a930d921b1416e85db0bda22b462c815b188629bc46f86710a0e237430fc4630a750afe47382bf11a21bd438086ff11d2237c472866d0b3216442c5868711aa238447188410fde286c474869705aa30ec30f88dd153213d456482e3016609dc313c68104c9187e2a6857f06ce19fc2bc81b10c3d0afe47386270dfa1bc446f88e902ce0ba457b884d0f7a30d415f832698a308d4466462791ce23942c888e10b16238c189887111ae3144367866d0d2e0ba457b870910822134421851914361ef44e28c5d0daa1b4c59a8627115a0cac64d832502c60a9c3b288cd012e315a628c54d11d22a4c379867911be059c62882a505b60b7446688ad046a310a628cc3b0d9617b42f78c59119a08d41538a6f0ce2237461fc4190cd12abe55788d1187b0b5456d8c3d0d992abe5578c35115a0b7436686c9187b179c2eb86a118b12abe4748a930d921b1415282dd0bce175c4568c5902b62cd461f82e311be141c580497184d609c459b88d0857f22b415382be8f4719fc55742bf987a233202cc059130222a448e82bf0b2e16742c7859b133e255c4d289a90f4624d462882730a9a32744d6866d0d0e210c4e28841143609dc4b8898d14a62ff61a18c1692e31a0434b897106ce15e42fc86d305c62ff264ec6110fe60d7c1b3898d081e19c434388410fde110c2778b1f86021baa3d1c54d135209cc3d1815313c6240c153822f194229bc4d686710fe60d9c4c647a38a9a26a465189a904e60a9c1178ca1135a1e8c3f9835f06ce263420786710d0e29bc42080c90fde111a3d1c9a904e625bc44389ad0fe60d7c1b3898d081e19c434387a31082265c3f78403163e110a628c93512e2027c46482d3185709dc19d8c51066d2ff65fe8bd315b12ff613b833897cb058c38d43c38342072c0f681eb078600ea3d1c84d0e5231dc4258815108627143de884102ce2cc459387a3045630aa35fc50913aa271c375463b8ca61a6434d83b90fb10afe02c88a904e6260448e85970b3a163c2cd899f12ae26944d4854d193a24d438186f9132e26b43368687108221344218a1b0e52271435f82f10df226b44cf854d0e06265c13b863b17fa0b4c15f463b8df226b44ab854d0e06265c50d863b0d7d0afe464815d057d1afe34b8be48c771afc31d8c02857f2fd450d869712ae221c06782bf05de2f9634086d3182a17e45f2898c993b165c4cf858f134a15342cd89a90b3a255c64e8ca393c6240a64ec273054e08bc64e89ad1943312464fc9cf15ed327637b87f3132e0d9c0b3898d0ce229ba64dc2e702a60caa615c1671855326602683d6992f00ec0f84c958cfa09dc180826299270c041324c9183522fca647c97107592b0e0d38bf280b3016444e8ac30b2e16742c7859b12f6252c4be897f18de17842a6869f0d422c840824ac384e624442cb859d0b1e166c4bd894b12fa25fc56185e10a9a2c8437f86f11252260c17481670cda1a5c64782a5064e1ed450d8c250da625dc2fc8be6991f30ec36586a102092a460b383268d7f0b8c548410592ba0eb202cc059020a165c2ce859b0d7e228c44b88a70cc6226c2f38b2091371a8434f889b07591afe2cb859b114631bc453457195261b22082c059020a243c64786630d3e1a841d685710d7e165c2ce89171642242a2b8c6cd0bce15c2647c59b123631bc2cb891698df1784362410584e6166c082866d0d0e21343de85970b3a163c6478c6f05aa30d4497893112462a842a68b210d8a1a7c3508926991f1b34364869f0d4228266448a08991b0ff429e4159804a056406a4c8b8bd217cc56a4c898bc217b456ac96d075928264ce896515a904162cd8a93020a027c2cb86c90d8a0b7450441058b36041204ac5e90129321e3388ac8985f100c29e410595261b2436282d505b60b742cb8a0915422a4c362859718fe16742de86c9054a09cc0ad8c2f065a29bc3918c430f6a1edc3dc86510c96193c338833d0f421e344e2875b0efa0ee421280d5037e0d243e081f503da04140e7828f0e1e0b8c4b08973153a257a63fc9010bc223f2617c227045e30bc47e4c4382b60cb45378c1d8f6e193c60e4a09918e1784461405980b2282448386ff0ae12a4613b8332941322441398c4315ee21343de8a91054a0b6c16e88eb141222c2548c89118862a4404b809f04b631044584a9184e62bdc4268729121e166c48d86fd122a059c593890b0b2e))) (q (q (ReplayFast.packedGroup 6 0x108a0fac59b0b1e16742cb82bf19e607d44518897114a229c449854d04de278c447866b0fab1f5413786110fe60d7c53d83670d0e227c420884d081e1fbc3de8443163a13bc17186ea8cd7224c13786910cd61f5665088aa8cd71bdc3f988a114f60f0e2568b8483eb0afc2cb859d0b1e166c679869104e61f545c083c30cd61ae45c3885310be216442e87a10f7a1ca43f48a0f102a1a1c328864f0ce2109404b809f15ca047c0768293051e083c0fa893712e62cec68141f58d22165c2ce858f0b3633cc35c88530f4209cc42c8a0f0d0e19443f4864f084a025c04f8ae5023e03b414782e3024a00d421183430ce2217c3c883c3104a2f5465e870504b6067c66081f50b7a15946688663153a2622660c227045e248c6718930904b1a4435c88530f4209cc42c8a0f0d0e19443f4864f084a025c04f8ae5023e03b41478293041e19c442e881510be1ca43de859b0b1e16742cb8519104a326c67b8cc08cd7165c2ce858f0b360f0c1398cf3097212b425284b50cd616f466b86870cda19c45ea8d030e0a33446808b9499af16f4348859d1082213450d87bd12ce2e4c4918937125a100c617866d140a18fa5c9c2730d2232e463d8c8119ae2e4c65085c5197d2e4e5578cd91209259e2de82730b1e16742cb8cff172632e463d8c8119f6334447f8967110625042e28a3a99a319e46684cfb91f6171465d4b938b3a248c5c9892c99a31534308857b0c7e19042048217049132ee4b08cba8cd709cc2cb859d0b1e166c67986910d6e217c42c87bd0f22283c3438ae50cd619b43388bd51a063344491892d19f624aa668c273197232046684d03933225644c7840308c61502668cc7b0b1e167465e822f163a0b8c6688b95132634064c48cfb8a1230ba668c54d0c221fcc37386eb0d4e3344284850d1276257c43e8121147600d40e781f099a3253c1b38984997b23d447d88ff19a223e25eac6710cda25944cd8851134233444c343c384e633cc3488885128625ac4998901133a08bc5ea86b910be21643de87910fd2283c65c8c7b19020cb434387390e76056c3278731084a026c1e14bd59346129425a8bd5195716f461b4bd584e632844b588850d221adc429885f10b21ef45078cb918f63204343805f197a193441781cf0c1216aa5c0c2bf0faa09cc2cb859d0b1e166c679869108a633ec2de882512da21dc5c086b9170e21644d387e9141e153434385650c9e2f525c0c2bf0b2e166c2ce858f19e61f542298cfb104a21dc2de8273170228e461b8930970332ac343487784e624bc6538a3915ed20961398691095a1ae45c0885310be216442e87a10f7a1ca43f48a0f102a31743438c9b0c9e30645ad842315ca025c04d83bb023e0d2407687c70f8a0a4c14788250b4a083c2e98b3b039621dc38f496d88a61bdc3678273194e24b44b68a39151533ee13985970b3a163c2cd8cf30d221adc429885f10b21e843de87e9141e1a1c328864f0cda32ac62e8b57012e027c04d8ae5023e03b4149828f041e33ec4828889126e25cc0e58cb91902272a67dc2730d221adc42c8a0f0d0e19c4327885d102a1fa442f87290f7a166c2c7859d0dee33044b68c9b19ef2cec491893119eb14e44954ce186ce1fca59dccb91902059c67b8761167533061398597125e23f44288b0d845e2c32655c6710cda1abc2568ca712da1c1c5928959131e100c231836706aa0e2a4b6c6f70e0b26144a789930a730d9c5c1445384e61abc4b6870b0e0a24cc4ce8955134628e4343867119c2262c0d8850908c60d9c29c8453080a33023eac2730b2e16742c7859b19e61a440f18cf519ce1ae435b84ad094a12d42de8cc719f632ac6808963127e33fc41389a10b422bdc3ca87d49a0306a459e8015177d33fe4a8899b10a233f62018cf98c2218fa655ccfb03c609cc6558a3915ee33e267dc92f19e224c267ccca719e2269a655c6f71955331e4ce8cc7134533d613985970b3a163c2cd8cf310be216442e87bd0fd2283c40a86870c9e19b43388cf5125e258c4ce89651102266c4d08987197231ec64086110e721f6c67b88510dee1afa67bc167095a149421183b107ed33d60d48b3d012e109c1a18bbf0ad215344d14cf385560abc4978931126623b4678c5e5198f06a460941359972331a093c127026a1482677c4b311790f0e1e1871099db09342a4878099d7257433686710cde260c4bb8cd112f933a612784130f01339e34882b113dd339610687d099c7100c5d34ce192aa262c2bf89a299bf183435286e499bb02ac66dc1ab04b533662d087d499af0f7c3ea897299ab1f4c2a4871499a721bc45a8a3a99a3184435f4ccf849a0a4a30fc5090c3d33362568b86999708bc664c1670659331e6628a3b02a60bb41934cc584560bac19247898f121cea5a8c1a916a1330e1698c449983030c0344cb58c2e1bba413c5d3074a209a657c2a51889180e30186d29473210c4eb89c5109a1ca43de884114361fbc1398691055631ec35b86b9097212b41df84a5195e320465a8cb9183e107c65d8cbd0dee32fc33682e9064e1b540648cc1004221e42238a38998321043f78a3b106e0cfc2234cbf9112251c51d4cbd910a250c51d4cbb90fe24f451d4cb9846e32de0b1832c996b0f7c4b0896b0faa1bdc4b94caf8d2217142d085c30faa32bc6588cb30dee241416c88ca9967) (ReplayFast.packedGroup 6 0x1b940a586e69a7b01d403885229a770fa43234d39817e29fa69bc68d0b8a1ada5adc8eb0b9e245a534c9d7138a12b45348b5a907708ec2e4883a9a6b2014280445786ce115a699c1671a6312b42904a418daa29042904a37815e28da388c09b0e2134be2528a3a9a5b0b644f54d2b876228ea694c4a11a4f1a3c35c4d25846e05a41964d2389ee13c451d4d218162065a68fc2eb05da28ea68dc5bf1a353476116883b1476346e34686b69a330d442b64d17815a34561a9843e8bf717fc2fd8a3a96c3103c2568b60945b28b435c4d13864e27340694d1182ba279a668ccd1102128ae51586bc811f023c05d4d0f89ea13dc5844d0d85a22d02685c2b5064934263148b9f0d261b4a683c7390e6200ea67fc69319fd341620784429a030bac116832a99ff1a5451d4cfb8aa219a267bc4c9087133ce1a98ae6973f0fd45cf4ceb8cae157a671c13f0a25335e35084c90d911b7636e88ea99a327142124a1982ce2862660c0a504a532ae2078425088627143f84ca1876a28ea64dc15b084a27cc0674c93802e1592633c2dd1161306e2228c1b019d30be20a866897fb1a7433441958bc21b1c0ca86630ac927ee4878bfd0d421a7c4fd83ad09aa1b325fec6c90d8e13144fdc90f13f52f56236843a977f055c1934b55813e12e45aa8ce69753088411186e6972f0fe41eb4b938436077a5c0c10b022204bc5bfc03d0e661cea59dcb15102a033c5bf852095ff100c1ca4af3886e005421c4a8f84f62e6c131826503622bca133c27904cd272e34180c1145102de05c80b7139510061228401175129ee1a88a070ad128e635586f7061619f45e14a078cce10ea4edca310d79259e33284508c331864373495d8eb6204a3eac67509ea1b423c7c09f0972326c673466b84860b4419d462783522efa229c26d013e056c5934231815623120fac239140d053e077814f02150726256840f0cea13d45ad8445019214820e0c4ad13b506de51886b8826b0afc2cb859d0b1e166c0db89111122245c48c891b0a9a09cc485890d121221d448789e311d6070425c84ad094a12d445889150392247c57d8687109a210c3de89d7026a241c1698cfa826b1a2c15a86b70b8a04d20e4c403121e1bdc3088c2f0c7e141c2f185d5075907062a681c1123e2e045ee41c18a9a1fcc1b389130ce22ff45b941bd93ae1ae20dbc2bf0d22166c2c7859d0b2e07d415281b71272257444e897b129625f44bf82730a9a278c47b81bd05a622f40e089790e06100c6178ceb15fe13bc4c18687170e210442184bb0952286c4eb8b770da21adc17785c50fa107062598b870d72260c42c87f3141e0d9c5478686837b23dc2a68273125233dc6798978836f07d4152859b0b1e16742cb82bf08a6228c44b88a5114e15344f1888f0cd60b4c4458ce710a621643f78a1b141e06dc4508b970e06100c6178afb11561504277846316ee1a1c44f82e304d6103c22280b30c4d06de67388590fd2217c3c8885314361fbc25c859b114e165c451858f114a15344f1888f0b3a225c44c886d112a1a443ea88ab0cda2e1c62f81b7037a070443b81c90b7a17442e285650fa60d0c52684230cb2195c04e871503961d120e4c69103da1e3c11881c9039e00e451d487781e2319a3eac6790fe60d7c53d83670786227c135840f088e02cc649466b912619ac13787d488a707d415282bf0d22166c2c7859d0b2e09cc59d845305a621dc57288c1118e22ec45b88c51082210c38184031436275c6178aff0d6e13bc57d88cb0b7a1b442fc863e90ef027c25c8ce710b21fa450784250c3f193c3434453857e165c2ce858f0b3607d459d8273054a1a4422988770c3e259c51c8ce30d0e210c4eb86b70d720efc2528cd6947309cc22982a50d221abc3838afb0d0e210c51c89d7195624c257dc66d0ce22c944ac898f12db100c231836715f5259e15282d913c615344d388c50d7f12e45c3461f84e61a442cd858f0b3a165c4b68b930c3e1a1c42688430f7a275c35b86b9077e12944b3461f8ce21c1435f8b950c3e262235fc54d0c2233443f985e30baa0f8c35f894d185e141c1d64b938352278c5df854d06aa2e5243bc5970b3a163c2cd8453167609cc1528691125e21dc5ea8687108221344218a1b0f7a275c67386b70d72230c2de83bf094a0b6467f8b9288a72cec13982a50d2222144a1896b126626744aa89a308a626542a68cc1120208bc65089ab0c3e262c338868714de2134421815302c61ef44eb8c7b0d6e1ae467ac7210ba2171425287d89983078c0d48cb30ad2027c25c8ce70686326e42c87e908512cee13982a50d2212b41e18b870d72193c33888590fd2283c60c8ae505a62cec4978923126224cc67a8936967712b434886b910ba205464d88590fd2217c39487bd18f62cea0fac2bf0b36163c2ce859703ea257444e897b129625f44bf82730a9a278c660897919ee33ee3818c2a99ef23dc4948cf71942260a67bc6f719a230bc2f185d50a0e0412660c97f12fa15344f188f7055e09cc4a5895d19e624a466089830df230aa4dcc9b90d0d33064bf854d13c623dc15786910cda3302679c273045e32840b3898314de1fcc338836712ed07d662281f499c719b43388d0299b30e0c31f4cc18d0e210c4eb8cab99561ada65ec2af170d30360d485e5177e00441024b818b7a3032412c8590fd2)) (q (ReplayFast.packedGroup 6 0x1ba437385111cb318540344e5786d6114272ac97909b222f2729c99909b2232a728c4cd0bbe3162727c13301a539366b3829e9c9708d46644e498c2215ea218c4310aca153c1d64e4781a602cc5144e4595ba184412e857c9c87192c52e4203882a38e2033c0670405065603381949393019c4e44bd380ce2f4a56bc06715ad05b6033816c94eb019c53a4a8f80ce2a3a615c06718550eb603383ac9737019c5cd4a5980ce29624e3c067138d2a260338a88847f019c11f485b80ce216a56cc06715b1270e03389c293db019c4f64a8780ce2a1a3d9c0670f650bde03382f680d3019c03449b580ce26d2720c41712e938fe2a685e515690fee26685df12e90d3e08d8125091e0402017c02f069e0fec1ca4e3d815a0d6421f4e3b80ce2eb41d64d4f8aa21aac6a74e3988be26ba40fc419103d292e04880f3149602f271bc17f0249097e2bf825f176138d663f89030bca26a21d9c5210766148a719c751017938c63518c7f0d9538be16e8e049c5b0d0c1c74e2b815637c2714c3610885389e2e486bc9c4b02ac02481229c470b647024d739ae6210a710c2390649387e2e484bb0d7938762e586b69c37004c7014e198b7a07ba70bc4f5159138560548e0281ff040c07f4e1381462d723a3c1a71a1915262a487469c23053415f4e0f86420c545204e0d89660ae45c34e0b834e02ac5b44e0984f20962703c0a51c0538160518e0384f2095a700c9cf143137fe34182629bfb0c946fdc2130f712cb63418b2c9bf31a8c16486c69bef136416786cc9beb01ec51d4df38592095a6f8c1a916d137be0d38d2c8efb16843be4b1f815e27a24b4c1690e41259600b843c91b309e46c1482189662e1a1f3c0af1af1019e46c80670b2e2592033c06711b10f8e37c8b1e8427283c343406787c6019c1f3858f12d2153410988210af137b61a9838a9bd708cc51d4de984e2056c5374de782ce37964e886869bc709ac12a4de197c223926efc133019d080e11f85eb0405377646d8ddb8b2e25ea1ebc4dd07ad37663458a989baf0d4c056843a9bab1b1c1e886c889db192c35b43a9875213b25f6c09b17d9374e6ab88428ae313642b84dd1809a080a6e7c6470792190222dc36b08b537362ea860d0c89372e25684289b93175c3664dc790861a1a0b2c165004a034a5e1c6a51785355e4e289d71aad37162ea85669b871ab46e0c0f9053d36fe02081249b7b175c3634dbb8e7e1d4c05e4db98052034a6dbc40f1795360e0518d8295bf19e456f4db58bc617546474db384f609923b9c77302d536c65d482689b5f17ac2ec8c8e9a9f076c2ec860b0b75207e07c881e9a132ad41a8846d140d326e54984c90d892dce1ec8d0895a7027c64d4acf86822b3a2fec67116e5147e3418ad286e31aa435286a7121d084e1f183e70af901e6256868b0d72214c50d87d50fde103c33a84f5088621643f4842310ba20541b88a9904262b2409983df003a148428f80790e361f241b183b10e721f6c2fe83f69a3b08ec68e4c65990631923b2c3dd0ec9281633f8a049a471ffc6a74c0787ba301a687c3dd1a1d17ee1ef85fa973f0f645cf4bb987ba348a05bc01d016d1df61ee8bb88d371a6c3be4bf787ba2fda6d6c66715e528ae15b8a2a88af19e422b4a758de229d2567c01d159d32fe4b98cbe99a722e4669484790e2211a569c46715a52dae1588b6a95bb19e456e4cb984da32e263bc26d18ed21de34d8876987b1bfc61e4b218a9a2c826d5c5e316412fbe6458bee9b5317845424c8b8bbe322a644c5db191131fe04a8c7e905b1a944164bfb8dfe2fea42bc55110ad23d647a83ac921f243c1d64d598d5635625f8c2cb17e1369e192832d05ca05a438d497592ea0eb257fc46f15fd065616a8194993712e464d4da58912145a6d1c351087536864e680ce9b3f1ca40674d9d8f720caa0fac26d03e92ace32f856693930d742b58ab30a9e27226cdc5db0d8d2f4e5cd8bd300d1366615283329b2f1a2c3684d6d8c9235b43234d958156230a5bac6a916e9364e20784b9013e2d5a6c8c41b0cd1052e37386e50296144a515c4b302c228aa5c7c9c513ae2e3a6c7c15d096628ae51585249b1b172c5664a0586ce2f9c50284509b1719cc17586050da533460b084af19a136260b0888a9b0f0ae44594d8596f61bba6c1c2c704ad1fae04f84b90fd610926c0c09f09722f2a6bfc6a305920a7a6bec31d145935ee15a8a6c9af30b4c0cb4d7785ea0cd2668ccd10a4135d627a84af148135ce4eb8ce69ae30b641294d6f8ebe03326b6c5ad0c4135ae0ae8a2c9ad31cfc3b38a3b01e61a641474d67828203120e8c7d303a21c6a6b2c5070d4e1ba26b1c0e5000e03a26b0c4ad0d71357e25c8ba29abb12cc5164d5b8d16297245dc8bb0759356635186ad191d30fe353867b187d0ab6156828e9aaf2d6435a4d558d1a170c35b4cd58a8e33526a9c0c10d0611845144d518cf23542693c4a91a4d2a3e3408a8e94eb1a7469f867914ea2b641818ad69aa3186c18186e69a9f082c292852100f604dc38d4d4d8de219e453a4d4b89c2179c365416d82fa05b26a4c60b0aa22f9a4d8c90f1361351e48d8d458b36233a0b6c16d00d1350e055825296272c4c6a0c9170b2e233a589cd41162624642c788ce962706ac5894d41921616744674ad7974e34fc56b49cb86ce272a69fc6110cf2) (ReplayFast.packedGroup 6 0x1df6134829d0623086c0d940d78efa0c4449b88d1125a22cc2cb892f0a9a035c49a859d0b36248c499846708da278c495892911da0ae403c40d784f233bc06b8a1e98e70a947034ac9814a095a410c2790d02099417188d9182a241a188c77d0622266446f88c104de2bdc1378999014a21fc49e896104f2213442187bd13ae0dd44cb868b056e1adc35c8cc5077e096463984a3856e349c69b8ef70fb205440af872086eb380c16d82c91dbe23ea188c3110efa0dd4474898f04de2a2c465816104de25cc4a38889109a210c42587bd13ae20542518821135a0adc25989e714de1ae435e852509ee08dc115868d19412086465816104de208406b8e0313ff0a9416d8ef71209208613c868104ca0b8c778437586221df441083751dc2239c46e8ec1115911260b08ac886eb33bc05980d71c060b2477088dd115a233c27a8c2502c20ba44ff886911b61f3440a846d0892148c1ba88d49dc309bc57b4cef8d02099c0d88ee090430c443be8841109a210c3f78a1b0f7a275c7798ef5016602fc06b882111ce22b452ec68b056e2972410c26f1c060a946778ed510423b3a677c26f04f21a041528eed058a3b7466282e304c606c4034806b19de11b470b8b87096612c425088af1a6e334a70bc59d12ad33be70b8b871d8e33ba70bc98d1c2e260277ac77d06223bcc4208a1b04f21a0413282e31dea239c6ec88dc9deb09e4340826505c621343de80a51c06096477681a705c13bce42687bd1082286c77a80d71c060a9416d82c91d9a3b540b08ef31def09bc117832c9deb21343de8841143609e4340826505c6236476a81611de209bc779c8dd184a233a778c0a5064e3bbe1528e028623119c1888ed99d6a23a2188c6810182099c0d8846708c21df418888df1a7716744a7431184f2030413282e31db20294188870715ee09bc47388db11aa22b434584af02c20adc35c859910a6217c42e88e514361ef440a86d3065214942fc82271a750c4613c826511b22dbc1884ed984f2030413282e3109a210c3de89d71dc23bbc1888ef104de029476c8b89054a094a778c8e7119e2dac4564ed9864e058476c88bc9ddf210c4eb884d0f7a09e4060826505c6029470182a51dda239c6ad88ac9ddb09bc15282c5064a0c9c1178161115d3b8613c826511b20c440528b6f9712096246cc2c91c0d1df63be893711a22dbc46c846d1757167449148d9925a24ac7178935125201e43c4c2a51c091df671782790f12266449e887f11be265c5b7826f0d16261457b8841109a210c50d87bd13ae3b844bc88d9122a0aac1748c7b17660c945668b770da612d411b877c8f1338bc5d588e9135a09bc75a846d0f113ad62ce8958975738bc5b78eb508da2eac4208e05054a2bdc1378ebf11cd2eae71782790d021fbc50d88d91d9e3ba417182e904ca2eac48989111dd702cc6434ee98d162ddc6ec8bab11ba25dc155826f07853b9e4c682b51dcb069c47c4eb596de38bc13c80a308e22d3c12c8d8305b206ac77288411086286c4eb8ecf1d9a35ec4c38c25122d2dbe34082791d6a028c5b74ee595ee09bc771c1af11c13b860818b4f1b0632c476fcc4912291e264c188d9123e0aac34883c283ab1e8441c828f0526151c172878903a93ade06c8eb69dbb0bb45df4edb89ea34125ffc3db17fd008600e8021171a21f276ccec711913b5e4e7873c9dab22fc61288b09da70ba439e4ed18e3630a4115832a9d973b2c3644ecf931a309448e4ecd91f230944754ecb8d9617a43844ec982ae1482763c68b07853b166d485e1002e304a5b7c0c101c2028c5b74ec38146287a760c4f502c21a2c564c4b3056e28b24ffc4f5182a27fc5644b89827a2e2275fc8dd00f2236a75ec06b00d13ad606c8eb490c30ba439e886118493aee75c8ab700d13ae634081b1060e09a275bc0df1d6b05dc42d4eb38d3e33ea758c009002e0e3a017c467005d39be30d830d0ddd2ec62de8e6f129915fe24e8520805f03041b3851f0afe2ec442b841903621444034802f07590e0e37883828117178404545dd8bba15aa573c35d15cd3abe69c8ad8869b0d9c1a68390976b1a945da4ead8796138a53ec18302e201a21f0c6a70a1e1b92045c54d1b522f9c31f864114fa022c1f04eab8c2e0eb2754c2cd0d8d39464568e51119935863258d609d4f0d4c21d4ea58c7e022c3204383970617846d48369070633e2751c25d0ddd3a8601680ea9d3f271c1318265036202fc0344e9b80663a6a74ec03300d13a6e0bb80ea9d33144c3774e97899a25d2672c5a119c93a5626a8e3a87f71b246ea86c711960fec4824e938b3e28ea748c69d0de61b922c1c6170aa2160a747c1371611292e0968a4a9d1b19bc33889889d171a944054e898de21b22743c4db07593a06740899d0b2a2552742c0f907593a0e18582689d0316642c889509cff0b3c14f4e7d89b613244ba4e7586862a121e4c3c9078a2a12595c4d51ce927ce60c89f3165530c60d88c309cf716742cb89509cf31be43088a609cef136c73ac5ed14ed38e61a8854d1b522ad44c58c89082a132471c4e738b7a304a738c247080e211271ec4dd1c7939be4c48cfd1315399e733897c9cdb1bcc37b89a89cd7166c38289949cd3070c1964e6792ee14e44bf4e658fe62f82731c6a90cd139862ce859b12a9397e3788c6e9cbb2bec4d54e5b938e)))) (q (q (q (ReplayFast.packedGroup 6 0x25a238bc9dd1765028638b874b014134261d8842294bb08bc68549ff8bde3aa23a4c0771e29123e21187d308261d2405040198092049408d8019091e3ab23e7c2db1679038e00b843a81af1f3c07180d711d202a42cd89ab0b3a163c2cb8959134e2684684854d06a236ac2ea8e4108751f3e07187cf1305208611a8a6e8f9f038c4cc89371112035c474826f0d0e2134421884b0f7a27144eb88151d9e263c20789ff135a1f3c465816114422dac15b8f0b064e343c53747cf881e09bc3438843138a21343de89ff135a12b42fe89d712e6251c2ce8e23120a0ad435e86b91a6e173c2e8868f0f9d0dd616d8e1b14f1038e07188df125a09e41ba80a904b2203e0d5885086eb09bc4bc8af7109a1ef41ba8997101e230435fc2b70d7d203e13c81030146203c47d8cb118a9203e6248d831229038e07180d714ba234449882791d9e24ac41089290152203c12c4821904224d403c82a50b2e166c497893319e238146c388ec9043103c71788b3095e20843f284230b2e0d0c2cd892f15422a12410c4f50fde286c22280b310413b4e09984449d9f09e4707c0a5070d303e24b841a94bb029406b8a5d04f20e1c46e84f5181e3b3c473868b1c1e095c1528f05115a0b1c16c88cf119a309443289d7176629b424e88e106ba10fa707c68b11ba13d446d8ebf095a383a767c279070e237427a8df31c5e233c12c88ad0d2e0ba40b08a41093a12bc46d8ecd802e10fa607c8dd04f2303c47386871082210c4258a1b13ae20546128edf119e3c0c6ad8efe981f237413c8df31c5e233c4308c0e94bb09bc57b8ed304de035c420884d1086286c3de89d704f20e1c7668ecf1dca29746074ee59082286c767884313ae3b947638bb3093a3ba421f8f13802e0962774cee905d22442772c2a505562d3c77289109d9b09e41378e2f04ae303c15282db02c23bdc7664f0b84de08dc0b48a6e9da709bc06b8af704f20e1c6f9884d1086212c3de89d7102a3b4c08181611e2613d478589e71e063bdc12b8f21858a240a789c103131a0adc7894ed39086275c42687bd04f20e1c6f9826f1e423b4c7818edd198a095c6c182c5119222bc5c38ef71a6e1284258816919a53b4e27a82791be63b4a790c2791b0622fa071c0e31dab163c46f4a2984f20e1a071cee1145202a476a8a2904f2035c071838704ae0a942c788cf11ba239c61288650b1a275c46a8acd0b7a161468488e081c73b54514856f01ae038c717858f119e2374456869705d213d40b08a410b1a127446a843f06a23c7e2c288e09e3b08bc4754ed5945202a476a4f1b86a20e2a76ac0d704f20e1c76a858f11ba239c27a868b04ae360c1528f0511593c5e3de8ef69e2726346ad88be945302945144d7585920952514c27901ae28a46ba80d7070e3b94777c58f11b53b96772868704de233c46e88e7055601e2772c8411096286c40a8ecf1dbe3c4c7744d75870e35d446d895b10f624e44bb898104de3c0c78b4d75870e35d446e88e71dde01e26bac38704de1a1c6ba84f51da7360c7854d75931a3b1c15282b51dca094a514c2791be615bc06b8e2f070e28a476988da9453163c46788ad11ba1a5c17481611ae90e1e34180c101ce0394041885a81c703043418a29082a0dac22a8439087612241c38515027e038a78cc2b31ded3c5e34584f515162e1c420884d109612c42508a1b0f7a20546c58d971dba180451d8169065a3c5603d8522957b2af42124f1385d2244a788c3e90a49316e2798c5a9e1f35645434f0d845e29ba76fc4f51dbd3c2e42588151082286c5108edf11913c2646c89109e0f321c52dca5b0d0d314e3698d8b0c022fda133c69718a5035e06b8267134e163c4744d0f8456343a4ffc2791c5e232c0b084af084a025c4ff825684cf035c13389311dc3163c468480f8b2e06ac497460583562642133c26711be035c2c7899286eb02941ba426781ae18141338ee111b5099e3028279083a203c47382671d7e0aac15b88cf1dff360c456480f8c0a38bc4568161095e099c46e84f5081e1484668880f012e286c7018c250592233a302c0d70c0a3bfa782c1611ab93c0e13c82a5147a0a944c082b71c0a22f2133c0d704cd3bfe7698ee188da2e5276ac2c91c053b4e2c7897c981f2b943ca8ed48c0b035c6078ed309ea1104063826f1dc2210442587ef102a3b6c0108c870c0a3bfc7638f018b1e269277fc2a50632148425684af1dcf381446446059082286c6ec860513493b4e60780d704de3b4c763898d04cf1a0c1334ed3854a3b4c3418e05131a0adc45f4ed3854a09e406b8267131a0adc45f80a31dce094a607c0d71c5e09bc3438841109a286c3de8c0f0882381c15282db05923b3476a81611ded303e60786830b1e2622607c26f0d0e21343de8e2f11b2099c45f8ed31225099e13c80c1181e099a77ecdd5132a175c77dc4cd07593b7e03c84ad1dbd3be611f82049d531a8c7544ef5853a0c441314ef3864a0c9c11b87729dbf2ddc613c3190a410d0619f8341127613d42214ad18d961b242f0870880e301c43b9460587b60cfc20784f5108627144208a1b15a22a6436b86930d2a181476f83db1096205442687bd06560ecc613822b06c21f42778c79515ed3bb632e8eca9dbf055c0b48cff0e7e0ee43a9808e984f0cac1d98523046e309a677c751185132861a781430235) (ReplayFast.packedGroup 6 0xacc11a88c688f3316c79184af095622d462688c687db059c13886871096205462d884114363c8c42189c5109a1ef462e852508f20fb462645a796fe059c1388687109a1ef41958f150732169c159822f1159169e3118b7f02ce09c47a980d70732063c3578479093a12bc4578ecb0d460afa23cc16704e21a1c425881518b6210450d8f231086271442687290f7a31742d38ec90a4a3c9404f8a4d050a03541bd860287332dfc1cc870902ce09c478a86871ea62104426884b14361ef440a832b18b611e424e84ab18662a5c36686a10d3e18a411a82a7123518a67918bef0b36234c626447982ce09c4343884d0f7a0cac4258815108627144208a1b1e2a040c3578c5d0a42149427784f50b4e08bc11a82a70452262c23c891b180e1654351881f0b3e282436345a784e21a1c425881502ce148427a85251d92210c4e28c5d109a1ef47928c5b0656210450d8f231e2a1f5c369862916e60834768873b0ea21e944188029180e0af42d38f5490631a1c4208a1b1e46210c4e28c5d0c060e742c788308faf31743298d0918bd1e8e76588ef0e373b2c36588fd0b7a33542af46d78d5e1a2462f8ecb11dd11e679281670656148427a85251d92316c7918687109a210c39489c517da317430183b10846194c369820d1e9a1c6a1f5c7510fad0e663118b7f02ce035c1cc82711e2a1a1c420884d1086212c50d87bd0e52271440d88150656316c1f588d508f2127425586d709de13e427a88dd18d2390456588cd1cae034c76588e1016619942c287a311c531a6469887111ae188c08186af1dda1f4662f8c690f2511e6195822718b6234c43888d70c463b242928f2507d2180c1d883b50846194c32b86d30abe17e447085e10c850fae5bf8167073209c4343884b102a316c42687bd06561ca44208a1b1e2a234c43888d70c46040c06b836f08f20fac24e84ab0dae13bc27c84f511ba1f447208eed854e08a44678f5b14751f46138832b11a621c446b86af119a317c7658eed0da6199410684550f2602cc56580d28daf12ac24e86871082286c46986d70daa083434486930fa22b4478f43eb8656234c43888d702061abc290852509de13d41f588dd1eae0a9c11488cf180e3d6e351881f0b3e352c62c4f579d922dcc62f86d287332dfc13683991e5a204a62fc6970d261a5415e87ab0fb10e665bf826d193e0e6240ec3b1076a2072629c09719b5180e1fb87dd0fb61fe439c86930c050e665bf81670ffe09b47a981030d5e035c548832b045e08ac11b8399093a12ac2ce8c5f09de13e427a873f0e421ea47ad82bd1cae3bc40b3826d1ea6188c36981670ffe13e402f882f0b520e8c7ab45a98d0e213439488410f42210c36981670ffe13e439f87670e361d4439d84f518b62fdc62985a719d203cc2d4824d017a1c440674e5795a230ec33186650cba1a8472b8dab13c623d272bc47911e225346788e5698bf1ffc31186af0a460fdc3ee87db0f4a1ce415e8ef118bd3d6e24e86890d263b2c4778c0a8733059c136832b046e08ac1178a9118b61ffc7a9862302061abc76485250e7e1ce43d487db057a1a5c2ce83f707320e742c788311eb33bc43694f57927e16143034f558d0e2134421872919d21f5a7a9c75d0ec10fd6176816704e22bdc42687bd1a02212c40a8843138a1ca4290852517da166427a83f518523d363a880bd0e56034a626c32b0476313240fc4cd103d2dfe5bf8f4781ae3d16137888c96ff035c5bf888c9b130a9416e8d891e292dfe06b88a10d0e212c40a8843138a21343b887bd1e8a229c7a38f5305c60ba417682eb11221a8c1648d7f01da3d34084c09710da226421480ab111605840848f190a4a0ef40378b7e9ea73d1c06b88a11e8a3d4c2578f4a9ea71a1c42189c51096205442687bd1082286c4538f251e9e3d227a8c5a10fa13d3e04b84250ca61b54214834310da22546d488a518a60a1429281611e9702ac4454f4781ae3d2c7a34f4d893a12bc365888b0bae179c7424f4b85d22244164825b03563d227a3c0d71e8e3d262cb88a29e8f035c343884d0f7a336c15282db064a08bc4474f4581ae3d0e2cd888c9e8317b43654f3f8852149406a8075050a0dec1fb802b0e5e1f8a54bc6a3152d3cde3698f370da937ae69b8dea9977129465d42458cc6091279ec8c1184612e438b42458f6609143a14f3b98ca000405e84f514a60ecc1a44f398d9237545d684e480070cfc0018edb01791e4e3c9823c989b34041958d7d09f23132567cec9159e109279bc4f90bf53bee2708efa8eff33fc51d85fb0a8e1dfa79ac4e11e6717cc3654f3196e61b4a613c69509e6309c36a4d71814635c2797c1ab16053cb65078af69e57179c7814cf7882e33da675c859103b20743f48ceb08453ca615a8ec69e4f15345f34ec989f23b225b9c32b0a4a08345b94f2582d20cac03d85249e470f7c1ee86d69e2b274457b4f0582c20acc1934f038bae0eb277fc0e304b13ba60b082b7064d20c65cf86070fa220c41f787209dcb058425987169d5b240c15588ea9afb17ec67f86d298ab0b7c5fc4321814a31520dec68b037a0c546be41bd8d162ddc5208865064206f25b9c07b00be2dcc3cb823c9c8305a4119832a9c37069c5b44e0580ea14926c3c4c91d0d343e11b815f065525a62a68a828e9708bc15983248e2f0adc38b415782ae)) (q (ReplayFast.packedGroup 6 0xbac17682e90392239c46688d311ae233c34584ad0d0e1afc5ed82c5039a0fd4420884d1086212c59e8a1b0e52271440a88e11dbe2fb462d852507e617342e1807507d61f4a0e4c1c9095e1afc0b38f5303ad07260b38f53039209121f9c7210fc612b43458c5b0a4a0fcc51d83f70b860d1467586b487e7173440e8b78839312b4345816705d60bb417186871d8e2f6c420884d1086212c18b87ef14361ca43c389c5102a31840e48bed18ba316c29283b507e612fc0128165038a02cc0d6858f04d21a043418988897f0bac1768c290e421d443f180bd1b720fda1f9c5bf173d091617488c9123a166c2cb89a91206267c71a81a9048a278a1f7c8a9111a3b1c35f83ee87db035c001870707e60fb421088e715ee08bc70044218d160ad40e043ed82ce3d4c24f8421095e1c5c1f6449f91ce234c46b868b095a1a1c5208841109a212c2798a1b0f7a20541e94421993e10845488a19044e08dc11584ff1de2059c7a98f23093e1b4c2fc851b055612fc48d451b82ce3d4c791849f0daa13e439f87a9128a0fb415e8af70956212c40a85a889ff3bc413f8a19045608dc1138a9102ce3d4c791849f0da61b542fc84f90e7e1ea415e84ff097e250a27fc4ad0daa1b4c50c822b046e059c7a9868717b6212c2d0881517ee0ed429244bf895a1a1c5ed884b0b7a20547888644893f1a2c4a283ed0956317a210c1671ea6166c47388d311ae1a2c256868717b62904420884d109617242798a1b0f7a205462643f3915222347728ec707df222c15282b5111e02ac59e8f4887a73b24798439d979a0f4c5e0821f13bd0e662708f4087033684195400380062dfc1388af7109a1ef41c082dd0592230461a89148703000c5bf827115ee21343de838102b6056447d8f1911bd05661388af7109a1ef461a89150d461ca404f8843138a210450d887f12c23b2c24e8bed084a2d645d1841111be056c067815907320bb47198c2887330cac36a822b18da203427f43818006328c407825a86ff12fc5ac437b91f6024e6518c568007000c5bf8271054a0b74164837b095e059c357837f01260ba4537822f119d024e257809f02ce024a1bfc1671ea6075c78a437b82ce22c413882e91e29024e7828093004f1eec40a816700fa009a1b2c16717ea08dc3ad8d9c83df3c8c3e841cd815622b2049c7b90f761d6c40a8e0501a901f627c8ec9148220444e28b58806b16e45c940278a4a316c3da87b70f72286c4e2875b0ec23c8c06a842916b20a1419e837a80072dfc138839916fe059c06b8f530006009c25584af093a0bac17682e905c6059c343884d10961e4440a87ff006a0c5c119822f1a0e233c351829d0d96071c2de81f2806b1a1c42687910e5212bc24e81e305c6059c5378093006a025c06a806d00fa02ac55c403585d20b8c0b38b1300d6212c40a884d0f221ca40f186a300fa0a74365803500de01b45de852301a62e4c0ef84f5016601940c98125117e1a0c134409382ce1a1c42588150ffe21343c884ab095e0bb417587390e62127417482e300762c4c03ec6a3053a1b2c0e38e18804f000c5bf839903c6059c7a982ed05d20b8c343884d1086212c3948791138a205462e8bed0ffe316c290852509ea0fa401383ef046601d403780d501a602f43a787f90e22167c0e681ef0b7a2c4c35186c7053a1c245bd81df007f0854321402782ce1a1c42588150a4213d429287ff108627145f6884d0e520bac1768c290ea202f40698027045e0dfc395402782ce1a1c42588150ffe0bb4175873b1086271462e884d0e522fb429084f518521d4405e8b310e22027c06987390e621c843f185250f220ba41718027076e0ed40f781c716261a8c14e402798ba2fdc01d81cd03de17041bf83f680070e64174839d093a169c3848623093e12ac2578b7f02ce3d4c17582ed0d5e035c343884d1086212c394881b0f0620543ff86030c52000c03d874900e613bc27a80d501a6026c21080bd0ea61f2c0138e57007e3b2c35188ce807f23bc47586a30e35009e1c0858d06c9000e3578b7f02ce0e6417482ed05d63d4c1ce84af093a169c38486230d0e212c40a87ff0c0618a4421881b138a2134394884114361fbc50784ab14de0af436b87a70f561f143a880031906033c06a8c0b004e34f427a80bd0126104c3c084270a8e0d22001c4af0d5e0af43d487350f4e1d443e487ab093a1ffc25586d70b4e1c2424f8f5301ae026c210803f0006148c03e84ef09ea009c72b8b130d461e8a001c51b00ea0fcc36880d3000602f46058edb0c020d8a314c73f0f261ea415e8a6e8c070e64174839d093a169c38486231626165c71845a78d921a8c36e44798386034a1cecb7f02ce3d4c1cc86af03af0bb40b38687109a210c4258729138a20545f687ff0a42149427a81d7013e033c06a80bd00ea33ba0ebc1670d0e212c40a852109ea149442189c517da213439482ed05d2075c03a807b01a629bc05e82bd0f4a1d3a0ebc1670d0e212c40a852109ea14943ff8843138a2fb462e884d0e52212417582ed05d230a439f805f0e761d443d4878b017a0af459880d314de1c442d3879308f206d41ce83b103ae108c32c86570e81169e2cd83f488f31c843f1879300520fda1bdc37b1e6e180a1ccc39916fe059c35782711e2a1a1c7a98841109a212c50d87bd102a0cac2d3847907da) (ReplayFast.packedGroup 6 0x123e26a86c486373d1413583f51e8a123c135800304de0c6c46a80a504b200c400b859115fe239224fc46f13da039407580bf1d3906960d281ec891f09ac1fa826f090b165447044218cbe16ea1fac0a5143d0fb676188ac863709bc47042bd856a3632142c2b713dd07260d589f8836f129435c41a3978e2bf2084cb9307561aac5dd407d80fa0ba40d1810904d6004c6f9826f11cd068e03e82e90346224445482c91bc501f67a28e071e8a1a2c03e831506360bb417582e905c6000c0e4826f036e1a0c34081e706da12e435c88590fd22374471840f0b16108c4728343172a100c237838a83df23842c288e2836f09ac0d581b703cf22b416388ce836f12e435c88530fde099406080b3033e06dc47080371559075e2e588c6839309ac4f88f44836f008446e88e1171a16142ca8bfe834709ac4f84165890a104c07a415985923c8203ecb4305d201f4084c26f119d01f6162826f119901d644882c5111d009e0d388cc8007009c46f86cf0626009c06b88a104da01d400182a500fa23ec1178dfc8127058c39d407d85b60b6479e8996800701d418986cf01ae009c450826d083a1a1c42687bd00fa29743a5899702ca000a03ec3130d9e035c01388a1083a23ec03e8997000605640b2407d86261b3c06b8027114209b435f809280eb0c4c36780d7004e228413682e9122a01d415282c9058a0b1c4cb88fb1182308c345810880eb01d40cf86cf0626009c174891505da0bac06b88a104da1a1c42688430f7a1ca44e289d7034623ec03e81a503421a8c4c8825b15a2025c24e8c7717da20f20d1c3130d9e035c01388a104da01d40b286bf02b2265a0b2c19f1951042611784b9036d01d601386cf06261074001899705d2245406b88a104da1afc343884d10861ef44eb807500fa328c6f8407d932e0bb4175826d154a23ec5c38cb91a6e12d465d407590a2009e084807d02ce09c40e480270f7e01d2013c075004e042403e81a304e2059c7a9809702ce1a1c78a8841109a210c50d87bd138a3c8c0eb8c8302c9075e0b38a9103ce0caa0b2c1671096205462d884d0f7a0cac3948841143603545658165095e12ac62f8c4d0daa13e40f74165908627145ac8164834701f40b3810904de068c0e4c2a51e29068e03a810900fa09bc0cf825b193e025c0b38a1903760a1203ec6cf0626035c44683130d9e035c01388a9021201d40cf826f1b12096c7a586871096205442189c5109a1ef44208a1b012e226444a886d02c212bc687859b00fa10944538ed108263d3c38a81a3114506f646a858711c104260138075033e1b3c18980d705d206f413581091122247443a88cf0392025c04f8c6704b5042618986cf01ae01d401381bd04d60bb417582e3033e04240eb88e7059235fc12d80970d46059c7a982e30d9e0c4c46b8687109a210c4258729138a205415e849d095e1b2436588ad0e12179c5de836581f2316215ec16707ea3cfa0ebc6cf00ea009c17182eb05da0c4c06b81bd021209ac0b38f53033e075c164825b012e07260b386870392212c40a87fe83af059c7a9819f12de072404b809f13d223220e4c1670d0e2134394884b102a210c4e282ed05d60ba45938b3117ea0354614873b03761f143a887a514de3cec0d281a3057a12bc567410984d6067c18980d711520b246bf86a30d0e096c076888d109a210c42587bd0ee2271440a8109093a2b4476588a3034a223a0dec2e9033e06f44678d7511cd06f617482e3033e09bc0de8891123a059c343884d04aa29e43de82a51dee23aa0dec26f033e35d445481bd016609943408f00837b1a1c426872902ce067c59880d3012e06ec12982a514dd009e3578075037a09ac0e481671ea6075c210849f04d61a2c0e082a502ce12b40cf825b012e009c142c75d01a9075e0e481bd00ea067c0eb82a5056e09ac14281cd04b50a1612d80970d0e0bb417584ad0d16210442688431096286c39489c5102a3b7c5fa8b3117da318400e41d784d633320e4c1bd04d612b435780750d9e0c4c06b8895113207244478b8717ba2bdc35f82a51082210c425888b1436271440a8c2701562cf4451855d0b8617342478428837b01d40cf81bd050a075a013c3650376009c50c42858d160fb20ebc1bd095a01d40cf83130d9e035c5c386bf054a075a0dec271095a01d418986cf01ae06f427c889910da12b4345819f048a09645d9809710a6217c42c8a1b0ee21fa421483430ab6228c2b4856d015615342de888b114a28ac0b081110b1a162c6c5828500de2d121f6c3ed13f207021f6c167095a1a2c17582ed07da096412a87ff1a66149404b82a509ea29a45e587b70eb2104c6648b3100f6007203ac6cf0626107403a43f3858a28921f7c871108e09346b4401d803a36ea1f6c4ad1022275c50b8bb2822b045410243eb8bca278c32181ff03b22c1a122c2b7111602ac6084075848a01d21e9c2711e8909161388f4683af350c44541c99e5222a20b2ca4109e60f74420884d1086212c50d87bd138a205462e83d280eb035c00183ed07de01d40b28f2911cd05960b3822f02ca12b415a8a311765059611781671ea60b8c57b884d1086212c53787290f0e271440a82a50b3a07240128165038a02cc0d6858f04d21a044d241c992de0bac1768c290f8a1d442cb896f02ce267c66d80971e762cc203ac1671ea6))) (q (q (ReplayFast.packedGroup 6 0x28c163868104a6067c0d388fd00362134343401b8f0e1ef415a822f14ba3bdc66282e305da006c2e0826297ff0b8c3a5424591522234345889910da19b40018519097e1a4c445824516920b1c44882e90ab7156c3434b9f85d20aac2ad43ed862e163c4f483ed157b163c78f4a118b1a16144a849ed8b1a255a4f4c8e70d2719b4349477f854a091477345ff85d2156a2fdc1a7173d0c5e2c7888c825b04b4048801c859b056c0fa8c510659043e18b810f0cda17ec1388687109a1ef4001859b17fe1abc063841d115a233c16e84d905d20afc166814d012e0cac12d8235004d0c5e087866d0bf609c4343884d0f7a166c61a88ce859b19b42fd82710d0e210c4e2884d0e5230b46418316821f17ec138866d0d0e21343de82cd021e2ffc16480030b3621c446988ad09b20c5c04b825b0c0608d41958365829a310218bc5fb04e219b4343884d0f7a27a44208a1b1e46210c4e28729000614645ff86af06fe17fa166c10f17fe19b400182e306c9043e6088bff059219b42fd82710d0e210c4e2884d0e521ef44208a1b0006166c0ad809f106e34043b08c830166043c4f4832b046a0c5c35188cd0d020b3446e8abd0efd0c5e04f80b913da2e8a087cbff05c635fc07686a305920a7417685fb04e219b4343884d0e5220dc059815b0ec21ef46808c111086000c2cd88d71d721a0418b8441021e0cb415988cd178e3a543bfcc7511e90c5e46b81c7138a027c64182c90d46107446e8c0f081e2e8c7598a110772127425381df0a9a1b2c2f988e10b7a31643bf80fb1d79043e176866d0bf609c43438843138a027c641884d0e52056c3b087bd1a021dc44208a1b00061464507823b062e043a608c59b1817162c4714abd893a14ac2978abc980f10a41de811097ff188c5fbc66d00e12fd624e8b068bf719b42fd4b6f804e094a4f6c4a7096e2dba3bdc4110ef5220e791888313da24625e6cf2310de27b44584a319e4623ac43989ed8d2e04ac36a45fb897e37ec2fd8f430c4627b403884bf146231cc19245fb8c4601c47a185fb17ca27b425f8dfd0c462f340384be582060dd455c4bcd847208d45e0c8cd04f2009c53c412b864e0c9403b812a87df235c1f74bbb84522eea0cac6ff03290fbe46983ee97770ad46f54b6f9e4635f21bfc68b06fd051e0a38b6e94cf19f453349ff8ce237a20acc27902b11b764ff86dc8ebf1bf43af474f8dfa1d3a5c4c14717112ed633e8e5a973f09e466046758cea3b6a5bfc6811d3d2de61e88e5085bf0b7c79a4b7388da33ca4e5c45f13952da634e8e8896870adc7214b2b8cfa39ba591c6f719f92c3e33e8e62960f0b647124acf8de62caa1f0c67b07c12b2e33e8e82952b19f454a4aad8cf22ed22c1c6790b052a962aa8e34952f09f47094a4d8bd236ba520c5e11b6928c611c8a2b9c5e22b250bc279004e35d21bac27906e90d96351859b0b2222b447084d91cfe0b3c1cc8c3b06c927e62cd887093db0ba46a285fb80e223647a14487818601a2087c73f101227b464286d1090e17ec25b810f0851121e20884a7090d27be0af832c821f0ef408749ed8ca627b22ffc6d518da17fa4f6c3b919fd20de0ad809f019d05660ac869489fb1a2c4208a1b0da6210c4eb884d0f7a12fc001851909fa0c94106883689fb2ecc25284b50d1612fc3438841109a286c3de8b770da60c9419384fd041a37ac03b879293d3058c11d832a903f02cc5c6480f94de058c68f4695804e3302349c4bf0d7d0dfe349869506fd17fe36986d50bfe1d921bfc65306fd01c603888e70b3626a2314c8c9058e2f1c62785a909ae2c8a038c81f097e1a2c03888e51286268c31486bf0d0e231c420884d1086286c3de89d7101e32e45c38cc5159a12d425289e91ea21b4a4f4c94312d622141748d1f123617144efce0b120118a631487a9856e203c4634629897e229c4728be10f5215343148acd0b7a300a2adc841109a286c3de855b0da918a64b58885097e000c28c86bf0c511ea6174891b04f2360c35f88c680e31a2c25f80710b3621c446986bf0d0e22b4420884d1086286c3de89c513ae0af464e88cd05b223d40d4860104b6233c04b82e905561b5463587a891eb16444704071897e166c44686bf0d0e22b442189d7057a388c466401b803601c2424c27907e9211e70582e91235203e15a82ab101e2402418ccb91a5e2eca40fc58b103b163c472480f9c16246a406c77d1ace2aa23ebcab7018a1df23e8c683161d09161528e0704891ea619386d302a6058c2fd47a78bd23aa22a9c5af0aa5024e0a980928f4b136470842cd8d460b3475487810bbe1b242628c588dbb0a9435186d70db91e8e34f86a107591e2e2f383ac8e370a9455c87810f061b2438d86c68f071a7c35088ba8f0313542f986cc8ebf1a8c16486c70d9237543aec5d70ea313141d6474f85b617a455f86cd0e83135444d473589b20b7c366471b8bbe1c5e26288ba8dbb1b1c3648dd50bb6131445d82b311e91b5e26c8a968cbf22fc71588f88b4f169c47f451b82b6027c28d8284825704ac3b9465782a62f92314c85310be286c3de855b16ed180e0138601919a07345b445c991fa365470d45c1835a07122d4cd591b82323a2d3c2311c35161e01382548ab73314193812b1de5146e3af80ce89ff276414244f3875a135c09244bf84e20c6a255c9d70509) (ReplayFast.packedGroup 6 0xa941388687109a1ca467881a904b6025c63b831b07db02ac458431b8cda09c4343884d0e5230b442189c51082286c001851905d21a5c15586d5134a31b46c58764854319b400182710d0e21343de831b0aaa210c4e28729021e0a8415482b3013e20dc48d8c7f01661b7466a849d0a5e14ac5d184251316103453942a18cda000c1388687109a1ef418d82a5021e231c26c8c3b05420a9448d82a719590a863518e0b19aa322407c8dc305420c1c0ef431b854a09c42f086fd0dba1b344fd84d9186a1c6a0b5c16b11ce0aac467416b91ce22b415a80a31be2233200dc3f502d639841f6807d00361bf42f089c3180505ae1fa816b0036156c087807d07da220c3a7891b05d219b418d810f0ee637ec3a54773920206a413c8a788e9f156c46c801a87eb043c472801b0cda0c6c03e83ed0bc21bf41fa88cf05d21a5c3438841109a286c3de86d3064a17e4113864087eb1bf4122c5e11bf105ae00d855b021e05ac71788c682d705ac03e801b0cda0c6c1f685190bc21bf412286871082213450d87bd198a0fd44578ea9179a0ba445843f58dfa146433684d91bee315447582e9146109160b5801b0ab619b418d824515ca21343de8c4911b222c2122c01b07da1bf403e85e109b20b74366416b8036043c1f683750cda0c6c343801b021e01f41f6824511ca21343de83250452089c4208a1b00fa0fb428c866d0bc21bf40b58bcd09b22bfc34486d30bf21902122c2e305d2155412288c71236136435182cf1876370c50486ca848b233c0b5c6fd0dae22b200dc55b02d6006c473416b8cda0c6c35f874f02d619b4038831b00fa0fb428c88ad119a2e1c1fa849d05c60ba446782cb1792370c50b8c5882d719b418d86bf0ab60fb400d851911ae05ac1748245119d1d3e00d855a87eb1a2c336831b021e1a1c35f83f482d71a2c336831b0d0e1afc5c38841109a210c25284b514361ef44eb8325064e34dc119822918c605ac3b987750e8321e43fc455b821e01f41f688a70ab60a9427e85e10dfa1b343a086c689fb22a427e82b71e95156e08788a70cda0c6c1f6855b14562234343884d0f7a0c94117874f111d2a3635084c515fd28ae2ad810f1a01156e2ad888c942f0d6c60847778bc61cd62ea83ac8ab722a4336831b00fa1a1c42189d7159a16f42c78c3711490fd63368841109a286c3de877680fb01f446d807d1bb50dd647286fd119a1cd445641598ab61b3203ec66d0636056424f83f500fa23843368687109a0dd471788c286eb1ef43a5837511f90fd624f81590cda0c6c03e83ed0d0e0fd42cb8a2b0b2e21343de86fd0cda0c6c50b8325064e089c0a6859511aa2a3420184c51089285e1598a1717c927a63638dd50d92175c38b43f580fa19b418d8159093e1a1c42687bd0cda0c6c08782791c5e231c1fa874b11c90fd6600890082b30fd40ac849e87eb27a424f866d06361a1c42189d70036239c13c8d7b004e0fd23bbc6d3064a0c9c106807718c608f43bb816a848b09e412249e9893e006c4f4449f9a12228a03ec2e900fa127c784889c893f01f417482e307da34bc336831b11b233f424f860f835e245a24fc66d0d0e210c4e2884d0f7a236471788b117ca043c48d86fd04f233bc367840308de34f424e84d5098a2e8c48780970bae127c032860f0a2e191429f8227169534f608788d912361bf471788b117f22a34475814d1e32233a697c10f00fa340617483ed11221d7c45343ed8cda1b3c18980d70006227203ec07d114625ec0acc8e1003709e41f6801a80fb01f46848ddd05d234040ac4d098b2e2232683c59511a9056613c83ed0036233c13c81590d2a1afc5624d018cda161413c801b0d0e210c4eb8d7b11cd33fe2ca889699fb2244677891299e7244c16388be99df09e4596407d8cda09bc03e88da99d702bc1a989b699cb02c47534cd58d460b243654cd1844e1922660c09f19a132ee0d38b1e94f702c470d400786a20e44004800714f51f5e33287d6995308d4472457f89de15fa64ec8ad05b22332562c2c7058a22ba156c09718ad03be34b80ef09f22b141564309861208fa64cc96504b52fe616d8bf898e72b345d983bf08fa3392635c4a118d112f65668bb31a6e0efc25e471f81361c7a634c5d10b8a1f62633c17f10b5202e355880a98bf02c46f84c5b81563132628c4a508222f2a626c2c719b5309e2f1856496371ab43344a4d895a28b22d4cdc30b52293458d4c1187fa17ac64c4b0d84da0ad42e78b0c973f153c6e240a7814e29ea5a4c0a71a292bfe37e8c6e910700c41aa8afe8eff135c1d647358bd21cd2349c0a71d4117fe1658bc91b860eb22e0c2db18ad156e2f3889a89fb0aac15a88911be2223a1fac0a50cda12fc3438253054a1a2c336884114363184087887111a6079c17484fc848b09fc0f38b491159006e122801b07ea0fce2cb899e8037091433680710006146425f868b0d26156c3bf83f30d0e21044268883173e286c3408cf1014631842ff8259033e006a1f9c3f31b0622e44628ae5115e1a0442688430036275c0cf8e731599156e33682450d261a2c0018519097e17042cb89631102245c17482ab0ab52e7e3458841143631844378b9f116117fe4208a1b18c23ab447588730bfd220e42687bd1082286c48c82e9055631ec44145c18d2619b40018519097e165c4b188c31336)) (q (ReplayFast.packedGroup 6 0x12d410685a1026a307c04d83ef119d043e038866d04e21a1c4208a1b01f6032c02482e910ea242448e8b87094a12d408782ed0cda09c4343884313ae34dc5dd880e821f03ec03882e9123a01241388b87093a1afc33686871082286c065841d018e23ac087819d029a04d4467410f80e20ba413880fb123a1afc45882d900922e1c25a890910ea0bac176866d0d0e210450d80cb1086275c42687bd012e2cf448b8d551062233a038c0490cda09c4343884d0f7a01c4193815302b60c9403b8841143603ec42189c500061464087888711ce331411781a51206025c6f883f2821f012433682710d0e21343de8071064e054c0ad832500ee210450d80fb0196210c4eb89c50e521a2c5c38acd0da6127425284b5041a168460f8cd3012e0b1c1b2825a80e319b413886871082286c07d807101973184345896e80e301c4065816305d60bb413f82ad009219b413886871086275c4e2884d0e52043c5c38d371af6129425a8cd312e2307c1638c52821f09fc15680fb1192239c16385970dba267a065c2eb05da03ec024866d04e21a1c42189d7109a1ca43de832d0ec23bdc11988e711ae234c5c38cf5159901c6171827f055a03ec33682710d0e210450d800300e205340dd868b18c219b400180fb04fe0ab41718071029a06ec0248271170e12d424e86871086275c566868b158a2134420810f039a025c04d80cb083e066c0cc88731be2165c4404199863e0bac32b80930fea06620cdc8ad119a370c5e48125009a31620ccc78704e219b42cb85d30746168c38a8839033606640e241cd8cda000c07d827f055a0b8c038814d037601241388b87096a1294343884313ae2b34345884d0f7a0dd417582ed138a1ca44208a1b0a3230b460f873f1aaa168440486d1190a294c18d88cd039a37c4470431b85d61ca41388c2d0cae1f142ce8348837718a448140718cda09c4343884d0f7a012413f82ad05c60dd407d80711082286c196822706361a2c63081ba86eb32e430141bb809219b4138868704fe0ab442687bd065a06ec394876105d60bb40878793012e2b142cb837519b623f21bacdf10b9106ee02482710cda1a1c42687bd065a089c171827f055a03ec038884114360c6c0ce868b18c106760248271170e12d433686871086275c566884d0f7a0cb439480d500e62714641876105d60bb40018519021e0dfc3c98c29164e06ec0da87c518a2307c6aa85a30b4a31941a486d903390c6e56288c912062f240d385a8855b03ec13886bf11ce19b41388687109a1dc442189c50092056c04f87bd064e0bb4394876101f61afc4b782eb065a0354039873f0ece0c6c41b8ef705590c6e25b83b902ca042a156c7390e621cfc3b38b81007a129c083809101e90a8612681cb158d06967918c830cda0dfc3b286d481f7012433682710d0e21343de8003021e107407d81a50d5e09c406382a1055a22b446784d905d22bbc15f42ad8d5e0ab41748c49064e1e9445742ad8d5e22c447584d91c223bda150c27102b630d41968f1d119d06963578271018e0b6c15682e9186a0c9c0a682bf09b213544638783157d03ee024866d04e21a1c42687910f7a000c08780fb05421d7c16486a312022394463822f09b20c9466a82e30b7a2ef46e1829d1412071c0d242a181f60b2435180490cda09c4343884d0ee21ef4001810f02b6027c19382e31afe03b4085849d0d921bf44808ef711c903ee16486a3009219b41388687109a1dc43de8003021e078c55f888512d6382c47288c7197233140ad809f064e0b8c1768d7f0e7603b4399810702160f0401e40498cda000c087804901f60a8415482a515560ab648d86fd157e1e0434f86a1121d0a8607d82a10cda000c087875f1bc103ee02482b705421d2a024c66d0006043c02480fb118e22c415588c90dfa1c6a07dc049054a19b4001810f01f60dd448d82a712020ab4087866d0006012407d837512360a9c18d890086eb136415286fd18661b346e486a10bce2fbc153890e863719b41388687109a1ca400180fb09b21abc024841d018e0afc0a680cf1086271464187610f7a210450d8519021e078c1ba8c77063625ac48d884706fe311c36a832b04561d9218dc4d9063503ee02480ab07ea0a9462b4049854a19b4001810f00921a8c07d88c70dfa27a207dc049054219b4001810f0dae1bf46f04049809203ec46482b5115d03ee02482a101f61d2e4cf86018b2e239a07dc0ab01f5169e2cb88cc81f70a8415a82a504b6009c025c59711f9012602485a71159010e021804b00d203ec45d45a785420c262cb88c2809319b403882a5000601242ec85eb0612313c64784c701f21802184ce8504e216f45fa8bdc809319b403882a50b4e0a9433680030156012418483ec8c03048c08f804d008a3c3a2d3c0f707db01240d38ef886371bf462a430982de046a150c2a106120c6c15b88e686370c6c1f5c3f5054a2cf462782ab07d90c6e47382b5063606a4300431b856a2332184c66d054201c415282710d0e21343948003021e1b3c18d82a9056e0acc41b8453123a2a9448180b312ae33c40d484030b4e0fac559830886370a84152831b056a1b766278cda8b4f198c6d58d58863706ac18d88af054a2fca184c3090ef90c6e336831b03c60a840388cf10b1e169a18dc2a106360fd675682b5154d0c6e33682a100e2) (q (ReplayFast.packedGroup 6 0x76c0e387b2833323ec47c867b03310736562829d10e621bc43f81db0f66370c0e3c045037302ac27941b5803e0c740b38049036a198c34486a90d561ab44cc897503d6210c4eb82ad0d6e172c2e789ab134236ac75a41b5803e0c7418f816702c6054c0ad827f05c601240dc84410ce21a1c420884d10861fbc3c889d7004201c469b80251612081c10781b5058e232c45a87f90fb2201439b8501192e0c6c68285cb0b9e02cc1af88c711862b2c5c181b2836b19c4343884313ae009469b8071109a1e440b1815b009206d44a3820d119506d614e86710d0e210c4eb80251a6e01c4426879103c6059c0b1815b036a308c45a87d90e6e077c64b8a3903ad06d614f829d03c60534357841d01ee06d414f80f7053a078c0a6867d039906e600f831d063e059c0b1815302b609fc171804903720b1c0f988b510de2b942e58b09109a210c107879113ae01c469b802503d106e600f831d063e059c0b1815b05c6012414e81c70372251c4cc88cb03d62134421879113ae01c469b8025041b1f6439b8c970b9e33744d041eb8d0e23a42cd859d1cb906e6171829d038e007c18e831f02ce058c0a9815b029a01240dc8c23116a22fc5728a9d109a210c37b879113ae231c0388d37004a172c0f4c7d90e6e325a0dcc2e3053a0a7c0f1827f01ee06e443e89850cfa2c2410381cd96f601a40e2c40b0dce02ac020852b024906e6171829f01ee0a740f1827f0d5e10740d0887f1612081c0dac06903be328c1d48dbe83471a1c33788df10a2167473541a18cf60a740f181998a123612012c4b5004904be35486ab0d5a266448288cb12ea135c0558bf081f7266448288cb03b6370c4ba80cb89ae2f8a02bc4b5077a108a02ac6a90dce2dec14e401f84e2007a028c7e10ecd00ee2db8b92803f007c25c809f038a007c13f8049041606dc09981b4804b174435e401f80aa0b8c024801f00ae0144105820f065a29bc3db864b0ce2275c35b86b91ac2172c07d8025128e1aa40cc4025865a16743db89d714de192c35b85cf0ba234dc038878d18d21f4c39b87c500760d240f5872303421c7a00fc05504fe0b8c024801f065a29bc3db87b90ca2192c326867113ae1d6c50786b70d7201c469b8d610ec22b942e585d1058e04bc2ce8025161204cc5b380cf037e06e404d80cb0d5239744cc40cb853a06640e3874513810096024804f03360094179809b01962d9a097c5cb05c603ee156823c803f015413f82e3009208d4119822f01f6214c42f885910ba1ca43c887e9141e20543b08ae50d0e2c2416386510c961934327866f0ce204bc09981370346033c699809701360ab40cc801f096a174421183bd0399007e156829d038e08342e281e918d227043a28785003d0836156829d038e08e42d5860910561ccc10640fb84fe01c469b83650d721af432585d10b9e1a1c07d884d0fce04cc394833d01a61f4c3e2837d06910d961568d3700e209fc17184b501f604cc09b831b047b12b411e431b8ce23c1a156c6a911d108f60f181f3053a2dec47488df11ca1bdc52f4199927a251c49d8199128508e63878731041b00ec0e641f384fe0b1c67988cb118e066446041cd853a071c3df81f281f70bcc58487410f59015613f80fb00a9071619687b7138a275c0ddcb59050903ee13880fb04160cb453787b70c9612aa07dc271036e04cc25c804905e606d43d7832d01f61eda0dbc51b0ca62b4a0dac4b9013e0bcc3d780fb0eb21d8406a80730e7d015613882e300aa082c19687b9141e1edc4eb804914de2b943258d610d7212740558671158a06d20d2c0711aaa28ec25a85cd0d79068e34784a50ef5067662883b9147501de281839b07ed015602a8ac505c6012403b8133026e033c3ab87590eb62c543f789c513ae29a43dc884b190e0cb43438ae50c9e13b4213862b0ab202ac0ce407780aa09fc024807703362c24439886f0b2e38ac440419b98ee273465c407784fe012417987af00ee21c439f407780d601da07dc9d700e2271435c86bd171e317434683bb0e31015604b8ac505c6012407d8055009e04cc09b81a50c9619c40cd832d0f6e275c6b086b9093a06d20cdc097034a19c43258ac5009206dc35c8a2d10be1ca406981c3119a237c0d1819a836f025c5628049093a12b40dac19b0b36165c0ce41a58136025c562804914de1a1c420884d1086212c3f7872913ae205464380d31a62069425a810f171e0d1c0ce41a593ae01c44e28097158a06945c786b91576317435e86890d1a0e943e9829d0f2e1c540e381b50c4608e42e38b3d119906d60ce823d0aba06d42a441a5812e12740e1819a833b067459e89871342329c4c886a91539066e56288ad00ee237c0bf819a833b241447d890111f21aa40ccc6f7153903ee04b8ac504fe012407d8b0910e62cf4440859710e1043e25a8e2681f7026c13f804900d601dc012823714de2d9c33882f3019702f438e87b080ef22b447488cd0d521eca038c68f036d01260cc80490cda09c4343884d0f7a043c193815302b60c9403b80711082286c07d80cb108627143d080030a32221c48e89450d2e1b4c36a820d034a195c049809b0e2a1d8c1268b99051d0666024866d04e21a1c42687bd021e0c9c0a9815b029a0c9403b80711082286c07d80cb1086275c4e287290f421074063868b170e2b34369849d094a) (ReplayFast.packedGroup 6 0x247c34882ab0d72127420e81bb065a053409a88e88377247c67388cb05b21a4415586b70b7a1ae424e894712e6222420e822711d208dc09a81a50376268200fc27100321abc17183130cfa03ec155869105ca0b9c00f81150e161ba427781c712c224f443f899500ae2a2c0d141c782ce293208ac691055610740638623022a0674420884d10861ef439489d70d7212742568985081e19c40e389d70d220aac35c84ad096a1adc0388271065a237c1388761127a258411b8a3b0b4620e4674824d1079067613886870ce2067208ac6230d220aac138841d018e11040ce884d10861ef44eb8ce700e21ae435b849d095a12d42de8961127a21fc02d8115065a071e0a6813511bd045665888fb118221fc49e8961083a089c46f8237026a06944c88c71022a2cf20cec2710d0e068c3278d6102ce12b4090885f10b2217451687290fd220541ee8761084614941d8837900f62d1200fc691055609c420e80c7003e06740a6815b02c607640e68591038e09c45458458839b053420e80c71316073c33884ef0d0e0c6c42180c9138a07345d141d9833a058c0ad814d003e1a441558271083a031c28481cf0b22011c0e3c84d10861ca44e289d700e21ae435b8d1b021e25c424e85cb19a62abc09a81c6808f09c4572859b11ae234c4388047119a327456141cf883a231c0dc866f0d0e210c4eb86b9039b127409a88e4837319f437789a3039a185c26384d715a9067600f8691055609c420e80c7033a0cb453787b70f72193c33781b913ae283c5aa85090d721adc572849d039a166c2e588cd193a32442e341cd93462cac47289b50269067600f8691055609c4063819d03721a1c420884d10861fbc39489c513ae008467380710d721adc24e84b50b7a071411d859b046a16442df897119a62abc0e3c1a905b2096c04b88d7183d07160388227083a25ac4a188c71776240465988e5046e04d40d2899d03772cf40d48114837319c40dac4591315067600f8691055619f41388a9d0a121bbc0ce884d10861ca44eb8ce70d721adc24e84b50ec206d44b5859b11ad06d62de884313ae0124063862b00e2089c28c841d1286231c5dd89011966239411b8135034a26d4653821f035207fa0cec2710d0e193c3378b55036a166c2cc8591046a238c46a88e1119a32740ce41b593463784472822f1cc22404659819d88c6097c512401f8d220aac33e8271083a031c37b8093153a1ba43738d6509de18443068e8d0d0e210442688430fde1ef44e289d70042339c35c86b7093a12d42de8199025e0cb40a68135115a01c413888dd0636007c064833f14a6016c1a188cd182231620ccc3db1a0a257a097c4090dee3342090c16704e2332453787b713ae358207dc0191625032e33e86e909de143418d8069016636c2049c6f70dd21b9c2868e5880bb059c256884b102a149442189d7109a1ef41388cc900e21ae43f3807b0d1a34aa02dc2711a6e2eec65b8a3a80af09c442688430f7a275c0388d1b021e28ec68e8cb6808f1a441558271046a172c35b885f10b21ef4507832d0d0e056c327804680a709b466540478d220aac35b88590fd2217c3c8816301261ccc02381f100ae325a023c691039e072c388819c808b135c02381208033012400c89730d520e841cf839700ba016c02983dd07b60b8c138801f12be19ec065896102ce1ffc408881313ae283c3438d6116860a9415a88b9008a2aba065c04912e60f6c1ee8271003e257c33d86a907420e7c1cb805d00b6014c1ef83d90a122a7437786f712d6032c55780fb155222e4076815b056e027c25c810b0eda1c9c3f4885d037503ee1638dc3053e0a7407b821f0b6e01a44da81c681970ad411a85cb0c5e20cc41a803b93ae283c2768686803f19c452d8d048033012400c82a5056e0ad400f86a9120a2b0c465401f80320ad415b8049003e241470588ca803f0b8c00c82a5053a0a7c00f8519056a0adc18c83150d5e0c4c01d88af03b6076433e8ae51096205469884ef08161ba438586310c72010e0d38043040900ee00f8019062a0a94171803b0cfa011614e81db053e03dc6e184ad0a321abc18980ab167a0eb4022870b0dd213bc69988111026275c50786870c962f842e386b4808b17ac1f6403b80320a9415a8cdd0b4e23f200fc019056a0adc15282e30092007c354812f1332241446589b503b20a6c0898c56803f006415a82b7054a0b8c024829d003e266448288cb03b607646e18975136a032a00fc2e300320a9414e829f056e1074063801f118207a46b38c0f15960c4410681f2803f0a9415a82b706f60a9414e82b5018e007c0ed81d90f6601144da8dc30371007e152829d053e007c2208d671596086c4da803a803f0a940cc829c80330b8c024801f029a056c0b381b5158a04bc14e80fb05c6012400f814d02b6059c0da812f158a0a7414f816302a609fc20e80c7039a2c2410380190882359c60781c5184619f45658311115a083437386f7041f166c463420d8ae62c3a0f9c67d0816125451f41c5825e2b1414e8dc30076076c3d9804501562cf4092877f10a100ee14f80f7053a23ec33e8acb00d200ec0e24019829a056c0b38049025e107400c8c23117e07a654e86f703af2ba44634019825e2b1414e86af1b8606643d9804503ae328c09281a7175e0064042874283af04bc5628dc3053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45417382e50d1219f4338894512de221c171810306c2265c0b38a8b14de210442681ad0f421ca418d80cf01a613c404d807314761cec3b180f286c31a943538c8f135239b41fe81cf0dbe18fc520874a851300644d48671081e0b8c14488c902b6027c1b08997072f2a2c5238c1886c319f40498e6d00c61ba437384ef0c22306c0598b64851300644d4867d0ce21104171841d018e081c4cb847302ce2a2c02d8a6f108221343f78729035a0c6c5c680d309de0d7c01186e90dde18dc3088393134a0d844ab41ad9516082c4218841020619c400c894512de221c20782e3009202cc13488e7035a3c2c1178b09120602dc16c824d189e096c59e819f133e33b41448548840f26a433e8e6d0dce18444d281c58b1e239a089c2e3040e044c0e281b486231bcc2b841c5809219f454986f10dd21b9c277860d034622fc0e28985063a28820e2c6f11aca0eb42f384d514ed068e16e833c8227081c0e282e300922a4c54f827f02260c440d141ff882210920d1c2e300922a4c54f867b0032107418980c70b360bcc0d1818f063a22b415f8a21013e12bc27785250b161644374862d11c623843608e750e45068e2cd81a309c213342cc83ad11aa07fc466858b0b22238c4b488e083ff166c11a8a6f0b162a0442b88e283470b742cd804915261b2c0cec58b0b22238c47083990bb6153461f83ac82270b8c0248a93153e044c0b38c2305ba0672089c2e305ca0b9c0248a93153e19ec13f8019083a0c4c0638113031e0afc24e81ff05b61b0c37484ef063a14840d188de863b204440989c5141e0c720d1c1a311f63c5c42641ff893a0124549841d033a07fc378888512d6231c472809f0336083439f810b101203c40968503106e257429041ff953e19ec6ea8bcf09c9044e33d82dd067a07fc1bf83ab099a143c20c8c3f057e1b2c24d811304b6158c56185f486ff0b741bdc1ff06eb0eb41b8c8e50b1e378473089a30a9e185c5f343659586240219ec6f11a962da43738bcf0331067654f867b052a06744ca431d95ca0a140d1425f9b56267a102c2051351081e00c823f0032263410389a8838b071412f8d448537064c1a7425f838a116412f829b0623059c179429b8032045415682e31afe03b41798311013e0a6a188c59b059222b46e1858b0b32164447188d511c20d9c1cc885718b10bce2cd88de855b006411f429b84721db43f48a0f050b187c60c425f80320454171823d153a1bcc11fc59b11cd08f64c686f30592375436386c9053a16cc3a841c585c6006409081c51352246c4728d7f01da26540b3823d118e027c1068238847b0b2466e8de0847312bc085420d8eda1dac3ad87b71cd203520ffc3991bc1071633e801905c607fc0e28115122a24743788d4d0dd21b9c48c84ef0a1e1834337890f0d0e375442582dd102a288445841c58cfa006408a82e3038a0064103c8e7040b16742c7859712ae269429c899e838b1bc416486e70d9237540e241ff822a263448986f105922da46ea86c7175a3c0a0e2c60d1c75067637486e71baa143c0ccc60d0759048608a8e6d153a26344c5891305923754363875d16d1045634e86a9123903ee1ee8198803f04dc00f405d8252377a02dc133026e0c6a023ca3b0a9602da00fc1290266306a00cc0490032007c344804712e6247c15582e505ce09c4090404780b609c402e82ab05ca0b9c07d820d0206011a07dc59b00af27e446b88d300ad017602d80191a89016e00f86890032016c07d891b132a22144a1896b05560b94173805d033903ee02d801901f60b94173811480b709c400f86890cc6006420e80c700b6246c3d4888505ca0b9c102810303b60ebc26b81ff131619c4343884313ae1adc2de81c514de23940a6813483ff09c448d820503fe2392102c8c71ae608320ffc41d018e135c09a89b503fe163c7308be7134507fe30d858f1345016e00f82e30d4a1a9c00c81ff05ca0b9c1d681ff055606dc37b82710d12198c20e80c7075e0ff40e68207041a213442187bd13ae32e467380710d721adc66988b510de22e402d849d0b7a355445788c3040a36ac23a8536840b1bdc28686df040908363438ae50c9e2d52103c8ad11ba07a62078b54839b0ff40ff82ab0dee09c435286890cba198c20e80c709ae073c277850d0dbe073413480b30636237409a814d03a61adc2de863e83a709c442f87bd0e5211e419641cd89ae07840f481cd1b5607c40e9813483e3237446688e10ce2173c4dc41b78d4a1a9c1d682710dee14243758611037602cc0db81f1115a163c46241ff8dee09c435286890cba1abc20e80c706e207fc48986710d0e213442187bd13ae0a1445889f7039e13bc286831b016609a40f081cd119e0fd44758135029a3bda0ffc3710dee14240f886eb03fe22c2102c23f0c8907fe30881b7016606ea0f8c6f70a12073e1fe84d7039d07362f5823f039907a626b83fd08ea15040e9c9b5042e373a079c71101e6074c66741db8d4a1a9c1d641d985b22b0a0e7c6eb0a7a18544da41cd85b237420e3c9b509ae27520ddc5090cba199454d845a803f00640248271003e25cc48f82ab0d220b941738121837607ac34389990c9e19c40b384ad024235845e5885f11d2026c3de87291a4a1f7a0ddc049123e1a44155894712e6222413880c7109a210c3de89d700e21ae425a805b120a) (ReplayFast.packedGroup 6 0x44c46541eb8b2e232c64889a0822733745a340ed854a1b2c4cc8319098a135415482b312ea247c5e28904800301640248019135a25cc171827103d6059c08988cb013e12bc474820d047203b46bf891f05ca000410f864f0fda3062089c113062601640f585190e12059c024898f04e200644d68a9305ba352c36588e9099a25d40fa831d958624120fac59d045e25645378d49164907ae0898059009209c400c89ad1526266438681eb109a1ef418c81f511d10c664658e5305ba1b2a0eac15b013e042a089c2710092016400c89ad152610741718113016e247c0ea8311854a0a9c15483fa83ab012402c8019135a0b7c188400185ce0b940b380590092251c4b988890d0e29bc420884d10861ca44e28b3101aa01cc390801d025a23a431d80010826093c1178b2703aa3192188c04900b210741718019135a2a4c08980b7123e0b944cc816712e61b1c36282dd093a232c10f87ed109a0a1210fc09f0e52087c06a411384e201640248019135a044c16fc8e9059b166c4d582ad8bc22d1a141c59512b10a062c889a0822701640248019135a066c465809f05c62a4c089891f0552056c17382e50d8e1b1416d849d09aa131448289750b3e0a0c14080d485071d5c3ac876b138a044434d8039006e32fa140c059009225cc10f884d03d5087e04f815b0e521dc441b810b022201b409640b79afe0b241cc80f91baa02dc363411385921b246ea86c7098a02de5de897480b309c402c8113016e087c17183190502103c16f86710d0e210c4e28c1915d10a063388687109a210c39489c5050209fc15488c10de61c6a140c44100922a4c152841d018e0a0423988c1122a0acc04f88371afe23ec52980d50166303c1a1802315962c3c33e88df101a114c2ba8391129d0a0637986c90d8e375424e84c51746027c4588bbd1175087e33e80b700b2044c024821f06ca0b8c1528a9308820c4411d8b12843f0c74338868710820a942078319043e0a0c15382811072150c33e86710d0e212c40a804908822a4c171841d059a19a44808c0f08361334583421f80920c442208a9305c60ab4378821f12350c7602482a506222a4c171831d067a24541b2c2a7047d0cf6024831108822a4c10fcd7f1b8603dc33e821e863b0b8c14a867d07350b363788b690afe1ba2089c2e3016e0164089823d059a0acc11f42cd816e0b8c02c8ae9047b0a940248a930cfa0e8437888c711ca0acc04a8900822702dc02c82a502260a9c1718049047a08fe2c5859b0b22238c4708969119908f6549867d067a0d9204ac58f0b2e0254663411380920b8c05b805915260a9433e833d1a8e19f402482e3003202dc02c811315260a946e18ab7047a087e10f8e98847b02dc152805900922a4c11e819d8b16166c2c888e3033a30dc470423d85c62a4c090cdc30cfa0cf41bd411395261bcc54f819b047a22fc154891280b302dc00c812100b103ce35386a5191e198c089405981e602dc00c86710d0e210c4e2840f047e265c60c88c910962054420844106320a94171841d0626031c33e8035123a0a0c140883911ce150c33480590dd21bbc385861107d626942a2899e80b3124402c423f80320b8c11f8206806b19f414e829f1586359c6078269006a2c3a109c5131b0903ce05b821301e5097e2cb83eb133d084e00c8121822a1aa41fa82a911920a9456141138b3a166c2cb895704be26a2079c0b70032263407988c902260aa4171867b0626239c090870b063a084c37786111e0104862cd8120842713bc2848a21132d044e33d801905c62a74374899709de288466088130c9e084a079c019131a02dc00c82e3054a03cc56183f481e70a745618b7b11ce16742c7859712ae2694793899e816f044c05b840f05c603cc16f8a8b10862714166859b05e6306445642cd951621343de80490cfa2a4c3798d650dd2032c1d084ef00c60b6c18d80b316ca2ab416683ad115a2b3c2c988c285bf19f40248a9305c60b7c1cb86e90dce13bc1d28d4d0c2a2d94059831a874b103c4ca8cc1118d0e8e2488668872f103c3788295072e231a1d0c6e70d922f3c0d142df85c6012433e8a930de61ba4277831b0cfa1bcc17186e7016609a411181b31a9a0b8c47286f30dce088c6b281b3155a2f8456783ac8347375416f86c681e7012416e831101e6068a1cfc8cd03522382079c67101e61a1c42588151086271442687290f7a016c0248a9305e6059c7258cc90ffe166c466820b073e025c3e788f4873f03545d1872b093a2cbc63a88e087370b743738c331baa1b1c26682df8b5a0eb20d1c2e300920b741888a930cfa068c338899502ce29bc472822f120202ac3e78de0843f0b7414e8dc30b6e087c0ef82df07590e661648f38855b0b7461986c7099a322c156891b0bae26c2156cc33099a0b746bf829d01ee144c5bd86ea851316dc10f861c80b313bc2898521027e2adc24e805884770a746bf8dc301ee02ac28985c11b0906b616d8a4883370b742b840b782260ab405b40f382c608ec53740b7803226a433882890cc61a2435386a5022a323c07988c9013e02dc41b87570eb21fbc4e28b8d14a60d7c1b989571b56267c3f98585134902de1d782e705ca00644a2896f110e239c04f8671081e1a1c0cd884d10861cec39489c50f86114c529834919da02da079c2890d4a00643538c8f075e)) (q (ReplayFast.packedGroup 6 0x22dc02288c300ae175c59185851189015e02b86f3013629da022c4031366011204dc5e70b0a22ec46285070c223a4202cc0490de6066c570405789aa1c5a022cacf151a22ea01cc6f717b1008618582628033000401c801911920b1c16c891d1206008402b898d0ce200ee6fd8b1c804300e44738019800210740638021116a21bc45c8ae51082213442187a10f7a275c193832500e205340a9816300b2006456288b10d221ae424e81350349008600080c7058e008401d86710d0e21343de8cb9064e0c940a681530456011201dc0010b360b6402d803b130a33cc47c898b0dee1a4458e87b713ae1adc2c7859d176100ee2cd82d9058e016c33e803b196232cc37b8509038e06dc374403b8002166c02d841d018e08bc52e87b50f6e1ee43d089d70eb6283c0388d37004a1a1c2c7859d0ca2192c27686b90b7a127409a814d0ec200ec146828f0396292c1c0809b019225ac4a189c081931edc4eb87b9141e1a1c32586b9093a16742c7817f0dee14240e38bd70dd618444a9403b922a044c48c8b231215008616c82c7000200ec22086710d0e210442688430f421fbc3de8729138a275c0108327064a01c40a9816303721a4435c84b501f60324477810f034b1e4c10481a48193110407d816302a601c40108d3704522eec60f833f01922e320dcc909121a0064475403b83723274000803b11c906e602d88df0dee06e40ea850911b906e646e86f70cfa35942848a9d039e1a9462c41a5851a0a44127824d0e2506862f1863e822723ac01d891a816f277435b4039800200e446488e700ae263405b899702ce274454540b791ce015c4c68001018e02da065c59d0b1e165c4ab89a5133e2c8c3088af1148102de33888e7083a166c34389a91cda21343de8327064a0534113822f120602dc187830b138e07d409a8409098e2e9464740b786c2081a02bc59b040900e6000805b016e110433886871082213442187ef0f7a275c0108327064a054c01c893d12c2230400c8ac311f500e600086710d0e21343de832702c6054c0a68325088219f406380390b36297411580450d520c2c14f8d670efa015c37b89df118d015e18586a90cfa1b9c0898611118d011633886871086275c038844110821fbc01089c5083a04d424e85fd0d721af462e83bb0d1a1a444868a3a807300043388687109a1ef41938153064a22b402286f700710116472822d00ad00e633e80010ce21a1c42687bd064a089c193814d08821074022830f061607544e381f50a0e1b843718409075a00e432240458cfa00043388687109a1ef4193814d0882359408980450d4a073462c40458cfa044c6b280cb0dce0184022860d18b102de02d80b711be166c4ca817f8b3a163c382885080b7000402d40b7800202dc45a886f11722b9442688430f7a275c193832502a6058c113801900b222bc46388ad0456069460688c2816f19f420e80c7016e1bdc0da817f0b3606e410f81a0837300042cd85090dee107406386650d5207040ed8135029a14d422a80b31a26163c0118e6117c20d344d141a18a1205fc2cd841d018e06842c781b8834305fc2cd81a113bd05fe4728001007623342c8858b11c2238c0d48c38816f000420e80c7016e06d40bf820d0b36087e185830d061e271c4da813503ea131c1ba420d91ca00ec0138bf283eb0e9c022417f8a1210740638a9d0dd61aa40bf81c1026a166c2c789b50c36268a0e0c4d703b505fe54e86a50a121bac33e8d6502fe18744da8c5915fa239429e8591079223820bfc61b1816239205bc67d00021074063817f061a070405b41c7861a19f405bc9c7136a071c4ea84c7016e1a941d641d5861a19f44e389b513aa131c05b86a515f90706185830d0a121b8c48989c7136a1a4420488dd026a127435c885f0f7a0c94113864682ff19f46b2817f0dd6073c0cc417f8cfa3594284850d0226070437380930c1a05fc02283ac83831a940e683ac822719f45618054821f000442688430f7a275c1928c8100b103c61e8853c807708d42e583250f6e00ec3dc40b78dca18341d684d71919016e0b381c1064e192c6fd4059821e01c468e401f8f7a275c1928019804a01c45dd4001803e0c541528001081e012400c8059135a2a4c33886871086271402d80b7013e0acc60c80ed120a1c342f78280816f01640248113003d016e00f82a50092006402c89ad15260b8c20e831103ea1b2448f809f1196136405b40398b5e364200fc00100b201243388271003226b4549805b02b6083416482db123e2414410801f093a12bc38680390d89011e0118e2c8073012400c805905be26b200fc2e504e200042078671013e007c0ad804900b2251c4b9888917461f943f687290ee220dc06a81d502220a2c078828700da00e40238838841b016c04f800100b201241388019135a2a4c16f80ec83eb012400c8059135a2a4c00082710d9212745d189c510862a2a076c6710d9612743438a471745016e02c8049003226b416f800104e219c402c804911961a1c425881500b600644d682dd1526251c4b9888906321b2c0b3849d09c2133453785fd0a4214944ba820b09e201ec1d88e92800301640248019135a0b7c02482e300b200644d68a93000203b428c82a50d96107447481f502060aa4159891f120a2eb427283cb168e06a42b641f580920164089c2a511d2) (ReplayFast.packedGroup 6 0x10c549809b11ca025402d40f1854e2c4a04dc2a50de22da436384cd0bae026c15389b080b7246c15389008087012401a8a9300320a94185867d07421bcc02d81671846237c2cd804280b70064152803500922a4c000805b01e603c411f40f380320a9401a804915260c2c11e805b861619f41d086f300b60674185812081e30acc11a8a4f15c9010e14a8c331dfa1b1a01ac035008603cc4734043803200d435482a507ea2b0c0784035803200d402180f1123a0aa446440f1856e0aac4584043803200d4152804311920acc481830b1552239c2cd89a91e020c2c30881f2808700641528001056e0ad457288af109a212c3de88150cfa0c2c3b78bc7155222b40788c2311820cac2cd8d33044e231c277840b0dd218c402140f180320adc15282b5115e22b4063820f061619f437b8a9d0dce18444064035806a03c400c810304be239a078c019006a0aac589401d824e0072064c70b0dcd00fe11683f6806b00641528035158619f400c82a5083a0c4c06380ab04b60c2c3fe8ab71b862dec00786e70e16032409283a909c62ebc0ef83c7007d03265bd819300c6022404381df177a190a05ec12300fe047a01ac019054a2b0c33e8019083a031c152830b0ffa2dec37785090069011e214804701a9026e6458bef0bae240202dc67d061608ea022c5110ddd007e3788a56803309c4024801911d2007c4d68a930002166c4d5805b0ce22c944c780451332059c166832700da232c2ce82dd12b2352c3658d491d2d011600c8049003e26b4474859b00b62c944d580451d8a268202dc0190092026c06489990e1a056c0cd88ca808b012400c801f135a1bf40cd88cb02b603243388b25131e25b4141401f81e20dbc00c804911d2166c4d580451196016c4cc8afb003e02f2078c01900923b6200fc0490032251c4b9888900021a1c064884d1086054c00f40cb919602f60ec89048173124428b409b82ce0322049c9d90d79015e51783268073027c6af40198032027c0ad8001007209c402280c9064e193c33786710f6e1ee403689c50eb6109c41b80d501660df4049805705e60a52049c6f3134a26344ab846308ad013e533838e807309c400c815b000200e4027832700da0bca027c0190072015c02780930f7201b43ad809b1a9a18444e388df08a6253c203863f0bc22142027c15b0002013c4ca409b8032024c0368ed51325024e00c815b00020c9a036c7b9141e1edc4e2828480af01140ad8001132e013e1938c1d019100e600c809f02b6000401c859b064e03243db87b90c9e19c43b589c50eb6109c1dc883701aa16642c883490f821f1c3a6872f0056013c03680bd0122041a01cc67d0032027c02480391526015c049898b0ce2026c06580b9093a131456a861710ae1b941af84ef195502e602b867d0072026c06580f10126012454986c914ee03ec37285ad05b62b5423d85bd138e01ac185891b1316103c4b588851286006404f815b000224042fa855511ca08bc19187b70f721e344e2875b14a60ee441b80d508a602e41a481bf0f8a07440f640fb8a0e32246f040f19aca2ab456a40cb8072015c5678de0813720744d1409380922a4c33e80190206142454f86e5061e0c2c049861701362b5426289d2813701245498a9f138e142456784d507fe14dc2318e80812701245498a9f061a19f428486e506e2187202bc04900722a4c33e80f100ae3534308830d06161b9428383ad0bae03ec36386c50a5219140fb81dc80af0064081803900922a4c04d80f10cfa027c0ad8001083a031c1b68093081226cc1d684c5151a141c53b853713aa11d4041838f0686015c334840d084e1fb43de8729064603540e181ee813703c433e850919be0eb454f830b061e03f201cc019008a027c0ad89a90196198c35386a5191e00e44c6840f0ce2043c4d28611022a100448181630dc2026a0b1c6110ce2103c022867d013e056c00086eb09de306c059826511ce08bc19187b50fde34141af8e44822b19f44e386eb09de143460d8c3100d1043e0228585133e36ac4f64039808a1a9c3528c8f0a12026c02286a7022a26940b180391482044a01cc045088225144b78887021e127401c41638a12271c0dd86eb0c2a121a065c019008a26a433e80ca825f255c2ca899e8197032c47340938cfa271c049410f813e056c0008163021e04bc5ac4163813e056c0008659084a04be3f687bd025e0c8a087c09f02b60004087812f06461edc3b589c5180d044e2c2899e821f01ac04f815b000204bc08783228073269401c89ec808b056c00080c90c96011207ec4c50832142407e410f8f6a1edc3dc87a10ed61d6c146814f106e27142128bed082238cc0e840fb8bae20b2078c5e7091d03260008de481370ff43088dcf0dd618fc52c80f080af15842a9404589fe0c9a00cc2710002011400c8c2313a22b9200cc04500920064549800105ba015c378809b0b36237c0b383270f72283c545819d0369026e37882dd052a23940b383270f72283c545858f13162f841bd89a30a9a30fa02bc67d00320b740248a9318661b1c6ea84cd0136166c02b409b9866133433e82dd07420c3c0d186e50a261b1c6ea83ad0bae0dfa02ccc891412175c4ce4057893a012454988df18b22de40b385ad1c961b943dd84ef1841011602480190de6066c0eb867d00920064379819b00b2))) (q (q (ReplayFast.packedGroup 6 0x59c3438a8b1686217c42e8729102a1494466807b0386074c00e809901a9013e3db87b913ae283c5a18686808b1a8c3508100806b02bc02782590cfa00d403f843d035610fc20b841504ae0b6416e82c7054a0f9c004800f021e03244db817f033a03f408b8687109a210c02287bd13ae045408d83f2819302bc33e8035009e095c163807f087e10f420b82590012003c064810f9d6e054c07040c9882a19f423b80c901f60314633811c819305bc53f8d67023901fe0578f13009f026c16e89eb002e02bc01a82dd13d601fc34e86cb04f2032433e85af0cd2310420a8c330de6013c5b640c981920eb203fc0350d3a30cc37982dd0d9609e40578803079a0f5420a8b6d024a013e03f804e81930b744f580af002e2c1204dc09b006a02bc511866706ba305a04dc279006a19f405780c901360514163830b0d522c7c14f810f0fae359c75d800f1c6d05166f783e7028a03243a58d41013609ac3488ceb1cf607c20a9cb19023903260648415006a02bc21c845f029739ec7714127845e32a2087c035015e10f400b8b1e819309e401a80af021e0f9c3328417024e094456182510cfa0324185829d156e084a064c0c9028b0fd449a88ed055e241a064c27904d60322093c27904d60f9c057825b163e34b415280c9833a03f408b8687109a210c02287bd13ae045408d89970192240a08dcd551a6e23f208bc8cf11ce1a440f84115822a165c45180531321045644788fb120623ac6408cb90962128463d8aae81fb192c3388985130e263447c88dd161a227a01ac3e7093a137c26984cb09ba00d415282c705b203f43338665082a10b41d6811704d609e412881150cfa15ac2ea85ad0e16052a08bc0fd0856105401a811905b20b1c15284d309be12741f380af04b206ac00480eb02fe04560ce80450d0e19c44c381078b2e2372022c84d10861ef44eb80e3132e0114481403b84de00ea07ec4dd099619f407e8e8b075903f626f867d093a132c26e8035054a0b1c16c80fd07ce2e546eb8b7308be05fc74686871086275c071874a81fb04841d640e38d721af43488b5a819309e4022c8e700a622a201accdd169e09ac05789eb09ba132c26984df0cfa0f9c00b81a7075a002400780450d4a00d421580c90a2603f4171830b138e0d3c0a6808901c6058c1c640fd8996134c09340c98d4a19f4032830f156e041c08d8b19028a045413440358d4a132c269867d015e19a401a85b50b72046c3fe810119420514377404589ba132c1d686a513d6003c0578e0309a619f41f384150cd216d42dc87fd0192271c022829a819327ac00b80af082a10ec22f8061015e2d3c4f584dd0996134c26f867d07ce0eb400786a50cd216bc2da85b90ffa0d3c043808901c6190c064407f815e26dc187830b0cfa0f9c07e8eb700fe064c0418089071d03f605789b707ce10fc08c81171c060a6c04180890729013e05789b70cfa0f9c07e804f087610fc2c084170a26049e37781270dd103f605789b70cfa0f9c09c813f01fa00d433286ef0dd2049c0a9870b05ba27ac007812282a718440a9412789be13740cc870a81fb105c26580fc809f19f475b81a3015e26dc1f38193009e144c20b84890879013e031867d04d206cc0448083009e1994093407f8cfa3adc0d180af136e0db403f81270cca105c6718a6680ff0db47978def034a09ac05783e7029a0b8c09e830b138e01fc0b184df05ba2c14080812282c706741fa8162834b19f475b81a3015e0f9c0a6825704b2099415282e3035605fc0ce8163864e273c0b141a3827603120cec8d10337165c497417f87a62344139889282c71a1c3388a810b2e261a093c0af136e10ec22f803481c70c3413c80af0cfa005c4da80e316da105426584dd075a04845ca41158cfa097465a81b281c700d405783e708ee041c0c980e30232005c5b64107882e199433e830f027e054c3778e3d1d55038e5a7847706d200d420b86650cfa01842898e3d075a2e542c186171d4500d6057810704f204544f5803508ee038a01ac035020e09e41f3815303260224041836d024e0e3a0a9c67d00ca0c3c09d8b64824f045400b89ea806b19f4090811513d602bc01a896482431a9467d4115820e09e40578119021f10e421e835308ed041e057825704b204644b240fd8d4e126a07dc417020103ce0c28a7d01ad03c613b826281db04a4727409b882a117451b40958bc61922036c4c918b1016e1ae8c26809339dc36785e10032326c21840438b96024c725403589ba132c1d6401f86ee0fda00cc69d1cbd00061388049003e0064000891f055223a41538905054a07aa000c01f00320a940008049006a232c0ad82b7013e0acc4d682f9120a010c4cc806d065623a42cd8d0f045626ac2f480ed00b61fb43948c0880b712bc024801f12e630645f6864f0d0e21344258729102a007441b40438092007c00c803511960adc4d682b3120a0be41528abf1356166c4744035803e00641528049063a012400f8035135a23a417c8019054a0004189822f0086266450c859b0f7226ac5078d4b0d0e2a2c2ce8b250b2e263c4ac89a11a923a5c56840438092007c01a89ad11d214643bc819a806b012400f8019054a0ad418e401f84e20064021805b1572012401a8a93054a007c00c8d470552075a02dc0350032010c02d80f1047d016e02480350032) (ReplayFast.packedGroup 6 0x2c0c00e421f94e200720d8c1b1003908762bb801c84270d9c00e42118c260072107c61b00390836305801c841319e400e42078cfe0072102c681003907fe2be801c83eb15ec00e41f38af200720f8c611003907be2ba801c83db154400e41eb8a9a00720f2c56f06d9077e2b7862083b315bc1b541d785820bea0eac5d50c7d074e25281fe83a306a42a785dc8037000400d41b98d2206e20e5c2250c41071e17a829c838712b4535417d88ce2e420b6c68f18a1035e16181c302fa05b417b80d683870cdc19d824705ed06fe20a84610871029e23680a683771bc453b41b9855e38720c6c06300ca0632080c4b905622e1a06bc2410669007606b8919003a0b0413b86f51615035e06b801d04ee2cdc4d240918fd2024206bc1bf020221643f481c311c6035c4c4801d04ee09cc4528a9704b2231404b80a91abe25f2080c1010d2206e435b81a7037623fa0dfc0d71d1a070c343884313ae040600e82770202339c513897c8377173c0df41b9855e06e2080c01d04ee23141188b5c81af007406b827703a1035e00e827701ae24640098b0a81af025c06b88a5020225f400e823100262d0415282d5134a12e4471827316aa064c3278dc68203040422f8b94820302c420a801d04ee3bfa06bc0d708ce2e5206bc01d04ee2cb45cd8183013703046b1401d803a072c4be401d803a026c471401d91c600744c981bb01ae02c408040d78cce06ac06b41bb88d216744a9410186ba10ea06bca631729007649889410a320074367866d0006035c4be88a504e204044d28687039a05bc462891903862c7a080c01d0cda24c428c88e3000625f404d88e30356166c4d185e11a322e52073c1ab144d01261748100803b24c44d3801d038e2a4c0248e2f118a05840e9897d095e09e471788c50376238c137859b1346300447f822f1e32167453787b712a6193c74689c5084a03045da8467012e00cc07341d384f202a40e8c2590387070c4714049934e2294000897d11c6166c4d18b950b2e266c2f0804906a22ad40588a06838f24c44d281c7114a0004138897d039a00d4462401d9262072c4be88e3038609bc01a88c5003a09e445281cd134a1bc42cd89a2803b09bc01a88c504aa096415280a9114a166c4d186f1134a00740278a90839f09c40e6c01d009e3ba20e5c931000222940e3c27911c627c40e1c597037f06ac4cd40ef85e203ba0ddc2a5056609540dcc1a711fd066635c8c6b0d6d026e2cb899a805f165c4978c5b0b2e24bc0dc80a3005e026c4948935120e1a440e08198837300bc49a809b125212b40bf81990c961a4434389071086355c04b8c4d033506662568bdd126e2f6c3378671126224ac2ce89230b2e166c1b3892f170624ca017c935013624a44928921037623b42e785c50b96174449789330b3a248c017817f037e06641528cdc833333341e189370cde06640dc41bf895a192c358868f0d0e1c3c63e87e6805f24d40dd88ed0b9e24bc3c481bf126a06ec47685cf125e1674491809b125212b435c8859141e070c3438ccd0b1e19c401741c3814624d40dd88ed0b9624cc2e7892f0b3a248c2de851904d61a142c780d712622e0c5bf8a85070a3a6a017c92b126e00bc49841c184d6287a0dfc0a30d22313448341bb9886066a04dc1bb01362eac0cd817f015e24d41a8843d093a137426589270a9e07045ee81be838316f455a41bf806a24da04dcbab126a06ec0bf8415125619c4343884313ae199c057819b06a2336c0d5856b054a09642de8acd013624da0ddc519037624ac338803501ad048633c8120837702bc2308a28837319bc338893119c224aa0dbc30119dd06d668d8d271c3e28ec68e89ee83671a9430c41a58b0a24ba0d1c4b90d6a217404f89e1085106662a68930826318445ba406785960134091829901ee019a07ac08500c6101c6b640919026282a037c5cb05721af201ec68d0b861ad200fc15d0972027c492892103261fc43ac88110a4a279c0cc87ed0fd21dc442c82390222339c6ad80710d7a1ae4098806f076e192c329868d0fb21fe439b87690fba201407a8503012200f406684470b96007a0ccc09f0972064c60c864f1086031c0bf8686832727144eb8be882df0ba415581638d1619b4420884d1086286c3de89d716ee1b4c1928acd0c4a31ca0a9c67f185d02e609f80b8828b0ad415582b7111e224465d888a823b156c44e40218cfa008208ac2f1051e04c436a410f85aa2d02086c16105660cb2080cc9f1e0903f614b821d03b90326177828d04221b4a04cc6791c9101fe35186c880ef0e9c1d585f6803b059c13882b70966013c5c38cc904160074426884310961ca44eb88150ec22dac68885250ffe04dc03d8b08803b00740f18271056e013c664820b09662e1c0b386871516192c5a1844910be21741ee81370e5220543b0852500f618b43c9873f0e72167440487db00ed007613882b7009e332410584b3170e059c00e823300fe1a1c54586510c962d0c224885310be0f7409b87a10e521dc43b0873f16122024281848305260794086407f84e20adc0278cc9003a08cc0b3820b09662e1c426884310961ca44eb88150ec22dac68887ff1d1d007613882b7009e332410584b302ce21cc47788f3003a210c42589d7102a349c35e86b91a2214941da868d026e37d200ec8f304e20adc0278cc90966)) (q (ReplayFast.packedGroup 6 0x4b6249812c8a7b124c68f412b892604aa29dc493177514e624987928947124c25141578926055a29bc4931b4d14d62498a3a8a67124c413453189261c62297c4930ff114b624987d88a57124c390452989261cfa02fc49300bd149e24987d28a3f124c41d451b89262c2228cc4930e55145621984828a270ff423944e78b32235224cc3db09cd0d6e0d5835a87070194431435b8f46198c2f6835b0ad505c60b88382880b2e8c52984af068611641c6c4050719125e24b84990cd11396447800111d9124e27284928a1f05d403444d3880a062400143e587ca11d2249c49309a50e2e109845b07151386109845b08060e2a249c1eb0356124c4ad8569002a21241eb84e08a1b118c76744ff88be3392249c4ff09a50e8e24983a28a17100c1ec82131bd9039620180a904fa061c07284730292119456c88448a1309cc59344ff89fe235a283c41515cd14162328af28a0311941d644ff8b1e16741a6894889e70ff420d847486eb084c1ba44ed88f2022423a439b87360e442eb86c489d3104426844e788221b32272c58f11ad138e201864889c32494000889889b330ac0ba818915b22e6c19a44d389a6258a26bccf7087212441f644d587da12fa269c59711ad134623483ac899f0fb4364413f88ea11cc09f8189098f01a456c84c58422191a261c459030e11ca064c6970191045634b811480870ad4021427b84f21a520b8c27b02e10e6e1ec839a87f319dc714428d856a014a09ec13d051906861fc81a087230f641c8436d8df20db2079c06301e512fe2368b48896f0fb472a44b58cda12fa255c5190e0d11c628c8470832314640c844a78a3213a223bc51908ed129628c8708892b1464385418f8a32063a248c5190a29123e28c8512890f146427340038a7e000a241c53d000511e629d800288eb14dc00144738a82000a0c2c185000506260c4800282e705cc001417582ea000a237c505000511ae263800288d3131400144658986000a0c3c1870005117622e800288c71194001445b88c6000a22cc46f0005115e298800288a714cc00144098812000a202c4050005100e2018002889f14b4001443b8a52000a219c50b000510c62868002884f141c001441f8a12000a1fec3fd0005106e26780028823135400144018dee000a1ffc4d3000505ee0bd800287f7149c00143f58e06000a1f9c52f00050fbe235800287db134400143eb8dfa000a1efc6f300050f7637d80028303060400143db8e02000a1ecc46900050f261068af88723199434f839a86d71494290807b17710bce3438b87109a210c25084b10f7a275c76e8bba85df0fe417d42c385a20b0a001c8df00060e42161c27d0641000e46f80030b1e0a4c428428d827604e453240bd817a2a1c08f41c783d62ad2001c8df0b1e000c428418d9af63cb442c400391be0f244508003125a00044bc834d1a75000e13b88fb00060a3448a82af1daa06341e488a1038e25e41798ca311be12e41398b8713321be40f882ef15460c041ec82c2851b3b540c683c91142071c4bc82f311f6000c16088df04e60bd41028ca3051a0ae425c8b871331065e4eb89c5057212e41b5418d831a065a146c6f900a906361e488a111be09cc0e3897905e6000c16082d3122a230408089990df209dc33e83011546098c0c68c0503e20bbc14683d98dd61a9c0a4844f0a25063610b818d17d50f5e13b8258838f071c1f388c0838f09dc51381c7000623ec2e78604838f02c447d80030572213c4c883d707b21a1c42189d704ee071a1ecc3c9114209cc46f43d785e619b43378671133209544c286f903e209dc5518301089e1baa179c2f313290f5656c8290838f000c35b8691122a0b0412b41098212071a1e4c84910a10f1e2ea854f19262e7a1e0c3cb078e0e521dec20903e21b9a1dcc0bf1ac50e861718cee85fb06ac1bd4283886609620b8c2fd02e22b62001c003074224b2045c2d51a41000e46f899701162664336800312f216744a7859b05062652045c8df0b1e265c427899111be0e4434e86f101150ede2308386875f07c437243a988be087a1d2c2711bf62cd21d0ca13132d0e6e6c38af28507237c2c7885106a20a0a1ccc69f03da08342dd42cf859e28021cbc1f105f10e462cd899485f31b9c75289c6811707c404582f885fb0e0c19a82fd14f90e165cd8338870709ec19b833b048e2e6a0dfc0a9037d0e0619b82170276021c034437f895a1bb21bec4b30dd90dee0f5856886b30d641eb437789f2318c290437588be11421b8c45f000d01fe164807e86db185418186ea86d72d6435d42898caa19645ab41cb8ade072a07ac56f01e904c62b78288803b04c400e415382a60072090c1210039026604c801c86cf2bd400e4365986e00721b0c56f0aa50d36797801c867f15bc77a433d8ade1df2195cec500390c8e4e5801c863b3acc00e431996fe0072045c08b00390c5671c801c86232ab400e42fb99f2007217cc38300390bbe73c801c85bf399400e42cd9c7e0072161cadf00390a6e6a7801c8533281400e42978a3e007214acd5100390a4e678801c85232b5c00e428f97ce0072146cadd00390a2e542801c850f352400e42859a9a0072141cda900390a0669f801c84bf29d400e42559706007211fca8f003908f6590801c84772edc00e42399826007211ac56f172908c65d3801c845b) (q (ReplayFast.packedGroup 6 0x11744fa465191ba22346a988da872f08241cb464d8cca0d4c21e46438f2a1f5231dc69f1b35134e22d841f0ada134c544463989662d4a31bc2d507b60fb434f86c88c5b100c1568845040515ee13e80a9006615ea2dcc68f09422e122b0c41508ba10e2156c3d90559150652c800289cb000403e448f89662e12046c183048e023219bc54106910cd625c8bdc82f705ec1fa85b88663100c22c80028097139413b804a821f0c0431c404b8096043a0bece9d02f905d61fa833702ea0cd20f4c40f08b2018c01980e913ca03aa087c63709ca07a4171830105ea2e6c48288eb0cda1a5c247832f06623294087890319ce214c50d86d30bf2158431689008ac3191c2038560891f2d04272438187020cd209dc13b00d105d60ba8ad883d313945a084e5021e240c31b82a5194a0b0425c88eb0d2207a44478b2d11f2103c24746399d5e168a247c4e5021e240c31b8bcb012e0f5a0f4c4e5058223ac652810f120618dc24782650d0607a447c448f89ca043c48182c111d61a4431b8ca509720a94247820504c623340d88273170e24142cd89010df207c431c86eb0c2e13bc6b5463983e22b640a486ea8c6f139447b804b01620f5a10fc41508be087a317c3f503020ffc2d9462d8b36233230dc6f906da062424146038d52187a151c401046108de0628d6700ca0a8a076c20b005208dc076851a89cb13942b0c60311e10d8633e866907da0f7c17780b106c2158421e44e589ca23dc30d88cc8c57163c102462989de13d41f683d907d6100c23a404b919a06ac025462587b22bca310c40307b20d340f28f1a8c3f10041de46038b3a2332272c4e50c06233210fc213043e187c4fa448f8b1e233207bc6a9053e0a7407b848f1b09187e0a4849087e305841f8461d89922bb230dc5970b1e0d3447e461387ba184a30cc30114c21bac353848e8c2f0fd4309c1890671072e32386490b5a072a308c15d1ade356a24dc1410935182e58280768c1300540754605884e11a424146039092012a0aac155119117d61f783ed1d9915462f78550871b09e4231838681d301a474e8185071a03a41af881e8bdf165c474414784f202fc032882304f202940a3452f8a5e34d22eec8250385174e00d89768b9b22fc46580791191172e03c899e8b9312e40c9445188ba105433d84508b8f05bc2a54173830a05cc03445c580021074549835b00f917061858dc28b7f271c37445b984fa028c19b833b023e050c56c45b78a2e120a2d9c3d90b57100c23945a9880618fa056c0ad111500be01788b28b4f290c44645a58bc21b2a2d1c3f5030e0ce22c9c4f50e91160e05483ef087115ee53e80ea8ae706a42f782db1391011631188e9008a38bc4554571880605ec22c84728acf212c40a884313ae1ae4346836a8ac7173c35e455d90aa0be2266c3ff11950f861fa866a87ab100c1ca43c782fa0304079885a85ef163c2cb832b13410bbe1f686c4852b035c1e34281899a30ca11dc565078a18fa10cc45b043104f613b82c1185635dc09e8ad8820b0bdc14e40d79dde035a07cc427075d035e06b855d1139035e6ee88db04e603e446d8ddd05de24a406b825503e204141b483e10ac608ec752824104ee2f4a082cddd03d636ac2b385d5020a1a9c140829507a9159e0f8825519b20a2a06bc8db05de24a42bd88f701ae236c2a5884313ae260c3458ddd03d61adc2de8567002e0a2a177cddd062615c4177835513050bbe21982091bba07ac31182ef1b56399c2ea81050ce215ca06bc27705720abc45e80d71221143e16a8170886716744a5442182ea10cc00142198806107c269836d0a1e000a0d9c219042a10840d942f9855e26f2177c1f105de0be435386a5020916061738bbe8aff0c3c21886e888a3107c228457d85b628ca2bdc3c711b6163c1498ddc878f0f1c4bf4579840e084c5ce4577856e2cca2bac66d16ed06260ba818900d106b654981ac8ae71a9c1d783bd084e0b8c6f3456f86b631ba2b6c67b083e1ba22b1c5d50bc604121e3c59b11b503e61958980817b1ab407c80bc86ab24a4137887b12721b3c2c7859b0b3a37744bf894b03d636ac1aa84030ac626042b883c7020a11ec2ae811d0a96213442181630f7a275c17582ed19722b34295853f0add0f1e2cd897f078e37722b1c35b07d631bc1e4846902090d562c78ddd0b3a252c2cd897f0ac626042f083550515158e6ee858f125209bc43d89390d9e15c42b6811d0a96158c2b74571856a15be14988f68adb163c6ee81eb0b3a252c6d5892904de21ec49c829311ee158c5458977050e041420c82968ac71a2c426884302c61ef44eb82eb05da349429581988abb21246ee455b856a0adc155865f122515660198b9b1659154e2a588ab0b2e154642489a08a9b00b4070454b84e62bdc2a58b4687170b4c0c08c2a8017100c22d821300160e2a2a5c27315ee163c0f5859d16222562263c59b13550f3e1fa818902ea131a156c41708ca26ba09cc35104062bac091c41b08ca25d2022c549130626ac16e84df015e0ab4332869f0d4210f44ba83cf0246049409c8044855b0ab450045499356000463c8001126e2a4c16a82ad0d8d1516102866883ab08340ea43af84120eba2a1c4ef06eb081c20a83748a831f1429344939b5a054a179c49305e506662498198836b124c0da453f892631a225ec4930979) (ReplayFast.packedGroup 6 0x25ea21bc0b1079b069c12d42db8d0a24ba0f1c3cd07a210da0b4c1e305b5012e0b4804a8437078c10d423783c608da29ac1e30c1503de0f180f68a3f3ccc025451d8f4e012a27fc5730095134e2fd804a86430c84025429b8536012a149c29300950b36166804a80ab078c02a407783c601da08dc1e30235038e0f180e2822f078c08b44a39ae2012a24fcdf10095123e59e804a88a72aa402543f983c62e4a1f0c62700950f4e5a8804a873b2a0c0254383978e012a1a7c7b3009507de0fb804a85c3177c02542d983c617da0fcc1f9009509260f1824883bb078c0ee42018402012a026c04d00950b462f8804a858b078c17042c38bb2012a125c5eb009507ee2f4804a83b707ec02541d7858a012a0d3c1a70095050616c804a82130b4402540d183560f5a067c2c3009502ae0f58b108103020445388e510922f82040c081135225fc0008a13126502064bf80011266239413b881d0102012c5a88be0810300044998081012e027c6bc88c68103078c1028001126609dc4728273073a152c1808aa3192a02cc0d8810912361a4415783d30fe21d6406880cf005205344aa8081118e05741ee8391131619c420784451b2613bc5f085bd0dd208f40ed408184ee0b4c0558333049602041c1834e8213325413b8aa30602239416086a903ae05040848cdd17c10e76472884307a60a941ce43d387a6172446343d3800224cc47282d3073b0e742cb899c873b000450e893287273434025439187ba082420f845b0426259c269435988c611e218fc691091d0c3e22e8a5085e719fc02542db80ca0c141c18612848b100c0188392835b061c13e83e1009503f62a783eb152618342dd8245035a077407e82150dd610ec6e642d78aaa248c49a8aa11569090e1f68415073506ce29587e282d317cc16b86ff04860e745fd415780ce224a041c083023b0f4c0a2888d02d2019c45586f1023a222c0ab82f30095055e03a8161045e0acc537411d8d3a0b7408e4099884e0eb203ac07502d1020e509889280eb0fac04188ab00ea224c04c815682b3100c1e7415795b60b540ac4099810622ac03a889307d61044274889b0bae26fa041c3eb0d3a020c27485d70c1a26cc3208ea5087606cc034830f0dd5020e34e83eb0d920b6c2f385d7075a109c18f861b11260fac23a86050d3a0ebc33e81570dd2225c4e383d908b6020c44e81e5071e3ac400a809904b10c7e2f385d7075a109c34e83eb0c6626ea16dc3eb14ed097620f856d08b6150204cc06711560c2c448825d138e0b8c0a2841d04d622342c7809911160b6401d804a8133051444e82a505f622a416d80990096058478642fb89721a445c2409980ce22ac34e83df0b36229c1d784090132109c0f683ad0bce0bea179c5e90af908ee2f1823a85d7100420f86ea8597105427f41a98352012a0ccc747009505160a281699e86229a0a2c671113e19bc0a28213112e055e2ce888c828b19b4455866f04aa127a08ecb690de236f477d40b59586012a033c06711521b3c44680b51e9102b653d804a80cf04740a283d315ee210c4eb884d0f7a210450d868b00ea0474336886d112a123c2dc8b851dba2b34445849d0b7a04ac02581570a3e229c0b4832705c60ba444880ad059617fc0268067024a0d6404487b282d319b418f851d0da9055e258866d064a0cb40b4851d0a7a16846cb412b95ee057c42189d7109a1ef4345866d05e606640ab832c80eb0c4c095817f00e904ae1fc804b072222a408e82ab14f6224203ac39111522bdc42189d7109a1ef44208a1b07f2012c345811d0cda21b444a8b85159a12742de815f00ea222c09582e305d2224405682cb0bfe01340928e3d08a60d62095c66d02561b520afc84114361a2c6c582eb02c501d657b884d0f7a01d419382e9112222341fc804b023a165c62f88a280eb0e44454868b0cda2e142548af71086275c56683bf07f2012c436889502a2057c29a85c30b4201d445143f9823a0e4445482b507a62bdc42189d714da228c56685d10b7a21343de88410fde1a2c3368b85083a21b444a888d198a128c25e847d08fe1b0c3338415156a227c1b283f9112d1b0e1c888a907a62bdc15a884313ae047453688a30d1619b45c2849d0dba0f644d745db8162200a1c8c5db06b6228c08e839119fd1a5e0f585448bb704741f6866d0bb61b0c66a82db1122012c174803b1119176e37a811d07da1b7c45186e1114e176c2f683ad0d2e1bca37ac11d07da1b7c45186e1114e0f64379c599112d1b861f58c6e8dbf33fc08e83ed0b22229c1f582ef0bae179c1d684170c491b5e5fc804a83a3074402540b59156223405a85e10dad1b762ce88968db30b6c02546d7823a22342c7859d038e225a03ac1e3023a19b44208a1b0da60ba403a80b1167917962f2804a8d870fb436543bb880e00cc1ca433793ae01c45c286bd171e1a341dd83368d83136c0dd417b893a12e446182d302f51afe2728ddc8d77100c22c83cf0986122400146b18656255a355c5971cf6084c4c344c38806130a34dc68b02ba13d46ae4697882e26ba34ac3d107591a1600088a28d03278c025467f86b6292233cc2b90fd51536336827105d22e1c6f3849d0ac1030606080a30a9919de27b8ed28cd70524551465f8486012a148c2270521086e5bd81dd043607d232ec7a305dd195e2e782f88cab))))) (q (q (q (ReplayFast.packedGroup 6 0xb4068405d80c615ea029c2b50ac5012e571804b005b00b405888bc8097012c459802d117a22b41378ae51086275c0d4849f1162096c0aa8b5f0b7a2834025802d117a06a445688b3093e22c412d815504de2b9442189d7054a1a4435c849d0cce288a025c02d117a02c4459805d15ca21343de804b115a06ac704825b11160a94029404b91660174459804b11920ad40388ae50b16231c076884313ae00b445e88cb0252100405a845103b2100c12e862c816b00b445e8621016904a601688bd0cc61a2435b835d0b7a2cfa076c84313ae21043f788b30096232415a802d117a01c445a82bd176612f4463849d08fa11fc046866f005a22f445f86211c5222da025c071005a0d6c25b86e100950236058856080bf210c4eb884114361a2c336815f17660bb429e805f08fa20bc30386d080e322b42cb859d118602ac45b4045882a0ea2016cae9115a231c038826b04de09cc459888b1592011411f824703062fac0318061054a03b420489f1005a003c04640ed81da17340be859d116d01c6463804500e2165c46181eb026604dc46581f10df208ec094413782662b9442189d7008a0a4c07688c9040a03c413b81b1026e22c40d58b0a826f107413f82af03862ecc0c48617093a091c11f8134826701141498ae51086275c4208a1b01da2324171830111961a2c33686d30bf20bd45cd88b1048e0abc17c81c30b7a0fd43204129877a0c4435388ba80e3231c45983090002222c07688c915ca210c4eb884d0f7a011420e855503d60a4c15a8d3714ba08f4012801b05c604a4465825506be01c41b78cef06d101c602288cb03e22b9442189d701da232403888410fde22d445b828f117e103c3388443066e12b429740ed915a03b40fe80011116212418441238d321fea076c0ed142622ca076c0011c0e222a065c0ed1086271442087ef0cfa07a406589c717521ba413084ef1dd503b633e857e8197210c4e288410fde07a403440b58b1a22da02ec26f1159012e2c588c6808b163c456403d9d7e23a2014c03d03f61b6436382f3005237742e2869f0d42198c1ce804b075900f60fd86d90d8e0bcc0148ddd0b8a1a7c35088d100963162014c1fb0db21b1c34f86a11d0e1b5a011c0230052059c0ae805d126d00a60148b4711d100a6014898302723b62014cb39007a000449b83f5005201144d68023029a340c01c89c5108604ca01ec8cb000202d449b40299672032c01e8983008a26b40118029126e23a42a5884307ea256405a84e3119616f42f2809f032d032e01e8983008a26b40118029126e23a42a58843138a0fd456c8b3912b2100c05a88cb0072263c22d8420816b0fd41c5403d804600a449b81230a9e17540d5856b086a0f5a014c00102b613344c140238c4623a40148023135a1b642a480ca804700f405a80230266212c40a884313ae271447484b10a4a0ed41d886bd0d6a0a9432984230197260c0768b46807b00a40658983026e00f44d641378b3e1b640fd8e7d15261b2a01ec0cb1306008c01481331086275c09b89a1007a355425982a5169a0f3209bc02911d2163c14940cb8c46008c01481331086275c47480010a9224dc4d684ad007a26840d48392816b188c01180290266210c4eb89c5109a1ca44748273128e02d4293852d0f8a1eac06580010a9226b425685970a662ca435e86b5013e1a4415d40ed805202c424740cb804600a44c180ed0196066449b40cb91d209cc0e680ca81db00a447480ed135904ce2a988e8816b00a401188e9026626b42a584a11086212c4e289d7102a34a429084f10902263c05a89830002074c60c8937012e232c13b81a716b902d634182a511d2152c4258273016904ce01488e90c4615244c180ed89fe2d1a05ac0b5012e0f3205ac415164e2cec22f8958805323a402289ad0a9621343de823d126e00a402eccc3119500a60118045135a23a42a58843138a12cc4eb82b90d72194c60c89830d7a16f42f78029134101162f789a111d2188c2a485e1130600a62c7859d038e2562011c8e9168e01144d688e90052152c42687bd047a24dc394802302722564284809701a1011617b88e88053008c01489ad07d62a4c36c84ce8053066449b88e904e6152c42687bd008a232c15b832d0e52008c02e898f0d062d1c011845d11d209cc09c829312b207640148e4680bb23a4115854b109a1ef415b8cb91086275c69382730aee251c44484410ce2017428d852b0d222e1435b84bb0a5a170c4d08621052616344ac405d85c6213439487bd10821fbc4748889190204cc09b805d123e03b4222809703ae2564206838307b2048c21c4045804623a402289ad0a9621343de83e7126e08f40a080b4847b0ad477b40239306000449b83f500460e2c465402391d2188c2a489ad0a96210c4e2884d0e5209cc04f84b91abe2c9c06a8429131e2564011834308b60f5204ac3fd012904e61ec840306a23c6c156813915d625d40f285e3047917a6295853e85070a0c2b445df85721a6a2ecc6a115b5172e2e589a08b771b3c64d86c1075916e645480011301168644b80011295036e06d84728afb0c0430c866b0dd5072e04b8b26813b0fd40e58616800b027c04e8275000a1e722b9c5ed082229da212c469124d0e762cb839d125d104e209809d084915b60eb8109120d1506509899e812302445d142db85b6) (ReplayFast.packedGroup 6 0x1842002c8d105aa239c16088cf05a600b408482a5111a169c03d81c310b21fa4002858511c208d4337803d11ba010450f403d836e1a0c06e40058386214c50d87a1111a12e4468887111a600f446e80a1004619b4666887701de09d4677879b0f3e08fc171853f00d60a84294800505120322050c8dd036e223201ec1c310b2283c42987ef11a210742208671081e1a1c01e805506de169c551827501661e6c22387cb06c501ee2d3888d11a20b5447382c1119e0b4c01684b902120a9443888d3148a01ec011866d1766214c42c87a10fde1fa450780a10a1a08fc46e8061081e1a1c6af81e90826108c13a800511aa1e6415083730e9a0bc405d8b8c81430284060c58b11c9028605081e5046a116412240a1804619b434180dd0469023e56c85a280f70b541698109021e239c01684b911ca05a4037885310b21fbc3f4807b036e237203dc3dd0ce2103c2c885990846162c47088d5068608240f5845903d203a4544820f0672085c0fa405793ae236c15288e10b2a015c47382d505ba234401684e5004601ec042c59111c901ee37888e10b0a04e202bc2a5095a070c35e88cf0b9e075a020c09701462e8c257802c807f00fc46d804109ca072400d40418042008c33e8041005a38bc0518eb711ce015c03d8a1f010a360c467408591c209fc2c2811701820c6203dc0270945015e05182a5056a2dba020c04105660adc5e088e68083008c01f88db0042010446e846308ce2cb40b084af11aa0b8c2cc832700ae239402784ef11ce16342e286f1075d0106011803f11b6008443888d30882010422c805586d20552020c40f0ce211042388a8b02c212bc1b78841109a210c4258a6f0bfa1fbc3de89c5102a0c9c2098525041619dc69183b100f61f1438a836b0a360d241268122807f00840548a3d08da0fbc230836911ba023c152887111a6010443088cf1be600fc0eb4041854a21c4469802d193a38bc01fc12b11cd0086189817f010a00fc47080210312236a010c191062605fc010802d0146021413584b5004619f475b80a1119e079c18586a9067e170413d831901ee010402a83f302490286189817f004200b4042819111ba103c338803f11c238bc473827110e2234c15586910b2a235422c84ad16c2070c2ee88590aae196c127824d0141064601f88e1062605fc0428467035d00fe189817f004200b405181c080430214189817f04e2008401f844108ce194425a808f82aa008a01fc31302fe09ac04788db015200fc04788db062605fc042818988da341a047c4b500460084042831302fe023c22c815591aa165411a859911c20954472408f883a2374042831302fe11c4047858502a9023e2578161096a008c010831302fe09ac18c808f0a4a0fa418c8033071e029400b8e08823b1fa47168422811f00cc257840f102227142028423012e0d0c1c7840711ca164401fca1f11c10086042831302fe09c4135887106be047446e81e506d219c4102836f08b211b40b088db096a103c2578023063201ac01088cf007e239c549808f09de1c94221408f862605fc46d84b500460814047415590922382047c84911c2164403888e50de21b92010c35f152a0084059821d171a102c3f78b7c807f0adc257840f02c21a4467385dd17961124429885f10ba13dc3f787bd102a2e3429280b3011e0ec4132875305c61f84294803f06510476042831302fe09ac23084630d061f442338b2d0896113446d8161095e23540ec82e3096a08740f780230816233c1548bfd11ce339c42f885d0f7a205419483f10a4a089c47283e90c8e1b6c2a24089895e1724408852506f210a2042c31302fe0294042826b143e3c7a042c085040a0c4c0bf814704e209ac0528031070e287c07588dd0ce2022401180f300fa01a412c8e03097e06c4013811904c6064418385f505890226189817f04d60294042803101d60c640448259002e0e52042c31302fe09ac46a80a5143e121200ec3130aaa16442ca858511ca2354102815511ce06240118401003a01c408e88cf044e195c42f87bd035209ac0bf831908b206140428609077506a647382b51a160b8c175811683130554473859111ca165446a84030aaa35ec33686bf10b20f645078687062605fc0afc0a91c12005c018839482ab164447285950b0a0c4c2aa83eb0019047620182a281f303e401140999baa3162006c8d111aa003416e8e2f023a000406b80af09be193451a400d91a2235401680990cca1a7c2e286a101ae31641a985e709b6003204cc02911a20acc10288d50132035c0aa81890bae179c0af83ad0992105c03f8545119e36b4058846d0a6a05fc1c48049032f08c4011418980521b1c36282c909b6132462c81ed04360e620afc2270bae179c1d684c9082e02c45798b6308da23744ff811c82ab08141f6840307b20bbc6d684750792179c1d183ac813300a415988d5083a139409c802308060e5c1d783c90bce026209cc8d50272008c549825f050a0ebc46882e309de058451088190f7a0c341488328827310742728a1311a103762ac83c681b70fb4177865d107e03741e280da826f11cc6d2800282670ffc01640238aa223a44558023098d04a61ec81590b5503b6208851e8053147401440d19af200b205accc3005901c62c2859103e22392031c2b114d500b60168ae28097163412a402d8096)) (q (ReplayFast.packedGroup 6 0x1d40c284e90905012601783eb009216ec14a40498d3a0fac1d7802f0bce0eb434e8295082e0d8201fc02f0d3a0fac3708573084900be34e83eb0c1a00bc4dd40358b42248a017c9b30bae10ec0dd402b805e234200bc0af0059001e473888d000e005c135800504ee234400081cd11b627ac0164017804e09ac011887111a600fc008c2b50255001e473803f111a09ac00081cd0055001600388e509ce001c472800511b6162c2c88048801b017411f40078022003400388d105aa00d4081800511b602c41eb801719ca002421f8417072a0f04253840280230044003803f84ee2342008c8d50b2a238400280e711b5003600288db001a0f6411a800511b6001c468800d07b2235424282770021003600288db000e234413b800d08be23542ca88e1046a00460f581ab0505003600388d105aa239c152800511b600d416088cf001a2234259869102ba28b427788dd0d36008c00888e10b2201c41f188e48023001c46882d511ce0a9400288db006a0b04467800d111a12cc46e869b0046325423b869102ba28b4277834d0b1623941b68c04801b1a441f7846d08c212cc46a88dd06d2018c4298595143608d402a88e103d6008c3ea85f9040a07ca003c035000a236c152887111a6008400688cf0592075c4738007002222341f7846102c212cc02788dd021a19c41be8687045217442b34011807e23540088484807f00841ec846d039a2232003c00d119e0b2447381d7006a001446d803f000e015c25980a90042012c470805310b2283c54588dd082a0d4c5ea4057800a236c003803f001a233c0eb801d11c2012e0d580a6800f00fc00688cf0592239c0eb8021006a001444681cd11b60074470834d06a20ab4003858b03ca23941018aeb0836316201fc8d5001a233c16488e703ae00d400288db054a1654470801110922232008c8cf004221c446981cd02b608d40f58011004619b45c38af702c629bc25484bb10860bb44eb853a80231aa418581530c06237409389fe801b001446d800d00221b641f6803f00221b64006800511b6239403d88d5003a162c024c34d11c100fe1f5856f0141004613f8021062600d4081800511b6239c1628011009215dc01f404991ce00d40068021000a236c3db87b913ae283c0318687093a19c404688dc8023239c0068021006a001446d82e305d2008c33e80110f6e1ee44eb875b141e018c343849d0ce2237420a8cef08ba107c2b0888d08aa025c0ad8c4a802309fc189803502060b1400288db007e0ba4011800d10e2234c01a88e705ce0b9415280210092237433886871086275c0da88e508020b8c33e8bc316be16f442687290d222e1424e827f0626040c162800511b6056c4ff82270a7201cc06980d50166025c132826904a207841008011087a10fc333866507b215ac0de861e80930ba401182e304fe0c4c01a8103058a0034010800511b61054677845d08a2107c187888d004e02cc0ad80490d0e012c42680971b3d012620a866f1502048446a859511c207ac1ae8c3f0ad6078c62c400d804200d4152800d11ce0c7c02781cd0ce21cf4446801987422372006c049004600644708d0706de238418985850b222394378800c80330124011800511b6015c220805506a20064472858b0699006600c85e10d822bac03640578092008c34e800511b62374058805711aa166411a88e50de217841cb4057882a117c6d14049804200d4152866d063e239c02486d88097001446d85610836119462c804b11aa08d42cc859503da239434088e0809710546d188e10b22161428588e4807f223405480271c1100d601f88dd0ce200b416988d100420b7447381e7193a001446d82a511a61a1c42088431436275c01a8023184a0ba42ba84fb097900fe01682d311a200840f382dd11ce001446d80af193a0a9443888d3007e008c2a6812b071a223201fc0050057236c01a802c800b001401588dd0002223413c803f1c1d00ae0028021054a19c401586d9193a075c47382fb119d00ae0028001111a00ac0108a8b108610744248056805700ac473841d054a001400d802307be1714035809d11ca012c050c01d11c102763388001111a107400d802300422a2c410814d04f2032a035c2a5000a110420e801b00aa008a025c41d054a001400d802307be178400c857308d203f462c402b8ce211040028001111a1074152801b0046008435786871086275c025802d03ce0b1c34881b9022e2e14472849d080215c401588d4809719c401086871086275c4698441083a006c01184b900de014c47288e1066e0dbc015c3690095001615288d105aa042416982c111ce00b446784b90d22001404f8db711ba01ac04e802b07ba0e4410c80c0805702741b7806b0d9e027c34884b902ba070c6c0819302da28b442f864f0eb2210c3b88687029e04441358503006e2a8c40380b30e5a00ac066409d813e235404e815d03862b04044409d91aa01ac46e841f07ba09dc1808c950dd6088c5e98613048e01ee2cc88e480d7027c34884b9004619b45d981011b021e3c0c9885304d6103432c834310ca1e8408a80c900d6235411a834505fa2382035c0231766217c3b8866d11ba0dbc035845b00f623942c5829903d623d203dc45b0d060fd4201839508422b6427080f5013a191c5cd822301e101ae0ae8111021600dc020c12d0a32) (ReplayFast.packedGroup 6 0x17e2c7805e811b017c241408b87ea178c04a83fd05162b641e783cb0a2901f639a8c02801b0fd406b819512ae07ac340866d180616f403d8af717ba157400684b91216225c016827d1b0501ee1398849112d017e2458039891a1512019c00b0b1e02aa006c843138a0fd401c400b8b36165c2c7859d009a25444ce892f001a0fd40198ddd0016017c2a588a309861aec738823e80bf261c017899f12a205641fa8843138a017c451803980720e2c016405f930e00bc4cf840307ea11640bd827d000604dc5d18149174100ce011899d005e267c201815907ea18bc1ec85b3005a000c24e8465108a197c15c8bb310b2283c2a580e5114500360118597009a24bc00680331bba09cc2cb866d0a821a2c65783c28067008c006827315ee212c40a804d0b2e24bc2ce895107ce00b4165898709ea3444045899e801b01342cb892f0b362674451800d133e1bfc287400d809a165c49788a30b3626742ce89510b1e008c006886910ce1f3402f827d0cda12b401e823f130e101c019840f0cea0d7c08e400d8d5e01342cb892f114609f42cd899d0b3a2544011866d0b1e00f4006823f130e377407982471bb2172c1718d9880bf25ec006c46d001901362ce858f0b2e166c03d807d12a224fc4ce83130046013c137809d133e023402683d90806017c48b816f0141017e4ce84030626008c02783d9015a017c050c54b02be019a02fc2b50d1624fc4408313009e09bc42688430f7a275c52e815f02361adc5d988a3077e32e402f404d8626013c49f88810cda1a1c760801102de00b448b829b075a0d4c12584dd009a2e5a046c023133e24fc440866d04de0c4c05080a7095602343438ec1002217e40b7802d1d4a245c356834e814f0c4c011804f082e24fc102826f07b211946d68755163602a448b85c711450286189804f082e0eac1d3899f0b7a0b6405083d90a09028649f8313009e19b43438ec117ba05bc016849d122e02bc0a080bc813b0c4c027899d040a02740588353160902760178313009e18a4336826f1e5602741b3831d0d3e0d7c20684430fee27f43de8867184a245c05682cf045e0434016409d86263cac017804f04de0eb41a984db172e335448b8c2510c221ac01687bd1892013203ec59b0b1e16740f5807d1622255203ec07d0b1e07ac588858f0b3a1ac203ec02300fa008c345858f03d6081403d84410cda1674137834d1cc20da40f983670bf2016c1d684171636242c1748f58811b1a2c33686430d0d021e2ce8e61005e255a03ec59b0b1e0c4c1aa808100360ad4149407b8046166c2cb858f0b3a09bc03d894d131621f44c3893b03d601f44c6855b0ba60d4455a82cd15d6178c1d68011055901fe265802c80fb163c2cb807b130e166c195898a80f7008c2c7859b0b2e1674189807d00fe01ec1958e6080f7163c2cd8313062a0d54000808300f6020203fc2050046013c4a8899d082a00bc22f83a906ea087c06184d7002a187203ec0230b1e08142cd85970b3a09bc189807d009e25444ce899f082a0a5c22f850b1146087c0e685791a2e00b203ec0230b1e01f403f821306e101fe011807d082a163c0f582050cda167473082930a8a01fc48582e9007501fe405805b0d5a0eb203ec58f03d616741898355003600045fb84fd00f6255c15a868080f70a5c20c877706c901d67308e7b0b1e08140f5850706d20d9c02d83ad082e2b9a038c41b06ad015e2dc8934807f11bc1ac402f805e00fc35083eb08d22b6a017c03f0d420fac23486c9005e008c2b7805700c2013a02bc05707d600fc23486a1050200b403f802f0ade105c31280230cda01c4497891705d20e92038c02300e209c457b884d0f7a30d42ca890a80af00fc234807500ae105c2c1405780ea00fc1f58469005e008c2b7804f00fa00fc1f5846900ae1654491840308b211cc0b98585098901862cb800480af0fac01f84690ade1a8402b86c50d9218f4239800500c201d4036c4591cf501861f5803f08d21a843648057000a01fc2b786af00c201ae2d98e7a80c3031c15f405787d600fc23486a10d920fac036803f07d611a452c802f004615bc0b98217000a015c03080a90ea901862cb804e80af036406f826080a719b4537403f80d601840438a59007e3cac02b83ed07d619745b886cd00a601cc03680df01b501ce1318265036204ea036c08700520b74124806503150186035802f007e3cac1f5805707da19741fe84730906117428b806500c2092436b406b87d63cac02b865d07fa192202bc02f004600fc02b804f00d60eb427483eb052a139401f806d00e31654491406d87d600fc01483fd00a600bc31f8649042201b422d824900c2021c2db406d87fa0f94289406b87d61a7c36383eb00a608341cc8641042a07dc16481dc80af0cac029c0530bc20fac1ad86c700ab163c0024053805e0fac508840300a60fb42d983d9073611d412180b880a700fc01780230b0a013e49784e512f500fe1f5803f0093175c34f89be807f1e2c16a8499075900be1f5869d007e2b6c02485e7005e1342024cab1007f012401f84110375012e468800111b501262f3803f807e00bc34e83eb075a109c23484ed009100fe017803f084e1e2c01f83fb037500fe34e83eb007e1024024c67d0b7d00fe34e83eb1602012434e83eb075e00fc0d24049938e0fac01780490002))) (q (q (ReplayFast.packedGroup 6 0x4bc2f2818f002a24d2004c46500ca05dc2de849d005e002403b8015018901de5ee89808013119414a806502ee16f424e802f018a01dc004409380020232032c0650302024a07ec15b0265030608a811115b1024e3bb8123080601c434a86470126091c56c80fd02220452049c2c30326163c03882c30b6216f424e802f01ba045c1718597133e24bc15a80930181064e4708191803a2342091c14b02461dda0c0c489091a06020c2ce7b11c1035e03e80d70239056603e80d70ca9054e06a815882471234244806503010026004827700aa05d203bc3f508060194323832f0019005600481770b7a12740178bdd13d9002613b83f5001201941e8802f0246191c32f801500ee13ac0bc401583560dec00a83d682470fd431e845708120e12078c27d0b4500260c885af0b6209dc102854502a610bc216842b04b200241ea836906cd0196032827700ca09e407841138d7e006c15985e481e316b4318817707a216f424e802f075a119409e8295018a03a4337805701e2224c04f8dd30d0d03c6074866f02ee16f424e82b70dd9019601781850326019402b849d02ee06143188193052a01941e885ad075a04f408982b9005e16f406280e90cde1bb2062c15700020412032c1850b5a03c40918065044a088c10881951bfe0312091c0f10b5a00bc1e8811305b20eb4245848d02461a5a0cac123044a088c13040f18c6a03c20c9c5ad03230f4428041858b5a0f4431881850a020a520c2c3d10b5a064420e83d1005e0614089418f8566006a089c1130317042400641138bca063c08980a9147a076c70441138316179401785ad02ee0f442de86bf01d2044c337849d0d0e210c4eb86bd056e064609e83ac831717940bb85bd093a00bc49a818b125d063e01785ad02ee0f442de849d075a119416d818f126a062e5ee818a831f1afc0c5c58501d104165ee893481fb041407e806881f301c40b480f90759060603881808313228c138892e81e30fd407983390c2e113c07881148303035408e417782ee06041358188817f02fc6d94189830e06241f7818b0772023a0c5c3ef030e1a4c5cd418987ea0f4401781ad02da06160c284ea8303008446881810bca066a0c0c02111a200bc1e88189124e0b64246848b0301062601088d10baa066a0c2c02f109201da0b6c187025a05d419d816d15b105de0bb816f82de05fa0bbc17709161234017888d02fe00340848077030318ac334858f03d505ee06a80f3023505de1e8802f075a05dc275817f02f304b400641778b5e16c42ea826b02fe05bc44688a30b121514215842f085a096400483d519fd05be1398005001905b60518b8904a505a606d80d9075905260a4849a824b19b452a8686808b0114092837482c724cc0178934819b105422e80d700fa033440b41598112045a011c0d30112008a092c149024905563348c0f053d03ae01880a301d5007e15c801e8207040c0c5414f8206063a08fc103090d00b608f802c82830504016413d88d600b208cc119005904ee0bb802c827305e4016413789be00b2096c2d30059028e051802c8257137401641278d9e1292092c6cf0921048e36781de82431b3c28b40238dde008a08ec6e50045046e3748022822f1b9c01141158dd6008a088c4310045043e1ee8022820b0c1401140fd8606008a07bc30d004503d6288802281e70c0401140f18c2a008a077c60d004503a60f8802281cf1b8c01140e58df2008a06fc6f100450376104802281b71a9c01140d98d4a008a06bc67b0045035633e802281a71aa401140cd88be280a065c5810a6d0326256817a81870ac418f401f8002007a053c4af014d01ce1028072803b165c00e400b85be002a060c26f14b902f62c786aa815f11a4057403f8aaa00fa010c26f0041006e00d808c81770f7c01140b984ee03c41c08264815f0f6c2ec40a7813e057408840a18cda099a046ceef1bba07ac588808c812b0b1c016408d8866236a045c2dd00590226185802280e31004011405b855a0f641a88aeb075a016c333807080fb107c011407b99de261a03ac02304fa0c0464a81b71a72238403a857d044629f419c8ad917bd01d637c8bde80bf19b43388023036e261a020c68b095a1ae442e88150cda214c50d837710b21fa442f87710f4233341398d81013e057432c8089021603240204059824a00b2026c1a71c1100f6108822103fd00e60d983f6806709f401e400d84ee0fd426c400b8b3a163c2cb859b0016003401980390d62398201cc1eb156a00fc1a8822d03d6004c20b8039087900fe02c8a41135100ce2c7800b001a0d340068023009a16742c7859b001600fc01980751cc20fd40f5866d0d02017c11c85bd0aba04f448540758b3a09cc44b83ef00e900ce2ce800b006601ec0198e61004616742c7800b001a07ac340805f047216f43368e0d0aba00b458f890a80bf06ac005403f83d624cc16b89230d5e0d4411682cd1b562bac0098927055a105c0158bd502fe3832006c00b0b1e1674026800d0156248a006c58f001607ac2cd859d0102003458881950046255c345894b03d619b460185bd00f62f6a006c00b0b3602040ca858f03d61a042ce802307ea035c0198957001a25340458c0300fa16f42ea805f007e061c0c08897005a09cc19a403f88de081c1fa808d0c6607d41fc803f026a0b0435684090209) (ReplayFast.packedGroup 6 0x3c49784b31c1a01bc072899c8017002c007892f142a0b0448b812d021200c433688e104e632f4080855d093a25ec5c5858f025239ea018c8e1001e24bc079800b17c2163c08380e90181002e007892f142a0b0448b8691025a0a94259815d16d628b442c84ef141e00a40bd866311c209cc2c78a8b017a002a014c00f125e04b40848e0d004b09cc470402385ea245a00ac0f301aa02e2007c015001e0acc011808d0062267c25c802501c62164507802900422a2a014c015001e008c0468031133e009425c82b301c6217c3de831305b6261c67788e100422ffa012c8e1001e008c0468031133e12e4189804f05b60054159893f045e09bc13c8089005233bc0598987063619c45458b8514de210c347868d02c205444eb80250a5d00c6189802305b600c446c891680630084189802305b609e4018898711c202941c384671cf500c6189802305b609e402780d51526023400780150ce22a2c42687bd11c208bc01d810d05c602ec132811b016613bc18d4023804623842ce89510062261c0588b62806300c445188e1001e0054159822f13fd00c601180a911c23824766846d1cf5008e011803107de23845f08e7b0806057a018c02308ca106c1d683ed133e127400a800f05660c4c451818902b600c40218169009a261c3388b8510421a444ce8ca7122e03bc0a9404d882a19a40f6858b0b6a329c06b4043801e0c4c0c4802307da267c00a849d05662e1a018c31303120acc5c380d48047008c470402981aa02241324023801e058424e80151e3209bc3dc8a0f0046228c0548279076e2a2c4c3402382c23c643dd8815039e267c01c8521152603545f08abd09de037c04e400f802a0c4c01188a305b62384136822f00520ad4007849d00b204cc03f812b0086163c1d6899d14de39ec1438030801f00a400a82b511c20c4c1178023114609b416d80fd009a15844c386710d0e166c537884d133a05343de800f012a245c6248ca700d5003e007825a809b08bc13681671cf629bc5b180318ce2261a014c8e10626008c16d899f00722a4c04581370d92037c5f0402391c239ec01480d5004500a600a831301fa00a415a8279003628f423684bf023203aa014c99f0116380a011c36f11c20054189814704f2008411780fd11022f8455e80e900520134236845908ce02344c38a8b0ce2210442687ef0f7a00c407080b3190e2e34277836300461f2448b82a70195013613c80ea805304ec03480f700e500561898015028203f41e64015802a00a40568916805301344518029039e238400a8063130e041433680bd02b1041602688a30052018c4c38691004200a40e7801508ba105415b8af3093a2e12031c029039e0adc470867113fe0e942cd822705d2041c4ce404d802a02a4026401580520c4c04682db009e04144ce81110282075c25c891700c6217c42c87bd141e00840a38a8b130e33bc17180f70e7a01a403881730812118c00a41118626134c16d410780e239ec55e8403032d041618982db04f200a40828917020e04440a0832082230b8c155808d0972018c42f87bd00423884470410786260b6c13c8029020a245c34882ab011a33bc4c386710642050425c80211709041618982db03ae134a014c3130052041405282da820b02c4014c99f007200a44ce86d904b6166c1cf40fd8146005c16d40e78146380a014c0df005102861a883e0813b03a408e4059800202340b380fc80a707cc06b8368808b16142cb8a8b0646237201cc0210e9600e402280530d7e005c0458137013a335464c84171e563a02007c00f00b1027635f81370cda0c4c07380a112161a1c420884d14361ef460a809d129a06fc0ab409d8d7e005c0458a91054e0f32029c04500721d2c0298e7b0139039e0178e80813b19b4740802f090a242c76b868680a701143a586bf00a602b464f82b31e0a0c940178ca880a700e473d404580721d2c35f80b1008a027446c806702b60b2412d81a70566028446a822f00a502862ca859d11c102761748d40808b0ba417186bf0c1e022c00b825b1c0604dc351829d19aa07e45de8c9907f2198420a823704d100e63a5809d007200bc2cb808480731d2c04e80a101ce019c1b786bf083a19b41898af702ce2104426884310961fbc3de8729103620543b08045088213d450583410a460ecc24e81050d921b2c09385bd0c463cac0fd847b082e00e400b84c104b610f4400819f068614c42a3855e80730434782859304520bb401c410581621932022c0e700ce2bdc42687bd0d7e011433286a30d3e1a841d6835309b60d2c21e8913186a005a022c09d0d7e2af4083845f092615e4022409d91c21afc2cd8abd059602744c340a181ce019c16486d9011600140ad8f190f6a286c2cb8917014200bc5f040a1814213bc17486bf182a261c55e837481cf1afc23680a901ce041408882c9011600140b08f190f6a286c2cb891704f20e1c1748c15130d044670a86be820b135435f40e78d7e02a436c8e028137005c0a083cc80cb0f640998d14807f061c04d40098012000c32284890242039a00ac07d000500260178623001201dc01f874a801301940bb85bd093a00bc232813d022600241fa8104801301dc004806508ca04f40898489005e24d400a8187066101de03281770b7a12745ee401580ca05dc2de849d17ba04f42328065005e)) (q (ReplayFast.packedGroup 6 0x27c0ae82730b922f42007c29501ca3982006c00b00860034046805702ae05fc25c809f018a2bdc5c38843057227140d38038801b003445488e7001e0184043400f84e6002c4c0809f095e05742ce8af7012204944ab884d108626341f48729138a084c023400d84ee018c00582b9001e00b425c8bb310b2283c0308af7006200340b786dd000900b614a88db07ea00b2007c27700c60ae40058d5b1c1a216442e87e9102a003c030803f04e61b7201fc88d11aa027c31c83791b95003e44e800f11b500060248000803700fc01d40018016006c05a803b000200f601b802d8b360202000c0b502fe002c02b808d008600ac2568001007a05141bf802d0d0d006e024800b016a006c030803f8b3a00d201dc04b1119006e468804b00ce00ec00d403781d201c401b8403007e013407c4037806e010c074807100b205a201bc0dd008603a40388052806712bc021868705720dfc016c7e70b7a0d0c01640319cc2239473084e6804f00c41d68033004d002e0218031001600da001c0a1000501a634b800280b7016c001406583a2000a031c3d300050186055800280bf18ec001405d86b6000a02cc23b000501462d28002809f0ab4001404d83aa000a024c8490005011655a8002808707ac00140418526000a01fc1a1000500f627e8002807705ac00140398d66000a01bc569000500ce168800280630d74001402d8aca000a013c56b0005008e2a7800280431784001401586a2000a007c2731c19002e0d580028013336c001c0150006003c004800b062600e435f81cf056e055c6ad859510b2283c010859700750056013819c8017002c016808c8017008c20e800a800700242cb8015000600242c8818b11c9005600a8043001d00560118014805b000c04d40278006066200ac005000610da005c0030016009c1c9400b801e1afc4684003805a005400480330b9e00c40078003018e002c15c8acd10b2283c0b78af6801700c40bc803680070024684814b001200cc0078031006e0fd413e816d057229b44298a1b030e19b434584590806000c2778b770da20b8c2fc8175001616240024037801200c42cb8190806700c4007803902c600cc04089a907da18dc16a83db015e2b6c56a86cd0cca176a019c009006200bc3004031802a003c004803f006600dc15c8d5b0b2a217440a80310bbe165c2c28d1111b623542a188dc806300242cb8030806f00cc004803d006e165c4738c3d0992010461e84db18b1010637f8048806f0a5437f8980806300c446d4033807e003c00484af0066057404f8595012201342e7868b0572356c0d18679145a363c42f834709f21dc4053810b006e01041fb805102c900ce0048597111a002401f804d0572003c33685950b2e011420e8ebf00662352026c0450012284c3004045801e1074021c6bf033900fe05a8043007e1abc004800f011a01140bf818d0055011602280610011011600b8e02808700fc05a800f083a1afc357802a807f02d401ec00f0072067201dc04511a9009607a80fe801f008c0078019800a3112007c023001e002454980050b22239406f86c70d9237542eb8c5909121614012400f801e0064063802311a2239c0258005000e095c0e780168033006401180318076223200cc00f0012023401e814d00462344473888d004200c42e782b506fe192c3388019016d00f60ce8021033a023400780090046239c4468279028e00c42e782b50b2a0dfc46a866f0ce22a0446e801519de00f40be403184f200142c34015801216446f0400f801e043c01180050029007600b8064801f002400780230321003e011800f111a012c0028436801f008c00788e7152602ec00286c701da00c4364400f80462344007801d011a00ee0028e14803b002400e80710109007625c82b7001200842c888e50b0a165400e88d4806311a41708c58805b1644004401d880603a42d486470b7a01dc11389db029a0072014c07d019a105422e84f300520eb406d8465029211e427681028053036407780d6803b11642d5400f8012008c468801d0046003c446804b002e00141e6402581ba0272011c5970011003e004819d003a0504269400b880616a403b813e8013003c497854100762384007892f0016228c011818707ea00a413e817117360bfc197840900da00fc0048472804700a4007892f004600b401482e3004a1a2c007892f0016228c02f8b6b00620612016c00f125e002c45180cf001e24bc014802300520b8c012868b001e24bc00588a300be09fc1578185005a2ecc018c85314362a640198986805b002c45180a3001e24bc09c812d00521274064802d12f6050c23680fb087100a6012800b1146003c497803101e2010c152800b11462384014807b0016228c007892f00f225ec73d846d00b9010e00588a3001e24bc018827d0666060c01440318016228c007892f04822b6413e88288053002c451800f125e2af411f40258016228c012800f00ea24ba012c025001e24bc13e808f01aa02fa012c00f01e624ba005c00f125e09dc005401381a6045414e811b02620372005c00f125e002c00983f50075004e00980250052003c5a0892e804b004c12c80d5001e24bc0798265012e02cc6ca815d004a2c5c02140138026009400580431086275c01881a68087002c007892f15ee039401dcbe111c100c6007892f01a2) (q (ReplayFast.packedGroup 4 0x349c01482e3000a234c00b88cf0aba32042f440178002000c06a80d31c9a0cf200ac001000e005411a400f8002001c00e8234800f000418b80070022073c00c800b11ca000c473800501be003a004c58d112d001e0008009002e163c002800704ad00560d38015009e0f6403280b1140e009a00cc58f00010046000800d1dc1000e005800100062072004c08b0011000e00680010006163c01d40038002000c02d823480070004001801100ba006402a80508033000400180110042136c26483ad0046011411a4011838a0002001c00d02ae000c0b381cf04e22bdc42687bd0e521d8404d828d11a60042001c001001a1abc0ab867302fe234401586871c1a0574061884d034e000c2b687291246072c12d401391ca00bc473400f80ba335c02f80988013005c004400d8002163c00c400b8b1600060308001001600bc018400b80020184006800b14260174034840d00920234041817f007627cc01a400d8016284c04580e700350006024800111ce018470b400180020034005800f002600dc040800b0b3600ea009c00b0002003c01d800d040a010c08f814f026a0224069801f0082075c229849502aa125c0128012803f003c0bf800b011a007c0a28032801f00340058019007a081413b80f304ca006405980630572002c030800f0dba) (ReplayFast.packedGroup 2 0x9200340bf80010022000c04983168007000400180070b16229c02d80088007000400180070016163c009400380020034008800f002a0acc0ad858f000e19bc0018687104229bc426884311ca08a411987bd0e52275c03885770ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h44 h52 h58 h60 h64 h66 h84 h90 h91 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1125,Z2053,Z2817⟩,⟨⟨(R u71 Z363 71),Z3927,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1448,(R u37 Z2287 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4013,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u91 Z1586 91),Z2406,Z3306⟩,⟨⟨Z800,Z4138,Z800,Z800⟩,(R Z1840 u44 44),(R Z2645 u116 116),Z3485⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),Z2135,Z2858⟩,⟨⟨(R (R Z461 u2 2) u26 26),Z3953,(R (R Z461 u2 2) u26 26),(R (R Z461 u2 2) u26 26)⟩,(R Z1498 u89 89),Z2332,(R u121 Z3137 121)⟩,⟨⟨Z702,Z4065,Z702,Z702⟩,Z1618,(R (R Z2458 u44 44) u64 64),Z3328⟩,⟨⟨Z865,Z4157,Z865,Z865⟩,(R u37 Z1880 37),(R u37 Z2703 37),Z3589⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3858,(R u66 Z284 66),(R u66 Z284 66)⟩,Z1217,Z2170,(R Z2907 u116 116)⟩,⟨⟨(R u91 Z529 91),Z3973,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u90 Z1527 90),Z2354,Z3198⟩,⟨⟨(R u71 Z742 71),Z4093,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2487,Z3388⟩,⟨(R u52 Z988 52),(R u37 Z1914 37),Z2757,Z3632⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3880,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 (R Z1388 u89 89) 91),Z2253,(R u121 Z2937 121)⟩,⟨⟨Z593,(R Z3993 u84 84),Z593,Z593⟩,Z1550,Z2375,Z3253⟩,⟨⟨Z774,Z4118,Z774,Z774⟩,Z1773,Z2573,Z3441⟩,⟨(R (R Z1075 u69 69) u81 81),(R u101 (R u71 Z1988 71) 101),Z2790,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3754,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u7 Z1132 7),Z2057,Z2831⟩,⟨⟨(R u71 Z369 71),Z3937,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1462,(R u101 Z2304 101),Z3105⟩,⟨⟨Z674,Z4051,Z674,Z674⟩,(R u91 Z1591 91),Z2414,(R Z3315 u124 124)⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,Z1855,(R u52 Z2651 52),Z3519⟩⟩,⟨⟨⟨Z161,Z3818,Z161,Z161⟩,Z1184,(R (R Z2143 u44 44) u58 58),Z2869⟩,⟨⟨(R u90 Z482 90),Z3958,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1503,Z2339,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z713 7),Z4070,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1630 u64 64),Z2463,Z3339⟩,⟨⟨(R u90 Z908 90),Z4163,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u101 Z1892 101),(R u37 Z2716 37),Z3602⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3862,(R u66 Z290 66),(R u66 Z290 66)⟩,(R Z1229 u84 84),(R Z2195 u44 44),(R Z2911 u116 116)⟩,⟨⟨Z547,Z3978,Z547,Z547⟩,(R u90 Z1533 90),Z2361,(R Z3207 u122 122)⟩,⟨⟨(R u71 Z749 71),Z4103,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1735 u2 2),(R u57 Z2497 57),Z3415⟩,⟨Z1025,(R u101 Z1934 101),Z2767,Z3645⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3885,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 (R Z1393 u89 89) 91),Z2260,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z597,(R Z3998 u84 84),Z597,Z597⟩,Z1557,Z2379,Z3260⟩,⟨⟨Z778,Z4123,Z778,Z778⟩,(R (R Z1813 u67 67) u97 97),(R (R Z2591 u116 116) u122 122),Z3449⟩,⟨Z1089,Z2011,Z2794,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3759,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z2837⟩,⟨⟨(R u1 Z398 1),Z3944,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1471,(R u101 Z2313 101),(R u57 Z3112 57)⟩,⟨⟨Z678,Z4056,Z678,Z678⟩,Z1603,Z2427,Z3319⟩,⟨⟨Z808,Z4147,Z808,Z808⟩,(R Z1868 u116 116),(R u60 (R u52 Z2658 52) 60),Z3534⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3825,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1194,Z2154,Z2887⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z3964,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,Z1510,Z2343,Z3167⟩,⟨⟨(R u7 Z720 7),Z4074,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1636,Z2476,Z3372⟩,⟨(R u91 Z961 91),(R u37 Z1906 37),(R u101 Z2734 101),Z3611⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3868,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u90 Z1325 90),Z2217,(R u57 Z2922 57)⟩,⟨⟨(R Z570 u44 44),(R Z3984 u84 84),(R Z570 u44 44),(R Z570 u44 44)⟩,(R u90 Z1537 90),Z2367,(R Z3232 u64 64)⟩,⟨⟨Z761,Z4108,Z761,Z761⟩,Z1752,(R u121 Z2525 121),Z3425⟩,⟨Z1038,(R u101 Z1939 101),Z2773,Z3663⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z3899 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u60 Z1413 60),(R Z2270 u124 124),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,Z1569,Z2383,Z3292⟩,⟨⟨Z790,Z4129,Z790,Z790⟩,Z1819,Z2606,Z3458⟩,⟨Z1100,Z2028,Z2798,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3764,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u71 Z1163 71),(R u121 Z2102 121),Z2847⟩,⟨⟨Z441,Z3949,Z441,Z441⟩,Z1493,(R u101 Z2322 101),(R u57 Z3123 57)⟩,⟨⟨Z694,Z4060,Z694,Z694⟩,Z1609,Z2435,Z3324⟩,⟨⟨(R u1 Z819 1),Z4152,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u37 Z1874 37),(R u60 (R u52 Z2664 52) 60),Z3581⟩⟩,⟨⟨⟨Z267,Z3833,Z267,Z267⟩,Z1200,(R Z2166 u122 122),Z2894⟩,⟨⟨Z500,Z3969,Z500,Z500⟩,Z1520,Z2348,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4085,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1657,Z2483,Z3382⟩,⟨(R u52 Z980 52),(R u37 Z1910 37),(R u101 Z2745 101),Z3616⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3876,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2221,(R u57 Z2928 57)⟩,⟨⟨Z579,(R Z3989 u84 84),Z579,Z579⟩,(R u90 Z1543 90),Z2371,(R Z3236 u64 64)⟩,⟨⟨Z769,Z4113,Z769,Z769⟩,(R u66 Z1756 66),(R u52 Z2553 52),Z3433⟩,⟨Z1051,(R u37 (R u7 Z1962 7) 37),Z2783,Z3670⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3911,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 (R u90 Z1423 90) 91),(R Z2275 u124 124),(R u121 Z3036 121)⟩,⟨⟨Z635,Z4009,Z635,Z635⟩,Z1582,Z2392,Z3299⟩,⟨⟨Z796,Z4133,Z796,Z796⟩,(R u52 Z1830 52),(R Z2641 u116 116),Z3477⟩,⟨Z1109,Z2049,Z2806,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3750,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1126,Z2054,Z2821⟩,⟨⟨(R u71 Z365 71),Z3929,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1451,(R u37 Z2291 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z652,Z4015,Z652,Z652⟩,Z1588,Z2408,Z3310⟩,⟨⟨Z801,Z4139,Z801,Z801⟩,Z1845,Z2646,Z3486⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,(R u71 Z1174 71),(R (R Z2138 u44 44) u58 58),Z2859⟩,⟨⟨(R u90 Z478 90),Z3954,(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1499 u89 89),Z2333,(R u121 Z3138 121)⟩,⟨⟨Z703,Z4067,Z703,Z703⟩,Z1627,(R (R Z2460 u44 44) u64 64),Z3331⟩,⟨⟨Z868,Z4158,Z868,Z868⟩,(R u37 Z1883 37),(R u37 Z2706 37),Z3598⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3859,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1223,(R Z2191 u44 44),(R Z2908 u116 116)⟩,⟨⟨(R u91 Z538 91),Z3974,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1529,Z2356,Z3200⟩,⟨⟨(R u71 Z745 71),Z4095,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1712,Z2488,Z3390⟩,⟨(R u52 Z989 52),(R u37 Z1915 37),Z2758,Z3633⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 (R Z1389 u89 89) 91),Z2254,(R u121 Z2939 121)⟩,⟨⟨Z594,(R Z3994 u84 84),Z594,Z594⟩,Z1553,Z2376,Z3257⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,Z1788,Z2574,Z3443⟩,⟨Z1076,(R u101 (R u71 Z1997 71) 101),Z2791,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3756,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u7 Z1137 7),Z2059,Z2833⟩,⟨⟨(R u71 Z370 71),Z3939,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1463,(R u101 Z2307 101),(R u57 Z3106 57)⟩,⟨⟨Z675,Z4053,Z675,Z675⟩,(R u91 Z1592 91),Z2415,(R Z3316 u124 124)⟩,⟨⟨Z805,Z4143,Z805,Z805⟩,(R Z1865 u116 116),(R u60 (R u52 Z2652 52) 60),Z3524⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3820,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1187,Z2144,(R u52 Z2872 52)⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z3959,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,Z1504,Z2340,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z714 7),Z4071,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1631 u64 64),Z2464,Z3351⟩,⟨⟨(R u90 (R u66 Z910 66) 90),Z4164,(R u90 (R u66 Z910 66) 90),(R u90 (R u66 Z910 66) 90)⟩,(R u101 Z1901 101),Z2722,Z3604⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3863,(R u66 Z292 66),(R u66 Z292 66)⟩,(R Z1231 u84 84),Z2198,(R u57 Z2919 57)⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,Z1534,Z2362,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4105,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1749,(R u57 Z2506 57),Z3417⟩,⟨Z1028,(R u101 Z1936 101),Z2768,Z3647⟩⟩,⟨⟨⟨Z334,Z3886,Z334,Z334⟩,Z1394,Z2262,Z2999⟩,⟨⟨Z598,Z4001,Z598,Z598⟩,Z1562,Z2380,Z3261⟩,⟨⟨Z780,Z4124,Z780,Z780⟩,(R (R Z1814 u67 67) u97 97),(R Z2592 u122 122),Z3452⟩,⟨Z1097,Z2022,Z2795,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3760,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z2839⟩,⟨⟨(R u1 Z401 1),Z3945,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1472,(R u101 Z2316 101),(R u57 Z3116 57)⟩,⟨⟨Z679,Z4057,Z679,Z679⟩,Z1606,Z2430,Z3321⟩,⟨⟨Z809,Z4148,Z809,Z809⟩,(R Z1869 u116 116),(R u52 Z2660 52),Z3545⟩⟩,⟨⟨⟨Z185,Z3827,Z185,Z185⟩,Z1196,Z2158,Z2888⟩,⟨⟨Z493,Z3965,Z493,Z493⟩,Z1514,Z2345,Z3178⟩,⟨⟨(R u7 Z722 7),Z4075,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1653,Z2479,Z3373⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u37 Z1907 37),(R u101 Z2736 101),Z3613⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u90 (R Z1335 u89 89) 90),Z2218,(R u57 Z2924 57)⟩,⟨⟨(R Z571 u44 44),(R Z3985 u84 84),(R Z571 u44 44),(R Z571 u44 44)⟩,(R u90 Z1538 90),Z2368,(R Z3233 u64 64)⟩,⟨⟨Z764,Z4109,Z764,Z764⟩,(R u66 Z1753 66),(R (R Z2537 u81 81) u97 97),Z3427⟩,⟨Z1041,(R u101 Z1940 101),Z2776,Z3665⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3901,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u60 Z1414 60),(R Z2272 u124 124),(R u57 Z3010 57)⟩,⟨⟨(R Z621 u5 5),Z4006,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1579 u27 27),Z2385,Z3293⟩,⟨⟨Z791,Z4130,Z791,Z791⟩,(R u52 Z1821 52),Z2633,Z3469⟩,⟨Z1101,Z2029,Z2799,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),(R (R Z2112 u73 73) u97 97),Z2850⟩,⟨⟨Z444,Z3950,Z444,Z444⟩,(R Z1494 u89 89),Z2325,(R u57 Z3124 57)⟩,⟨⟨Z699,Z4061,Z699,Z699⟩,Z1611,Z2437,Z3325⟩,⟨⟨(R u1 Z825 1),Z4153,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 Z1875 37),(R u60 (R u52 Z2665 52) 60),Z3585⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3835,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1202,(R Z2167 u122 122),Z2900⟩,⟨⟨(R Z514 u27 27),Z3970,(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z1521 u26 26),Z2349,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z736 71),Z4087,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1658,Z2484,Z3384⟩,⟨Z982,(R u37 Z1911 37),Z2748,Z3618⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3877,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2222,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z584,(R Z3990 u84 84),Z584,Z584⟩,(R u90 Z1544 90),Z2372,Z3241⟩,⟨⟨Z770,Z4114,Z770,Z770⟩,(R u66 Z1757 66),(R u52 Z2557 52),Z3434⟩,⟨Z1058,(R u37 (R u7 Z1971 7) 37),Z2784,Z3689⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3921,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1426 91),Z2276,(R u121 Z3037 121)⟩,⟨⟨Z641,Z4010,Z641,Z641⟩,Z1583,Z2394,Z3300⟩,⟨⟨Z797,Z4134,Z797,Z797⟩,Z1831,(R Z2642 u116 116),Z3479⟩,⟨Z1120,Z2050,Z2808,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3752,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1128,Z2055,Z2824⟩,⟨⟨(R u71 Z366 71),Z3931,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1455,(R u37 Z2294 37),(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z661,Z4016,Z661,Z661⟩,Z1589,Z2409,(R Z3312 u124 124)⟩,⟨⟨Z802,Z4140,Z802,Z802⟩,Z1846,(R u60 (R u52 Z2649 52) 60),Z3506⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,(R u71 Z1175 71),(R (R Z2140 u44 44) u58 58),Z2863⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z3955,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,Z1500,Z2335,(R u121 Z3142 121)⟩,⟨⟨Z704,Z4068,Z704,Z704⟩,(R Z1628 u64 64),(R (R Z2461 u44 44) u64 64),Z3333⟩,⟨⟨Z877,Z4160,Z877,Z877⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2710 37),Z3599⟩⟩,⟨⟨⟨Z287,Z3860,Z287,Z287⟩,Z1224,(R Z2193 u44 44),Z2909⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z3975,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R u90 Z1531 90),Z2358,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z746 71),Z4099,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1726,(R u57 Z2490 57),Z3394⟩,⟨Z991,(R u101 Z1932 101),Z2762,Z3635⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 (R Z1390 u89 89) 91),Z2256,(R u121 Z2940 121)⟩,⟨⟨Z595,(R Z3995 u84 84),Z595,Z595⟩,Z1555,Z2377,Z3258⟩,⟨⟨Z776,Z4121,Z776,Z776⟩,Z1791,(R (R Z2588 u116 116) u122 122),Z3445⟩,⟨Z1079,(R u101 (R u71 Z1999 71) 101),Z2792,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3757,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u7 Z1139 7),Z2064,Z2834⟩,⟨⟨Z386,(R Z3940 u84 84),Z386,Z386⟩,Z1469,(R u101 Z2310 101),(R u57 Z3110 57)⟩,⟨⟨Z676,Z4054,Z676,Z676⟩,(R u91 Z1597 91),Z2418,Z3317⟩,⟨⟨Z806,Z4145,Z806,Z806⟩,Z1866,(R u60 (R u52 Z2655 52) 60),Z3528⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3823,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1191,Z2148,(R u52 Z2878 52)⟩,⟨⟨(R u66 Z484 66),(R Z3960 u84 84),(R u66 Z484 66),(R u66 Z484 66)⟩,Z1508,Z2341,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z716 7),Z4072,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1632 u64 64),Z2465,Z3353⟩,⟨⟨Z917,Z4167,Z917,Z917⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2729 101),Z3608⟩⟩,⟨⟨⟨Z293,Z3864,Z293,Z293⟩,(R u57 Z1253 57),Z2201,(R u57 Z2920 57)⟩,⟨⟨(R Z568 u44 44),(R Z3980 u84 84),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1535,Z2365,(R Z3210 u122 122)⟩,⟨⟨Z758,Z4106,Z758,Z758⟩,Z1750,(R u121 Z2516 121),Z3422⟩,⟨Z1030,(R u101 Z1937 101),Z2770,Z3658⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3895,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1411,Z2264,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z599,Z4002,Z599,Z599⟩,Z1563,Z2381,Z3262⟩,⟨⟨Z787,Z4125,Z787,Z787⟩,(R (R Z1817 u67 67) u97 97),(R (R Z2593 u116 116) u122 122),Z3454⟩,⟨Z1098,Z2025,Z2796,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3762,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u71 Z1158 71),(R u121 Z2093 121),Z2841⟩,⟨⟨Z410,Z3946,Z410,Z410⟩,Z1473,(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨Z689,Z4058,Z689,Z689⟩,Z1607,Z2432,Z3322⟩,⟨⟨Z810,Z4149,Z810,Z810⟩,(R Z1870 u116 116),(R u60 (R u52 Z2661 52) 60),Z3548⟩⟩,⟨⟨⟨Z247,Z3828,Z247,Z247⟩,Z1197,Z2161,Z2889⟩,⟨⟨Z494,Z3966,Z494,Z494⟩,Z1515,Z2346,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4077,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1654,Z2480,Z3376⟩,⟨Z976,(R u37 Z1908 37),(R u101 Z2738 101),Z3614⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3874,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2219,(R u57 Z2925 57)⟩,⟨⟨(R Z572 u44 44),(R Z3987 u84 84),(R Z572 u44 44),(R Z572 u44 44)⟩,(R u90 Z1539 90),Z2369,(R Z3234 u64 64)⟩,⟨⟨Z765,Z4110,Z765,Z765⟩,(R u66 Z1754 66),Z2541,Z3428⟩,⟨(R Z1046 u5 5),(R u101 Z1941 101),Z2780,Z3666⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3907,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1415 u26 26) u27 27),(R Z2273 u124 124),(R u57 Z3011 57)⟩,⟨⟨(R Z625 u5 5),Z4007,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u91 Z1580 91),Z2388,Z3294⟩,⟨⟨Z794,Z4131,Z794,Z794⟩,(R u52 Z1824 52),Z2636,Z3470⟩,⟨Z1102,Z2031,Z2802,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2117,Z2855⟩,⟨⟨Z447,Z3951,Z447,Z447⟩,(R Z1495 u89 89),Z2329,(R u121 Z3132 121)⟩,⟨⟨Z700,Z4063,Z700,Z700⟩,Z1612,Z2439,Z3326⟩,⟨⟨Z833,Z4154,Z833,Z833⟩,(R u37 Z1876 37),(R u60 (R u52 Z2667 52) 60),Z3586⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3837,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1205,(R Z2168 u122 122),Z2901⟩,⟨⟨(R Z519 u27 27),Z3971,(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1525 u26 26),Z2351,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z739 71),Z4089,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2485,Z3385⟩,⟨(R u52 Z985 52),(R u37 Z1912 37),Z2753,Z3619⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3878,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1372 91),Z2250,(R u121 Z2935 121)⟩,⟨⟨Z588,(R Z3991 u84 84),Z588,Z588⟩,(R u90 Z1545 90),Z2373,Z3245⟩,⟨⟨Z771,Z4115,Z771,Z771⟩,(R u66 Z1758 66),Z2560,Z3437⟩,⟨(R (R Z1070 u69 69) u81 81),(R u37 (R u7 Z1973 7) 37),Z2786,Z3690⟩⟩,⟨⟨⟨Z360,Z3923,Z360,Z360⟩,(R u90 Z1432 90),(R u37 Z2278 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4011,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R u91 Z1584 91),Z2401,Z3304⟩,⟨⟨Z798,Z4135,Z798,Z798⟩,(R u52 Z1834 52),(R Z2643 u116 116),Z3481⟩,⟨Z1121,Z2051,Z2811,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3753,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1129,Z2056,Z2829⟩,⟨⟨(R u71 Z368 71),Z3935,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1459,Z2299,(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z673,Z4050,Z673,Z673⟩,(R u91 Z1590 91),Z2411,(R Z3313 u124 124)⟩,⟨⟨Z803,Z4141,Z803,Z803⟩,Z1848,(R u52 Z2650 52),Z3515⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,Z1182,(R (R Z2141 u44 44) u58 58),(R u52 Z2866 52)⟩,⟨⟨(R u66 Z481 66),Z3956,(R u66 Z481 66),(R u66 Z481 66)⟩,Z1502,Z2336,(R u121 Z3143 121)⟩,⟨⟨(R u7 Z710 7),Z4069,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1629 u64 64),Z2462,Z3337⟩,⟨⟨(R u90 (R u66 Z907 66) 90),Z4161,(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,(R u101 Z1891 101),(R u37 Z2712 37),Z3601⟩⟩,⟨⟨⟨Z288,Z3861,Z288,Z288⟩,Z1228,(R Z2194 u44 44),(R Z2910 u116 116)⟩,⟨⟨Z546,Z3976,Z546,Z546⟩,(R u90 Z1532 90),Z2359,(R Z3206 u122 122)⟩,⟨⟨(R u71 Z748 71),Z4101,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1729,(R u57 Z2493 57),Z3403⟩,⟨Z1023,(R u101 Z1933 101),Z2764,Z3641⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3883,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 (R Z1391 u89 89) 91),Z2258,(R u121 Z2942 121)⟩,⟨⟨Z596,(R Z3997 u84 84),Z596,Z596⟩,Z1556,Z2378,Z3259⟩,⟨⟨Z777,Z4122,Z777,Z777⟩,Z1799,(R (R Z2589 u116 116) u122 122),Z3446⟩,⟨Z1087,(R u101 (R u71 Z2000 71) 101),Z2793,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3758,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z2836⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1470,(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨Z677,Z4055,Z677,Z677⟩,(R u91 Z1598 91),Z2420,Z3318⟩,⟨⟨Z807,Z4146,Z807,Z807⟩,(R Z1867 u116 116),(R u60 (R u52 Z2656 52) 60),Z3531⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3824,(R u66 Z180 66),(R u66 Z180 66)⟩,Z1193,Z2150,(R Z2883 u64 64)⟩,⟨⟨(R u90 Z485 90),Z3961,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1509,Z2342,Z3158⟩,⟨⟨(R u7 Z719 7),Z4073,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1634,Z2473,Z3359⟩,⟨(R Z942 u27 27),Z1905,(R u101 Z2732 101),Z3610⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1254 57),Z2214,(R u57 Z2921 57)⟩,⟨⟨(R Z569 u44 44),(R Z3983 u84 84),(R Z569 u44 44),(R Z569 u44 44)⟩,Z1536,Z2366,Z3211⟩,⟨⟨Z759,Z4107,Z759,Z759⟩,(R u66 Z1751 66),(R u121 Z2519 121),Z3424⟩,⟨Z1032,(R u101 Z1938 101),Z2771,Z3661⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3897,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u60 Z1412 60),Z2267,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z602,Z4003,Z602,Z602⟩,Z1568,Z2382,Z3263⟩,⟨⟨Z788,Z4128,Z788,Z788⟩,Z1818,Z2594,Z3456⟩,⟨Z1099,Z2026,Z2797,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3763,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u71 Z1161 71),(R u121 Z2096 121),Z2843⟩,⟨⟨Z440,Z3948,Z440,Z440⟩,Z1475,(R u101 Z2320 101),(R u57 Z3118 57)⟩,⟨⟨Z693,Z4059,Z693,Z693⟩,Z1608,Z2434,Z3323⟩,⟨⟨(R u1 Z817 1),Z4151,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1873 37),(R u60 (R u52 Z2662 52) 60),Z3550⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,Z1199,(R Z2164 u122 122),Z2893⟩,⟨⟨Z497,Z3968,Z497,Z497⟩,Z1516,Z2347,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4078,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1655,Z2482,Z3380⟩,⟨(R u52 Z979 52),(R u37 Z1909 37),(R u101 Z2742 101),Z3615⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3875,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2220,(R u57 Z2926 57)⟩,⟨⟨Z576,(R Z3988 u84 84),Z576,Z576⟩,Z1541,Z2370,(R Z3235 u64 64)⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,Z1755,(R u52 Z2544 52),Z3432⟩,⟨(R Z1047 u5 5),Z1957,Z2781,Z3668⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3909,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 (R u90 Z1421 90) 91),(R Z2274 u124 124),(R u57 Z3013 57)⟩,⟨⟨Z628,Z4008,Z628,Z628⟩,Z1581,Z2389,Z3298⟩,⟨⟨Z795,Z4132,Z795,Z795⟩,Z1825,Z2639,Z3472⟩,⟨Z1104,Z2034,Z2804,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1171 71),Z2124,Z2856⟩,⟨⟨Z453,Z3952,Z453,Z453⟩,(R Z1496 u89 89),Z2330,(R u121 Z3136 121)⟩,⟨⟨Z701,Z4064,Z701,Z701⟩,Z1614,(R (R Z2456 u44 44) u64 64),Z3327⟩,⟨⟨Z864,Z4156,Z864,Z864⟩,(R u37 Z1879 37),Z2700,Z3587⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3854,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1212,(R Z2169 u122 122),(R Z2906 u116 116)⟩,⟨⟨(R u91 Z525 91),Z3972,(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z1526 u26 26),Z2353,Z3193⟩,⟨⟨(R u71 Z740 71),Z4091,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2486,Z3386⟩,⟨(R u52 Z986 52),(R u37 Z1913 37),Z2755,Z3620⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3879,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 Z1375 91),Z2251,(R u121 Z2936 121)⟩,⟨⟨Z591,(R Z3992 u84 84),Z591,Z591⟩,Z1546,Z2374,Z3251⟩,⟨⟨Z772,Z4116,Z772,Z772⟩,Z1765,(R Z2566 u58 58),Z3439⟩,⟨(R (R Z1072 u69 69) u81 81),(R u37 (R u7 Z1974 7) 37),Z2788,Z3691⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3925,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1447,(R u37 Z2281 37),(R u121 Z3039 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4012,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u91 Z1585 91),Z2404,Z3305⟩,⟨⟨Z799,Z4136,Z799,Z799⟩,(R u52 Z1837 52),(R Z2644 u116 116),Z3483⟩,⟨Z1124,Z2052,Z2815,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
