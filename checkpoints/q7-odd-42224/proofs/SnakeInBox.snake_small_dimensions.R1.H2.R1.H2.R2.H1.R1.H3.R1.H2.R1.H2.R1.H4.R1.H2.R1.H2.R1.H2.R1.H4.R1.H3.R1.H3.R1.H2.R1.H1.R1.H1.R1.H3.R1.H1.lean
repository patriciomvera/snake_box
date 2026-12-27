import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2484831 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 123158187999296) (lf 141839281831940) (lf 141839281831940)) (lf 8781505959783715651750) (lf 136904298930329) (lf 2023603)) (node (lf 30238650327059) (lf 136902151184567) (lf 140202833862815) (lf 17114816699)) (node (lf 10671579287) (lf 140200551833775) (lf 131407277777063) (lf 3162383)) (node (lf 100617059377319) (lf 6107603027) (lf 139104127639781) (lf 123155503644696))) (node (node (node (lf 24740957921293) (lf 117661971955796) (lf 24740957921293) (lf 24740957921293)) (lf 91882494649641645491191824) (lf 14967070875) (lf 8523817079)) (node (lf 18143619768329) (lf 549471593488007194) (lf 123710025113761) (lf 4686022498755334094910)) (node (lf 53328528744465) (lf 1613893) (lf 66528037642341) (lf 3309863)) (node (lf 12416524455) (lf 50583441154130) (lf 9298240007367613317292) (lf 126454307012636))) (node (node (node (lf 5435957257) (lf 126458870415456) (lf 5435957257) (lf 5435957257)) (lf 450611) (lf 68725718556701) (lf 17114783959)) (node (lf 1269787) (lf 138550948757660) (lf 15504023779) (lf 8523817025)) (node (lf 8264866511433774596240) (lf 876635) (lf 1117020816129425576) (lf 3195211)) (node (lf 10994736874783114616866) (lf 4353854988144777674774) (lf 1144046262788341934) (lf 138549740404776))) (node (node (node (lf 12013723795) (lf 139654083887216) (lf 12013723795) (lf 12013723795)) (lf 531458844581576726) (lf 139103053652125) (lf 9187586568371679461560)) (node (lf 1286299) (lf 69823216672815) (lf 15906709733) (lf 3187075)) (node (lf 15369347235) (lf 15906480325) (lf 62129722712109) (lf 3285391)) (node (lf 7449485359) (lf 66526963769431) (lf 974947) (lf 1490998)))) (node (node (node (node (lf 4630585349) (lf 136352327729216) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 1117015867454570648) (lf 1859795)) (node (lf 10256777044239291965458) (lf 106115288604825) (lf 1008928926708973726) (lf 8389501021)) (node (lf 14966579351) (lf 1581121) (lf 9076870068535266394278) (lf 3293455)) (node (lf 127005875364007) (lf 12470404365078758055954) (lf 132507057823949) (lf 136349643374616))) (node (node (node (lf 9887797121270329483268) (lf 131955623329876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849705) (lf 1810525) (lf 8523800679)) (node (lf 396334361072549896) (lf 12953542829) (lf 123709622460577) (lf 1148555360443678942)) (node (lf 106113677910169) (lf 55531042021381) (lf 132506789404901) (lf 3309873)) (node (lf 128104984289447) (lf 121510330785989) (lf 13503584177088541573166) (lf 139648446742556))) (node (node (node (lf 11879587985) (lf 139653010145376) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 139103322218715) (lf 16577650871)) (node (lf 32437673615379) (lf 35738356244527) (lf 15504007331) (lf 8389599345)) (node (lf 2886000675) (lf 1925339) (lf 7449960547) (lf 3342667)) (node (lf 1053937981860438178) (lf 119311441649815) (lf 4169459615997977296944) (lf 1409068))) (node (node (lf 14295441555) (lf 105015642841255) (lf 9298167940976408625308) (lf 8523849851)) (node (lf 1810589) (lf 106115691405495) (lf 57731273482279) (lf 3285391)) (node (lf 15302230184) (lf 1712209) (lf 68727060930661) (lf 3187075)) (node (lf 7449600047) (lf 53332287332377) (lf 1007699) (lf 125356540198966)))) (node (node (node (node (lf 22541666164741) (lf 1753174) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 6107586587) (lf 16980582645)) (node (lf 118208171548823) (lf 864792845495894168) (lf 53332690051105) (lf 16980549869)) (node (lf 35736342749213) (lf 35738289045536) (lf 9076870067985174806694) (lf 3277079)) (node (lf 1384489) (lf 14698602707) (lf 132507057627309) (lf 94568469331996))) (node (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 106114751766673) (lf 51133398294557) (lf 7986798647)) (node (lf 101715631349911) (lf 16980074669) (lf 1013431976446263456) (lf 1148553160883421374)) (node (lf 123705863938201) (lf 14228750533) (lf 132506789404841) (lf 3195205)) (node (lf 15637881001) (lf 14832804037) (lf 140203907735783) (lf 1376296))) (node (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 12282388643) (lf 123709890928845) (lf 136905775456473)) (node (lf 10404369013426501148690) (lf 35738356211743) (lf 486445941139456068) (lf 8389533761)) (node (lf 1466531) (lf 7315497029) (lf 16040960235) (lf 3277149)) (node (lf 11879686315) (lf 9076798002144061571222) (lf 132507057856721) (lf 125355869110316))) (node (node (lf 14228357272) (lf 7010591510958326464662) (lf 52232909938719) (lf 8255266875)) (node (lf 4228112407) (lf 106115691372719) (lf 4353927054535982596166) (lf 3211529)) (node (lf 30239724216359) (lf 123709085556881) (lf 68726792429645) (lf 92369177608216)) (node (lf 12819243183) (lf 136903762043093) (lf 2023669) (lf 138550679928886)))) (node (node (node (node (lf 92919001391241) (lf 1966192) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 16846135515) (lf 16980549845)) (node (lf 819742003801809042) (lf 1116998273120665752) (lf 123710025212121) (lf 8523800639)) (node (lf 53328528777241) (lf 12953526449) (lf 57731273498665) (lf 3326235)) (node (lf 57177826205734) (lf 1744981) (lf 139104127393965) (lf 116558702215196))) (node (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 53332555767837) (lf 16712130791)) (node (lf 14563877001) (lf 16980123805) (lf 7181475939) (lf 8523849825)) (node (lf 123705863905425) (lf 21878325319) (lf 136904835899561) (lf 3227975)) (node (lf 32438613270563) (lf 48934106488855) (lf 140203773485231) (lf 125355600674856))) (node (node (node (lf 1269907) (lf 138553901154406) (lf 1269907) (lf 1269907)) (lf 1499191) (lf 123709890863261) (lf 136904835801273)) (node (lf 1286173) (lf 34638576148527) (lf 59380608049220) (lf 8120967233)) (node (lf 15235080355) (lf 14027432133) (lf 16040943787) (lf 3342687)) (node (lf 15906218125) (lf 1777753) (lf 1085498367919390896) (lf 138550008840236))) (node (node (lf 47830433718291) (lf 9076653869361651826838) (lf 140202833862875) (lf 16980599003)) (node (lf 10805829787) (lf 140200686117023) (lf 4353927053985891008550) (lf 3178765)) (node (lf 56628540203047) (lf 123159329734800) (lf 110016824881924623630434348) (lf 105563317338136)) (node (lf 16040452267) (lf 136903762043033) (lf 2007219) (lf 139650460008506))))) (node (node (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 1117015867454570708) (lf 2056419)) (node (lf 47832446984211) (lf 101717107875993) (lf 140202699612375) (lf 16846119099)) (node (lf 12819095707) (lf 140200551833759) (lf 128108608413863) (lf 3211535)) (node (lf 127005338443943) (lf 5704933395) (lf 130307900350637) (lf 125354526933016))) (node (node (node (lf 24740957888517) (lf 123159530176596) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783085) (lf 14698569883) (lf 8121147495)) (node (lf 48930482233353) (lf 12819325099) (lf 123709890961617) (lf 140204578824415)) (node (lf 53330676293657) (lf 55531042086981) (lf 62129454227497) (lf 3195179)) (node (lf 11342766217) (lf 48384216547396) (lf 1957999) (lf 131951865233436))) (node (node (node (lf 10805715081) (lf 131956428636256) (lf 10805715081) (lf 10805715081)) (lf 483379) (lf 68725718491165) (lf 17114783927)) (node (lf 32437673631771) (lf 138551351410844) (lf 15772459235) (lf 8523751521)) (node (lf 8265006124671624773784) (lf 181426532859980) (lf 1117024664621465768) (lf 3244363)) (node (lf 10994736881380318601250) (lf 119311441748167) (lf 1144045712696983726) (lf 139649252048936))) (node (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 531454995955236886) (lf 8265136760400524181660) (lf 1121531562716496056)) (node (lf 1319069) (lf 69823216672799) (lf 15906676933) (lf 3195139)) (node (lf 15369347241) (lf 15906611405) (lf 68726792478821) (lf 3309935)) (node (lf 4228243499) (lf 53332287348761) (lf 974931) (lf 116560447045686)))) (node (node (node (node (lf 4630618117) (lf 138551351017536) (lf 4630618117) (lf 4630618117)) (lf 62125695688745) (lf 1794139) (lf 1859763)) (node (lf 100615582834835) (lf 136902151184553) (lf 1144037465621479582) (lf 68727664902236)) (node (lf 14966841503) (lf 4362592305) (lf 8781695141208057757862) (lf 3326223)) (node (lf 819750800968704162) (lf 14430150867) (lf 132507057823917) (lf 138548666662936))) (node (node (node (lf 112161730035853) (lf 136353669906516) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607919) (lf 53332555817045) (lf 8523800663)) (node (lf 48380659310600) (lf 12953542813) (lf 1013431976714764496) (lf 1148555360443678910)) (node (lf 123705863954585) (lf 1459212463857246212) (lf 136904835916005) (lf 3277119)) (node (lf 128105521160359) (lf 14832804051) (lf 13503584176538450182190) (lf 94569274638376))) (node (node (node (lf 14027071633) (lf 126459138850916) (lf 14027071633) (lf 14027071633)) (lf 3959840803) (lf 123709890977949) (lf 2039929)) (node (lf 50029859659795) (lf 35738356244511) (lf 1876069) (lf 8389599329)) (node (lf 441380254091886627) (lf 15705260236) (lf 8255299691) (lf 3211601)) (node (lf 1417261) (lf 122609976533143) (lf 132507192107241) (lf 116559775957036))) (node (node (lf 14295474329) (lf 105015642742935) (lf 1826911) (lf 8389615723)) (node (lf 14832345229) (lf 106115691405487) (lf 57731273252903) (lf 3326211)) (node (lf 1368103) (lf 1513262256791060496) (lf 62129722662989) (lf 3219847)) (node (lf 4058562945784431853606) (lf 66526426865689) (lf 811091) (lf 126456051843126)))) (node (node (node (node (lf 22541666230281) (lf 1835104) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672361) (lf 4501428942933745877018) (lf 16712114405)) (node (lf 118209782161559) (lf 1116998273120780456) (lf 6510321753) (lf 16980484317)) (node (lf 35736342749209) (lf 12953575609) (lf 1908841) (lf 3326231)) (node (lf 57727649128487) (lf 14430134419) (lf 139104127590605) (lf 100066027552796))) (node (node (node (lf 1433745) (lf 125358687682646) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 68725718605853) (lf 7986667575)) (node (lf 119307817394327) (lf 16980074653) (lf 1013430876934635680) (lf 9408965512754617893054)) (node (lf 123705863938193) (lf 15302492357) (lf 136904835915945) (lf 3227973)) (node (lf 15637749897) (lf 9003002018649834406084) (lf 132507192058031) (lf 116559507521576))) (node (node (node (lf 5570224147) (lf 139653278580836) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 139103322218709) (lf 136905641238745)) (node (lf 120407194837147) (lf 69823350956087) (lf 59380608049250) (lf 8389402689)) (node (lf 1859747) (lf 5167947789) (lf 16846266603) (lf 3342685)) (node (lf 1450157) (lf 9076770979996205891734) (lf 132506789224625) (lf 126455380754476))) (node (node (lf 1237015) (lf 9076653869361651925158) (lf 12913153249393756520478) (lf 8255135803)) (node (lf 6375596055) (lf 106115691372703) (lf 4353927054535982596134) (lf 3227913)) (node (lf 56628003282983) (lf 132505178579089) (lf 68726792429613) (lf 94568200896536)) (node (lf 16040468655) (lf 119311441764505) (lf 2056437) (lf 139650191573046)))) (node (node (node (node (lf 10201727113) (lf 2031736) (lf 10201727113) (lf 10201727113)) (lf 62126769446953) (lf 14832853147) (lf 16443547861)) (node (lf 963857191877664914) (lf 1531963) (lf 123710025212113) (lf 8523735103)) (node (lf 35736342732817) (lf 12953526433) (lf 66528037642343) (lf 3178785)) (node (lf 57177356419080) (lf 48933972369477) (lf 9298240007368016167084) (lf 117658213859356))) (node (node (node (lf 1140957193) (lf 138552827412566) (lf 1140957193) (lf 1140957193)) (lf 132503030800529) (lf 68725987057693) (lf 16712130775)) (node (lf 14564139161) (lf 16979959965) (lf 6778806307) (lf 8523849793)) (node (lf 123708011454617) (lf 1753287) (lf 136905372803241) (lf 3260743)) (node (lf 58827831877675) (lf 4353854988144777773126) (lf 140203773452463) (lf 126455112319016))) (node (node (node (lf 1466515) (lf 139653412798566) (lf 1466515) (lf 1466515)) (lf 34638307581975) (lf 139103322218653) (lf 1121531563521933528)) (node (lf 50579682598938) (lf 34638576148511) (lf 130307766132963) (lf 7584096321)) (node (lf 12013887651) (lf 14832771277) (lf 9224444023324234498218) (lf 3342701)) (node (lf 1433647) (lf 53332287348821) (lf 1085498367650955440) (lf 139649520484396))) (node (node (lf 30238650343447) (lf 9076653868811560468630) (lf 123710025195679) (lf 16980598971)) (node (lf 10805829783) (lf 140200551866551) (lf 131407277777123) (lf 3195149)) (node (lf 10847144912193109418018) (lf 131955422757008) (lf 132507057873125) (lf 1245208)) (node (lf 12819226791) (lf 136904298930389) (lf 2056439) (lf 1572928))))) (node (node (node (node (node (lf 1327250) (lf 126456722931776) (lf 1327250) (lf 1327250)) (lf 26941189365801) (lf 1008925627905638552) (lf 2056403)) (node (lf 47832447049751) (lf 136901614297257) (lf 140202699612319) (lf 2072701)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 131407143526567) (lf 3244303)) (node (lf 127005875314855) (lf 6107619411) (lf 139104127639725) (lf 126454038577176))) (node (node (node (lf 42334217805837) (lf 125358553464916) (lf 42334217805837) (lf 42334217805837)) (lf 132503030849709) (lf 16846119067) (lf 8121147479)) (node (lf 48380659310614) (lf 12819325083) (lf 123709890961569) (lf 140204578693311)) (node (lf 87046201075363972919820304) (lf 46734412128261) (lf 66527500738601) (lf 3244331)) (node (lf 15637749927) (lf 50583239802948) (lf 62129856929895) (lf 136349911810076))) (node (node (node (lf 11879456905) (lf 136354475212896) (lf 11879456905) (lf 11879456905)) (lf 417827) (lf 105181121531399715726917660) (lf 16577781975)) (node (lf 32437539397651) (lf 1564735) (lf 15369789603) (lf 8523751489)) (node (lf 8265006124671490523280) (lf 1794253) (lf 1925227) (lf 3260747)) (node (lf 129204361732267) (lf 122610110881991) (lf 1974385) (lf 100067101294636))) (node (node (node (lf 14161240211) (lf 139654620758136) (lf 14161240211) (lf 14161240211)) (lf 105015777091751) (lf 9298167940976811344028) (lf 1121530463204868280)) (node (lf 14832378013) (lf 96114251527134608856825886) (lf 9003074085041039229124) (lf 3227907)) (node (lf 11544101026) (lf 14832738445) (lf 59930565189677) (lf 3252619)) (node (lf 4228243495) (lf 66526426882073) (lf 974899) (lf 117659958689846)))) (node (node (node (node (lf 37384200716293) (lf 139650862661696) (lf 37384200716293) (lf 37384200716293)) (lf 62126769446959) (lf 6376104027) (lf 1728691)) (node (lf 118207768879251) (lf 136902151184537) (lf 1144036915530088606) (lf 16980599021)) (node (lf 1318945) (lf 4362592289) (lf 9076843046387410583718) (lf 3211543)) (node (lf 1035923583082487970) (lf 14698586323) (lf 139104396091597) (lf 139648178307096))) (node (node (node (lf 385041) (lf 138552693194836) (lf 385041) (lf 385041)) (lf 106114751766697) (lf 53332555816989) (lf 8523800631)) (node (lf 10268893321) (lf 16980123835) (lf 1013431976714764448) (lf 1148555360443547838)) (node (lf 123708011454623) (lf 1459221259950268420) (lf 128108608659625) (lf 3350935)) (node (lf 12416589993) (lf 121510599237829) (lf 132507192090855) (lf 100066832859176))) (node (node (node (lf 14027202705) (lf 131956697071716) (lf 14027202705) (lf 14027202705)) (lf 3959840787) (lf 139103053766869) (lf 8121147497)) (node (lf 50031738740763) (lf 69823350956091) (lf 57731139264581) (lf 8389599297)) (node (lf 1368227) (lf 1679437) (lf 7181459499) (lf 3260753)) (node (lf 59376849494058) (lf 9076798002144061571270) (lf 132507192107217) (lf 117659287601196))) (node (node (lf 10470228114) (lf 135802505322663) (lf 69825498701911) (lf 8389615675)) (node (lf 4228128799) (lf 106115691405471) (lf 56631493189671) (lf 3350935)) (node (lf 30239321546787) (lf 1513271052884082704) (lf 62129722662957) (lf 3211649)) (node (lf 11879702699) (lf 66526963769369) (lf 811059) (lf 131953610063926)))) (node (node (node (node (lf 1188963496839159812) (lf 1867876) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 35737416605713) (lf 14967087323) (lf 16712114389)) (node (lf 118209782145171) (lf 1116998273120780440) (lf 6510288929) (lf 1139548161054703836)) (node (lf 18143888220177) (lf 12953575585) (lf 62129454243941) (lf 3195163)) (node (lf 57727649128457) (lf 14698569875) (lf 139104127590573) (lf 102265050841116))) (node (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 132503030833297) (lf 53332555767885) (lf 113039213253971785714155574)) (node (lf 119307280507017) (lf 12953428125) (lf 1859683) (lf 8523849849)) (node (lf 123708011454621) (lf 1630279) (lf 136905372803301) (lf 3342661)) (node (lf 8560118009301034123400) (lf 1761367) (lf 140203907735727) (lf 117659019165736))) (node (node (node (lf 369322658980085779) (lf 131956831289446) (lf 369322658980085779) (lf 369322658980085779)) (lf 12550824099) (lf 123709890928797) (lf 136905641238713)) (node (lf 837756402579759250) (lf 69823350956079) (lf 57181383442500) (lf 8121098337)) (node (lf 11476983971) (lf 7315628109) (lf 15906726059) (lf 3244383)) (node (lf 1417357) (lf 9076798002144061472918) (lf 1085498367919587536) (lf 131952938975276))) (node (node (lf 17044108140563) (lf 9076653869361651925142) (lf 12913288357932669026334) (lf 17114833147)) (node (lf 6375858207) (lf 140200686117047) (lf 4353900032388126785574) (lf 3293449)) (node (lf 56628540153895) (lf 132506252353681) (lf 59930162339885) (lf 100065759117336)) (node (lf 11745452199) (lf 136904298930391) (lf 2007267) (lf 1523770)))) (node (node (node (node (lf 11275468937) (lf 2064508) (lf 11275468937) (lf 11275468937)) (lf 62125695639569) (lf 14967070931) (lf 1135043461982748884)) (node (lf 963870386419851410) (lf 549473243359494186) (lf 123710025212065) (lf 8523604031)) (node (lf 53330676293661) (lf 12953460897) (lf 62129454243881) (lf 3211559)) (node (lf 57177826205704) (lf 51132995625029) (lf 8855504637150434525356) (lf 123155772080156))) (node (node (node (lf 2214731785) (lf 139652339056726) (lf 2214731785) (lf 2214731785)) (lf 132504104607889) (lf 68725718556749) (lf 16712130743)) (node (lf 119307817394313) (lf 105565599924380) (lf 7181492323) (lf 8523817073)) (node (lf 123708011454609) (lf 1884359) (lf 1117024664621465828) (lf 3342663)) (node (lf 32438747488291) (lf 4353854988144777773078) (lf 1080995317913796782) (lf 131952670539816))) (node (node (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (lf 65425170161687) (lf 139103053717709) (lf 1121531563521933496)) (node (lf 50579682598924) (lf 69823216705591) (lf 15906676963) (lf 14167666968140198969408)) (node (lf 11611218083) (lf 15906513101) (lf 1941613) (lf 3162479)) (node (lf 3288719399) (lf 66526426882133) (lf 1085497268139327664) (lf 102266795671606))) (node (node (lf 47830836387863) (lf 106115288719529) (lf 140202833862871) (lf 17114816747)) (node (lf 12819112095) (lf 140200551866543) (lf 128108608643271) (lf 3244301)) (node (lf 100616656707747) (lf 1728595) (lf 139104396091627) (lf 116558433779736)) (node (lf 16040452263) (lf 123709622493337) (lf 2023651) (lf 116561118134336))))) (node (node (node (node (node (lf 872488965) (lf 131954281152576) (lf 872488965) (lf 872488965)) (lf 35737416622125) (lf 1117012018962530456) (lf 2056371)) (node (lf 10256777031044749778962) (lf 136901614297241) (lf 140202699579551) (lf 8389615709)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 9076870068535266394310) (lf 3260687)) (node (lf 127005875298467) (lf 5839151123) (lf 139104396091621) (lf 131951596797976))) (node (node (node (lf 9887797112474236461060) (lf 126458065109076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783081) (lf 9224371956933029675162) (lf 8121147447)) (node (lf 48380189523976) (lf 9224227823600260169882) (lf 123709890896033) (lf 140203773386943)) (node (lf 123705863954589) (lf 55530505150469) (lf 66528037642281) (lf 3309867)) (node (lf 101716705222823) (lf 50583441154116) (lf 62129856897071) (lf 138548935098396))) (node (node (node (lf 14026940553) (lf 138553498501216) (lf 14026940553) (lf 14026940553)) (lf 417811) (lf 123709890978005) (lf 16577781943)) (node (lf 50031738724379) (lf 35738356244535) (lf 15772475619) (lf 8523620417)) (node (lf 1335331) (lf 1925325) (lf 7315742763) (lf 3293515)) (node (lf 837765199746654370) (lf 122610110881943) (lf 7584194609) (lf 105564659515436))) (node (node (node (lf 10537345171) (lf 139654889193596) (lf 10537345171) (lf 10537345171)) (lf 105015777091735) (lf 9298154428528259072156) (lf 2056315)) (node (lf 1286285) (lf 96114251522628260181950494) (lf 1892455) (lf 3252619)) (node (lf 15302230178) (lf 15906480269) (lf 68726792478765) (lf 3342711)) (node (lf 7449468967) (lf 66526963769429) (lf 1007715) (lf 123157516910646)))) (node (node (node (node (lf 1122313) (lf 1736788) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 6241869851) (lf 9224480056518695862450)) (node (lf 100615985504407) (lf 136901614182553) (lf 1843297) (lf 16980599005)) (node (lf 18144022470681) (lf 4362477601) (lf 9076870068535266164902) (lf 3227927)) (node (lf 1035927981531652258) (lf 14295916691) (lf 139104396091565) (lf 92369446043676))) (node (node (node (lf 148437157003280) (lf 139652204838996) (lf 148437157003280) (lf 148437157003280)) (lf 132503030833321) (lf 68725718605909) (lf 7986798679)) (node (lf 14563877015) (lf 12550774941) (lf 1013431976714698912) (lf 1148555359906676926)) (node (lf 106113677893785) (lf 125908377247941) (lf 136905372803303) (lf 3178821)) (node (lf 15637815465) (lf 14564368581) (lf 140203907735787) (lf 105564391079976))) (node (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 139103053766813) (lf 66528373178456)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 59930430971973) (lf 8389533793)) (node (lf 1400995) (lf 6241755205) (lf 4501501009324950700074) (lf 3195219)) (node (lf 59376849494028) (lf 8191327264458147414166) (lf 132507192074417) (lf 123156845821996))) (node (node (lf 14228357266) (lf 135802505322647) (lf 69825364451415) (lf 8523833403)) (node (lf 2080595991) (lf 140200686117051) (lf 65428391780391) (lf 3178761)) (node (lf 56627600613411) (lf 132506252353741) (lf 62129722466349) (lf 85772107743256)) (node (lf 11879702695) (lf 123709622509781) (lf 549504032302579762) (lf 136351656640566)))) (node (node (node (node (lf 1188972292932182020) (lf 1884262) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 62126769446957) (lf 14832853203) (lf 16980549861)) (node (lf 118209782210711) (lf 1116994424628641944) (lf 3579091739248066953248) (lf 2089087)) (node (lf 35736342732825) (lf 106115691389089) (lf 66527500755045) (lf 3277083)) (node (lf 26391030841352) (lf 981902380739747986) (lf 130307497500845) (lf 1277980))) (node (node (node (lf 11678236816) (lf 131955757547606) (lf 11678236816) (lf 11678236816)) (lf 106114751733905) (lf 68725987057749) (lf 17114800375)) (node (lf 12416458905) (lf 16980123821) (lf 6913040483) (lf 8523849841)) (node (lf 106113677861009) (lf 21878194247) (lf 132506789388457) (lf 3162439)) (node (lf 32438747504683) (lf 48934106587159) (lf 140203773485287) (lf 123156577386536))) (node (node (node (lf 1237139) (lf 136354877866086) (lf 1237139) (lf 1237139)) (lf 12550824083) (lf 139103322218701) (lf 136905641107641)) (node (lf 981871590655615122) (lf 69823350956063) (lf 59380406698052) (lf 8121098305)) (node (lf 12013854883) (lf 6241755149) (lf 16846282987) (lf 3318163)) (node (lf 15906218125) (lf 9076798001593970114710) (lf 1085498367919587504) (lf 136350985551916))) (node (node (lf 30238247673875) (lf 9076626847213796245654) (lf 123710025195735) (lf 16980599019)) (node (lf 3468267126628559306774) (lf 140200686117039) (lf 4353927054535982366758) (lf 3326217)) (node (lf 56628540137507) (lf 131956429430988) (lf 68726792233005) (lf 102264782405656)) (node (lf 12819226795) (lf 123709622509721) (lf 2007251) (lf 131953878499386)))) (node (node (node (node (lf 11275534473) (lf 2080894) (lf 11275534473) (lf 11275534473)) (lf 62126769446929) (lf 16846151899) (lf 2023543)) (node (lf 1253401) (lf 549473243359494170) (lf 123710025179297) (lf 69827243532351)) (node (lf 35736342700049) (lf 869299194036617376) (lf 66527500754985) (lf 3227943)) (node (lf 11879653543) (lf 51133264076869) (lf 9298226494919463764140) (lf 125354795368476))) (node (node (node (lf 3288473609) (lf 125359358771296) (lf 3288473609) (lf 3288473609)) (lf 8855234388183685070992) (lf 51132995575837) (lf 17114783975)) (node (lf 7969822190145161576584) (lf 138551351525532) (lf 6913024035) (lf 8523817057)) (node (lf 7084274890716363292816) (lf 15436792007) (lf 1080992019110461608) (lf 3162443)) (node (lf 58827831861283) (lf 4353827965996922093590) (lf 1144046262788374702) (lf 136350717116456))) (node (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 531458844581576742) (lf 139103053717661) (lf 1121531563521802424)) (node (lf 10805813403) (lf 69823216705567) (lf 130307766132933) (lf 3162371)) (node (lf 15369314467) (lf 14832738501) (lf 62129722712165) (lf 3211631)) (node (lf 4228259887) (lf 48934106603545) (lf 1007735) (lf 105565330604086))) (node (node (lf 47832447000599) (lf 106115288719513) (lf 123710025162911) (lf 17114816731)) (node (lf 14966595743) (lf 140200551866527) (lf 131407277777095) (lf 3326221)) (node (lf 127004935774371) (lf 5839167571) (lf 132507057873069) (lf 117657945423896)) (node (lf 16040583343) (lf 136903762026649) (lf 2023635) (lf 117660629778496))))))
set_option maxRecDepth 524288 in
private def p2484831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7642da85b1057e21a43fd8417119f1b3440e48cd901e232e1ee8810918b23143d881d90b6a16c415f88690ff6105c40e828f11931b3440d48c7827200da462c1d90b620afc28988170a3e146440d88150c6e184c356865d058a0a1c441c7e11103090445f48698a26205c43487b10a3e146440d88150c6e0a34309865c90d308e4144886d10d2231418f486d85ea2202434c23902520c7a377c02f002e1c043b486ee8e171cf4376c02f0dda1c2a15fc417103a21b440d81d90b62205c15f87e10c6216d4434887f05f2220c01b48c5826e00da434c6ad057e1f84436881b082e20740ec85b1102e16bc2da864110fe206c31888690c9d2216096813d006d21a640883d9110a21a41ee8037101e04b425884ad06de111c1a5488391061b2c461c13d1025220e32786cb11060f64460c4b11025220614482f90472220401b486d857e1f8420b881d03b216c440b833d0b6a168c31b86ad058a21b43fd82f905de00dc3fa823d049222fc3d8853b051622a42fb88c09103006444048c18492205c318833d04be09840b58073036a0f5c00c881100fe1dea45fc631118121b616286370c6221b43bd824104c201cc03f881107aa0fd445b486d858a18c445f886d051e1ec412088c182ea097a436c2c50c6e18c4458865d0cc6203c30983f9102a204425b824106fe097c43685ef02d61ec433687f505fe00dc11d8019036922fe31885350a7620543d888b5896e223e0ba84f2857f105c40e81d90b5e16d432186ad05ea0bec18187fb006e223c40d88b5057e22da44dc3f910210afe40e87fb1136203c1ba82bf117a12aa15fc8bf0696112c15f48bf88b20afa45ec3d907ea22ee1d0837f1021226e36988131136111c45cc451069522d621488b5101e226c45bc6d31025226e1fd889a916b10a421b844110261e5c43888a091670a1c458c3ff0c2a197a450c375095d223e17a887e882f105c2f886111036185c40a81d90b62205c28b86230c32203c2fb833d111e20441e6889d87b2193a447c5170c46223a20bc1d90b62205c2d7889d082e187c31b88a1103522be1ca860e915b083c18848a98a761972373c001005e1b8c3b58702882f1ab444e81d90b62205c2d785b50b4622a440d84170b9614d429d8695102a1ec4214886b1112229c409880f096e134c26a835106521b9c27985e30c620e843f083d907d2197c455c2870ef51b9e3cb817502de1f8417a82fb060622643fd87f5006e072c08e803901ba036c01480c50dfa1b9600086e70dc922a644e81d90b62205c2d78623114322a44508694915322244538813101e0f9c327489b86ea12aa20bc6ad058a22740ec85b1102e0cf42d785b50cba196c1ec88a10d2a10a44358889114e203c20b87e10c62090413083a100e60df444d441786060a1c1338899006e101411a83d70bba105c1ad834a914315742c38893102922760ec85b1102e0cf42d78513113a206c31b865d0d5a0b1445085870b1a20541a585190f620a3c142877b0fc218c4120826100e601fc40888a387220f5a450c5130cb60b1432e869506261fec453880f10d61e5c4448813023a10a428988a111461ec2453c44d114b11741a548a387b20c441d0819506fe02ac40883f90ef52286444828f050a06b43f085dd0c6209041ad834b082e113420283d7113f01cc130489d8a2607642d888170b5e16d428b851f102a1ec42c3869510d622741af835b09ca17742fe8163047608e4356803705fe0af244ec1d90b5e161c34a8889102621ac21485b1102e188c19e834b082e113440783e7111617f435682c502c622643f0824104c20e84039889b86fe0f5c408489985ea0bec15e488b86621392444c44908ae0d2a0ecc6a90be217f431b863f1036205c444881d03b2144c28b851f102a1ec42c384e50d2a175c2ea835904760cc4229837883b31aa431b881b11161fec0ec88978db2204a44ac03100660c12449c4b709a5076635486371036222440e86411022187c2ff85f103b2161c2be858d06961124447880f0c9e0f64448c3330765223e1ee864e90eb00041a186e50eca1d0a0ecc6a90be2222440e888b03b21abc34a845b0892115c1a5887505460af2446c4530d29222e35486410c6e206c357861f05f20bdc01b88850c9d2226354863710361abc36686cb0ff6204c17c82f705de00dc44187f5047a04f42ec866d095e1574214868a910f0d24233488587b221a41ba813d096122060da814d031d138e27183b290f30dd411d85da83b31aa431b881b10f2163c40e81d9046621fa0ecc6af0d5218dc40d88790b1e20742c5863f110215fc2c8834b0c8222142ed85410d9a1b2c3fd881305f200dc09e84af0962111c203801903b2013a442c81b0b1e207444088838d9a1b2c3fd881305f20dd401b488185ee21fe36687fa90f31aa42f8863710361abc43c822503ee0bdc2ec88750ff61b3436c881d10261a541b7887d88920d2a43cc6a90c6e206c31f881710fa190c35786410c3e21e401b80fd05f21fec408864f0d9a0f6443483dd103a12b4229880e90fb144c28f85d7045e1ec243cc031046a17641ba881310f221ee365881c90f30adc158830490ef01ac3cb48758b5e156c2fe86a890e719f433f834a90e304cc093803690df14c40c281b490db05d427985ed04bd21ae22784610695169e0bc85a709e521a640983e11021) (q (ReplayFast.packedGroup 6 0x72c3428a1a894f0bd413f813b063e190c35686ab093612640f984a7008a02fc074805700dd155e321820108d2283c0e586850ef21dc417a8a2303961a1423e877f07ba1b243c38a1b0d5616c43c2851f137508062348a0f03961a1410086430aae1de417a827d1442288e50d86ac944312742408a1f863e241e11b89068aaf0a0c3fd813b05ea261c18f8239044e155c24d8499094d155e32186af0d5a181c2ab8273030a16f250ec301060600da50cc37f07412856364883692cb0d6c1bd420184021dde36488188c0316dc1a544a78962120401b420188d2283c0e586850ff608e4100813b1429106e00c804e8403072c253823908520e6434287750c4e259410082ef05ee1ddc442866d09620f642aa85dd0aba1a2a100c7750c4e08e40e5864b040200cc09e86af096216bc1ec85550bba0d8c439834b0b3e1ab4225841b0c020b04153815f0391259623e84150efe0f742aa85dd0bb60d8c358c5af06951556289864e840308e4358849d082a120418f80370b6a25942ec81ab0aaa0802358ca190d5f1ac42fd86ae943316d450c8a1b8d0221cc22c82c09433221425886ad0c82101a253c2390d0a129c3bd8a1585120c7c1778a14910f0d1c4434a1786fe0efa234c685073203a4232c469068a119250ac0e90581265e0c28996941f1fec5078a138d96204a508c5e30741283e1f58429074e0e841be85e30bd20dfc327868b0d921ad42ae8573103e144c1908a051032283628988111412177411e822b0c82144c01b82f90d5a180c2f98a0b89ca2052504c64106de128c1e6833d10e616c43544a07898227e2502c49b08fa120441b896b0bb9280e11c831e9403130426185c293ff15640e449718be217d44b849fd900227ee36788068dbf1da436f80008e671d9439946f38eca1bca4fcc63f0b62141a4fbc5fb0be227d62c68694922309f448849e98cda1a2c364855d13d127ce1e983d50722122a4f8c85b0c621fca4f7c83d0c661fca4f6c3f507a127ae29d86628e931d241a149e98bba21824f3c3e901552796291819c93c7090413149e18bfe0eca4efc44d084d27762fd827293b712f425f887493b310dc1d049d780f601dc37349d587ea197a4e9c5fb0be622a24e8c231044600da4e7c3fb0cbd1c0e381802e939b092416389cb80fe18cc13049c9896e13c24e3c28d1161271614788b093870ae43d449bf8c0a17cc4df49c1901a219436c8848937f12cc1ac83b2937b061413949bb8c4a193a4dcc09504ed26de31387f28e871d0c1a149b588720e824d9c09307a5124624880a493630fa409180a4935f13542f583a2935b0fe432f49ab8db621824d4c5fb0be6269e14384010cbd2696311885a934719d440f474582fa09ca374c3430dd21d124d0c17105b2097a4cfc6170c06130c4448694933b1a2c4cdc5e709a5266630983f911d1231e09588c6932f234c13b4995812609da4c9c51309b126460198231060e0c7a4c7c519131b05d40cc498b8c2614d432e455586c615541a549898836035a4c3c137046e0a2418f42e7805e0b9c395c7070ec21caa4c2c0ff009200da4c1c605076619dc33c832f865e0d2a4c0c5b10c7e21cc28386a908fa0cea4bfc47d0d5125f604883d092f716c431f85db12d60be424086b092f316bc2be85d492ef11dc1c883cc92eb023c01b4973871a0eca114c229006d25c60c2850c92df180c355496d85ea1aaa491c675124525ae11e822b006d1cfe2f483a08dc31b8439f8342828b1dac3714143828600c40a2496986fe0ef24b3c66f053925962da82290bb5258e0fe81f30369258631682dd04c1257e36587b68e831d041a142ff8c8609d217ec2fd05fe00da4aec47d0c821ab24adc60507a1256633d868110cd0bb636c87e685d70bac1764957896e205a4aac6371151254e40989518db620624a7c2fb04e9253633b86790695252e36c86d71085252617b82f9006d251e0a681b4928b0ae440e494385d209d24a0c181006d24fe308865a927b184447146618c7a198249dc229036924e603587a48ccb15740e746638cc617c4332493788fa0f5249ac4c109c924ce2ae84290d2924c625584b301fe04fa497c643060609d2496c36106be1a52495c531102d24a624089278b6a00da492c6750d2924862c38920924716c435549218cea185c34a491f8c26198248ec611067e198239dc7610e75246e163831092331a04153433f8c7218ec19f491782fa094413b49158276100405f491385ea190c35542ed85da00da488c1811217242c178890f8c0209e2486c1f101fa00da485c2f104e1242611381810369241e1138036920b06d40a6816692070f74480c37f074523fe23e88fd8c820f4247dc4410d1523e609d881291ef1c3438ac76b0e2908b647b822d045e201a47bc7c704721f5247ac1630f911c8e3b5872291e70a3c144880891e301a400248ef827612ca476c7b1102a14dc40c48eb907e214c419847d0cea190435448e98c7214ac32d4105820a035a473c63b07e2197a472c02f06861c0c3b5874091c718dc32d48e18a6a196a46fc6370cb9237631c852b0cb9236e1c583d291b3030414f48d780fe204246ac10100be0262469c15111a3094c00248c5871a183a434c3e51021105e1c583cc857f173425741d9857e144c20b881d03b216c42da88690ff62314468881b0c6e198c20088b691a3) (ReplayFast.packedGroup 6 0x88217fc2f505fd2b2625d84d2958f0bd44ae4ac58722183a561c16d03312b0612f8a4b04c12afe23e84ae89eb0cdc27a4abd8bd219c433987510e9115e6191857895770b6c1304ab98c2e161c34a4aab955a2aaa55bc21103392ad61a5858d100d2ace1b784ae9563004c08a80aa955f16641a54aad8b260d2a555ca5f10992a8e2c78aa28fa31f542c387d095530b8c1708702954f004c08f80aa954b1d443744aa38b2a2132550c73306592a7e008819c8ea30e841a783a28dd31ba43a88444881b0e04063843108260f561c0840d074105160a28088824b0f540924a9d8c76275254dc71f02f5157e2af8a998972134a54bc38108560e8254ac25100090a8606282a080eb298c0e781cd004a008c03a4a93839e073401381bb0dc21be203ac243037206dc0dd87430e921b943768383018a01d402a4a918ff61f84547c63d05021972546c2bb0b1e1e8a545c3a300160d4c0134a7b94f60f4a544c739066e13c2543c2d505ae1baa542ca330d292a0e03980a6950315442de4a7f80ae026a53ec123022e1e7253dc09709160f3253cc3e9136929de283850d03fa16fa53ac50703fa29ce0a6818a94e307cc2de4a6f885610d43a44a6d80fe18cc12489cb04c60efc05382db05b205d40098a6b8dd61ce419c4a698c6205d428c8a68892301fc1bf83e9092129a625b84f489231d1c24883a094cf185c4274121802604840554a65837212fc0a54a63842200840e74a618faa297e2c6834a94bb0c4c3554a5b8c061aa252cc3d114af0e441a54a558a5e1972529c2dd0c5a0924484825f149705c452549df85b2277a528c1b70dcd292e0b689d6946715742694a3187260012517c6390c22288e297865a943700c411f49ff8c5a097a4efc24902e206dc12f85df053924661ba84b2922b0dd42ee486d8b6e131c2ad476b8f1a0fb4424476990d21dea3b3c3cf07a2191419e47658c36130c3074247849e0bec48c4245848a091c3724761897217ba3aec7b90ad21ef23abc24104c11d3e120825e8a17142c2fe850e8e9b0bdc43647478c66277a396c6791229000639680008e331cb438c47138e5a1c4a37fc72d0dfd1bde39686f686871d5c1a1402f8eae00ba37ac7570de91d063b0874c8e3f1d9438f470f8eca1c3a39cc7650e710e263b583888e6f1dac3a044658ed61192398c76b0e611bee3b586fa8e031da438047098ed21d72382c7690e6d18d63b3863487131d3c1c443438e8e0d0a017c709005d1c06380802e8dd71c1401740018dd600024a0c283128127b628c889293bf0f7c26749d387d602aa4dfc451137d169e31885a692c318ec4f64915871a277a486c51711252426124896091d309f448448e7851a245246ec28b13a51fe630988e88fb7185447347738c2623720fcc1f913fd1c1e17a831e8dc711f425644cf86fe01fc1de44a78e0e00ba0a2c001028a1c32232c6e300011066024890c845b180c2844225846a089401b42018402292c11684a70ee508b610084cf14961f1c20c80e90d0a0e64232842907d6284435a864f0d921f6c28987d5045a288c3d5851f0fa5129e10084cf14961f1c07486850732119435a84a6883303a421483990d0a286c3b987f907d6284435a864f0fb61b2428986430faa1064233835b1465286e517827f14620c7a253c7db1436129a525c4cf01d2292c3fd4a4d8c92025c13a4a4b83a61a141cc846514961fe4526849d1472190c35786ad0c0e22140fe831b04e5293e03980a4949b1a141cc8a4b0ff21b242328a390c861064233835b149a2064342839908ce0d6c2148a330a2628d2526c3d907ba0fac258847d0efd106620c84150d5927a630382728ff31a141cc846508520ba417a86b514421e343fc82f107d60dd4508864f0a2627a2525c685073228bc13f831f05ea28e2524c5b50bb1290604983ce941b16bc3554a0986b60d8c2ec44cf8402133c3e4472b847a0dd42ec44cf8e561b2435a87fb099e1f82502c1570c1d133e40c82a908521fd440f8a410cda1a2c2ae84cf07b20f741f588110ef611f40ec84b10c0a2822267c6270852133c32783a1074e144c1be837f064228145064a478aba1762395c2010e561b2c3e7472b8d0a0e6423282b514791c6e2d885d687ab00bc38087690e350c1e0198031060d0f3e1e785ff07a90b96172872b005d1c1e3b0870692df16c44b789f8936f18844db4a4587ce0fac3c04a438c4a189c3f249918b22176209ec031027a0aa44c844cf8c4e193c1d083a70bd2133c3454a41893a04f444289490b6a1aba51fc4291431256e4ad86ac913f0b1444f4a3d8d96200251dc08d07a108061008a38928309d4139808f128128e635a881e946f106c1b2802a946b28443274a338bb617741b18551069528c617482c0945f04bc09d846494431b2435a8860934b18844d2493786fe0f741d042f185e60bc401b420184021dda2abc6c90f7911a636487ec840311a43fd8557040224da4ddc7e513030f744dd4937944210a449b8981145b2054515c5731339288e2d88a2312f5260629484c112f60dbc4c04937944224da514c96b0bb124de3d887e1102e189c1208175067a193c13183d907ba01cc4088641126d289e1558792944328842d88a258f62147c40b4a219442288e1ba849b12921aba510c5130bb608f44b58a0f92921204357455788d2155c3fd8399094e))) (q (q (ReplayFast.packedGroup 6 0x145628a8c1d109614744264c1d8a32148c42a45158f721ef428a87ba98372064291881498330fe419d49ff85ba27fa60bc595057930563038ba09827176c1ae85d698230cf41eb4c0f8a6a1392606c437180d302e21b83a68153004c0544763805e1d8a5f3c28d17cd283633e8a0c9813054c0b24c078ae63016336868a947711f41c98a3a9807129c38880889803214c16987e897ff18fc28585070c0613244898b7703152ff613f827497f711f41fb84ac8c1b181c30686a909fe0f325fcc2c5058e1ab434087f497ef16442bf834a97eb10e41bf83db07412fce200828f13d52fc632d865f0a760a425f7c613151d2eee5ed865a9767268c30c8b45889a1a5253bc63914ed2cd63218b44963f162458f4aff867e2bfa582c3f5160916863238b348b37166c1a385a0971318fc5dd4a778c2629da58fc613163d1036339840c8a1f18fc2874a7b8c9229ea080c637020125be31f896e960b18ec5824a65849629925b8c64317652cd61428b8892ff19044bf49b38c9226ca598c63916692c462978b30954718445884a61954629824dcc6491371025632480949697161c5b84aaf851a2d2a551c585155d1f4655187d090db19f44364bed82aa0632595c51d16552fae22083a097d3015c05f4be78802198a5f2c2c70ead2f8e03f83e3161d2f86109819897bf00c400c8bdd813a02fa5edc637103d2f661ac837a97af20ac1c58838961b06143238b0c97ab0ba4127827297a705740024b0d8a5a2c325e8c2b300e12f3e42c82b90f412f3615b87cc94ef13042838a77068e1544445401b8066006c4744a4d85e2293401b4bcb856e1f225e4c56909a52f1e15c8792978b081c5cc4095872602541eb4bad975a2cf22d2c68105f61aaa2a7c5a50376153a5e1c3970c1d2f062b68892977f094c04d4bbd89fe1aa25ddc9f90b620cec5dcc3c50d512ede2258426976b042c2444b3f8c262cfa5d9c181060209ca3a2c2510e892ec60df854e820319742f986ac80bf017c0804baf855a1fd25d6c18507912eae26685ee9753224c41f4ba78ffe085c3e64ba585561fd25d1c2430bdd2e8617b85b50d552e7e2b48892973b184432e40ff806e252418f80ff0d592e6e1f483df10612e66253871711ca033c338829e8203040404d4b9788f219fc3564b95898e16b42884b93803a02fa5c8c50306792e3e2208a1893fb27f44054b8d8da62e2e36d885e97132c6c2fc8533030a25c433183c984ee0f2419d49b984a626e25c3c15f00092e1655c890f88520e82138c90f04e12e0e36a86bd10912ab62c08aac970316345bfc57d06952b1633f8641158901661ca8059084d13462f584d096fb188c5bdc5170c9d2b3625c8acc84f30a2411b822705e200dc047827896f3024c32483f311b52dde31f8b7695d7191c57546df8dbe1cbc1954b778b760bdc3554b7587660c8426a471f8e3e1baa446c619111907760f081dd09e52dce13b860d11f9248e31f892296e314a45b7c4c116db185c2724a078a52281a5b5c5b10c7e1aa408586aa96d308042574a0f847a25ac2e78a0e96cf189c3274b658a660cf24e7c615139d2d6e1ef8b5a96c714cc5b0c33d16a12d7e145866296bb05c40b686e696b701fc0534b5986420eca5abc6370a5e143a5aac47d079a0f3c30283930132041c3564b5387162cba287c5b112de27e428784c903f6062a5a8c38b07e218ec5974b4f8c0a1ab2598c637166227e248fc539123d288e31c8a2295c718e42958ae2969b14d43314b4b8c6e22c24b6c2f512da14041394b49822e02aa459c63d11652d1e31e828511512d1617a896b0b9e25b43578607021224ba5a1ca7f04f12d06309863d050a2cfe29c865c967b0a14299897116352cee35683c704e9224e28a88929673148c0cc4b3791a6183a59ac5330a1d2cce31c8509166317d432d4b2f87a60f340848057013127ce1e783d313e618340858a4c965b1c0437cc6f9004d2cae10d819896530dfc1dd4b2787160eca592c4c70c1d2c8e1f18b1c964301f40f182e6963f14d427283590bba17540f985c2962709045894ae3898214340a68ae2963b01fc0524b1b8c722c66299865c962f01ac15e4b1589be0d841994b1385a622fa57dc07f15f52c4631b86750c1d2c3e08c80a4961b13042864b0b93462ae24f3c12313cd2c2631d83f1082d2c1e0fd81fd0d552c1623e8a9d0bee0f320e4c1f503912c0e0558b0180120e8a462c615118907260aa81c8845308ec1144aff8cb614bc19e4afd8c7a0a0432f4afb84820b4c1304af98c760fd423e83cd079e17dc3028393153a257414281070131250e127894295ef139c29f4af589e613c40b9870b8e160cda579c45115e30dbc259415782ae062a577c44708f212b2576c01101552bae13f82f112eb09cc13a818912e92a662b28a9888e31d0c23886ea95d301f403c86e6932316d423e8885096108d611a8373132116e62dc86aa95cf18f41408a8f0bf209d2572c57309a52b8e31c850d0a0e2b860fe818a95bf18ec1fa865a95bb0fd437149d5850218f44ea490187be240250cc3df143115262a485ee95b7030c08780da95b30fa44ec4ad78b1215ec1a54ad58c42207a569c2c50d5d079e0f381e103312b4625c84d0934309244d04abb849201ec55d4acf8b5e19f43544acd8e8612ec3724acb8c8e13240c385088e53092445f42218e52) (ReplayFast.packedGroup 6 0x45c18880db15b6151410c8209018e23925f8c317101d2d4e1e48bbb04b218d41b583c91776171429f474b8bc2328c269855d124a31f21b5c3c9177614d440c833d07922eec28983171896203c40b8c91103a19d41b589e709df204c23e895d04ce0f3a1b5c317101e312c33a821b0996178c009801116a60e841d1875108520cb434a87310aba1d2c36d836b033213bc2e44b5387d2028c4098311058a257231ac513062e312c32584e70a5614bc40c86d1005320641e48a8500521bfc31a40298436178c2f0880f102a207433a819d0026004426a84d318b20c8c2ae87c900521a5421482bb07421e5c05180dc950b178c2f0880f102a20741ef8675074210a454243178792027c30f8bf1062e0a1414587df0c6218cc3ff83f116a50c5e5f8831707e2316a18bc31717e2321a641cc831929321e3fd8817050218c43f0431787922eec297881907922eec5f88c4b013e187c65886cf196a1ebc64387b705022d5423e84fd09fe183435786a9158a0c5c33e8cac996b0f245dd852b19672f2440a4cb18f620f245dd852b17e23222656c9bf069532964238ca1856e1f3a64cc453127d322640e87fb102a31645e54c878f5e1ed414086330f59316e3fd8281191d2fc662583c9013e2fc462d82850da6321a62dcc4b1912316c32c83f119220c2404f82910676322c40c4c5b97e2312c30f86d318b60cf46508c9098b70f245dd8c5b19131b445f8c30918960f2404f8c89050a321c36d8bf107e2323e3f086331021321e30f8c8699130c24625809f0522323c644865907e20cec40c8c8b1923326440b4c8d8f62146440b4c8998960f24184809f0522323c40e86750c3e2eec2898cad191a32445178c89067a1aac133830111b63294229888d0ba2163c2598871113132466258675192132b61e48bbb18960c2404f8291191e207433a861f091e32b46248cb10a7e0cf464488db04ce1aaa658c6750c3e32bc64486ab0d520c0c244844d071a24fa657c8550c5e20da656c3c9177614d440c4cab80e6236a647c6db18f61b6c647881c995311f41e64c9b88fa25741338960991f326c62583c91776144c6474ca78f7618bc3da4ca5908218bc4184ca3906618bc4254c8f8cea17844098c8f1029326e625861f0ff20cf464d8ca18716327e1e68c9d88fa204a64dcc97193318bc4084c978ff2205a641c631190532563f586331069229e2c383ad09ca130c4534c938fda18cc41b4bf18c3e2eec5f885330fda18c442a4c918bc2210c4268c8f94662232646c5350ff2210c42a8453111a18bc26f8b27106d322e4b785b104ca142a63ecc7d107532265dd86750b5e172c34a8bb31149321e6408bbb0a660cf464286310c662d4a642c7e70fd62d54641c62f0fc932061f883fb18ff20c431987e698fb18bc42c4c7b87f6204a5a9cbbb0a660cf45a9883498f3137c34a4c7790ce1b4c4244c69871a0d2a62fc0f105cd312e1e4881e983b1f7c318880496bf1f7c31987fe967b1eb462587ec96331fc4319883a879318841e4881a93ab0ae4036493f876624b419943c98c5a0f2449f87f10c22275249fc62d079224fc31587e507ea317a4eac3c90c5a18a43f589d50f5a2c6c31683c9127e18ac3f283f50fce27543d6828b0d8e1f7a1e4c6290792205a4b8c61f0cb90f2649f89d50c560f241fa8c2d167a1ed21e4c93f0c3e2c641428533030a2d7c2fc83c912e12d7e58c828516352c6658c89d518392c6630f861116be0a1458c4b5f8c2227543db86c30f7a14bc54786c70f5d24fe4ea862b0c5a18a463487eb0fca1eb4299893f16be1f7c63acc730d761fc2639c61115bd24fe3168c690fce24fc638c6b90fe124fe3168c690c521fac4ea87ad0a66187c49f4c698c5231a440b4c6f8c22197a634cc6913aa1ec2636c3e9102531ae023804d036931a61428c638a66198a62ec5330cb5313629987b0883f107c30749d593aa3132625cbc90fd12fbe5e4880293ab18b43158c4b13aa1fec3f0881105021f6a4eac62913aa205a53bc2b910b127566348c4d13aa14ac3098c5d0b8a1a5c53b833b15be18b46268c6313aa14ac5f787e693ab31a44ea4bc98bc2148c5e449d598c631742e28c4d0c5618b42f08811183620543f0881313aa18442698569103931a63618c5c98cf0ae43cb4c6398961fea62ecc4b0ff618a440b86290c5a313462e87e110323134140862b0a5e198c40883f518c5319621b8a1098c7203c630c5e3103a2b644094c5f8d721f9a62ec8170fc218445478c5b8a5e206262cc5e10ada315e29184d291ef014406788f70111312e35d8c4a98ab184c29a8ade9897312c40e4c518d8a217a625cc4d0c561b1c6288c4a98a718ac4084c519022313e1fa8812989718a43628c4a81c7038c0364c4d8c42206a625c817189328bc40c4c4782d60662622c7d10fb2162c42f4c4390561e9422f886298830fac3274661850a198261fc0010e791c7e38f817a987b0acc3fa4a7f94fe09d20aac155031530ee08c80aa9873022c13b4c37802a1bcc37549ff849227fa5aac64116a930d617a86ae9867090416989ca98630a3431d89ac985f0fec5dd4c2d87ea0cea615c0f1014930a63698842951318f41408bd4950f18a425b819d00262a245434c278c7a0a1c4ca4c25909e21742b4886298472c4c3f64c218482272a60fc585069530763db86b90f81)) (q (ReplayFast.packedGroup 6 0xfd41ec800b0c2a18442f985f5079229745c48c8910912976542865303420a2c299866307ea0f6432c8a5d18ca204a52ec00b0c2a194c0d0828b0a66198c54283f50cb220a436788228343194c2998a850016185430885f30bea0f242f181a107ea29745f78b89105e2b644244bef9712219a52ec1a1150a0fd452e41a18342318c3294bad8da221820d0c6530a66002c32b8c4b175a16c40d08b32975b1fec5a9865894bb196400586150bc6204c5f78ad90ff9196600586558c222072329c00b0be617d462586550ca62e2432c46558caa002c30986110cc614bc5f8496d8be617e44b6485b960a11f45de4655801617cc1e4861f0caa207c32c85b114b9196600586110c262fc232ac00b0caa195c54286110bee17cc1e4809f0c3e0a4440f8659193616c442d8b8d1641216e00586130c22216a542c00b0bf2187c5428c81191e14cc5d6866299032a141428c8e950b1ec40058c4b0bea18443098a8518b714bc19d89f890b7216c3d74bef801618442f2cb8d0bca211a590c00b0c2a1844630882290b72fbc403465996660994355400b8c3e002c32f885b1642216c0058659153a204a32cc61f0016197429987730a5e19645f8c7b1150b2a1440c4bef97de202a542c8151792207241ec9cf1025196604f800b0c3e197432f865910b60f243b9881f13462a14342851310792a1630f8c81139e2fc4400485b98b62a1430f800b10b6197a644c3c910ce3194417485b87b2216c40e8c65101d321e2a884631249321617a86ad078e09d41388251160e063262dcc5b150a187c005865f07b2216c4078a110872319a62dc6590ff52fc617a89130d5a1404138827302122efa542c61f001619743b9852f0cb2313440c86cf1911196630f800b0cbe19645908a850c3e002c32e852f15372d4c40e4a858d0a196400583c9150a0cf46488813160a207a542c6590c3e002c32e85130cbe0f243b98813103e273c1fa883d950a204232cc6590016187c45489508cb3196430f800b0cbe0f6441e8c4b15361b4c2f187b1101e205440b881d08170e844f6842908152a6e32c861f0016197c42dc3f1192120f630f800b1316254232cc61f001619742978950842b216c317883c8017027c2f18c4b00160a145f8821515b21964005828517e2178c10a8ad9153517963688842842b002c1428c4b013e08542f286598cb214cc19e8c85114718c440b45e580160a1410a8a9a84bb120c451421580160a2c3fd800b050a312c5f885e314f20fa41d08429152e1d444d881230db620744928a8d0bca1f843cb87c900f6097403b82b306221fd4103821517311d2e031842686d7304c263834a80171d2c005836b0cb22a6e64789d995be204a3a5cbf10bc6027c0058291091e29e46338c608e6b210431887e68053319c40e400b8f6200a4005836b0e96178c5f883d9074210a4625881718c220544f6840b8aba2492014c7b105021fec39a836b07b2178c1d08659189600a421b86d115350c5e6168812832b1aa4357860304ca1422014c4e7001609641b58659062e312c3258195185a322c014419589ce178c39a836b07b20e8421489d9154e0e8c3a8800b0cb2312c30f8195107e211c42183290cea249462789230b1e16c45b586a90aba0bec3e7889909121fd410780d908162a4a0cac3d9154e178c3a883a10852187c09189e714f22a5c5818195191616c419d8c61078a2e1633a86a8832b1784426885f0f4624942ae82bb0566134c3ea87f5032a2a4a4ecc00b04b20c5c625864b0b8a00a660d80288e6b0a041b58659062e312c3fe87350da220a46458c2d19451cd618b84e706d61964625809f0c3e20b433a87351052322c2d88c2d0d520f14202473580160c5c41282810ffa0964625864b0b8a148c014400b80160dac4ec83d90bc62fc41d08735086e2c863a588128e6b2fc41ec8735189527661b5800b190e1bfc3a5c3f51921002e1b5865907b20c5c62585e30982002c3d983a3064213943a587bd19162d2c61687c113b21eda3a5c2810f5e187c3a582810f5e130432c85810b260d2c36d87b7185a2e5c132850c80170a041b583d91896178c5f8800b13b22c8440083f518b52c861ec85e313b21b4432c8a9b9032204c6168c8a80170a0412c87fb098219642f183d907460c842728c4b00161cd2545ca9b0df91cd62f1881d103219d45c2400b8aba132c1ec821b0dfe20741fa85951022002c3e446ff8db6204a005caa70bc61d441d183a1079207340e7800b065a1cd437f8a8b022e10c418880a500ea2c82651c6d3104531f62d8850886d70f245dd836b18fa1eb43188c4d0f7531f604f836b05220c24643836b013e0a4463e83c9177614bc40c8cb30612322263ec30918f9325642c86310fe10dae140836b0ff531f63fc8c8686d70dac3d8474b8da21f0231ac6db0f6d0dae12c83c917760c5c625861f0c6a0dac342874b067a32442a28c608e970cf4369874a96a71b4440c474b8c3e209c411862f1042151623e83cd09df0f3c302826712b90dae1e48bbb04b218d42898c4b0bc60dac5a98bf10a8a207419e86750e9610a450c83a110220fa4277474b8cea144c2f0861f0e9624942ae85cb0afa1aa424184d3155515162f185e10c3e32bc42a885f109a27b433a84d50aba0c8c492842907420fa4421847d12ba116c35482c505f60c043d187f50b7a) (ReplayFast.packedGroup 6 0x2002176c4c1166d038e61486230792297431382ed00c2025c07185310b62187c0c28acb0a12180c26084690db2211a234c9270476175c2c7816681c714c42d880e314850f264a58c2882af055c40c41a185f6093c13d41578a422052071c1850676142a04bc3c9001621944248cb30792002c43289a5136e01840d0827d030a027c3b58849012e14c411c81b5001e270a04bc3c9001621945c1886080c3002c1e48caf00c21efc3e186230c4a189c3dd87b50f5a0bd404b847d12ba1abc33a85b10aae1f0204bc06100161efc3db86cb001601843df87b707921f0c65786270f5a0bd431187bb0f82248c36a87bc80c332bc184861f02ae038c0308c4b136a025c3118627040211a417a8a430fd61f8c23e84470bbf22e433e85b70d5111a618480970402188c30f8b9712f611f44ae86af0cfa22e42348826812f10a4342800b0bbe213c04b82f512921fbc31888570d16157461285b10e55025e00584290c3e2e5c04b883908fa2574357867d069611441ad882b14222f241ec899110b926d665781571896018407189b505ea0bdc6148627148611f4442894911422cf24daccaf02ae038c0308c4b1852188c4bd847d0d5e26d45e4881702ae32bc62580e300c230a44bd847d140f1abc4dfc5b1103126d642585b10d9221324bdc6251066189430f8b970c4620d452189b5069614942f08bc9106e16c41b7897b09a6283c52340978016025a4dac67d1969025e31987ef0c5e215c30f8b970bc22f2442e85b1197a1abc33e8481069625ac1b78c130bb2144c519406181c6055c6578309189630a431380610cfa19fc04b86a505ea0be417b8a43069600dc44289b506e22da43f140979896018433f867d1852188c0718157195e0c244df8097040222e4413847d0d5e11a62d886c91051025e6578157189626fc23e86af00c219fc33e85f30c0e30a4313862301c6187c40b85b108d211f435785bb110a2afc04b834a937f038c61486251896188c3648a0680c330a43138caf02ae312c0718309013e187c4df820114ee257417a806094ef189453b8451104126fe6148627195e055c62580e3137e0bd417c82f7148611f44428037114211a24dfc0e3195e055c62589bf185101863f1838b00c126fe312862312ba20d43648cbe921f0e44213406187de11f447e895d05ea0be417b8099110a01843718aef0eca22e2071c157195e038c6258c29121e20724dac3ef137d243e3138675121e257417a87e0921f19d43128623106a20cc65f85e398b22f32071c09f0bc6187c61486230c4a189c62580e307d626d430385f30cea19f433f87f110b220ec1a582f508fa1abc2dd8885012e243c55f409786e20d741ac8037126a025c280827a936b189c31289b5158f189c311861f0c2e0ae45098a7708fa257435482f505f20bbc3f584c10b6e0d2c2248391158a109c03180d494ef1894311861f148620d417a8913172e1802509c61708ae32da071c62501c617cc30286750cfa19fc416883b06960cbc1f784510765038e313862501c626d63f88ac71075038e31389b501c6257417a87e2936b189430f8821148632e444682f50b022e5c1a541578bc630a40ab83eb142626d43658beb0f3926d661486270c4632bc6258a77136a21043f38847107e0bd4491884318b232824dacc4b142630a40ab83eb0bc626d4614862302ae284c63085e314f21e82630cc4b1852189c6578c651896284c0ab8c290c4e32bc2f186d514f232ea53bcc4b1852055c1f586270c4a188c657861f14ee210441887e7108e0bd433a861712261ab42db84830696164c4928429142126d633a89b50f4d29de5098c2902ae0fac2f189b50f2d284e0ab8a130d0a3182509c157142629dc33a8c6094ef32bc53b82b9108d29de6148caf198a188c53b4cc5942630a43138caf0572319663287f0942732bc1e482b910cd055e62581570cea30a4509881c9987149440a4ca5994a21620abcc4b1852189c3118caf02ae208c41387e3197a1b544144ca58d9621020abc157189630a43138623195e329442087e7197a33063648842997f18945218cbd106d329661486cb02af312c61486270c4632bc0ab8ca5108e1fc442c8c6598ca32f62d88912994b30a43138623195e32f442087e7107e0bd4491884318b2329265ec6270c461b5440b8caf103216c448987e099771e8c3c982f51245055e0ab8c4a98cb1b5442f41579852189c31286230c3e055c30d8841106231943f341578c36189431186d5140e0e2c40b8caf0c3e055c40c4cb98c36117465bc593124932d62db891298cb13046324cb38d96219a4e1cc3b1385055e5d084c10b6214a430785091226055a658c5b112fd32be65787fa929f093c4a74caf98521b346448c290dae18943118c4b0c3e204423e881d103219d4656c6a9195316c440b4ca38c4a2042071c47d07160fbc22988fd095a015c0714a07867620d4503883699371a04127860e9913204c6148c818db21fea55ac8070afa2ad2632c38b166d318e29388189853002c40d4b218db21eda52ec6d9108127063ff86598db220c20d0c3c91382002e62581a1001617dc30f833d14ba2a1459086590bc62b640058bf18c2a203a59dc5f30bf22cea5f7c6d118512a161fa8ca894bb06846484927943a1ab43558487124d194e1fa847d067a0f320d0ca850ca6068414585330cc6)))) (q (q (ReplayFast.packedGroup 6 0x1cd24bbc7750c621e12479c0b1032a002c29989770ef223cc4fe8b5e92ef02c42998195042a25dc400828f13f925de299800b0c3e25dc1478b9d16322c6c33185f50802316c3698abf13dd25de3ba86330efd02c60ca80b10bc11cd636987349147184c29a8bba8bc3228c3f040b18ff608540ca85e11002323c1fc861f016220642d8852f0cb617cc475c97f102502c6058860d8da620722f0c215032a02c427dc6d1103902c64008c8f07f2312430f8c8f10020fe427d893d18de178436d87b708fa2e142db84ff06960f3c22b80b115b913ee49e867509060e4430686a909f62a8a2f0c801191e0fe449e85131332187c63786110bc21b6c4bb88eb09a6157449288130c0311f45c2844908ae1802475c675076a1a5c475883f0b7613fc23e895d079e024418249778c3e25dc62c89a985621f224bbc3b50d2e23ac41f85b709fe11f44bb83cf016226a255fc633106128ce33a86aa93f7181c30282750d4a0f424d9cb810bb126b60c28545006e182c2dd899093530d2c22b8bfa92e31754455c04d0bad06560ca881a8bcb061c2864545943a25020cac2150bca22ac0ca8545101b0cf4582454587ea187c19e8544832b0fd423e800b0c3e25c40ca880d14661de2406c3f508fa0a1c40689a9177a198a0cac5b10a5e0654331497187ea11f46398c6f170a13fc2a248ab99221fec30f82150bca22ac54d861f10020a1c2008c6e915714bc19d8c8b13f217d432e480180161dea2f2c00b0c3e1794648880111561de2400cc910c3e20044b888ab867a20361fc8287136617dc32f48019922002c30f877b050e0fe463747658eca0cba2f2c00b0c3e1794406877910020a1c1fc8c6f1016198c29789fa901b179430f88ab0a5e2034519828707f2197c2fc85f7157d203630f8611101a0a1c4d648ab8bca22ac4b8828713fb0fe433148ab8016187c30888ab0cb925c6005878b00161b4c3c045e58ff617942978952901b002c3c086db0f0d179610a800b0bca1de4143880d11be198c2fa85f3171120360058779050e25c430889fc8bcb08542f2880d0bea316a406c80d0016237c14387810da61e2a2f2c215101a17921edc80f07b620424baca1d12e928ce0058a32901b002c30f86110cba0a1c40687870676322a406c61f0016184432e82870db61e02196c32d06721c143974215842a2034432862d0fdd27be3f889ab8da21fb2406c81f13e220344d589ef0c5a31d4316852f14bb1b143f649f193e218a431687ea901b203431687de93572cf442489ab16d2184452e49ab909214bc4d54b69967a002c52689ef07f22eea59ec62d166f1b1c3f349ef93de18b431587e4949b1e343168774947b17dc53b4a338f1627ce3688786842b085440d480580ce001210ac61f042a27cc51e8a330802197c33185f90bee293440686290c56201428187fe957f309c5c889b2949b085451e89f314661004331861f0cbe17dc55f85f9149a2eb44334abf880214bc55f4a4d880218ac5268abf812e29de19e89b2949b14bc5238503984e140c4d94a47906e1b4441d4a33801628ca51ec9f300160a1c519c78d0ef21aec3c549f3842a002c30f861113e62a74637840114231e34315877e93e7002c45542158c3e08545088a3313e6291c5268a3c93e7187c04b83f901260cf44f94a4d8c3e291c5268c7694bb1b4c4334a4d8c561aec41d4a4787f2291c2fc865e948f0fe40498c270cc6140c4f94a3d901a18ac3ff42158c3e1844508865d0cbe28cc1fc80970a5e085440f4a1180160a1c5084a33801628463c68779110b1b1c3c042158c561ffc3628836812f0854314862b106901863c686290f09002e005861f00c2025c6578c290c46189c6258a110e361fac23e8884942332bc04b8c4b1852189c030809f0c3e284423e89e90fc1284630f8a111485221617a827d0d5a181c5b88a4d110a08dc3834a11830a0bd413e89e904e209cc2408bbe93d3061417a827d13d21ab24e1c623102d08b62d8822c936b1b344da49b787d6203a116c531045926d636b885e934b1b4441b4991867614424bdc6250d9a20ea116c22d12fd23de368885c8ed71b5c40c472b8dae1ffa071c2bb10e216741ae84ae812f038c61486231912025c413884107d6284421b8439179d025e4098c891852189c07183ed012e1f8c508843708722f1c3f840978c3e01840c2809719120bd413e82730c0e09c40398c2907da1ab40848907063e043405243c9853e03bc47b40e398520f24311884107da038c31387eb012e3294030827d0c3e0bd43a282b90f420464052807311a209d238dc71b0c46189441a471b907218bc42b43c981c6025c030861f079230a4313871b0fce061417a827d137209cc5c386070ed632f466088468e3730a43658c290c4e0f24071809700c2187c4bd87f10cea1b543f682390a6216c438d8c130afa1cac354497b8c3e018404b80e30792061417a827d0e8a22e64dc80048ed709f417a8745056e059a395c4830695155e367885c8793038c04b8061013e187c1e48a43030a0bd413e827304e2181c129809b02121ab21e4c0610016187c41c86330fde061417a827d11a609ca071cc2901c60f2451e44698da61f9a1e4c0e30d9a30a2071cc290c4e1894311809700c2187c07188050ffe1f7c405838b0cea186417683c9100e14c42d88acb08d10f260718c290daa) (q (ReplayFast.packedGroup 6 0x2c2446d891f0212122c1a2844d13fb0ccc59347198e3229ba48ecb651239272628b89c893f70ca41d149f186520e9a4f4c6390cbd270e226832e935b0dfc1c18086915f0ac43c8409181220f3a12bc257115d265e19d8ae292fb0e0c1d0497b82ea27fa298c6390a6125d661f833892bf0aec3e7435586aa1362485ca750a1923f619484d491e71bcc1948014918f0b4c16687dc90fb19b45d1485b8d8a2062424c969101d02c614180930161201e143865e90031b0c3d147ff85661e6a3e1c0f107791e0621183968e6b12dc28c8ae48e5719ec30c860e8dc714ec5ce45e58bca1fea359c1f517d91936088811b0dd5187e1af860186622d2a2f2c81f0bc71b1c40945e18d8a210a2efc1cb02c914c63088a54827704ec0b244b18cee2c9209dc4c90bc90186629881e8017002c4e1806080170184313800b0c3e23cc2ef85e10bc6290c3ba87ad08fa0fdc51d85310fda1934184813b0dc612c41ad837b130e0bbc35987e3040218043f846b381d2114c5e982c08a630fdc23e85b10a6232c411688790d5e18140fd897d006d193603086270bc61b5c3ef460b8c3232622f1c5e111e6187c2f181850c1611f4326809305060fdc5b9464d8c3e23cc2f085e30c1611f44f48185045a002c3c3806100161b5c3bc460b8bc6178447980610c4a002c30f877f0c1620dc32682f50f86261c04789ac8c1706142d88531132221e430585448c9b0184312872a8bc717842ef88f300c21894005861f0ee21ed4049847d07ee23f43028cb10d661ef446386c90f81178603086270bc6178448545e38bc2177c4798061001619344ba85e301260bd43e1895f0f811936030862512f617862ef88f300c2189c30f85e114861eb43f3864d0daa1fb22b7c56f0d59193633a85b10a622dac1148c13042a2dfc2eb45e191e619d42ef80610c4e002c2f085e3100e0bd465e80930f861ef436a87b68bc701842ef86250c3e2704049884916421eba2f0c78110021b643bc45df91e60184312800b0c3e1cd432685e30bbe0bd43ff827f02760c7c2f0885b142a20ea3ffc77f0f1611f436487ff0d5d177e2f1873511e6193418480610c4e002c30f8a430eea1fc423e83f702761b8c10087e315de177a42dc09312ba0fdc4fd45e38e6a23cc32680610c4e002c30f85e314861dd423e83f702762e1425884ad0b6e0d6c43e45e38e6a193403088f30cea2b1c31282f5197a257441b85e310651936030862710b61934485c7e70d961fc2326c0610c4a216c4bd800b12ea193439a88f305ea09fc0498271121605ac18f8203033125ee41886cb107525d63c086cb0f15216e39a806111e6189c00586750c9a200440387e111e61cd433a8b7705ea09fc04b831f0406024c6238270900f189465f86d5106120063ba8781197a1b543c3473580c223cc005873513e2216c1fb877912ea19d465889968fff16c43c3473580c223cc31386250c3e200442d87350ffe1f7c23e809311fa181465886b3100e231c364880a918f11f45c285b7118d1cd6030862710021cd442d897b0fe21b34030497b91e625ec23e809311fa181465889fc8d6716ec18086b293fb26d4030497b92f6018239ac85b100223cc30f867513e211f439a86a8918f11f44638bfb08ae29624f8cca300c1216e3fd885b102526663f386d30fe1265e36b878692eb1b343c5490b84fe025c0c4890a92db006417848f395aa018242dc6d900c12126141818513722a5413b480d8506265a3e1c283030a09c22f0ccbd12d6181c047892e84f3061413c456f890e00da012c56f004a073a030c0611035140e0c28279036906a64698005030e09ca058c8d304e9025e09b8129006d0186058800b0c3e140c0308801051a025c0d4880d190506a614684010cbe184c2fc813b17ce0bd438382730352283c29f409781622004281809707f2324204bc801051a002c28180610c3e197c33185f90be6178417a8bfd122609cc3568093011e07f42448037069204dc2de8b35063d018630f88f300c2025c4f883f9147a197a281c61f0a06200414687c307f2197c33185f310b6200414687c307f2198c424852f102624e636788189093200414687c307f2187c637881c8f87140c400861f12721f0c6478401051a0bd442486070cfe25d413980310a02122435747c38a06187c3e18c8e927324e4400828d0a06237c5f385f518b625b46498b190d9e31fa4b6c28d0cc60bd40578ae69273200414685030c3e2e746378c8f0cea0bd4424c9130a0202bc13847c38502197c4b686628a07002c424850307ea0fe43c0878d0f86214e35c878a8f87002c47988490a060fe43c683f50f02187c5ce852f0d861e1a281c849001623cc3b9861f0cbe198c2fc85f70c2214cc29789390a061f0c3f6862d10c11f0e30f800b11e6197c30889990d6e214c5e487c29333219c31687f09273002c3c687870d6e1e2a424c00b1422266449c89fd08022124551c6b9103d27f64cc800b11e6198c29789fd149b2184315883693fb24e44f7c6b7103d26660058a1111e6187c3088b9d0cbe14bc2008849103e18ac4bbc6c3106d2126424862b106124e6433862b107523ce14682811499222635483c50a0d1cd62db85bb118e22245fd42158cfe120c35440b18162206a0cac939105502c60ca82150016187c05888f3183a320c4bb828f07f231bc64a833d160a) (ReplayFast.packedGroup 6 0x14cc04f89a7059a1fd442d829105a613f4005872b07f62d343fc8ac70fd5216e27e800b0e5619ec308863d10b614d4470858715720ac41d68c0909c9136e30883fb111a196c2c9858109b623141a5472b837e1a5c18489e9147515ae31d8309001628ec0df856b050a1f8a27ec4fd05a61f8431e82850dc6216a34cc7e3168e20a227ec09f0d2e0c2434c800b037e203c33d83f10716182c31d86110fb6196c148824f14f61cac27e833c8d3319ec1698611013e1a5c18486c70d8a1a640df880f0fc2204c40c82b30c7a0fec229888d0cb624fc2e8838d126212ac018848c8aef0f5c46a84268acf15dc2b38748961316242724b0590260f8c4084aff86120b0a28ec51d0f612a9625b8aa495f712dc5ba4af38d8e1eda448c5ff11212b5630a83fb144529ee30a83f107162c2453d8345082a27f2122c00b048a17ba526c6970d8a293252cc16b0e9d06a60d488568bcb090c3fa453383a6206a16ac66f1479074e34b830903a614cc16a85e5051e1aee29c86628bcb0b5444281d314b20c2434b85e50c2a14cc56a8a230d76216426bc45309ad2b5618486970a661fe4362885494b3074c44282d50d2e0c242f286150a66296422988b309ae2b1e16b86c5184529660e988850d761f044598b130fe1135e47085fb15710b5644283090d2e074c29985e50d76135c42882d50f720a3c54a42d589ae074c34b83090d7621442998a59109628bc16a4a5983a6221426b869711661fa4600888089af074c44286970612179429984d7051e2a5434b83090bca2fcc52c4a9588a62a5463744d783a6221426b83090d2e14cc36288190c2a231e511881689af1aec0e988850d2e0c242f286150a6612dc45986c5118e1ef43e084d7158e22342c78b16958f17ec33b8679139e0d2c05b8af2954b28f41be8b7489af114c33d888d0aba16342be834b071a2d6426b48c7861212dc34b85e50c2a14cc28c88c7158e146425b88810fe22a9422987f516ea19bc1be8a3c958f22043f648c78c2a0b4c46387ed154b1fc433d8453111a2dd42c6857d18d12a562ff85fb127d27a609d8784910b002c0df880e8f0b1b144144533880217920e9c9e90ee22a9435d878b03a6221429c800b037e1df430a84530cb617ec55c8a9483a71aec3c58aa513d21dc400581bf0efa1e0c56387850a6618540e94ac7910a12dc00581bf0efa18542298ac70cb617fc2fd83b30d2a0c842ae84d6958f14ec54a4abf871618ec6398b65165d27a61848191154a1aec3c58ac7052227a45a68a9493d3002c0df877d13d2114c44249e9801606fc3be8615157e27a2563cac711092afe3c18519001606fc3be8615157d2b1e31e800b037e1df430a865b0a262b1c4708a94958f002c0df877d0c2a114c55f8785145e2a5255fc783096e2dd430286950aba27b24f4c9e90f092a9600581bf0efa0fec44248b58a2e2052225c44b06951e060778051180501c606c807080cb01943c0456b87ea31ba192c325074d0e96191856b074922be15988ae901b002c43e45038c8e140a176c61b05d91586323880c8a9f15842a746318c6222d22a2c6430a89038e22d80e2950f002c2f74a458c86321251ec00b174502c632480b091131914444450384fa140a49fc619127d122e1f8848a909300ec51e462f8c5e2122521c5f1167506a632381a885db191c17649278c86249a2a7c6710a9d28ce005864e916b146445a42798c8e09e2116c6410459278e0058be4932b002c4f1494f8c86326a3abc00b0ead1d3e005874e923f123c48f42158c82085245ec63714651d6e31b8c6e8343190c0d047598c86253a3a9c4cb188907d66168afe82ab07d40aa4717822e029234dc5e91485129e3248994835b06b42ee41bf8bc6269c0df885b0a7631cc3088b4717e6129a2bcc533102d129e253877a8a8f168440b44a78fc22bec408446f822629120dfc1bf0f610b5e36287bc85ab1b1442641d38c72196a0dfc5e3134e1a5c1cc81bf0276216a0dfc9a703a60b5c3fa81bf0f2e0b54222c2bb0f910b562f188150cde0b34121829d053e1b1440c8685091e22b40db8113023e1bb425387590ea61c5c0678ba3096e205c5358a2f088a0fd440841bf8bc6269c0e9881505ae1fd433782cd04860a7414f86c510321a1408b80c5018e030c16a83110412086437687030eb611bc51783d9117a2bb421f8465037e2392237c817191a12dc4f684d50a8e15e216bc9a703a60acc3cb811713520b562f189a703a620543628819041e22b416a82d70d3a1a6c23784e7145e0f641fa8aa7102229ac594446f85aa205c6468a9f033a0664543801302de0dfc1ef8ae907790cc660f87c883a7178c4d3861110b61dec200846f145e1f8458988168277184429a858718aa267c19d84e506620d1c22b836f163e27dc2ee899703a604ea54ac6c50f0d269e35d881c88e70d1c58f446f8c7a269a222c37f07be0eec3a8846f088a28642394a758bb617742be85c294b31aec62844d188ae1a521d2c4d1074926f62fe855a8823191c4de40d188220e0c0684a45823e1c0a521caa50e7d28f60038b2c89e707942794a3b8bc61fea38ac7150e05187e55c861f1695285637684a70ea61c5c0678a150741033e1c08383019d28563a8840f0889284619183a6941f113c1a54355869e0d5248fc3ed148a1df248ec1751655122e48e86190c76))) (q (q (ReplayFast.packedGroup 6 0xa445b288110e56204a0a1c30d02860414162862b10361b6436b8225103206ae00583df0916268c32186ad124606ac23c841510822c2c5bd883e8357027c184848b13460dfc00583df0c861ab423583bd00e61aac2d788d31026190c13a827b0356108414c81a714be2452112c3df020a0b143f387ed12461fac11285f1125224c426b8b7d0fd1089608282c50fda248c3f583df0016122c4d186ab172e19ac30b8b7b0fd106ae13a827b03560a620a1c48b020a268c1628225061a050a112c3eb07d220e44ae8844828720440a1848b020a268c1628309044a1b6436d87ef10ba249c32086ad09061aac2d7834b06e62e0404f80a500e6234c4df422582860b1424581051346190400582cf05a2029454b825b0db21b6c5fc86ab10ba120c24385a30b5e16c42da834b10ae00dc1a6803911ca1bb425e84f882870b1424581051346257442286e7058a122c08289a312ba21143208309013e252c35686ab124e120c24385af069616341b989d3014a003c03989bf0bf2093c4d38695057a050c1b28225009d26fe13a827b053206ac0d385dc8dcf0b142458105134625743f382d1059e0b14245810513462574320894b0d5a1aac49184870b4616d4420803700721b9a27cc73d09f10416082881c921f120c48749a78b1a1184492494f850a10143ad43978c861ab41cb827a92631fb433586af069615f4492849b1302144c4bc492988ae27da335c7ed0b5e19aa1cbcb07031a056600181590c1e10741cb491982b2000c5e148d5972e19ae1a5858d08ae24922acc16f14c9133e21c80da865b122c40f41058916041440f42e7880a196a082c105116d076e29d8285168e06265218662820b133c32182c500161b4418681050c0e199c34087f505920b2c0ed837f07be28645d18b030ea20294217807304f60f7c052807913b6205c0c48a0708d612045948037007229aa0edc105099e0b1446488110c0a17cc3218930820b133c32182c5172e1b44005839912ba1ab4355846b110a0dfc1ef83bd00e6156417381db05921fd43ac81a1137e04142d78818820b120401b82850d660634123800302b20d2c082845910e22462173c2c5099e221432186ad08d6002c18683df06fe0ef403c80731252120424582e70cda2e8c1d08b03085e10f45668b290746276c19642e78c8609643fa82e7034200e458380368ab3133c32182c50d5a11ac00586cd0da222141ef837f077a01cc49486ab172e123c12c848b0612027c42e84210b6216bc01c837510ae0d2c33582c90fea1d640d082990356069c2ee83630ab22352335c66b085e0e82498c47d15be2a1435784ff067924661b884b30cae24644a7492981ea1f0a032c24700ca253a363c0ed185519ae1a3834500161b1c173866b097a2e8a48cc05d072d235632186ab0b6a25741cc809f0f4a108443888c5880e2462442c95d1021216e32186ad090225741428b470bf229fa3fcc52f13f1133e36684cf0f370b1c3f044cf899e22da373c6ed0e7a002c052825b00ee13e42f584bf16061b9a27cc33709f1133e36884ce8d8f0d2c1a688e4899f1fd434082c509160c343638bdb099e1e6a363c7ef0d8e18ae1ef8b1c899f0b143fa868112ba18ac26783df102118ae16787e0899f0b143fa868112ba1aac2d88c830d5a11ac24584cf0c5610841bf83bd0072317a267c2c512ba1aac2d88c830d5a11ac26788108f370b143f6895d17f220dc23587468f0b08942ec472b87ea2d52210c6ad12521aaa082c421020915664228b8f0d8d07262ac81c88d8f257441c462b92ba1f92299c7a90f3a1e8c3d08cb10f35138e12581b912cd135e33c84491571122e360813a82ef097c130817902ee275a166c03f115a081c37741bf901a1fd209dc81b134e14cc04f86970c2204ec0df82cd07e2135c245828509b72d4427e833c89af0fc43088a9d050a2afa166c13b059a269c308853309b604ec26b8539037e269c30883fb08a6196c4c185ff09c6223226bc13b059a269c29984d70c551b1641889cb0fcd18ae30884db89b62d1c36385e3906215ae61087e689af06fc09d82cd134e184429983fb152a0a1426b853b0cb617fc2fd860a89fb18e462e44d78d8a0b4e41b8c210fd906fe09d89a706120b4c2b5862d037e28ec639853b0f090b4e09d89a7001606fc29988210c221b14619869882770b4c09d89a709ae0fc427e863b0c22238426d44fd87e218446398453164e260c63c44d785a604ec18484d718aa28ea26bc78505af002c0df413b934e0b4c09d87b50c5606fc3d982d715e6184426b42d785ae04ee1848a3b0c221a5c09d84fd0d8a18441fd8453130622342c087f9099621545558c23071a18f41d984df0cb504ee09d84d787f6135a2f0c2b314f90b4e16689a70c2214cc16987f50cde002c0df8815101e1b1c362881310320fec2298ad5102e323455244fd8d8a29340df882885a7221416985e289b71b1c2f042d38cf60fec446860b05620e345c082b30d8a1ef43d187d5022e22b2166c9a70a660b1416682d30fea13f4395800b037e216c26d8b370cf6114c55c8a5c89b7002c0df885b0a7219ec308863d050a093c159866104ea136c53e83d9149d216e5a087e28e5714cc4d382cd0fea13f433d82d30c22027c184800b0e56216c14888c50fce1b6c3f685350b0e2ae45ce8663075a17f427248c58612) (ReplayFast.packedGroup 6 0x38e159848f00161a1407182cd0fee217441b824307d624dc1bf84f98ea20f542f7829d053e153420786e887ab19c4339869a859b116c492857d134e190c1a588d5143a11e409988a081c7116c49286431346257423e8301170a154416680e308b60f5449242cd88b62494321847d170a15444d1895d06022c2c55685bd0982234c56242078142081c3cb82cd0dfd121e6108830859b122c4d180650612116c15989250aee10aa15fcc210fc1081e3cb848b09f22f6c05089a300ca0c2415f820708c2113c16682d3069616bc5678bb50d550b3618480650916268c5ed82bf1032113c23082b3069616bc2be8486840f0c2403280a10916268c27c8bdb057e0acc15d87f50d0e15ac5cd82d316161b1409189e713622a5c188803f040e0dfc610807d16020b343e2420780ca1f943e6883300f601dc1038b99086a28422b5c0a10916268c184871510310afe22d82b3057e24942bb82d289f3122c05089a300ca0c243cb86e702861d044d3856b0852113c1598693074213e41bf8659061913e61848641069616bc243cacf0d56121c27c456b8916268c03283090e2a0c3436c856b13811d064a5885c8e2b19041598925134e15f41a582150722120c21385b50d5a034c18246e793460e6404f845b056624942bb82d3134e15f415f85ff069611e421380df03c50afe22d89250566269c2be82bf0696049c23c8b97060a16d45c245778c82257423e857701fa2e140ff83048d0f090412187dc861b0c3441c42bf88b624944d3857d069611e415f8b848aef19044ae847d112a2e1425785cd08e907ae0db81ea89f3225418281f106f21762274c391090615da23ac35d06f50f562da85cd10e212ba187c34b0afa210a122caad155615f4426421981fa0c12050c81d014222da0cbc4850d59028627c8b5311922d1c0fa84ef0d8e204440b87b104320c3c5a387b103ea1b1c40b83df06fe02840538073033a065c0b584e9034206fa050c11307be0dfc005848f09160284008896907460e843a883d50d1211d44f68aa10ea908660328311041208641ef837f014a2bb403e8ae90dd612fc1d0868704891b1e2978c8b11bd13be3218a9d07ea11f42778a848a0b04cc50e44f9919213e4282846989162f6c032846918420c2c3a7816b17de19ae511852f0b62142c28483c514b51416184809f0bc21414332ca9d07ea13f414845e183ea2d5c29d85b10ff225bc59888790c06060c17e8b6b060914164d580651842269227cc8b7067a019404f872b08571f841cbcc2110210db636688f6861b30843f741f98c6607e2185c6d310610b26511852f0b622ee4287422585f609ca0fcc07f049209820f1c407095905661c88bb682870fac1f48844820b116455940d180e61c5a032c32d058a122c1cc809f001604144d1814317b6184445e86ad0b4611ac06883b506fe0f7c3e18065091e048c4d881e300be253c3fa82c907422c0c0558bf5085210d421583bb124a15740ac81f900261b6c54687aa83f30f7c3768ae911ca29ac55e84bf1761078e068848b02862f6c162810513461ab4235800b00ca26c403f812307be0dfc3e1861103c61fd416483a1160602ac5fa8429086a1e4c49282bb0aba05643e241e381a2041403289b100fe0acc5fa879280cb0c340f1405f8d5a22f4032805f02120ac4123809b000607e20f1c09f073203441ef848b02862f6c162810513461ab4235837f00161f0c1da8611077a01cc0f180650fea0b241d08b03015610a41dd8751124a15740ac8225129e1edc3e78aa70b1e16545358ba91085089645e85510c222e5c3e484d70695056618481cb057a036442481cf007e083c37740658d5a22f4308824f0eb20684142815905620e5c0fc850500c9078e068837f00160f7c245814317b60b1408289a30d5a11ac1de807f0f8622f430887e7172e19ac185834b08ae284c26b89250fd21f142ae8217015608940f183bb039e2f0401d8a6a861722f43088551147e1a52112c457124a15740e640d1861a03420edc5af134e0d2a068c14303b61fd416582c901a209642458bdb058a04144d186ad08d618441cc809f06da123c1f489e713620c2c2148439086a24942ae86db151a08943e6894f10921ed410781ce844b0b1445e85510fea1844241834b044a2982185c97d092e0104601422585960b2418481cb057a0c2c112436d8916268c1b688851061135e22b859912490db624589a3059f2574409422581b20d3423088490cca24920edc0d1020a050c308848b13460b141cc809f049e22140ed8831129e1b6c4d8883700e6248c1cb41db8732122c16281051346050c442861117b60acc35688bd0906076c1a68c870695076e16786db058a04140a180d1059e076c1f4848b13462f6c159822504b21ab423587a3087225f436389b10156125c04480410e221d041b641db89162f6c4d186ad090e120c30882b1056622f449181db0b6a16bc1a5858d0d2a26c403981a103920634123800313110b3e24582c5020a268c442881281a303443cd87f481a3041424582c51346089406887e0844b045c2f0895d0ffd034618481050286089424589a3058a221406842998db620da068c1050916268c0a18bdb059e0b44068427b925a164c5b740d1858a1ab4055829b08d60acc4098797087229e4267849701a2010438a4225813e0f641f4875b127a)) (q (ReplayFast.packedGroup 6 0x255c43e41ad812a017c2fa8c5b102e017c2f981db035a1ec450c868913d9076e02f8613102906b604f885a80cb019415f8143812a2042072c09500be17cc0328399013e0c3441c82cd06fe0f7c01983a1085211043d2813301c9025604a814302ef017c4da861700160fac0ab864e815702ac3088a668157218c3098850812b050c44b814307d6192c2e280ab076a017c2f985f100ca122c1cc848f08fa32c44bf86ad014616d40838073006e1d5c04a84cb0c3a069c38b80a50a6604340bb41a780160fac5bd409588fa17cc65880a300e617c456783eb034e207430b87170129069e3f886170fd105de22d88a0828702ac082c05f0caa206a055c0ab17de02ac02f85f70be617c4032847d020a257454283f512c21aa4039833d09fe198c1338757135504161b680ab916e017c2fb85f30be232c432988c8814717dc2f88c10812b25fc2da847d0f3e21c449381050896228202fc05f1026017c04a80a308722e6c45d40a18a5e1b1c511866b0b62237c1e282650d5d02560a180a104b2017c04a80a3022e01945a38c6d10260c441da81170e2e02ac01f87b104121e0426740a180be02540328399013e02840bb85e3034e1b6c16941a7880a288a0bbc0a100be122c04a8bdb08d220744d189530a5e288c33585b10a620b240d3821506d62222050c0a10287017c4a940a180be122c04a8bdb07320c2404f80a102860a44202865e8287027c02f8399012a122c5ed853b05cd0286050881700ca047e3f080d191021ec2050c33d00be31b4051811700ca028400580d11026205c3f088150872090405589f1062200fc0bb40d18916025429d895500be31b45ed80a301b20e6408f84830722034208fcb0b08c6161c1ad81ac80bf0254051811700ca017c1ec88e3023e288c1e48c4c823f017c08f83df03b5017e04a80a3022e019408f805f0b42050c40c83310f61050e0fa86c680bf047c04a80a3022e01942458399013e081c1da837f0286087c180830f1346017c3fa840b06620dfc1da811700ca1ee4653820d0f75102e42a87bd08162132180c143040e0dfc1da811f012a028c06c848b07320c2404f8a9b1346017c18043c990320cc610d831086030e842148c171249087e0a1820706fe0ed408f80950916028c08b80650732027c5a08301103a268c02f87f5102e206440a8c91041b12dc1d08243086210fc2f786710e2e0c4439b807d043e08343814143840e0dfc08f809509162d1c0a1830f1346205c3d8881513da24cc1d0430f903a0c06103837f17d6028a0a1c095040e0e6429a83010b0e284c0a1430186fe028c5f5881c840f047c0edc095067a13bc40841598f921664198411f812a0c2404f81590cca047a0acc09f012a0cf4395811e8287267c445411f90221f840328c20812b025444b881a822701cc3ab409582b2206424581131346050c32180a301b20e6408f809503b6248c2d8830105f61aa423c834b0afa131c0f1869509360cec2ec851103a209a448c81c683b7028c06c81430226122c4d18095023e206c1f586430e360b341ba81db040e0d2a04ac11f0c8611f4567834b12ba0bec1818094859b190c50e8420840f11245cb89250b1e226204ac449072232c423e8427067a025406a41438286056636b881a8287206c0a181590fc1078e2be886c83b715544bc415987d6028c46b87168287044c184848b134620644ae847d0c822e140ff8acf1962047c0a18305020e0cf452b83d68287047c320847d159e25741a5844907220a94213411f8b1a1342089c8cf1035034606883d681cb078c24088c5006d028e0508207014603943ce8a7d02261b6c3d1411380ca1b643d283e904b2122c4d18b470f1e22b43c8858f115e1a543ca842904860e842f4838106fe0f244d840e58146028434282b301ca1fd436d895f00ca1b6c10b83110226047c63682cc81cb028410380a301ca0aec40c8065168e204c09187c9115a1ec2072c0a3040e190c005848b0142268c032814302b2118422780e5061e1b64421834b03b62b3c355830309110c3e03280a10916268c00582070146050c0ac80e50576103c61e40e5889e118407286d90c9e210c1a5830f0a26249c0ed88ab12f10396214864310ba21144358927024603940758acf01560c44235800f0406125c1b4804e82b3028c0a1800b0916028434282b305761fd41218159081e1b64327884307aa20c4585837f12062eac41f440f8286090c03287d7108a20e409189e713622a5c1bf8311007e01e403e875117890566051814301420acc3fa8243124a122c4d182070d0a01940ac86d910860f544d3857d053e0d2c060890e82b3190c42e8845170226c410a8391090601cc2d88c1080bf190c17d805e81c7287402584aa81471e5c24782070016122c05089a30d0a019422d82b30576249407187f504861b5c0ac850509f2123c32180a10d0a019418487cd174e0c44089811f059a0f640518c6f11c60a14289819d0f690b3612183d5053a0a7c0db8a1482b3123c24589a30d0a01943eb821706220434089811f02b220e41bf83df14321d441ea829d053e06ec0db840f11c9056622d848f0c861a144ae847d143a2e1425684af0aa20f641b8834b07aa23640ac40e38142122c159848f040e002c4d1868500ca038c3fa82430a0a0b3441b84f986fe0f7c27c8a188a0b116c4ae850515b9) (ReplayFast.packedGroup 6 0x1cbc39887330e0a1c242d484f1066e1c042378ae908e20b2c06480f684cf1aac0fb855a84cb19b42f7424787860cea117c3c5067508b60b586ab058a1d3a10ec63d050e0fe432f86630bee14bc53b420b843a082c472406d800601b2112c6430449087e30a8b468343091c35981a0842f04ec41780170f19083615181f7038d08261f6864e83eb18fc63e41b18b2e160c1a541ad87e20cea0d5c345069216720bbc2131671050e31f890a82470b1c39440fb81f6026a079c0f30ead045e3b185a881c70dcc032c5890bb9017e00b809f00be206c03281170f66048c3de82b10fea050c31a86970c2219d45ed845307f6135c4468585069611e45cb80e315dd050e00b87b30612027c3d682910fb60b1c10441238c2219d434b8bdb0b1e24944468bb308ba0d2c2d78acf117a042c24480a10145045e40d8207022e048c14281ad0dfd048e02f881b00ca045c10382bb013e087c09186db042d048e308867507f6135c44685950b0a31a4305411780ca017c40d861103ea081c15d809f043e048c3f687a3106e06ac08b8b228247184434b858f0a7608bc4928bb30bae117435840658f62206c103806502460a140d688470c2a25545c5412390360a140d6861512aa2fba032c20d02ee1fd40a1806503622fbc3f840658286266440d82070c2a050c106806502ee1a1c3fa82c70246272c41d4123802e1b4c4e68122828705dc3fa820d1036081c30a8697091e0fec03281b1002e050a0d8c9e300fe291a0bbc177040e206c0d883fb07b208344cc8a7d163a0c2c41d41b19036081c30a806502ee08340d88b8d042f29f43f38831160a2c720d8c2071036185447181b10359083640d8207013e0fc430a84da82ef0abc02fc7b11036081c02f82850b422d040d6821702ee083210bc61503eb2d1c40c40a18cea1f6c1c583f10c2a190c34b80a111460cf449f88db08ba1134133834b0b5e22f20edc32f1611017e02f87b08147185404ac3f114462d8202fc0a3103608b402f8207012a1f140ed83fb03e9076e308893d09fa14e43f58bc10fd1025610b87c90c221a5c04a81db022e09920edc611127a13f429c88171782205204ac5c50db620c40ed85390129085e00b809f043e1b6c4118c7316ca2be202fc22d1036017c00b86db042d08b6051881b00be1e5c3f0822d035608565f188108357184414c86970356025410a88428533045c00b882910420194132c07f07b20292116c09f040e087e1f88b631279085e34b87990f221e7430a83fb012a13f429c87a117821e7a10ac241022e1a5c5ed8017013e085c10a807f1396278c05282c50fea0f6434080650d5618542d88826842b0c2410a821f1046048c30a8064843f1a5c04a85e1104217cc6584217822e005c04f84e7042a01fc05283d917e2019210ac33d042a208c5a88830842b1a5c04a872b104106ae29d88188247208c1f8883081472bfc02fc01700be206c05181230f66117c0b486750c221a5400b87b30d2e2c2c65c85810f7a0d2c1c6863507f6025426f83b28247184412c8017050a2d045a381230f961f540d6820c8247184458d8017024606b440c81778db620fc5e088408247209434c8bc1104d028e3d8805f1036081c142861512aa2e3402f881b040e0a1430a8955035a005c42386d10355017e00b80a30cea017c30881230f961f143d5845f05661a543fa821502ee27343e64215802e1f2c34286970a721d4c04a820d8db61f3a091c1230fc107d636d87e68247028c02f820708be0acc3fa812303e9082661087b483eb0b1c33a845f02ee0e5a0edc831106620dc1fd8bc109fa20d20bbc3f1071624fa091c6750c221a5465c89210b020d2c0bb812303b61ef410b891a83b724841638539127a0fc4610829882ef0e3433a86110d2a05dc29c84df0f6e0fec1d941778d2e24f404a83f1139a20c2082c89506f5017e051805f108a005c415861901b21a1462187ef0cea0c2436d885d05661c543fa89cd1071017e3f782b30fea005c02f89e28147183434b80170612027c40d8bdb03ea1fd40bb8697002e050c16380a3108e208c3688615108614ec5dd83f1090d028e00b86970286041405185f3041220b41fd809509fa14ec29c81da84131a5c10380950a762d4a103c017101d07d634b881b17b6005c184809f02ee1a0434b8017020a050c051881282871fc43688142820b1f64368810481471a5c051861507f6025427e853b0a722d4c0edc85f10b22f0442840a3802e20b4368800b048220a429d81db04c2272c12f8073104205ac23e8adf045a028a0edc69717b6005c1628bf912ba1aac5cb846b090220842da85af0b6201fc01b834b104e04cc22c8af107b218ba0d6c69717b6273a0d5c69717b620a44e7884282ef1ecc3db8291139d04163e587d5020a1f3a0a1c7e30fce1fb4082c53b012b185461740658a76238a02fc82b00e601fc41c8bd707de23fa00bc32d002e05dc04a4017812a1b6440981ad020a050c1bf809500161b6403283eb00be076c01c81ab13f6240c32784cd0a4a28f455e83d50dee005c5a441ab80ca06ac17d87f483b717cc16641ab812a192c02f8399035a132c30e81430db206ac03241ad80be06b430b8814835b2074082c6cd012b041404a8b5281cb01e439c8339142d025636988130016025402f85f501ca01940ed8c5b10220dfc0d682fb0fea))))) (q (q (q (ReplayFast.packedGroup 6 0xc744b5881108fe12ba31fc3d9136e0f9c31f877a8f3b0dbc2594165800605923cdc6bd103116f62de818513720cea3ccc2dd117d1e5618d84b28f23201c32f828d0fbd06a65fe808b03511e3e01a8a1a8ee7122c3fd47638c2e19dc33c832f0c0625342c984e513461d8c29a87730d8620623c0c6bd10351dce30b845318f6260a31fc36f0c7d1d8e28986170d1e260c1ec84259466206a20fc41d083d108e21184250c1d1d6609680368eab0be424086ae8ea70dbc22884aa8ea30dd44a4474d895a012c25547418c823274567473f989e197a39cc4530956161c2e6893f0bfe1aa2398c5070cb91cbe01b896b0a22176a31fc8f90965077628c81dc872f0a241cb41db868a076a187c289061d123e09b863e8807123c2014141891e0502231c48f08c510262478408880b123c2024379891e0de21bbc48f06ed12262478488895f12bc40944ad895a204a255c4ab102512ce2598812827304e44094127824e204a095c12b102504b6096881288ef11dc40944498892204a223c447102512962528812893f127c40943ef87de204a1fbc3f71025128e2518812895312a4409437186e2204a1bac375102512862508812893b1274409449b8936204a23fc47f10251206240881288f711ec409447988f2204a1b7c36f10251146228881288af115c409445588aa204a098c131102504ce099881288b7116c40944998932204a1fec3fd1025114e2298812880310044094135826a204a2e1c00b188114be23085c31832198a116c4fd08c2231c65485f3045a14ba0d6c615035a196a2c1cbdb0c2a23845858535114d11be2c1850e83bf12dc28c81de861f0c3c23741978cfe065a395c25318711ca60c6827284cb092413245c385ce17d42e1471b8c0e2ff2112c24f04491c5e5d080368e2b15cc48647098bea3064266470588fa183a380c08f1725178e5a785e28dff064402f46f79256135a0cbc949032e00da373c677090e14242ad42ed85da0e3c5c346df8c321a52363c92b047215f428485d68d8b138c18046b3812e02fa358c4c909d20944307469d8c86169234dc3d91465023604680048d33186433c8b448d271aac35485d712e2042c17e81f1143a0c1213bc18509d2234c2378277001e2a0a344c69d0e8d0c3e4b6830e8cd70bc418f43bb85ea0eea332c08d00dd196604782708cab0b1452c4411850610420a1c47d192e11642838c19050e0a3c0a1465385ba2eba2a0c28b0a81191e1458b3e8c8b185454741df91fa05d4120800b04c62204078898f0336077c01f8c3683bb05d425b800b132a29a40cc807f00f60cdc39e81dd0336004c376463f846e106a2cdc1cb0b3514061c585010c1d18e60a6818c8c6b11ac350462f8b6a0bdc357461f8882182e39f868a89cf084c4c643f589ce0fd21cbc4e7072d18062738a7085cf0b9c40b41438286205a0d0c4e703410c3e1878816859b0b3440b41f583ea205a2f4c4e71501178e2738c108bc319ac40b41e383c6205a13dc27b102d170e3fc88168b83139c53a44118822205a2decb0d102d16ee30f88168b73242c40b45b7932e205a2d9cae3102d16c630088168a6314c440b44b18962205a13cc279102d16b6273871a8b53139c64645a189ce29122cbc935102d0bb617688168b07322c40b45038a06205a2b0c561102d15de4c888168adf313440b451589ce14522b5cb95102d15565c488168a1f143c40b454d9246205a2a1cb4b102d150658d88168a7f2dac40b453d96ae205a299cb11102d14be599881688e7139c239452d95d6205a295cacb102d14a651788168a43139c51241838306205a0bfc17f102d061e0c388168a2316cc40b450d8b76205a285c5b7102d14262d688168993132440b4185830a205a27fc4ff102d141e29588168a0b18fc40b45018c8a205a27ec639102d13e6273874c89e314b440b44ef89ce1502274c647102d0636273818c89bf139c2de418f89ce063a26dc511102d135e285881689a3142440b44cd8a1a205a263c507102d130627385c0890f131c40b447d8982205a238c4e70a790cf6273833c88df21bc40b44698a52205a230c52f102d117e273854288b31dcc40b444f851627aa225c2390a6e1772210c51f16cd103e27685ee8817190427443fb8916268a1fac1ff0b850fc61478b3e87ab025c059891087930b7461043c38c8225242b743bb84fa08e43838643130e025c60a85448763184c29a8a8e872f08e42c385370bae185c0458911012e1c1c2e18a01068e01a4445437b858a09821b5c213153d02a608a80a886a701ec08780a486a318ec4c54339806201145ee43318c821aaa196c5010a7d0c461de83bb00f225d2187c8d308210c3610981ce811b0e4c04683d286170bd40458bfc860319bc14f89670186031452842e78c722952169c28d0cc62b9c059808f12d60c7a166c52f0b622ffa09ec8b30fc20a3430a83ff116622c42ff86630a6a2f6c2fd8a23155e0b4c1d9842901a21d5c039813d056e05a209ec84b051a2164166866911ce1a2c00e8573027a1f4a169c333076224b41ac88ef059a207444086b90f6d0b3642086b910b1097e131825f01e2021a164c2a90fe90afe36887f0857717c44f042b18cfa16e2157c52114650a662ba81cf06a61362064c20f002e002c25b851913da2f0426a819d15322a7c0cc8351002605cc0b786df0656) (q (ReplayFast.packedGroup 6 0x28c2046c283102219240498917011a204414188d3094e0cf40c241a39366218a0cfc0b11022024c14183f711a6129c0c0818502fa00dc085833d148105f600c8139017d02c6058881082cf1b640b1c0ad0ff505760e5816682a7190c075c401100d02d635381d8815f02bc05687fb016a054c40a848b103e1b5c075881882a702b43fd84cb04a60644245881f0a8a1b5c40c88ed0d9a1b6411d881d06ea161c2ee40af815e206405681478dae1fea075c6971466243436686d90aba20744d181d90f9e327446640af81d606bc002815d04a202b43fd82830d821b64366881f103a190c2a2891702720dd405784b308b628da075c283015a1fec075800504a21514360881e81d7006411d8947000902d628b881502be001428d88190a2e2054141851302c602b43fd82530116122c40f892f0a8a08a403386d902720d9a056c0b5015a068a05ac28302fa02d404986491372039e48b8004816b02d40a380eb01ce08dc045839900de1b2c4a240eb81ce05f414182b1120e06d405a864b04f223e4075815f08e20eec0d9825b091a10541788375096503ae07387df046d039e0be82830562241c0da80b504f2192c075800504a6022c395891104e20bfc2fe85f10bf6019c17480e70982054c238816309c2071c2ad83010581054e05a81470732192c20140e781d60014129828301160bfc0be8271028e0e6405a864b0806039a075c3d502fa0a0c1588907028e0e6405a864b02a205740af8153033e0eec201825b0cd6039c178826f08360d4c01582b901d61874257841f0919067e0af817d05060ac448381b5016a09e4325847082fb067c1418181012e09ac179826d04d20ba417a82f10506060404b80bf033e06940be8147073207544828805016a192c13c806f00ba0b040678617072e183c3ee84dd09860c06397869483ab060404b819f016a0a0c15b81d508360c04365866b14410c0643386bf0d7a19ac42f42f38302025c180414d8d721e9a0a3c283028e23a404b814d05e60014129808b017e0bfc185830104e10c2e41780b50d7a20a435f83f701cd0c060cf8283063d0bce478814d850605344a3890705630bcc32c4237850619820d9c8f904b618d41784147901e01a4002815f016a09e4325881508e20eec40f81470bf61ad440e890d0aba1afc3e7414784f202d432584710776207c40a84b7067a2de440881a50a260a0c5ea87f5048619bc3958005028e05743a287c9058a0bc435a8039103a0ae43cb84d505aa259c14f8301070a06ec0db80c3056102d640d80b5061622cc40740b5803206cc0d182f1016a08da185c81b05060c2c04983f90cc32444359430b90360c2c5a088148a072a8c40e430b903620441bf863d04f20a0c25b830b000a05343a28a8905ea140a185c279096e0dfc40d863d0506094c045830b1286140e40f836585aa1fd2135c26b063d08de31e86610bf22502073c2f1046e244404b82830cd6106c0ea80e706c9068e14181a300320bc413844119136206a1b2c02b06a70d941a9427984f20064187c8d30a5909e6281857911a6104417a8279061e1e0440c47df811600123c0c781103d1f763ee86d50d8621923eec85d0d7e21823ecc3ef0716190464f47d7827204ac01b42c383960b0a3eac9250be21aa43568a1d05fa08660ff82188b93227425643bd880e12b21a9c34506de12bc085848c86670dbc1994083870e020c1de42e5819e2ae212dc8f9063d04960528125014d079612d81e506a6029c052803d05c90d9e1ba8019009e17741b3802a8b5716ac2e447d3830624ea3e7c61908a61a523e6cc9d0f97313c1e645618ac2022c5c347c78b5e2b3c2408784857b072c15e4133826600da1acc4e506b217523e2c535189e2eea3e1c4790d190ac619388e483db07c40f689bd05611ef6256835b11811eee22b869486630cc424447b7818a031c43a47ab825a230c01b43fb87f62ae231ac37511810f46039825b0c6a0f423d1c27104a20632335c375095219aa3d0cb350e0d1e7e16288808f2308a42ed42cb8802198a066c99b048606740e681cf09b20a6400481b7109200ec1658a93019a0a7a3b1c3e510411cbe224871988ae0d2a2ddc0cf0b751c0601887008dd3230c096872e8d1f1494519468d8a0a32b233dc32b0e661d0a315c4510923111c1a5445988f20d2a1d3c64b074704ec40f42858016090c55d8491139618ac5ad82d9024b00f409240cf8c2e1a1430185fb0cce19ec33b867913461d8c34683fb0c9604ec3fa845902c6191c29c834b0ffa1f1c5b68b9d04860d341908285051e196c3ef877907b20af416e875701b201ec14e829f07460e9c0dd8381019e1c64374445988b21d8c407445987f6192c4d1813b0ff60adc22c463f8802197a22cc165000a1ec422c87c88b6f325c62785b688b305340a383fb134619ec3fa8243001619dc33c834b069a199c2fd86070c2e18fc15c87970d1e1dec22c82810fc225ec16e89a11576325c14e829f07b206ec0638ab111c9116622c898b0cbe19744bd881907b2144c3f08213156209cc54f87908d1f0a3422c898b12f61a3a3c8c2c506011a3e325813b18621e44200880117ea25da31fc3fb0c96268c23fc13b0ff50fee23f83fb0ff511fe40d86770cf20d2c4d186bd10321d8c40787630d1e18fc34689a30c0628cc28986bf16da0dbc19085dd1206) (ReplayFast.packedGroup 6 0x1f14116c28d045a2042117c1b5195218dc5d087ab04d61f842d18660845b0a0c3bd41b58c6e13cc48986ab0fea0b1417c894912d61f840da824906ea176c29d8461117e1ec20dac6370d560be44b58913036a1ec4145853b0a9613820dac9130c6e1aac17c896b0fc2064411681b501a108b631b89130d560b14441411f858a0a342978331023d07d61b386a5093e0c7a0dac697114618dc1668ca90a8a08bc43986a883130624299418f831e06d2068c1f5051a14bc0d182c501a107d63bd881504b217143d881dd059a32a423081f502d608b43a7822f15a5138623084e10cc515166548461182513e621b8c0486630a34297853b09f1068e146863705fe096c01a8ba10b6a17cc61881a285ff0a3434942d38ef607743d841a586921672080cbdb0ff61f841408659103e0bd408081a501f616d416980970f410406080846105ea0a0419e81890bc60bfc12e82710a66151430381fd066106262d085b5031116861408c3512260f1c2f9865e83130bd414086a30b42197c2fc81888d47181c0c4c63904e5040617a828103122a3a07dc2f505020cec0d282cd0b6a19e429980fb01361c1c2a28b35020114ce17a85328cf3000c12987288cb31fec3f08bdb103e167e14088a9043e113c05682f5148610122cec67d07a9069617a81a512261abc303810905fd058e0b1831e8397072c4124577993a18dc3188a690b460cd435486050f99072e2bb88028357072c0d5411d839604722ccc7850f910b8e17187c88b2b072c3c7416583960592106c1cb041906c60d887c88393072c0e4459197ee1f222c7c9d10f9116160e58904838b07143e441d183a21f22111c2230f9100ae0e5802a83af075c3e4457f8b0a1f2227bc1cb0b3d12560e5859c847f072c11f41c78396071a249c5990f9105a60e581688583072c16043b98afe1f221c3c5910f9108c62c787c8840b16543e441eb84621f220f4c013156d079e0f3820502e607a40f542d987ee12b208ac37f163a30845ad8115021e0b6458086ee866f17cc2f885f904fa0bd432c42e1870e0efa07ac8c112ca12b2079c0f501e5045e109811684c7202c33a8ab50f9d045e108811680d701ac40f824102ea189c13188bf01e20b8419b83b502ea147c31384f70332066c01f870a80d719e40358241066e0fdc0ba86270c82327413188bf00e60b144ad43379022147c3138175084226541dc84f684bf15f42c6845880d71084249849507c20f9c33c81750a3e189c27b83370e7a1c4c4078241013e05d4313806b0f2e098c12f805101b51a4e04b831e8cf3147c313877b04121dec28f86270cf228e432789b7067a1f643b44221805e088233cc77b084219e44db8769067a1f6435e881e8cf31dec1c28421136e207422980cf15722062335c45106950e161c284b7102919863188814819b15b4066465d83fa06320a0c033006a050232ccb71094d0e6e2f5839b09a908ee30c823a8c5b14dc445461d8e5e2482307c46906b316241ac45fb8d9a1de211ac2350f91162e2c587c88a73214429c87c08bdb29bc54b832511c9179e31189c88bc3186422e89248a870fec2a189c30b750e8e1d187fa8b7b13f414686630e12197229ec6e90bba12bc23d896a82c305843e441f58a0a20640fa853d067617d42f04577802e1e0a2aacbe917bd153e407843710390ade0ba82b717c21f222a5c5db182613d61bc8c6b0066011c0c7c947031d12fe144825a897b12f42a744a7833e129c356414584920b744b340898112051438884bf02de1cec27a454985161aea1e8c5bd170d02c6316897b121227fc0b580b107a1151617a8035021214ce3d182fe89e71a0417786aa83471abc0d186aa85930b243e444e185ce11842fa85f30aa908ce11987c8872f18dc4638ca90a6617cc1cb86a889bb11e4223874d098b287435644c188ba27d2253c481120d0aa615487c8892f00c40948109172511d63e482dd059111ce23a84b285c715fc3e341f183e21aaa092c2e302490ad615a87c888e30adc5e087c8884718ec6278c6e882f0fbc20b41e983d213ca1eac5af07aa2b3a198c3310d5d04ce29f85051952175c4b58692824f049c099441f8fae12ca20dc8ab06f1061e264818709d215da201c7b113da20521f9c2b90ff50b462a5854884c30b4413043d78b5e156c15186aa84ab131412a860e87ab1aac0858488877704dc11e804e872f327419d43858c4e147c4474301819e0c021b4c00b113a0eca1b3c62f0f5612ba1a9c6a3090228a2185c45d0d290c0630b870485e705d44ca42e985ce11840d6846e850701fc4ca42798c2a31ec32d426f98f62bf2135c28105ea1c1c59a896b09020402134c44d0cf20e3449f423b889a25ca11bc453127d07562c3898b0a6a17f4239888a8043008c01081b384921b120d2c2f512261abc0d1c67f0911067e0cf8759063d067e461831e82cf129418f41638bb617742a883f4823b0c7c09a82c081cf108c21340c788f2112425740c38802206a058c5a309a1024e06380c311c902362f685e7053d019e14188110126192448b8067067a061445c4067834a204404683f307f20f640cf80b102c6192404983d708d6042c073806702ce04ec41588650f4a1a9c241811c81cf204404986490506039a0b3c167033d047621c811d0db6125c42e86d306d208a40d141a590220a0c3248093122e))) (q (q (ReplayFast.packedGroup 6 0x914084898b102904262fe8651141501f603e8109103a203c3d880bb0ff6185417380b5014214ec11c88dd043e0ae426084f502c605042e04109903a01f4298861101761fec084863b0dc61ec2084c399016a10142278afd05a61eb2044c0b50ef501f605a877b019202ec3fd807d076a1f6c40e8c670a6218a44078439023214641f481dd135e0ca44be8b0f011203bc267407d8192002c03e86110c2a20ec41683e308da04245fa87a682130dfc05d87fb05561fd4121866f13f617bc25b84bb062101f605d87fb05ce002c40e8bcb18ce20441f18519096e30ec0088013055a2c3c5fa89ed09aa1fd403e85750656079c39986ea817b02ec15a87fa817702841d340b5816a14ec14780bb04b2028432580c902761fec227823908021ae405e82ff021214c440e4109812e08e40c7816300320de41a383f5182502f605a844f080208e429d828f01760964084831f017a1f4c4b1854a821302d42278401047214ec14780bb04b207ec0ff854b0b7902160428260816b02d40848122816b047c05d80b5138e04f43298bda816b047c407861118620a3429881230176028412087b1103e20443cc87f5055602d2091c0a10c960e8c20080bb04b2028414688f90cc61184091825b058a04f40c18375060e230425982ab055a1054443846707ea28220c1c28d0802198c091825b058a23e405d81131725007600e8be8817702ec200811f051a113c331812304b6062405d8401023e0a3447c844f0cc6048c12d818301420dd446084b3082a123410e87e083130bc43f041838062041c5c9412391f225ac2e984971181047e050864b0745042605085028193028440f40bb817618f43f040bb8176028432580c90ff604ec3f988b3105d03264e3880e8177028440f87e105ae08743fd88110a060ae405acbf50f2d028608f861102121ec408f80bb102a048c05a80a1013e077c08f8611014218dc06488070fc1032608f861102121ec405081230176205405a80c90c6e192c1fc8411034a2fd44f687970aba269c5078924824702842948c19014214bc230828f08dd02ee0508697114618dc05d898a8213028431b828f115102d60508697101e0ffc45188150c6e0284407861507fe231c45989c5016a1fec3f081090f610286050811f819202d430687fa814703fc3f040a18ef602d43fd8611023e1a5c2c180a11766157431b864b0dfe100c17440a1823e028452f8166814302843fa811f0cea032431b85af07aa1694051411f81422f443fa40a1816a1fec0d0811f0142184408f8b470c6e03240d281670c2218dc17486970b06048a0b3c697176617841a541238aba100a08fc29b0c2219d405a87fb0c6e192c08f80a30676048c65484610a9a14fc17484d703060c12091c7e1058e220402f877a823f02d4080c1a10ff5032634b81a31146032440a40d18cea08c43e740c981a202d40808191023e0a440c4816705f61fd43fd8697024603243bd4123816a1fec080811f0312059c068819105220c0c50e8375034606844f6855d0c6e0b8c2cc81230d4e13743a9834a834702d43fd811f03450626080819101a211841cb831708dd059e0b3811f016a1fec0c481a398f60686103877a83131a5c451881482cf18dc506811f020202d43fd8123059e1aac3568479090216d401b83750202146425b80d1016a064408f82910ff61a5c3bd834b002e203c30a8c7b08a22eec2598b750b96049c1be838f0bc2035c04d881d034206fa091c519096e17cc302867f0ef60d2c00b880f18f611445ba411f88020e5c34b88a301a20a1c08080b50ff618dc3f088150213048c31887f50b461a043cf86aa8203034405a87fb0c96017c3d8828f0ef503ee05b84b281c712cc20c85d881a30344331853b0f6202d431b898b107a03443ad83970cc614ec19e865f0bee1f343fd8207102a203c408881d096e0dfc40681df0fea1f8434e82250b6a18e2068c637107a02d43fd820708021dea05ac3090d2e034408080b50cfe19f42f9830906961f84548836f05020bd457e8b3502ce07d2068c0d104b202d433f867d11ba1ec41a580e30ef6042440a811f08c205d42bb80fa823f02d446e87b10d021fd412c80e30ef617cc31b86971776276413c83d91022203c1bf8a6c82130dbc05a85f30c0614d42c484e506a60d7c1b340d184b202d434087f50cfe19f446e86750be6180c31b87b1069620741a680e30ef6034440782e9014603fe0ba80fb85062042071c0b50cea207446e8637051a14bc08f898b0806068c40a85730465034621b800b07d22b6460283810aba268455d8121181623941908563181e205205ac0b5063206d405a85cf047a25244b586370d5a042457387e104721ec41018ca9131620542d4898c816b18dc5d080d1016a1ec43bd828b1152113c07184a7066e313c16282ef0fc220440fc87f481c703443d8828b0c6e22a430a86e3103a2e8407f853b036a32a42cf854f031e011c02185dd063e15741778c050fe903460c881b51952168c31b822f01c6262c40a80d101f618c43f040b5836a02d40d140fb8c6e0bd40d180fa81a318dc4c581b519522e8406881890fc1038e0da8ca9067a06442d7863717420a043f08175045a0f0c0688535132a01cc12e80e3069508b60da8ca905021f840ba822c845f06d4654863717421a5c3d5826b0fc205d411786131316) (ReplayFast.packedGroup 6 0x120433a81ed006e01144c2822912d61d04000814f0c860a4c09184810b5e15f40b785d912d619d43e789790a261dec0ae880e829f12042d7857d02de19d42cc86ab029e08320aec00102ba005c4c0880882f316bc2be816f0bb2120433a81ed045225ac2cc89790e82000455c89250bea17c42ad86ab07ae083418284ef030d05be240857d0cea126c1ba8925006e17d42f8826682c719d42be85d903da1aa435785fd0ab60a8c0e8814f038d057633a88eb102102260ce87c0810f20643e08b9f0f7101464b5825a8043190464e83f7118212b4317837506de0222007c06f00060572006c09f07b20f9c1ee88f90f6202b414482390fc2096c12082c50eae01cc0be80bf05d6003c3fa866f0d6a0a7c271881d00a203bc15c80870f2e1c340108465065200320a6c773103d05160c88168803b0074090412397d20ce200ec145003a207c36184fd0c22192c09d84010cbe0a343fd401d903e00740a28bc11796048a0a2c81f02831adc40e413182621e5a00ec001003a206209ac93910bd007600e84010d86207a00ec001103227bc00e401980321552083cba50f2d007640f801d01571b0c090401d8c96207c09d87fb103a192c0558afd186200742a48814803b0a3447c800117960504083809d17d204d400e4107806a041c2ca819e828323e45c980bf026b00cc022819f055a0c1a092c6110c2a20b2091c64b08fd04860008818823f0ad43cb41098ad202a207fc2ab0f2d03b613e83d081d72f6c30880ea81cb0acc3cb40bd88aa1e5a05dc001103502d6140883c81632f6c2008c6e815311044ce402584260092053c4450f2d029609a87968143230c31a409582b60832044c19708cd01f6338876080f718dc31f407783fe1f5a038c0011271019611c827d04ed018625984af08ee101a01ec36f00c9006e11c853704fa006c0cf40018142192c1d180a1103e00f435c89450f2e000414087e100c2185405a80010502025401e80b5042a1dea030c0a100e201dc3d48061007a0ab40a64077855601863fa80a1016a000401e828100c2203c038807d0112002c052876f0f520fa416e875700ee01ec4d089ff02422a5c5cc8a4b086a0c92052c2b9056a0294429878c814b277c00583e91576048437680a510ce294c0a281bb0bd9029654b84370ace182a044c7f30f260ae4638407d8482289c3434071816a01c2030c00105161ec201ec0bd0002047c140807d007a14d42db861313b2022407f811f00020a043f0403d80fa1ec440a8061189e18ec044803d023e000414080a1103e1f840ee8461118e02a42fa85f70cd202c4164406180fa1ec40508089007a000408f828100c2203c0058811103e0dfc1ef8309102a1f845e5824100fe029c40e89fb132a004c5f58171024a2b02030c07d0f6202d4000811f0502029430a8095017500f6050864b074601840008281007a022405e881503ba1f8205ec07d0f6102ee051808880c3018405080a9189e207c19d8811014a203c00084fd08c20a04030837f103a0ab43fa82d5096a13340b589ff0fc102a6294881c80c3028440f80010176195c2fb85f500c2022403e80a5014202d432582170ff6203c14084fd08c219a405e857311f602a43d887e10f2e02c45d240bd807a205205dc0610112000405280a1016a192c10b87fb101e0a0423089d9103e02a640887e10d123082052c61518f6231a030c06100fb000405a80a10c9614ec14587fb0276085c5ed827880c300f43d88735102900f600080610ff60a0414585b7000201843fd828b007a1ec2030c0b50142192c09d821718f6228a01ec5350c26276404480010502028a000c0a1103e00f435c803d0142207c33480b50ef602ec3fd80010c761f6c6278351101e113c331865f102a1ec428984610bee0cf425b83d300e601843cb84411456267415480a50ac615c43fa84d5150e0e6c1948383070202a456d887511ca05bc0de814a80c302ec3fd8001189e113c331846106a2205401e80bd0ae6100a000c0a1103e02d43bd80bb0ff6204403e82ab0fea000440a86130a6a0f24548400181761fec03e81351022132c000837f101e20f463d845509660ccc15d4001800212dc03e80bb0ff60aac3fa80a100c200f440f86691745000603e80bd01761fec15587f510220284030803d103e02d43bd846109fa198c13c83d9101e0dfc603843d085e0b5425c84bb12021d243a1832901ca000203ec811007a02d43bd879700fa1854064cb8f101d01f63cb8811016a1dec03e8c7b101e2e3c01e40a581761fec15485e480fb02ec3fd82e7007a028440f844f0cc62bf43d885130a6a1f8440a807d08ea220203ec4b715c900f603e881d0846204408487e1103a14c405a80c901761fec01e844f05a500f603e81090fc202d43bd807f103a14c406483d918f6203c1bf82d3032202944ca89fb18422d6c076803d02f21bba084c0c900fa207429884b70c22028440f80bb0ff618f457e883d189e203c40882ad06fe0d92064c07d0142192c05582e7102a14d43318c7b03aa207203ec64b00fa02ac08480c9102a0b9c05081d4819302ec3fd8109101e0324325807d01560b9c31480b50f1621441f483b106a21fc441d807f08da25a2084c81d00fa042433185351029042603e8109024604f62c388148247192c0558695019e2052084c07d0c9602ac2e2844d075a)) (q (ReplayFast.packedGroup 6 0x45a941b588f2207a060c017101e027c33a808c80930c2436686d70db22064024881c811b02340e8844d0dbe08c43b5408d83a204ec5d981b5046215743bd813b103e017c0c881d1089a0c240f189ed0a0a25440c8838d08f2077421386ad10ba0304162808d18ad078e102813b103e0c243e8884f0db62f6c0eecc7b107a137414841d18c3207441a58493061507462bf81d10f9e076e36d81d9817620620eac78900021e1a0e8c57f0db21f3a06ec4f91055036e06d80dd00461eda0e5c0d90581071630d834703b506fe36d8120837b003c3b541b593521fd20d3cc9d103d064e30389dc819b086c29180cc829712ec0dc824b1592052c0c981cc834b1bac47286e50376093415041a38df6009a0d0c41b0ba9065e22683fa831f186c2cb85110a121eac19784470a7a0dd401b847b075e12b20aac1550ab5062629585de82a305442ef41878176306a0c1c1910a3a20620b7c24515ae217a02bc1bb0125010e007881c8043064412c80d907322064000881b001e207402b816f103e170c3bd804311f200820b7c81902c7003c40e80a1800201b635a881a80af003c40e819104b2000440d85131986147c51c850f014232a419d87550e8225ac01e834a8087000440d87b110220cec4c086b50a26147c287881e801b003440e8a39001a20740b1887e801b0fb44db80431032027c3b483d9001a114c30c89fd02de033c1c5806d000a015c3b3847702f32ab43e7406d813e01b20b7c6d707e500361f6834502de1fec0bc881d001a1daa0bcc87f02df058c40f816702c6207c1f68345001a1e6a0b3c6b51039058e1f683d910d232744db87d9067a058c315874d095a25243d5850d0d5d058e33e850b11d505762938a32829f0a2c50f414d901202ec1b6413f838a156a09ec47705b104ce21e85710d15028633f87c280cb0fac3b1400f8002003422483fb00922f2c02182b9001d010e000800d08920fec02183fd04d1010e03280010086206a032c6190002003422483fb068a0fbc4fe40438ef604cc1ec8001001a11241fd80490086207c31082ad0c9e22d405080650fea1f841e4881082670004006844907f609a207ec7690c9d0036006804980860532006c001103600340248521001a012405085bb0092003407e8cc30f7103f6024800d0a4a1ec2050c00108a60fec66187b080930034000804908a60fec45a8239001a144c3638a5f0141012602486c714be01243638239001a144c050c5dd06de0d2a024c239001a144c2e28517048a177440a836f01420d2a006c0490176003407e877a824f188407c40fd8086207c310857d0cee1f3c07cc9b70c9d0036024800d0d8e2f2c2be8677068e1f3c2d88168801b012415c80bb17960ab42be86770f9e010c40f80f907ee0cf407e880f0fc218843fa82dd1102193c3d8800d0142205207ec6490cc903e602480bb0086207c31080f91196193a07cc57d0cee1f3c40740df93761f8a068c57d0dce05542b540a18afa0d1c26186170c59012605d80491702010c40f862100020d2c22b836f07f62f2c15680a10ef607a432783d907ca1e7425588150f560c7423587f50bb219bc2d185110d4212dc16f8af481270a7414f81b70125028622b88f90d361e72024c34b08ae2e041b787b100020fec021881f047217742ec892b07ea12fc310877b0c9e0f644db8769102a18641c58afa80870284024858d08b2010a063c3e51465010e07c804306ce1d4406840498142037c050872f00860124063867500022ae41b3848112d600dc2ec85dd19521a9c4c384ee81f3028439740df8e5e010c1ba89490cea037a063c0430cea0284063837512921cbc06fc92501a217c42408716818f010c33a87cf014201243d5872f00020d9c2598c9d080d01261158a48808719d402180490f9e031c22b836f13ee1e7406f87d7020103863d780170f65037e2da81f10bb1031e050834b0092010c33a8479089212b43a687d4809302ec024858d0142116402186750e7226dc0ae404980922df409e40498cea097c3464043808611e45c083d90cea0124099851300021092024c043093219d455c88150002010c64e85ad07b22dec40d40438cea010c1ba80c703b20122068c6750d5a1abc2f885cd1249031e32184c4809319d43468043067a128c1b780a10696102c021836f01420d2c33a84a306ea12a400083bd0f9e034439685cd0d5e0bf407082bc8087028433a80c70d5a1abc2ff85b5008600dc02484a501f227dc213834a8093028409f4043814204fc33a80c70d5a1abc2da85a30c8617c43468001094a1f5c0248043157224942e58295031e1ec43f083851035031e05086850b8a037c01980c70e5e12bc09c8127029e1ff4068826301fa0af20a7c77b0002202433a868d029e069c40140c78cea058c06f80a1018e04e409fc72f095d031e05080c702ce203a063c0df006619d434680a1000215742c3858d04620d2c0638127057a03f4415890d039503f6152872c81bf028433a816f101e114c3e783fd095e163407e813f01be1cb41a5416f8cea1fec0b1c01702bb07643bd414f8c3a028633a85af0afa053c35485f1124a02842518162814316bc0a786af02ba02844a4415d8cea053c0ec86750afa1f3c080414f8cea15f42d78001090205bc4bc85d90452053c0f1855b098613ba0a7c179093216bc2be816f0bb2) (ReplayFast.packedGroup 6 0x18445ed821b03be06640b58293028a11240da89a904d2099c10c84ac828b05640a24041840e0814150821f03920a9a016c6f10ebe005401680410b550bc610a822d05650bbe116825f093607da03bc9a3034e0acc256807704cd033606682eb8ff60ba6024877a84f706f43e040cd8326010c0668147828e2062082c6d701cb010c40c40cd832604c417480bb019a1f043df89a304f618445ed840101d612cc34a80e506ba12542a8810504c503363fd819305d220540ec881d019a03943fa42e983260ba2149c21d042a0a4a174c0a710390b2e40d80eb1039064e43f819285430814150427386f6098a129c1870f61064e3fd80bb16a50606118827d015a081c09687ab03022444139819304a6013c0d3809a85232f6c148405184fe01440e5808f1285096e13f825a850b0a040d382850be6013a097c001051a30c416585f30bee2bdc15984ff050d03a6097826b058e16540f98037009a03a425942e7847224ac16642e397b60a2c41e40fb86ba03ea170c4ad0256035216fc1b5069502de0da80b709590b76006864e85b3112447c813c85af06d4027416382c612ca169c225095d028625780a10bb10b3e2d1806b04510b3611485db18260dd416042c98fae18d401b41c9839209ca0d9c3f703650b1e118820704c50b0e1d488d30ec90b0610e810b003e0ad2048c3f704be024215fc1a70572098419a85a30bce08a215ec1a704cd055610e825d042a055426d42bb898e0acc19d423d847a0c7a11fc2b504c60c7c124823e856b08a4131426b84620c7a0b1c1631182176420a826b0449093626581688367069c460409385ba06cc193809281430284068416382c603420c5c6b50085056e36687ae81731eac12680b881a303442bd8363001e20740ad8491101d056e0c580ba81a3205405d836302b622d46618229003e03420c5c6cd0401056e05d815b06c6007c0c582b303af20444c0880e8317056c0c580bb16fa08a20c5c363003e203c05d83dd03ae204415985510b9a08bc0c5415b801e056c40e42b3834e0834134415b856602ec0ad8cc3085228b2159c44706c60ee41a5415b888e164440a800f06c613dc2a8855301761574214804302b60acc45a899c82b702f4007836309ee154c2a882b502b6034606887b082b702ec31283b5116a03f43fd87b111f20a2411c815b063d0ad600782b510390ae60d3820d082d0ad636680ba8567034410e87b5034e09a2150c20705410ac660282c88173127405c87aa83af000440d81d3936e1dea0e3c21d04c5062e3eb83d9118210541a5415b801e091408581cb06ea075c247410b84ae093401b40d19256087413482630936042c3c840b9845e0982027c2070462099a00fc217042a0d2a001c1c7045208744d1826304ae25ac1268037003e08c41228269001e2f2c18983150562144c49580030912013c30c838b0696074c0ad84b0809f007c0078001069615f406885d9078a0f2c02380bf1036002c48f864e803f16341b985d880070ac44958513038e08744d1822904c60c546338bcb04ae25ac126803703ea09a4118800f00020d1420a841d04960cec05c80030056062c26d85f50d2a1744027801f00d20f6c21240b9868a268c007800100de24fc5d984090ba202e401583ba8563071c10e89a30452098c1898bcb04ae25ac126803703ea08c413485d71826176c2be8691008e0d2c20e824b0676135c155858503150aae2648a0483eb003c06781f50b0e11a40f685090341071e00785c50d7e07620adc15b038d0a9611486f685470e2c1f781a70ecd0a8610f8262852b0c8411d4293890e097413484db034e0cea148cc4f034e0a142fb866316ca0f32147c275078e099a143cbdb034e1f2a142cbdb0e7d07de1dc859881c717cc2f885f5045a156c13181f7006e0dd407140d981b20b0a141c0d908c501be06c806e8057036401540d781b2035a06ac0d901a909ee22d879681d303a43cb412f825e1e5a069c0d30f2d09de34b85be84d71a5c24642698d52207a133c6ad103d098e355881e84c31abc40f425f8902207a12ec50b103d0966242881e84af0be440f424d85ee207a125c483103d0926286881e848b0bbc40f423185ea207a117c5b5103d08b62d7881e845332a440f42258d4e207a10fc2fb103d0876282881e842f19fc40f42158cfa207a106c641103d081e321881e840b1a0440f411587be04520ffc0170509077e00b81de803702b400d407980f20b8208bc1e1022d05e60678178810b18cc04241fb88fa183a0fac0010a8507c627e873083db185c13d41e78d06095a0cbc001032d06b630c84c0810718cc0414143867e06b200ec143003905be265816e80f701ec00e41dd84fe0ac20a9c1530039074e2be86e6830f330c0c341bf955e00720a2c7190d29050e147807a81630a3405840c1907a31ec3ca405f8002017c5c680011032051402481d3103e03042008c970c26054c02f8142828b030402481d30c26000440c8bdb0802196c265805f0da214e20a1c91d057d0306024805f0f1600044f9405f80921dec02481d317b60fc43d8804903a6207c0a181bf01d6048448e87e080930c2404f8017101e012409d881f00be06440f3867503b61f3c0608cb90b020d2c40d8bdb03b903060f380490276207c060814500bd076e02481da83cf078c40e41dd8cfe07720f1c8c903a3)))) (q (q (q (ReplayFast.packedGroup 6 0x60404740b581860062054c08f11f21dea047c907029e0c7c144878880af144c28b82cc8013031c41b40078f62205400380090016015a045c1f7070e0d2a043c375036a089403ec23503ee0d2a02bc52505b9002640a824d001100fe1ec84ad034e1da2004c009002e015c01f877b0fe223e4103823104fe0c7c0f5858f04460c3c03bc08f03ba06341288bfc80af1eb43b88207046209fc47c8086807f00240038017102a149401f877504621b243c38057025a1eac04580b9045e0b1c13085f30c0a085c10a849f09420ecc1a583610b31015e40a801704621b243c3800b0a4a0c2451983d900ae098403b804f095a08b43be82170cd5015e0d380fc807f001c00b8815007e1b2447c852500ae0ff403e8261095a029c13f804f04d6181c10a81eb044608cc26f852c814f1fb4116862a80fb23e412f858f063e09fc3f0405791f20c2402b80770fc620a4119825a80ef002c10085c880af23e412f81a70b1e0c7c13f80de807f149411886c914661fb41ec803e801305a400440518ada266c14e802500ad00fe12b896b007d0026004881c8043087410a825d04c500260038017004200243b886c911f20ff440c8233007e014403b8261095a08b4248407780a2097c0da834b042a0bbc1dc822d01c62244131405188a21e7201fc8f904ae01440854009902a01f400b800700421b2400482a90a4a189c18482410fea268440c82cf00ee00fc0b58175043a098c19d860309b500fe3a7819903360b6c01f40098a4a189c18482c5048a042c01c82410fea19b414f829d0e9e1d5c4d080c501de05240178b5d04421c9c0ce81c1001202da010c7b1000e01f40108016811723e43d5877d0f0e08bc4c08261034e1dfa010c6c90042203a028c375020a069c0b1404191f209fc118831f040e01440e58595040a093c4a1804105ae022c06b408d843a042c11f408784d6163c12f808f0e36013a003c007103500fe01f8220800f2074046800717b6029c0008279010e15ba053c017015220545ed82790a260e6418480a70ae6264c5158a99069e10cc066836b0cf5029e5ed8017016a1f8440a80170152029c09040cd933a134c36e8433088612e439b876c8153005c0df877a811b001c046886310561efc40a80e103b1023640e8007019a20542b9808d0f66094c05440cd800e033440e40e18a460422066c001002e02343d9875d08820ac2053c00b0a4615a44ce855f06aa0aa421987f50e6e268455d87030416004c4f2408d8002206440a85230ad202a44074007800e206a041c5730a46084c4ce89e5002600440e78357004e1bf4399832b09b1001e00b800717b609e403e80010b36205404180cd1031020e40e80a5017a31ec25681b5034e097c5ed82790a2612cc30a80b50ae613644f6832107660cec304860502aa0d2c1b8810b006e092413140079036001c03e881d00020232003c08300fa205407080e901d6029c2918006814f000400b8771014e1eb2075c001002e1df405387e281d3000400b877b014e1fc2070c001002e07543f680a784fe10040a985f301d1001e109857313ca266c09981cf0076001c01386fd0de60052041c81b103a020c000807d011b20541298819101e15cc4ce83551532136421783290f621b840f486f90619020e03e881d102a005c05282530ef6100409780ff0fea203c2b9800b133a1364214842f087a0ca41ce839f04ca12b4408808315990116022812280fb047c00bc7fb002e06f403e408388d6020a03ec7fb119e005a03bc6270546227c15f40178ff60ba407580170ff6003c40c808d102a2f0400b80eb08a60ff410e807700fa1fec04689a30f9e003c19d82370c1223c40bf829309b61254124835d083d02364d187cf014e26a42bf8493011a0d2c0da80e10e5903ae175801700fa03ac30a801c802f01f407d800f10321fec40786d7002e02be3bd881b0c220072042c33b015e021207dc0fb0ff5041609c863481f7233c07584fb024103ae0a6886281c3114c1fe806905c102de2b18ad0810b0614152407d902a02143d7807d016e1f044d1800f1032038422987cf00921b5c3b887bf07fa2f6c41e80eb01f61eb424a8bc10aa2098c32a829281c301f440a8085016e1f0400788190f5e1b5c0708771001e20643df8bdb0c22100432d80cd978215ba05bc0850f5e074436687be80fb021403e87bf0f5e09ec042807d02b61efa03ec0850f5e2f6c09080490ee2100403e880f107a1b443e089a308a61f3c2bf8493016e0d2a03ec0850f5e01243b88401102a002c0908bdb019a07443e080eb0c221eb432d82410a2626a43fa89e3020a046c0888145096e169c326870f135a17bc03e867311ca10fc1d2414588022f6c308856f0cb50416024877101d61eb44d487f508022f6c308865b0242246c2e388930add02163fd82e9010a1fec0c98104810b07640428193102a05a429183fd103a268c3e7855d0afe124c26c8295069502163fd880f002e1dec40787fb010a078c08287fb102a061c0ec82cb04362ce40b583f7041a20740a280771782115c2248293069502163fd880f102a078c042880f0dae1a3c40c83dd001e20ea042c0c30ff6033440a818710220564165808483931bd400a4085841e06740cc801703b21f842b68241010a05c426c8a6311e61baa0acc7fb102a061c1658145903a206c0ec87e11346) (ReplayFast.packedGroup 6 0x52c0e781cd053202240bb836b03d206dc424802715762a2a01dc21d10c600ec3fa8205048a0ad42ab403b8ae61e2406e839901060762016c047009a205401f8017000e00ec0df807700e2027c016882c8077005c083804710c620540038c0d032900b629182130ada13641918329039e067454c803b034600b2026c00700e601340428073102a00fc00b800700fa206c09085410af2198c2b6808b07b2187c40e408580e6001c042804d809a1efa042c073102a00fc00b80071036150407f87f5010a022e0388124810b303440e407d802e0a2c40d40739036005c01f86110a821ec2022c6d5103100fe40a8007007e0114311851704121dea026c0710f8100fe40a8045007e1c5440e403f808a001c36a803f0322005c02680659032268c032403f902a011400388191346188c28b833d0f6200fc5b38241121a0f641f383e10aba203c4088699035a083446d834b00e608b41394077800204d2033c22b063d019603282c6808b011440a4065845e015a026c7e1009a205202bc27f0462081c04b823d00ee00da026c631110227b42b282f3131e03c408b404798ce005a00cc0ad026e0062022cbc103b100fe3f08085076a019a01cc0d3084d005e3fd81db000d00261f384391469001e00b800700ae002401c8815001e206401f800d055d00fe5e5800f10322f0410e881b0af22e7201cc0170012001c3bd8057102a003c40c88f91796268c01c831f120e097c0474039802e20540038009001e02bc0ab810b015e1dec47c8bcb001e20644d1803905b2069c1fb82b30f7a02a41a5403991f202b400c83d916ce1f82004c007001e00fc0ab800b00120b743bd4009802e23e440a8007002e015c004826b1346013c12f82c703e600dc026800f007e055c01c8a3307b212cc3978047004100fe00b800713460024027825f058e081c01c801d00ae022c5a1816b03fa067c101803f0f7e061c0cc403f801e0cb45ce4009802e001c4d18039003a20545e5800f007e055c02280650f9e114c0d580c7001220dc3d58bc10492071a004c9a3003a003c060800880cb011400b8007007e003c32589a3007200741568c670fea02e45e54045802e001c4d18039003a015c007877b11f20c7c03283fd0f9e114c022847280cb005c02b8039000e1dec47c831f007e003c40a89a3179601f4046804788e2206201fc00700ae003c4d1803f0f9e15740238065043a31bc40d4065902a12dc28a84d2808f31ec40d403f802e001c05a877b102a268c01c801d055a319c3fa8bcb001e02dc5ed803f04cd00e6003801700ae003c162823104ae042c18a803902ae002c16e877b00ca069c1fb88c1008e02fc08987e080cb1dec0eb83fd08a601a4259809d008e02fa01cc017021600e411882c5000e0ab46338bcb001e019400b8231058a015c0038423016210ac3bd407d809a005c461877b0366001c3bd800f02ae005c461805701be01141ec8b6680cb20543fa87bf10ba061c343805080af001c00789a3002e205402b8819051601f4189831b00ca1f3c22981ab103603065e082af00420f641a5835d0965019600b800713460c4c00e82ad00ae064463387f505121dec13e828b001e019441c87ef022a20aa054cbc104b9015e003800f1346005c02b8231050209fc163801d0ef601f463382ad06361fd405480b90f9e154424a835d09660f6412984248173205405b806582ae002c032864e816f1efc42e88391056084c2b683df00eb103403a40a9800e114c00b8007046202a4010872e8153005c00389a30462007400785150b5a03e440d4057800e268c0548057016e02e413340b780ae02dc05ccbdb052d02de03e80a900ae1dec14b803f8fc2005c00388151346098c0da825f08d60074007803f004209241a5803708ae0dc406088110e8e203a02bc007015201f44d1881500ae02dc133405780ae087205bc815000e005c05489a304c606d412f80b50016003c0ab88f900fa015c01082490e5e00dc1a58371113a12ca05ac017000e022e058881a80fb001c5e5801680af003c01fcbc1103100d61fb811302f9001e003881c803b083415e400780fa00740038017102a02d440c8239016e00fc0cf831f006a08bc13084a1023a08e42ec8261036a022a01fc01d000e02d440c80170636005c11c881505ce188c02b864f05120b9c184803f04020cf43b4800d05721df205bc2e70e2a0aa205ac6c9003901f603e80170216230c0038257120e007440a80b505ce015c1ba8623113a230205ac777003901f600b8245016a072c11281b5003a005c3bb825702160dd403e40b5802e001c08f801d102a1b2440c871505cd02a6189801680b3085c223838d00b20354213408f84ce2f0410e401d902a005c003808f10360004145801d04620604027854704c20c7c10a8600803b0a2c14881210ad20b8c5ed80010152098413385f30cce08542a0801d0cbe18041ec831f021a02943bd881111f62c743f140a981520a2c14880b7102102a6145810b11860a4405a877a811f001c00b825f120e023c13e818104d5023e40a8017000e023c40d825f02420b8c145814f014a127c331857901521fd45e082a8815315a46028441101d023e00b808f015202de12287f5058a07e43f040a9834e2042047c25f000e005c0548017000e069c12f808f02161dec46180c300330a2400c408f8462)) (q (ReplayFast.packedGroup 6 0x2e405a8085012e02241a58449036a00141ca874b019500ce10e80c704ce008416f402b82ce009c01980b1008217cc05b82290055010610e80b704520aea019c8190d922072017c02f004f009c40d402b818a007a013cc810d7e21ec633821d002a01bc02d805d019500560138015037e017a00ac81b0056234c015801509d200cc1d580ca80670054015803300a2031c0478694806713a40638051071a1ac446880ca8057005401380b70066087401583fd01ce020c0da809302560164098402b80563202019c77300570054013803300560ff447c803f8106039a015c015000600cc10e80410056031c02880b701d60cec01f808101120d2c1c6844d06d22c5426682ab00c500fe00a80c700a202dc34a8bb302aa2292015c015043a000c01f80c7004e02dc05c8c67067602d4266802b098e0ddc0fe848f04ba042c01b834b04b2099a020c0150066031c0138051016e14040208049010202241a5824b002e01a443b872d04ae0352024c03f002a031c02880b70d2a2ecc22e834b04ba008404a855a8067005400180c7004e010435f845307fa1f3c47c80e7096604f4044823b17b20cec58a803304ee135c0b586bd0fda27fc3fb4041855a005600a803f004e036443b4015802a0124036802704fe08c406683fd11f20c7c43b8041004e09fc024804c819b207400a806d0462009c10e86cb04fe234c0d4409380a20e340f380cd0009020e0da84470959018e05b84cd15c2131a024c0c3004d00fe0498027804e017c01f80af0c8900fe013805f09fa02bc02880b7028615042dc40278ef601243fd8027007e2f2c06380db02ca2752013c81b01e600fc02880270f1617ec27482310d921e1c11482b501ae007a013c0490ff6009c06f803f008603cc023823100420d2c0058063001a020c0704063807e010c005806301dd009e02487fb007e010c06f8027001603ba06fc0f300a21b2c36a80de81e7206c01f806d018e036c3bd862100921fec00180ef801a0386075864e80c702c40708188807f206c077821d016e005406380f30ef61f3c040808900921fec1568c67069606d401f82670e5a040c03140f38daa03a440c4015802a207206fc21d016e217c11480b101ae007c0d08269098e037c125833a81df206c03686bf001e1e6a00ac81b0d0a01b4077801480ef01dc40c405f80be1fea00ac87f01e600543bb40f385ce1dda031c06301a903be365881a81db00343bd4093812623c2036c06d01da01b443185c50d7e0392076c8630d7a217a066c683019903ae63187b0800f0b0c00340e983ea001a073c179000d038e0cb800681c3063c00340df82de001a02fc05f000d0376225800681b70bb4003403d807a001a00dc01b000d035e0fd800681a7152400340cf8b6e001a066c255000d032e1808006818f033c00340c586b2001a061c561000d03063238006817f07c400340bb8b66001a05cc4f1000d02de23e8006816b07b400340b188d2001a057c507000d02a65b68006813b06c400340979116001a049c161000d023e5568006811b2d04003408b85ca001a044c581000d02160af80068107162400340818b26001a03ec4c3000d01de29b800680eb161c00340738c2e001a02ac613000d014630d8006809b1c042c74047842e0b5a021c0ed000d00fe003861b042e06d4223838d01cd00ee47a8006804f001c234858b0466063c2eb4015800e11f423481c5043a08a416084d1006629ca003c007007e11fc00a80511796001c01f80270d8600ea01fc0070d7e009a017c6b50d7a0392013c0070916005401387fb17962072013c04d0242206c00386b501c90056003803f0d7a0052011c595063d005601f80070d6e0054003813b0ff6206c02380230c2a31ec57e87e08047205400a800702761fec40d8047007e008c109856d103a203c3f08611004e054c3bd8afd07b20ab403a87f4804b0a3403d40158046207400a80268047001c01186b7007d008e40a881b000e04ec3fd803f0ada20743d886111126150200ac815007e15b410981cf0046073453180250a46001c1208199133613640b8816d13ca2a6402181c30e4a1c9c39186f30dca00bc1a18aa9002a0204065810f01e603da028c03f009b1adc0034047800e1b0c01f4043800e024c40a403f83b200fc35a8006807f206402181d90d7e001a013c0070276319c3fd4017841a085c1258266800f001c00b86cb002e001c05d8938802f20740138bcb002d00ee431800110bd009e01d802710f6001a01dc027007e005c0018045000d009e0038047004e00b603b86cf1039009e4d18027009a205401f821d000e07642b682130a46009453181cf039a008c01d87f5048606e40dd81b702ee315c2f5802d00a21edc38f817b01e21c7402a8464808f0134013804710c6001c21d88150ae6061c4ce4047804e013440a803f002e001c001885d0ada148c0238789023200941b58ac918ae136454c85eb007629e43fa867b085a036a023c09f009a205401f801700062174109856d1346009c10e800714c6073c0e6802300761fd40dc81b7005a05dc4f2817b03921c8201dc2ad002d00b62b68c570bd605dc0b885231532084c5618241039e008c0128a63133601443db82c505b6099c0d2846b085a104a013c017020e005c40a8007007e0134023802d007601dc0388523042615b40c8800b0f16) (ReplayFast.packedGroup 5 0x1c00680170d921f84010801f0006027c29087b100060904311898d02ea01ac21081e10422265444080f1022e1c0c375834105a21c3c1db8053135a0e2200fc0030042148447c833d003e095c085858f004e1fb40438375005e0282013c003003e0b144408026803f009c00f87e0805f1fb4117802f0fca26043f183fd014e12b2017c3f701220b2200fc00300d6168c13081b504be027440c859906ea0dbc01b801f069601f409f40278f62008647c8077051220640178a028037031c4ac81ca801b000c00380170066188c006851b0c9d003600380e50d92001c00b8033001a0084001400d8f62206400b8007001a08c400d400d903201dc00680268067000c19e87690572074a017c239006500360018239000e005c01e833d06121dec3f0801f001a00bc01c881105720074178880f02160d2c10088c306ea018201cc685061201fc610899503960a6c0f2402f8006003411c803d0c46029407f87f50c9e00bc019c10b06ea03742ed80d105a500be001800d003e188c00e881100fe07fc40780bd0006007c00e8811132a13ac1df83c106fa11ac13084af045a08bc1ba834b007200da013c03b0f61005e35e88190316001e003881a801309c4128865c800f1b5440d8003008200bc0038009015a0192004c041000e009c0178c670fc2000c290833d0f62108400483d907c2203c408820d19560bca003c0030c46010401780c71032022c00b877b009e105400385210411001e045807518ce001c06e835b0505005e0018041005e206407680170a4228ca00bc0750116319c03b8239006603742eb831306b608b43f0877b02322c741a580171021010643d881a804f0a24019400784fa031c40c807700ea022c11c80e3035a009c2ee800706f2012c635826d063d00ce001881900ee01d404582390bba0d6c27a402f8d7e206a016c0030a361f8c27387b2804704a4011402b82e62ba2013c0c700ea06b405486990009008628f8a32802b000c118827f015a019c02b400580fa0d2a001c00300be000c00284fd015e015406080bf0502196c5e580bb048e05440654005800a000c0578055151e017a007c551012d0016001805500be00142a080ce800b00b4001c81b0056000c074814680070014001802b001e030c00a8bcb02ca01ba001c003002a0402001c00500561dec0218003004e08c40108045008e01241a54027800603ac00a8126801f319c01540059036009c0158005001e051a002c027005600bc3f0804900660b14007800501d6002c026874f1882193c0b5877b07ba0a4c0208810809b00544074049818e01cc04087ba80830b641a54005843a031c0398015016e))) (q (q (ReplayFast.packedGroup 4 0x16545a181ef0cf2063404d825104e9006602a8024800f000c28e87b1000e1f8200bc003002a0294002800b0002015419e8c31189e069c143828501ea0f3c1c9803101310056014800f80e20012005c00500aa002c14680ab00f5002e0018005001e002c02a864b03b21dec00a8019101e005c547808d15fa144c3d883d9189e084c35b8811103a0dfc63382ad0fea156425e83a105aa0664218843f09da0dac03c8874802f000c002800f0ef6005400c880f0c9607643f0801700060014120800b0182034c31d83d9102201fc610874706fe285c4ca869f081d006600180050c96076402a826f18f61f8406980178a3a139c3d84015800a192c0ec8bcb0281003e361800d82420016002881a800f139c00140058006001c00b800d11f20064056801508be007c00188f904fe09ac00a804700e6031c0248021058e00140078600803f207447c80150eed00660018007001a23e400b833d003e03942e2801908be009c15c81a7041a0fdc1e687bd0c1217dc30283910696025c2a882b2804f23e440e8bcb004200b440887b107ba057200cc007002e003400f8003004e042c16280e50a361f8414480350d360062013c003051203942e288f9130e0c7c483822704be098407a86010bd20ff403e8347042a099c2f881af012d00861fe803e803f) (ReplayFast.packedGroup 3 0x2c00780130036000c005800d046200141408bdb0182004400080130046002402a8afd009e0b1c244834909be18040fe831f016609c2009c005000e00440df8009001e2f2c4168bf510750046001800500aa003457e8009002a0f645478513001e001c32581d90ef620744088bcb055a1fd461d85590022004c587802b17c10026006800f0012031c40e400980060014005805515fa08c41408bdb0182013c163828f078e0022006c00f002a000c00680050002060c40e82b70fc10056002800b17b603043d84007800a002c5ed80c1001a047c0038003000a005400c8017014a047c0058bdb01820004140823104d6)) (q (ReplayFast.packedGroup 2 0xe3fd8001800e0014005805500062bf4000804700122072003c005000e002c02a80030002006413782850ef603244084009818e0124027834b0932022434a4003800a002c5ed80c10002006400487b10006028c3bd400980060014000801900160cf462781a7050e0f3c3028393003a095c04c4001800e) (ReplayFast.packedGroup 0 0x180011035000e00286d70005001600186d90d9a0392000c00100bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484831 : (runProg 6 (evenMask 217) (s2484831,get4 s2484831 0) p2484831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h36 h58 h64 h74 h82 h94 h100
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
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
  have u184 := (R Z3832 u216 216)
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
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2484831 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4072,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1177,Z2268,(R u121 Z2938 121)⟩,⟨Z505,Z1427,Z2418,(R u121 Z3144 121)⟩,⟨(R u71 Z742 71),Z1597,Z2627,Z3382⟩,⟨Z948,(R u57 Z2070 57),Z2784,Z3953⟩⟩,⟨⟨⟨Z261,Z4132,Z261,Z261⟩,Z1206,(R u101 Z2317 101),(R u57 Z3000 57)⟩,⟨Z551,(R (R Z1472 u30 30) u157 157),Z2470,(R Z3237 u191 191)⟩,⟨Z776,Z1712,Z2658,Z3505⟩,⟨(R u82 Z998 82),(R (R (R Z2140 u10 10) u58 58) u170 170),Z2805,Z3975⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4148,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2348,(R u121 Z3037 121)⟩,⟨Z599,(R u94 (R Z1551 u90 90) 94),(R u121 Z2516 121),(R u64 Z3271 64)⟩,⟨Z806,(R u37 Z1885 37),(R Z2697 u100 100),Z3663⟩,⟨(R Z1046 u5 5),(R Z2195 u171 171),(R Z2857 u103 103),Z3997⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4164,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1364 u28 28) u155 155),Z2375,Z3102⟩,⟨(R u94 (R u74 Z684 74) 94),Z1571,(R u82 Z2580 82),Z3318⟩,⟨(R u82 Z897 82),(R u101 Z1937 101),Z2757,Z3823⟩,⟨(R u7 Z1139 7),Z2229,(R u57 Z2920 57),(R (R Z4038 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4076,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,(R Z2274 u100 100),(R u121 Z2942 121)⟩,⟨(R Z519 u3 3),Z1437,(R Z2430 u103 103),(R u64 Z3172 64)⟩,⟨(R u71 Z749 71),Z1606,Z2642,Z3388⟩,⟨Z961,(R Z2086 u33 33),Z2791,Z3957⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1215,Z2329,(R u57 Z3010 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1528 94),Z2479,(R Z3258 u128 128)⟩,⟨Z790,Z1732,Z2674,Z3550⟩,⟨Z1003,Z2148,(R Z2830 u39 39),Z3979⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4152,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),Z2358,(R u121 Z3041 121)⟩,⟨Z611,Z1555,(R u121 Z2529 121),(R u64 Z3275 64)⟩,⟨(R u1 Z823 1),(R u101 Z1901 101),(R u37 Z2712 37),Z3670⟩,⟨(R Z1072 u69 69),Z2205,(R Z2882 u184 184),(R (R Z4005 u36 36) u100 100)⟩⟩,⟨⟨(R u74 Z470 74),Z1378,Z2381,(R u57 Z3106 57)⟩,⟨(R u94 (R u74 Z697 74) 94),Z1580,Z2598,Z3324⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2011,Z2764,Z3866⟩,⟨(R u7 Z1149 7),Z2236,(R u57 Z2924 57),Z4044⟩⟩⟩,⟨⟨⟨⟨Z155,(R (R Z4106 u36 36) u100 100),Z155,Z155⟩,Z1194,(R u37 Z2294 37),(R u121 Z2973 121)⟩,⟨Z526,(R Z1441 u90 90),Z2439,(R u94 Z3202 94)⟩,⟨Z761,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2646,Z3427⟩,⟨Z970,(R u121 Z2102 121),Z2795,Z3961⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1222,Z2336,(R u57 Z3014 57)⟩,⟨Z578,(R u94 Z1535 94),(R Z2486 u128 128),(R Z3262 u128 128)⟩,⟨Z797,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2680,Z3633⟩,⟨(R u82 Z1011 82),(R u74 Z2161 74),Z2837,(R (R Z3987 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4156,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1276 121),Z2366,Z3086⟩,⟨(R Z625 u5 5),Z1559,(R (R Z2562 u58 58) u178 178),(R u64 Z3279 64)⟩,⟨(R u82 (R u65 Z845 65) 82),(R u37 Z1911 37),(R u101 Z2729 101),Z3746⟩,⟨(R u94 Z1104 94),Z2219,Z2897,Z4011⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1388,Z2395,(R u57 Z3123 57)⟩,⟨(R u7 Z722 7),Z1584,(R Z2615 u179 179),Z3352⟩,⟨Z922,Z2052,Z2770,Z3940⟩,⟨(R u71 Z1163 71),Z2252,(R u121 Z2930 121),Z4048⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z4110 u36 36) u100 100),Z184,Z184⟩,Z1199,(R u101 Z2310 101),(R u121 Z2978 121)⟩,⟨(R Z540 u67 67),(R Z1446 u90 90),Z2462,(R u64 Z3218 64)⟩,⟨Z771,(R u94 Z1643 94),Z2651,Z3449⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2117,Z2799,Z3971⟩⟩,⟨⟨⟨Z334,Z4144,Z334,Z334⟩,Z1226,Z2342,(R u121 Z3027 121)⟩,⟨(R u74 Z587 74),(R u94 Z1542 94),(R u57 Z2493 57),(R u64 Z3267 64)⟩,⟨Z802,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2688,Z3645⟩,⟨Z1028,Z2179,Z2847,Z3993⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z4160,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1341,Z2370,Z3098⟩,⟨Z652,Z1564,(R (R (R Z2567 u18 18) u58 58) u178 178),(R u64 Z3283 64)⟩,⟨(R u65 Z853 65),(R u101 Z1932 101),(R u101 Z2742 101),Z3757⟩,⟨(R u94 Z1122 94),Z2223,(R Z2909 u128 128),Z4015⟩⟩,⟨⟨Z497,Z1392,Z2411,(R u121 Z3137 121)⟩,⟨(R u71 Z733 71),Z1589,(R Z2620 u179 179),Z3372⟩,⟨Z935,(R (R Z2059 u100 100) u103 103),Z2777,Z3945⟩,⟨(R u71 Z1171 71),Z2259,(R u121 Z2934 121),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R Z2270 u100 100),(R u121 Z2939 121)⟩,⟨Z509,Z1428,Z2420,(R u121 Z3150 121)⟩,⟨(R u71 Z745 71),Z1598,Z2630,Z3384⟩,⟨Z950,(R u57 Z2074 57),Z2786,Z3954⟩⟩,⟨⟨⟨Z264,Z4133,Z264,Z264⟩,Z1210,(R u101 Z2320 101),(R u57 Z3001 57)⟩,⟨Z564,(R u94 Z1475 94),Z2472,Z3251⟩,⟨Z777,Z1729,Z2660,Z3519⟩,⟨(R u82 Z999 82),(R (R (R Z2141 u10 10) u58 58) u170 170),Z2806,Z3976⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4149,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2349,(R u121 Z3038 121)⟩,⟨Z602,(R u94 (R Z1552 u90 90) 94),(R u121 Z2519 121),(R u64 Z3272 64)⟩,⟨Z807,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2698 u100 100),Z3665⟩,⟨(R Z1049 u5 5),Z2198,(R Z2858 u103 103),Z3998⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4165,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1365 u28 28) u155 155),Z2377,(R Z3103 u128 128)⟩,⟨(R u94 (R u74 Z690 74) 94),Z1572,(R u82 Z2586 82),Z3319⟩,⟨(R u82 Z903 82),(R u101 Z1939 101),Z2758,Z3824⟩,⟨(R u7 Z1143 7),Z2230,(R u57 Z2921 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4077,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1189,Z2276,(R u121 Z2943 121)⟩,⟨Z522,Z1438,(R Z2432 u103 103),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z751 71),(R u64 Z1615 64),Z2643,Z3390⟩,⟨(R Z964 u67 67),(R u121 Z2093 121),Z2792,Z3958⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4137,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1217,Z2330,(R u57 Z3011 57)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u94 Z1529 94),(R Z2482 u128 128),(R Z3259 u128 128)⟩,⟨Z791,(R (R Z1734 u33 33) u36 36),Z2675,Z3610⟩,⟨Z1005,(R u74 Z2150 74),(R Z2832 u39 39),Z3980⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4153,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1253 57),Z2359,Z3052⟩,⟨Z612,Z1556,Z2541,(R u64 Z3276 64)⟩,⟨(R (R Z833 u18 18) u145 145),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2714 37),Z3690⟩,⟨Z1076,Z2214,Z2886,Z4008⟩⟩,⟨⟨(R u74 Z479 74),Z1384,Z2382,(R u57 Z3110 57)⟩,⟨(R u94 Z698 94),Z1581,Z2604,Z3327⟩,⟨Z917,(R (R Z2033 u36 36) u39 39),Z2765,Z3868⟩,⟨(R Z1151 u151 151),Z2239,(R u57 Z2926 57),Z4045⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z4107 u36 36) u100 100),Z158,Z158⟩,Z1195,(R Z2299 u173 173),(R u121 Z2974 121)⟩,⟨Z529,(R Z1442 u90 90),(R u64 Z2447 64),(R u94 Z3204 94)⟩,⟨Z764,(R u94 Z1633 94),Z2647,Z3430⟩,⟨Z977,(R u121 Z2106 121),Z2796,Z3963⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4141,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1223,Z2339,(R u57 Z3015 57)⟩,⟨Z579,(R u94 Z1536 94),(R Z2487 u128 128),Z3263⟩,⟨Z799,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2682,Z3635⟩,⟨(R u82 Z1012 82),Z2164,Z2839,Z3990⟩⟩,⟨⟨⟨(R u1 Z402 1),Z4157,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1277 121),Z2367,Z3092⟩,⟨Z629,Z1560,(R (R (R Z2563 u18 18) u58 58) u178 178),(R u64 Z3280 64)⟩,⟨(R u82 (R u65 Z847 65) 82),(R u37 Z1912 37),(R u101 Z2734 101),Z3749⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2220,Z2904,Z4012⟩⟩,⟨⟨Z493,Z1389,(R Z2404 u39 39),(R u57 Z3124 57)⟩,⟨(R u7 Z723 7),Z1585,(R Z2616 u179 179),Z3353⟩,⟨Z924,Z2053,Z2771,Z3941⟩,⟨(R u71 Z1165 71),Z2253,(R u121 Z2931 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R Z4111 u36 36) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,Z1200,(R u101 Z2311 101),(R u121 Z2980 121)⟩,⟨(R Z541 u67 67),Z1447,Z2463,(R u64 Z3220 64)⟩,⟨Z772,(R u94 Z1644 94),Z2652,Z3469⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2119,Z2801,Z3972⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4145,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1227,Z2345,(R u121 Z3028 121)⟩,⟨(R u74 Z588 74),(R u94 Z1546 94),(R u57 Z2497 57),(R u64 Z3268 64)⟩,⟨Z803,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2691,Z3647⟩,⟨Z1032,(R Z2191 u171 171),Z2850,Z3994⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z4161,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1358,Z2371,(R Z3099 u128 128)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1565,Z2568,(R u64 Z3284 64)⟩,⟨(R u65 Z854 65),(R u101 Z1933 101),Z2748,Z3817⟩,⟨Z1129,Z2224,(R Z2910 u128 128),Z4016⟩⟩,⟨⟨Z499,Z1393,Z2412,(R u121 Z3138 121)⟩,⟨(R u71 Z736 71),Z1592,Z2621,Z3373⟩,⟨(R Z943 u3 3),(R (R Z2060 u100 100) u103 103),Z2780,(R (R Z3948 u36 36) u100 100)⟩,⟨(R u71 Z1172 71),Z2261,(R u121 Z2935 121),(R (R Z4067 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4074,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1183,(R Z2271 u100 100),(R u121 Z2940 121)⟩,⟨Z512,Z1429,Z2424,Z3158⟩,⟨(R u71 Z746 71),Z1600,Z2633,Z3385⟩,⟨Z952,(R u57 Z2076 57),Z2788,Z3955⟩⟩,⟨⟨⟨Z267,Z4134,Z267,Z267⟩,Z1212,(R u101 Z2322 101),(R u57 Z3002 57)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u94 Z1476 94),Z2474,Z3253⟩,⟨Z782,Z1730,Z2662,Z3521⟩,⟨(R u82 Z1000 82),(R (R (R Z2142 u10 10) u58 58) u170 170),Z2807,Z3977⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4150,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1244 26) 57),Z2353,(R u121 Z3039 121)⟩,⟨Z605,Z1553,(R u121 Z2523 121),(R u64 Z3273 64)⟩,⟨Z810,(R u101 Z1891 101),Z2700,Z3666⟩,⟨Z1053,Z2201,Z2859,Z4000⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4166,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1372,Z2378,(R Z3104 u128 128)⟩,⟨(R u94 Z694 94),Z1577,Z2588,Z3321⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u101 Z1940 101),Z2760,Z3854⟩,⟨(R u7 Z1146 7),Z2233,(R u57 Z2922 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z4078,(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,Z1191,(R u37 Z2278 37),(R u121 Z2944 121)⟩,⟨Z523,Z1439,(R Z2434 u103 103),(R u94 Z3193 94)⟩,⟨Z758,(R u64 Z1616 64),Z2644,Z3424⟩,⟨(R Z966 u67 67),(R u121 Z2096 121),Z2793,Z3959⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4138,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1219,Z2333,(R u57 Z3012 57)⟩,⟨(R u74 Z574 74),(R u94 Z1530 94),(R Z2484 u128 128),(R Z3260 u128 128)⟩,⟨Z794,(R (R Z1735 u33 33) u36 36),Z2677,Z3613⟩,⟨(R u82 Z1007 82),Z2154,Z2833,Z3982⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4154,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1254 57),Z2361,(R u64 Z3057 64)⟩,⟨Z615,Z1557,Z2544,(R u64 Z3277 64)⟩,⟨(R u82 (R u65 Z840 65) 82),Z1905,(R u37 Z2719 37),Z3692⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2217,Z2888,Z4009⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1385,Z2388,(R u57 Z3112 57)⟩,⟨(R u7 Z713 7),Z1582,Z2610,Z3328⟩,⟨Z919,(R (R Z2034 u36 36) u39 39),Z2766,Z3888⟩,⟨(R u71 Z1158 71),Z2242,(R u57 Z2927 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z4108 u36 36) u100 100),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z1196,(R u101 Z2304 101),(R u121 Z2975 121)⟩,⟨Z535,(R Z1443 u90 90),(R u64 Z2454 64),(R Z3205 u128 128)⟩,⟨Z769,(R u94 Z1635 94),Z2648,Z3443⟩,⟨Z989,(R u121 Z2109 121),Z2797,Z3964⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1224,Z2340,Z3024⟩,⟨Z581,(R u94 Z1540 94),Z2488,(R u64 Z3265 64)⟩,⟨Z800,Z1765,Z2684,Z3641⟩,⟨Z1021,Z2170,Z2841,Z3991⟩⟩,⟨⟨⟨(R (R Z410 u10 10) u137 137),Z4158,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u121 Z1279 121),Z2368,Z3093⟩,⟨(R Z646 u69 69),Z1562,(R (R (R Z2565 u18 18) u58 58) u178 178),(R u64 Z3281 64)⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),(R u101 Z2736 101),Z3753⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2221,(R Z2906 u128 128),Z4013⟩⟩,⟨⟨Z494,Z1390,(R Z2406 u39 39),(R u121 Z3132 121)⟩,⟨(R u7 Z725 7),Z1586,(R Z2618 u179 179),Z3357⟩,⟨Z926,Z2057,Z2772,Z3943⟩,⟨(R u71 Z1167 71),Z2255,(R u121 Z2932 121),(R (R Z4053 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z4112 u36 36) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1201,(R u101 Z2313 101),(R Z2998 u90 90)⟩,⟨(R Z545 u67 67),(R (R Z1469 u30 30) u157 157),Z2465,(R u64 Z3221 64)⟩,⟨Z774,(R u94 Z1646 94),Z2654,Z3500⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2122,Z2802,Z3973⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4146,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1228,Z2346,(R u121 Z3029 121)⟩,⟨Z590,(R u94 (R Z1547 u90 90) 94),(R u57 Z2499 57),(R u64 Z3269 64)⟩,⟨Z804,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2694 u100 100),Z3651⟩,⟨Z1034,(R Z2193 u171 171),(R Z2855 u103 103),Z3995⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z4162,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1360,Z2372,(R Z3100 u128 128)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1566,(R u82 Z2574 82),(R u64 Z3289 64)⟩,⟨(R u82 Z891 82),(R u101 Z1934 101),Z2753,Z3818⟩,⟨(R u7 Z1135 7),Z2226,(R Z2911 u128 128),Z4034⟩⟩,⟨⟨Z500,Z1425,Z2414,(R u121 Z3142 121)⟩,⟨(R u71 Z739 71),Z1594,Z2623,Z3375⟩,⟨Z945,Z2064,Z2781,Z3951⟩,⟨(R u71 Z1174 71),Z2262,(R u121 Z2936 121),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4075,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1184,(R Z2273 u100 100),(R u121 Z2941 121)⟩,⟨(R Z515 u3 3),Z1430,Z2427,(R u64 Z3161 64)⟩,⟨(R u71 Z748 71),Z1605,Z2641,Z3386⟩,⟨Z958,(R u57 Z2080 57),Z2790,Z3956⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4135,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1213,Z2325,(R u57 Z3003 57)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1499,Z2476,Z3257⟩,⟨Z788,Z1731,Z2665,Z3524⟩,⟨Z1001,(R (R (R Z2143 u10 10) u58 58) u170 170),Z2813,Z3978⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4151,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2356,(R u121 Z3040 121)⟩,⟨Z609,Z1554,(R u121 Z2525 121),(R u64 Z3274 64)⟩,⟨Z811,(R u101 Z1892 101),(R u37 Z2710 37),Z3668⟩,⟨(R Z1070 u69 69),Z2203,(R u64 Z2874 64),Z4002⟩⟩,⟨⟨⟨(R u74 Z467 74),Z4167,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1373,Z2380,Z3105⟩,⟨(R u94 (R u74 Z695 74) 94),Z1579,Z2594,Z3322⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1941 101),Z2762,Z3857⟩,⟨(R u7 Z1148 7),Z2235,(R u57 Z2923 57),Z4043⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4105 u36 36) u100 100),Z141,Z141⟩,Z1193,(R u37 Z2285 37),(R u121 Z2945 121)⟩,⟨Z525,Z1440,Z2435,(R u94 Z3194 94)⟩,⟨Z759,(R u64 Z1626 64),Z2645,Z3425⟩,⟨(R Z969 u67 67),(R u121 Z2100 121),Z2794,Z3960⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4139,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1221,Z2335,(R u57 Z3013 57)⟩,⟨(R u74 Z576 74),(R u94 Z1534 94),(R Z2485 u128 128),(R Z3261 u128 128)⟩,⟨Z796,Z1755,Z2678,Z3632⟩,⟨(R u82 Z1009 82),(R u74 Z2158 74),Z2834,Z3984⟩⟩,⟨⟨⟨Z386,Z4155,Z386,Z386⟩,(R u121 Z1274 121),Z2365,(R (R (R Z3076 u28 28) u58 58) u188 188)⟩,⟨(R Z621 u5 5),Z1558,Z2553,(R u64 Z3278 64)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1910 37),(R Z2722 u181 181),Z3699⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2218,Z2892,Z4010⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1386,Z2394,(R u57 Z3118 57)⟩,⟨(R u7 Z716 7),Z1583,Z2612,Z3351⟩,⟨Z921,Z2051,Z2769,Z3939⟩,⟨(R u71 Z1161 71),Z2250,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4109 u36 36) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z1197,(R u101 Z2307 101),(R u121 Z2977 121)⟩,⟨Z538,(R Z1444 u90 90),(R Z2457 u176 176),Z3211⟩,⟨Z770,Z1638,Z2649,Z3446⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R Z2112 u97 97),Z2798,(R (R Z3968 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4143,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1225,Z2341,(R u121 Z3026 121)⟩,⟨(R u74 Z584 74),(R u94 Z1541 94),(R u57 Z2490 57),(R u64 Z3266 64)⟩,⟨Z801,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2686,Z3642⟩,⟨Z1025,Z2174,Z2843,Z3992⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4159,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u121 Z1280 121),Z2369,Z3094⟩,⟨(R Z647 u69 69),Z1563,(R (R (R Z2566 u18 18) u58 58) u178 178),(R u64 Z3282 64)⟩,⟨(R u65 Z851 65),(R u37 Z1914 37),(R u101 Z2740 101),Z3756⟩,⟨(R u82 Z1121 82),Z2222,(R Z2907 u128 128),Z4014⟩⟩,⟨⟨Z496,Z1391,Z2409,(R u121 Z3136 121)⟩,⟨(R Z728 u143 143),Z1588,(R Z2619 u179 179),Z3359⟩,⟨Z932,(R (R Z2058 u100 100) u103 103),Z2773,Z3944⟩,⟨(R u71 Z1169 71),Z2256,(R u121 Z2933 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z4113 u36 36) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1202,(R u101 Z2316 101),Z2999⟩,⟨Z546,(R (R Z1470 u30 30) u157 157),Z2468,Z3227⟩,⟨Z775,(R Z1657 u128 128),Z2656,Z3501⟩,⟨(R u82 Z997 82),Z2128,Z2804,Z3974⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4147,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1231,Z2347,(R u121 Z3036 121)⟩,⟨Z597,(R u94 (R Z1549 u90 90) 94),(R u57 Z2503 57),(R u64 Z3270 64)⟩,⟨Z805,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2696 u100 100),Z3661⟩,⟨Z1041,(R Z2194 u171 171),(R Z2856 u103 103),Z3996⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4163,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1363 u28 28) u155 155),Z2374,(R Z3101 u128 128)⟩,⟨(R u94 Z681 94),Z1569,Z2579,Z3317⟩,⟨(R u82 Z894 82),(R u101 Z1936 101),Z2754,Z3820⟩,⟨(R u7 Z1137 7),Z2227,(R u57 Z2919 57),Z4035⟩⟩,⟨⟨Z503,Z1426,Z2415,(R u121 Z3143 121)⟩,⟨(R u71 Z740 71),Z1595,Z2626,Z3380⟩,⟨Z947,(R u57 Z2067 57),Z2783,Z3952⟩,⟨(R u71 Z1175 71),Z2265,(R u121 Z2937 121),Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484831 ok2484831)
