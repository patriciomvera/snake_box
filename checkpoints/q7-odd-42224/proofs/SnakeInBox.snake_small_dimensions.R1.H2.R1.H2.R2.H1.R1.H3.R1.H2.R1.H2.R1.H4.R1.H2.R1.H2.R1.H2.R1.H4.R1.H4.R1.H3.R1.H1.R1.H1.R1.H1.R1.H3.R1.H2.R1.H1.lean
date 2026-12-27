import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 7449485359) (lf 68725718556749) (lf 3195163)) (node (lf 14027071633) (lf 855786745484361882) (lf 1062977070778040516) (lf 3424613)) (node (lf 1286173) (lf 179227241136199) (lf 132507057823917) (lf 123156577386536)) (node (lf 55528894275619) (lf 1744981) (lf 2023641) (lf 126458870415456))) (node (node (lf 13221666949) (lf 35737416605737) (lf 9298167940976811344076) (lf 3522869)) (node (lf 29139004497941) (lf 8389042205) (lf 57731273498697) (lf 3457393)) (node (lf 4228128799) (lf 8560262142083443769480) (lf 132507192090855) (lf 138550008840236)) (node (lf 125905424130181) (lf 972894631594852500) (lf 140754468831452) (lf 125905424130181))) (node (node (lf 110512261111941) (lf 132504104607889) (lf 53332690018337) (lf 3424585)) (node (lf 117110136348821) (lf 12953575585) (lf 132506789388489) (lf 3539325)) (node (lf 53330676293663) (lf 15906480325) (lf 9445818464107210014896) (lf 1753174)) (node (lf 1384489) (lf 53332287332425) (lf 17248821441) (lf 1384489))) (node (node (lf 1302673) (lf 12148056213) (lf 15504023779) (lf 3539285)) (node (lf 18143619768341) (lf 125907840344261) (lf 62129722712165) (lf 131951596797976)) (node (lf 8265006124671624741008) (lf 1080987069898653896) (lf 2023651) (lf 123158724870216)) (node (lf 1053937981860438178) (lf 104576584825608357357961242) (lf 3211529) (lf 1053937981860438178)))) (node (node (node (lf 10872832132) (lf 12819243183) (lf 139103053766869) (lf 3375401)) (node (lf 10134659219) (lf 8389140539) (lf 1062977070777794724) (lf 3359079)) (node (lf 86322065875085) (lf 15436792007) (lf 139104127590605) (lf 138549740404776)) (node (lf 55528894308389) (lf 48933972254741) (lf 1024123) (lf 131956697071716))) (node (node (lf 13745036271621) (lf 62126769446953) (lf 9298167940976408625308) (lf 3375425)) (node (lf 46732801155093) (lf 4362592287) (lf 62129454227529) (lf 3359091)) (node (lf 10805829787) (lf 1925325) (lf 131957436235950) (lf 109963242962996)) (node (lf 125906229436549) (lf 103367511432038939215151126) (lf 1720442135784570974) (lf 125906229436549))) (node (node (lf 756688309946753156) (lf 3557187603) (lf 12986944728738332016672) (lf 3195211)) (node (lf 1237015) (lf 1153027620231053472) (lf 16175145161) (lf 3441023)) (node (lf 35736342700049) (lf 15906480269) (lf 9445818463007429755056) (lf 1966192)) (node (lf 10920940892388331929608) (lf 123709622509781) (lf 3227907) (lf 10920940892388331929608))) (node (node (lf 1187857) (lf 1482905) (lf 15504007331) (lf 3359067)) (node (lf 10268893321) (lf 125907571875973) (lf 62129722662989) (lf 98966515908636)) (node (lf 6644129827) (lf 1728595) (lf 1859763) (lf 138551887888456)) (node (lf 90673421184014633310388236) (lf 14967070931) (lf 3211535) (lf 90673421184014633310388236)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 123709890928797) (lf 3522857)) (node (lf 10403111059) (lf 4362510381) (lf 9076870068535266394310) (lf 3539303)) (node (lf 121506840682637) (lf 99135754527527676485877828) (lf 8855504637150434525356) (lf 105564659515436)) (node (lf 99517145063587) (lf 12544182333624451366932) (lf 1007675) (lf 138554572243056))) (node (node (lf 40134925950981) (lf 97318524526761) (lf 6510338135) (lf 3506497)) (node (lf 99516339626131) (lf 106115691405487) (lf 13282128667113555558440) (lf 3187075)) (node (lf 10671579287) (lf 6241787981) (lf 62129856913457) (lf 125356405981236)) (node (lf 56628003282983) (lf 9076770979996205891734) (lf 1720439936224313406) (lf 56628003282983))) (node (node (lf 95118293082253) (lf 12148170899) (lf 9445746397716005191840) (lf 3342667)) (node (lf 1252017190694215698) (lf 55531042054213) (lf 7449976939) (lf 85772107743256)) (node (lf 87045020344130017658339344) (lf 62128917192781) (lf 974899) (lf 117660629778496)) (node (lf 1400875) (lf 14564384969) (lf 3350935) (lf 1400875))) (node (node (lf 5435957257) (lf 105565197238424) (lf 57731139018789) (lf 3408225)) (node (lf 10404224882845128286226) (lf 125908377182341) (lf 68726792429645) (lf 123155772080156)) (node (lf 11476983971) (lf 6107619411) (lf 974951) (lf 131955623329876)) (node (lf 130303739125901) (lf 1810525) (lf 3326223) (lf 130303739125901)))) (node (node (node (lf 13221568645) (lf 1450033) (lf 139103053717709) (lf 3309873)) (node (lf 1220629) (lf 8389140525) (lf 9076870068535266164902) (lf 3285391)) (node (lf 990879889489084556) (lf 128107132035269) (lf 7584210991) (lf 123156845821996)) (node (lf 125906229436579) (lf 121510330785989) (lf 140754468831452) (lf 125906229436579))) (node (node (lf 40134926082057) (lf 97318390276241) (lf 122610177982622) (lf 3211591)) (node (lf 99516339658901) (lf 4362592305) (lf 16175145191) (lf 3416479)) (node (lf 14966579351) (lf 14832771277) (lf 13577312605488510795824) (lf 1523770)) (node (lf 127005338427555) (lf 48934106603545) (lf 141304224686273) (lf 127005338427555))) (node (node (lf 918828891648401540) (lf 3557187621) (lf 6913040483) (lf 3391829)) (node (lf 117657945956498) (lf 55531042021381) (lf 16040943787) (lf 1245208)) (node (lf 123705863938201) (lf 12396716465226405969936) (lf 811091) (lf 131954281152576)) (node (lf 102815948431523) (lf 119311307448473) (lf 3490053) (lf 102815948431523))) (node (node (lf 10805715081) (lf 104466155454634) (lf 13134550210374361710628) (lf 3514795)) (node (lf 120409073885339) (lf 1630279) (lf 139104127639781) (lf 1376296)) (node (lf 8338730055520019054755) (lf 14698602707) (lf 16577781975) (lf 126458199326806)) (node (lf 1062946280693907596) (lf 53332555767885) (lf 3408153) (lf 1062946280693907596))))) (node (node (node (node (lf 1204357) (lf 7449468967) (lf 105181121517887267174711324) (lf 3326235)) (node (lf 14027202705) (lf 4362559541) (lf 1062977070778040484) (lf 3457381)) (node (lf 88521223397525) (lf 127008023060679) (lf 139104396091597) (lf 125355600674856)) (node (lf 29140078370853) (lf 48933972369429) (lf 2105577) (lf 131956428636256))) (node (node (lf 13221798021) (lf 62125695672361) (lf 8265136760400524181660) (lf 3359035)) (node (lf 46731190542357) (lf 1564735) (lf 57731273498665) (lf 3482023)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 131407411994799) (lf 1474612)) (node (lf 99517413499013) (lf 990909030104334484) (lf 8255299647) (lf 99517413499013))) (node (node (lf 110511187435657) (lf 8855301943827497287824) (lf 53332287299617) (lf 3457353)) (node (lf 117110136283269) (lf 17248559295) (lf 15638241481) (lf 3359103)) (node (lf 35736342732825) (lf 13758931085) (lf 8892402629997261095088) (lf 1835104)) (node (lf 26940786647049) (lf 53332287332377) (lf 1157563658807279808) (lf 26940786647049))) (node (node (lf 1433745) (lf 99517749035156) (lf 15772459235) (lf 3359063)) (node (lf 10330573015638421454868) (lf 112713432342661) (lf 68727060930667) (lf 138548666662936)) (node (lf 1335331) (lf 1008921229187940496) (lf 2023635) (lf 125357748158536)) (node (lf 1053944579064422562) (lf 14967087323) (lf 3227913) (lf 1053944579064422562)))) (node (node (node (lf 1089541) (lf 11745452199) (lf 121510733455517) (lf 3408169)) (node (lf 10403094675) (lf 3959857197) (lf 1892455) (lf 3424615)) (node (lf 121506572230805) (lf 1646665) (lf 139104127590573) (lf 98967589650476)) (node (lf 55528894341157) (lf 51132995510293) (lf 8389615707) (lf 138553766936676))) (node (node (lf 22541129293829) (lf 62125695639569) (lf 1826911) (lf 3408193)) (node (lf 46732801187861) (lf 4228341807) (lf 62129454227497) (lf 3391859)) (node (lf 10805829783) (lf 1925339) (lf 131407344877742) (lf 116560312827956)) (node (lf 8412526037914533249156) (lf 9076798002144061571270) (lf 1720442135784570942) (lf 8412526037914533249156))) (node (node (lf 900803498022609028) (lf 3959840803) (lf 12986944727638820388896) (lf 3244363)) (node (lf 17044108140563) (lf 1613893) (lf 16175145129) (lf 3473791)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 1007735) (lf 2064508)) (node (lf 10920940892388331913224) (lf 119311441764553) (lf 3252619) (lf 10920940892388331913224))) (node (node (lf 2214731789) (lf 1581225) (lf 15772442787) (lf 3277149)) (node (lf 10268876937) (lf 125908377247941) (lf 62129722662957) (lf 1277980)) (node (lf 11208532131) (lf 5839167571) (lf 1728691) (lf 123159530176596)) (node (lf 97318390292645) (lf 14967070875) (lf 3244303) (lf 97318390292645)))) (node (node (node (lf 78582687194285503361908741) (lf 16040452263) (lf 139103322218701) (lf 3195179)) (node (lf 12013723795) (lf 4362510365) (lf 9076870068535266394278) (lf 3228009)) (node (lf 121506572181645) (lf 99135754527527676485877768) (lf 1957999) (lf 109962706092076)) (node (lf 125905424130211) (lf 12544200349672429617172) (lf 2072701) (lf 125905424130211))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 6510338079) (lf 3522881)) (node (lf 117108525670547) (lf 106115691405471) (lf 15638257893) (lf 3219847)) (node (lf 12819095707) (lf 7315529805) (lf 62129856716849) (lf 126455917625396)) (node (lf 1324114368627269666) (lf 9076798002144061472918) (lf 17249050865) (lf 1324114368627269666))) (node (node (lf 95118293049477) (lf 12550824099) (lf 9445746397715736690848) (lf 3178833)) (node (lf 1252047977422446610) (lf 46734143692805) (lf 109412288176133265261609002) (lf 92369177608216)) (node (lf 106113677910173) (lf 62128917192777) (lf 1007715) (lf 123158187999296)) (node (lf 25841543503907) (lf 14564384921) (lf 3416479) (lf 25841543503907))) (node (node (lf 5436219409) (lf 1531963) (lf 59930162274341) (lf 3440993)) (node (lf 10404368998033204142098) (lf 954875284611965060) (lf 110016382146554406048989228) (lf 131951865233436)) (node (lf 12013854883) (lf 14430150867) (lf 974935) (lf 138552693194836)) (node (lf 130303739076749) (lf 53332555817045) (lf 3211543) (lf 130303739076749)))) (node (node (node (lf 10000375941) (lf 35737416622121) (lf 121510330736797) (lf 3391797)) (node (lf 29138736029715) (lf 8389140509) (lf 9076870067985174806694) (lf 3375473)) (node (lf 990878240020267148) (lf 8560262142083443769540) (lf 7449960551) (lf 125355869110316)) (node (lf 95119098552453) (lf 117112149942421) (lf 17181941996) (lf 95119098552453))) (node (node (lf 9740205143287027277828) (lf 106114751766673) (lf 1843297) (lf 3227975)) (node (lf 117108525703317) (lf 4362592289) (lf 15638257865) (lf 3441021)) (node (lf 14966841503) (lf 15906513101) (lf 13577312605488242360368) (lf 1572928)) (node (lf 95668787273890) (lf 53332287348809) (lf 141304224555201) (lf 95668787273890))) (node (node (lf 253969) (lf 3557072917) (lf 7181475939) (lf 3424597)) (node (lf 117658348617879) (lf 11953868503918762827780) (lf 15772442795) (lf 102264782405656)) (node (lf 106113677893777) (lf 132506252353737) (lf 811059) (lf 138551351017536)) (node (lf 129205167038635) (lf 14564368537) (lf 3514795) (lf 129205167038635))) (node (node (lf 11879456905) (lf 104466155454618) (lf 13134568224772871192612) (lf 3539297)) (node (lf 120409073868947) (lf 56630687899719) (lf 130307900350637) (lf 105564391079976)) (node (lf 1351717) (lf 14430134419) (lf 17249001705) (lf 131955757547606)) (node (lf 1062944631225090188) (lf 68725987057749) (lf 3424537) (lf 1062944631225090188))))) (node (node (node (node (lf 1335429) (lf 91277957943850287122169894) (lf 139103322218715) (lf 3211553)) (node (lf 7674638256168252833928) (lf 4362559533) (lf 1044961022799544484) (lf 3506533)) (node (lf 88521223397517) (lf 14362935495) (lf 139104396091565) (lf 126455112319016)) (node (lf 55528357437477) (lf 51132995624981) (lf 2105561) (lf 138553498501216))) (node (node (lf 7231862348606289805445) (lf 62126769446957) (lf 9298167940976811344028) (lf 3277119)) (node (lf 29138736029701) (lf 4362592315) (lf 62129454243913) (lf 3506545)) (node (lf 6375596055) (lf 181426532859980) (lf 131957436268774) (lf 102266661453876)) (node (lf 125906229502117) (lf 990910679573102740) (lf 7986733119) (lf 125906229502117))) (node (node (lf 110512261177481) (lf 1466419) (lf 12986944728738600517712) (lf 3490121)) (node (lf 7822122132367603810436) (lf 141300197744801) (lf 15638241449) (lf 3383707)) (node (lf 53328528777241) (lf 15906611405) (lf 9445818464107209818288) (lf 1867876)) (node (lf 57727112224777) (lf 48933972287513) (lf 3162371) (lf 57727112224777))) (node (node (lf 1433759) (lf 1581237) (lf 15369789603) (lf 3424599)) (node (lf 10330573015638421454856) (lf 125908377215173) (lf 68726792478821) (lf 92369446043676)) (node (lf 2617548835) (lf 1080978823225868432) (lf 2023603) (lf 126457259802696)) (node (lf 1417261) (lf 14832853203) (lf 3326221) (lf 1417261)))) (node (node (node (lf 2483101701) (lf 12819226795) (lf 139103053766813) (lf 3424553)) (node (lf 12013707411) (lf 3959857181) (lf 108203214782563847118798918) (lf 3457383)) (node (lf 121506572230797) (lf 40136939708425) (lf 130307497500845) (lf 1409068)) (node (lf 55528894275589) (lf 12544200349672429731908) (lf 1007723) (lf 131956831289446))) (node (node (lf 22541666164741) (lf 62126769446929) (lf 53332690034775) (lf 3440961)) (node (lf 46732801122309) (lf 4228341791) (lf 57731139051561) (lf 3252619)) (node (lf 12819112095) (lf 15705260236) (lf 1974385) (lf 117659824472116)) (node (lf 1368103) (lf 8191327264458147414166) (lf 1720442135784439870) (lf 1368103))) (node (node (lf 900812294652502148) (lf 12550840499) (lf 9445746397716005191888) (lf 3260747)) (node (lf 47830433718291) (lf 46734412161093) (lf 15638012073) (lf 3506559)) (node (lf 53330676293657) (lf 1712209) (lf 974947) (lf 109964048269376)) (node (lf 11879653543) (lf 14564384981) (lf 3285391) (lf 11879653543))) (node (node (lf 2214731785) (lf 1581209) (lf 1053968771944571042) (lf 3318163)) (node (lf 7969714099905612644488) (lf 117111747289221) (lf 68727060930637) (lf 102265050841116)) (node (lf 11476967587) (lf 6107603027) (lf 135255098540210) (lf 125358553464916)) (node (lf 97318390292621) (lf 14698569883) (lf 3260687) (lf 97318390292621)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 123709890863261) (lf 3391789)) (node (lf 14161240211) (lf 8389140533) (lf 8781695141208057757862) (lf 3391851)) (node (lf 720662262378037388) (lf 99135754527527676485861384) (lf 7584211051) (lf 116559775957036)) (node (lf 99517413499043) (lf 121510599237843) (lf 1711436586065690716) (lf 99517413499043))) (node (node (lf 40133852274697) (lf 132503030849709) (lf 123160269373598) (lf 3547567)) (node (lf 117110136283283) (lf 105565935485086) (lf 128108608659657) (lf 3375485)) (node (lf 14966579355) (lf 7315497029) (lf 13577312605488510992464) (lf 131953475846196)) (node (lf 96218610196643) (lf 1777753) (lf 17249050849) (lf 96218610196643))) (node (node (lf 112711552835717) (lf 12550824083) (lf 9445746396616225063072) (lf 3211601)) (node (lf 118207768879251) (lf 55530236715013) (lf 16040960235) (lf 94568200896536)) (node (lf 88521223381137) (lf 53331750363153) (lf 1007699) (lf 125357211287616)) (node (lf 10994520702001000833058) (lf 15101272277) (lf 3449251) (lf 10994520702001000833058))) (node (node (lf 10805715085) (lf 94905178124557991190806554) (lf 13134568226422340206660) (lf 3473761)) (node (lf 102815008792731) (lf 1026932878649892996) (lf 139104396091627) (lf 94569274638376)) (node (lf 15235080355) (lf 14698586323) (lf 2023655) (lf 123159664394326)) (node (lf 792728653582860428) (lf 68725987057755) (lf 3227927) (lf 792728653582860428)))) (node (node (node (lf 13221601413) (lf 62125695688745) (lf 139103053717661) (lf 3473717)) (node (lf 46730922074131) (lf 3557138461) (lf 1908841) (lf 3408241)) (node (lf 990879889489035404) (lf 7969930299079227113608) (lf 7449960495) (lf 126455380754476)) (node (lf 125905692598437) (lf 990910679573217476) (lf 17181941980) (lf 125905692598437))) (node (node (lf 9740205152083120300036) (lf 132504104607917) (lf 53332690051153) (lf 3342663)) (node (lf 99516339626117) (lf 1441187619047604256) (lf 15638257833) (lf 3473789)) (node (lf 8191210140627843104918) (lf 14027432077) (lf 13577312604388730732592) (lf 1638472)) (node (lf 126455112851618) (lf 53332287348761) (lf 17248952545) (lf 126455112851618))) (node (node (lf 385041) (lf 1387137825643986964) (lf 6778806307) (lf 3473749)) (node (lf 117658348609682) (lf 11953940561512800755716) (lf 1071986469458690218) (lf 105563317338136)) (node (lf 123705863938193) (lf 123709085524113) (lf 679987) (lf 116561655005256)) (node (lf 129205167055019) (lf 15101272265) (lf 3547567) (lf 129205167055019))) (node (node (lf 14026940553) (lf 104466155389082) (lf 13134568226422339960868) (lf 3375461)) (node (lf 981871590655615122) (lf 179226167279687) (lf 139104127639725) (lf 109962437656616)) (node (lf 29139809902627) (lf 14698569875) (lf 17249001689) (lf 138552827412566)) (node (lf 1062946280693858444) (lf 53332555767837) (lf 3473689) (lf 1062946280693858444))))) (node (node (node (node (lf 1335443) (lf 11879702695) (lf 123709890977949) (lf 3211559)) (node (lf 1543675923) (lf 4362559517) (lf 1062975421309026468) (lf 3539301)) (node (lf 121506840682651) (lf 15436677319) (lf 132507057627309) (lf 131952670539816)) (node (lf 29139809902597) (lf 46734814781461) (lf 140753999036632) (lf 126459138850916))) (node (node (lf 1122313) (lf 35737416572945) (lf 9298167940976811278492) (lf 3350935)) (node (lf 46730922074117) (lf 4362592303) (lf 62129454243881) (lf 3539313)) (node (lf 6375858207) (lf 1794253) (lf 131957436268718) (lf 105565196386356)) (node (lf 125905692565637) (lf 103367511432038939215151174) (lf 7449862207) (lf 125905692565637))) (node (node (lf 110512261243017) (lf 3557187619) (lf 12986944728738600517664) (lf 3539273)) (node (lf 7822230218758660702340) (lf 17248559281) (lf 128108474212521) (lf 3408255)) (node (lf 53330676293661) (lf 14832738445) (lf 9445818464106941382832) (lf 1884262)) (node (lf 10920940892388331929636) (lf 53332287234073) (lf 3195139) (lf 10920940892388331929636))) (node (node (lf 11678236816) (lf 1482921) (lf 15772475619) (lf 3490135)) (node (lf 10330573015638421438472) (lf 117111478853765) (lf 68727060930661) (lf 94568469331996)) (node (lf 2885984291) (lf 1080987069898653840) (lf 1859795) (lf 131954818023496)) (node (lf 3288703013) (lf 14832853147) (lf 3162383) (lf 3288703013)))) (node (node (node (lf 4630585349) (lf 16040452267) (lf 139103322218709) (lf 3457321)) (node (lf 14161191059) (lf 8389091381) (lf 108203214782563847118798886) (lf 3506535)) (node (lf 121506840682645) (lf 44535120437257) (lf 139104127393965) (lf 102266124582956)) (node (lf 95119098552483) (lf 12544200349672429731860) (lf 1007707) (lf 138553901154406))) (node (node (lf 40133852209157) (lf 91882494582086001678942224) (lf 6510338139) (lf 3473729)) (node (lf 86321931657363) (lf 11732417495893935505438) (lf 62129453998121) (lf 3449251)) (node (lf 14966595743) (lf 5436448837) (lf 62129856946225) (lf 123157382692916)) (node (lf 56627600613411) (lf 9076798002144061571222) (lf 1720442135247568958) (lf 56627600613411))) (node (node (lf 9887797112474236461060) (lf 12148170915) (lf 8302034753247350751392) (lf 3293515)) (node (lf 47830836387863) (lf 55530505183301) (lf 8855486620552901755048) (lf 3539327)) (node (lf 53330676293649) (lf 53331750395977) (lf 974931) (lf 116561118134336)) (node (lf 8560081976655523119240) (lf 15101272279) (lf 3326211) (lf 8560081976655523119240))) (node (node (lf 3288473609) (lf 1384601) (lf 55531981545509) (lf 3375457)) (node (lf 1269787) (lf 125907840311429) (lf 68727060930605) (lf 117658213859356)) (node (lf 15235063971) (lf 5704933395) (lf 2023543) (lf 126458065109076)) (node (lf 130303739125925) (lf 999920078253867162) (lf 3293455) (lf 130303739125925)))) (node (node (node (lf 11074084997) (lf 8781505959783715651750) (lf 139103322218653) (lf 3457327)) (node (lf 7748434236364146507923) (lf 4362444829) (lf 9076843046387410583718) (lf 3309933)) (node (lf 990879889489084564) (lf 128107132035271) (lf 7584211047) (lf 117659287601196)) (node (lf 125905692565667) (lf 119311307530437) (lf 141304224653533) (lf 125905692565667))) (node (node (lf 40134926016521) (lf 132504104607919) (lf 123160269340830) (lf 3178821)) (node (lf 86321931657349) (lf 1581121) (lf 128108608659625) (lf 3391869)) (node (lf 12819095703) (lf 14027432133) (lf 13577312605488510992432) (lf 138550545711156)) (node (lf 127004935774371) (lf 53332287348821) (lf 17249050817) (lf 127004935774371))) (node (node (lf 112711552966797) (lf 1482805) (lf 1859683) (lf 3342673)) (node (lf 86871620378770) (lf 55531042086981) (lf 15906726059) (lf 98966247473176)) (node (lf 106113677893785) (lf 62128917192721) (lf 1007667) (lf 126456722931776)) (node (lf 102816082665643) (lf 14564368585) (lf 3482023) (lf 102816082665643))) (node (node (lf 14026940557) (lf 105015911211163) (lf 13134568226422340206628) (lf 3490145)) (node (lf 102814874558611) (lf 1026937276964839556) (lf 132507057873069) (lf 98967321215016)) (node (lf 15235113123) (lf 14295916691) (lf 2023639) (lf 125358687682646)) (node (lf 1062946280693907620) (lf 53332555816989) (lf 3375385) (lf 1062946280693907620)))) (node (node (node (lf 11074183301) (lf 62126769446959) (lf 139103053652125) (lf 3506485)) (node (lf 46732801122323) (lf 8389042221) (lf 62129454243941) (lf 3441009)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 7449927727) (lf 131952938975276)) (node (lf 99517145063557) (lf 990910679573217428) (lf 16980476124) (lf 99517145063557))) (node (node (lf 110511187370117) (lf 132503030833297) (lf 53332690018385) (lf 3408201)) (node (lf 117108525670533) (lf 12953575601) (lf 16175145189) (lf 3506557)) (node (lf 1318945) (lf 14832738501) (lf 141303419363565) (lf 1736788)) (node (lf 126455515512999) (lf 48934106505241) (lf 17248952513) (lf 126455515512999))) (node (node (lf 148437157003280) (lf 12148170917) (lf 6913024035) (lf 3490133)) (node (lf 1253401) (lf 117111747322053) (lf 1941613) (lf 116558433779736)) (node (lf 123708011454621) (lf 132505178546321) (lf 13651140118577370775602) (lf 117661166649416)) (node (lf 129205167022243) (lf 14564270233) (lf 3178761) (lf 129205167022243))) (node (node (lf 11879587985) (lf 102816283967642) (lf 130307766132901) (lf 3391845)) (node (lf 981886983952621714) (lf 179227241021511) (lf 139104396091621) (lf 117659019165736)) (node (lf 55528088969251) (lf 981902380739747986) (lf 2105591) (lf 125359358771296)) (node (lf 1433647) (lf 68725987057741) (lf 3522841) (lf 1433647))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21861e88586908f00e411484af108d210e2f385fc90570d443ef438b829a0f0c01c84af06a620cc18a838b08951fa601c882a8e1f00e41e3882a8ddb14f4306869e860317c418046b38d661b9c14286ec8d8b12cc23086b9890a120c1a082f28d670a1c14b870e826315d42d980dd8972161a048c13101220372358c05103e91abe27187de8d5b0954438832c8d57095407b827a86bb0d7404246a3875a0ebc2bc83068d43095434ac25300111a4e12382490b91199e333827a846708cc11d866c8d1b159413d467984aa1fa2336c2b300ce03d413e449987ce1264334c25304fd0e8e2b583a289330024333825504fd125624a85610931199e07d80088c9f13dc196464983b60cb2313c3c7108514fe10a853e8003189c00046038c4e180a2f2c6270bc90c96336832480bf19b402f46458d5a1a4a2fac6ad0be918ee356863a8c6b1acc32445c78d66171a2ecc6b10bb1184631a86108c831abc320455f8d72157a269c6b909a5004e33c80128c8719e433346178cf21912102c6a3040917be35186a08bd71a8c34645e78d46190a1f0c6c507c1157e355855e89a71a5426943e18cd20f82192c64f0649081630b820480bf17bc02f45d98bce017a2e7c5eb00bd004e2ec80128003173c000453f89aa14fc2934843895e210a425c3c11095206e1e8881a905b13f44164827841e2182410c10b104d1fce28b8459091d1aa62bc8303092117b62f6805e8c4b000441085f2824f16ac29b821d0b5214dc093822b055f189415745c78b8e0002311c6c50c4501fe03f87f2847f1b143544235847e08d4033487583b209e2439c27703e90d1e1a2834703f121c60ed827890df1404244417382e615b21d9c38707190eb61d6856307651a662bc830307651896312805e8bdb1a642f6486d86720d9a1afc23d02b60d7a3d6c3e704f50d7e1af87ac870f15641c3847890d703541d7486986d60e3a433c5470a920d1426a832c90cb0f941f183aa88530cfc19c831a884b10a4193842490c71184231852a90c313640f04665831e07640fa442d83b205e21b8c371085a0e9a2f1c6bb0b29055602881550239171635885c500010f7e35685e2808f0f7c26680470645175622385d50cc91946328832490bf0934131485d831212ac0e5485b89be167a42cc41d073d1fd63fa847490af0fec1c748558aaa0e3a420c2d11081214e12e855d071d21461e883ae909f08ec11980669063051422547f78b2a1a0e3fb86828bff0f1c41845fb8d5e17ea2eec5dd0bfd17a62f4805e826b116424640ff826a03fa307c4bb0b0d175e2eb860e8c1b1abc306484d834a098a425c0a3106121263e9844a8f4b072c15e87a50c19211e1a9814d062a0af4422c7a50c81192e32583249087053411480390396039c30786a30bf9210622c8474907f0b44254847c907b0f0c0a680e2907711e42ac839090730f04168839290630514418483787ba20d6261858690670f14418c03901cd20be2db85a0896f12dc241464d81520e422e6c3250b9a1932416c1db03f520ae2578353062520a62308579060612d424b481b8aea12ec40d46638d8a198a413c08b07ce03f2312c5ed0d3218920d0c1a105e21212120c52108ce124211bc241046e019a412c517086216ba411c45908ed208635985c6903f08b41ab853c903b13542938215041e09e240dc3030ff6159c24b4819826a0fac21a45b186d60ea22d7c5b10a9616ba40bc5510aae16b232dc6af0cb5205617284809027145c29a46498c920c92408c78505321c62145c73905161c32407c1d904fd203620e8373073d0ace15882b2901710c42d641298252200613d827f025a2002118c23100cd0f661ec80bb01d920262648586900f0a44141870e900b1f1c35a47e187f6112a344c7e10d111ece3d9839090070a54371472185220a543904801841a019a3ffc517091d00ae2308480805300ac01486f88ffb069428584828b330d0419f8598805300a413786d88ff70c0c2bc83b08ff315d42bb83088fef1a8c35e41b5831e08c40da81ce8f4309743d0847885670acc03347f58d061a8c32e47f3841204b403347f18a7a11f43f7c69d0cff1ae433f47ed8a0a166a3e8c321063e0cdc17b45d58baa19ca300c6b30c01185635c86148cb31f4432c47eb8a16166a309c6b30c25174e33f85d30d3a14f23f4c377012d1a0635786808fcf15d425985868fcb16a43f1c7c70cdd1f86362869a8fbf017c19285e90d6619223eec567072e12123edc411073d1f661a085a08faf10742ce47d5881e0e7a3e9c6310cef19e433b46b78d6e1f4635c86708f9f0dcc1d847cd8f561a723dbc7c70d351b0e3db86c28d171abc34547cb898a120a3e4c67d0f8f1b1436147c58262024406b47c38a2e14da3e0c41d0b3d1efe36486af0cc91ef61ba856c8f77137c2cd47b9829a0af23dbc6c50c5118862ee86208f6b0dcc1d547b38bb6187a354c6a90abd1ec602f803d0bce1ac42ef463d8182098a2f8c63d0ba3017c2e885f08f5f014403347ad80a2021232fc501034a120a2edc5db0cbd1eae35c86b68f530df42b647a78d8a1a223d2c6af0c59172e000805f0b8e1acc2f445c98002172c2e447a388ee1e8630e879f8d461a0a319c5dd0c651e7635c86588f37000419285c90d5a192a3ccc0f904fd186e35c861a8f2f09dc0fc479582be0b223c9c2e50739) (q (ReplayFast.packedGroup 6 0x1c524b4c757044a1c724b3c9670b7e16dc3c849678eb216cc3ad49658b7a17043ac4963873e02d40044961841a07824afc4e70fe524ee21985ac8fe7116424f847681a3034422347d58ae21fca3c1c7530b7e1e0a3dfc14d12bd00be052802f01cd0f261e487d48d170f14256893a8ab3093413d43bb85f615cc1dd84310d16154c2ac87be91f70dcc1e4840f11f5257e01c83c701cd23761b4855511ba0fba4aec20d042205e24adc8550b2925660c48249013609721fbc3f7085e111a4abc353088913ce22d84f285b7171431b82da92ab062423e4503883e140c2cf495382b6054c033495180e201b4224494f86a61ec24a6c373079a0e7a443c49f117915262e083d50b0d0cde2e0887885e708f42808481090615240d3833705e5219e0bd8484906f16fc4434453829a0f0c1fd844686b70f742de835b06360c8400c804900f201ec41b845307c6219a4a5c14d101603942ee86ce929308440dd49478b5a1f8c22347cf86e60f342bb89030f9e24c409c839f128b0f8c21a417f89ca05fc3cd49438b7a21e245ec88b0a2e22f24a0c7c7111524fe2c485950f9a204a404c3d71011208e2738189104524f62a9859492770b442f84939895606240e34937854e0aa43ef49358a3214543ef485786d602a442b469786a61294409468f8d2e0c52068c68f0ce1021e04380d08d6f165435b8444826b127c2b8851702691fce24f87f292670d4c224493187620eac09c87b78112035a0e5c1cb0ce514ce2d787b7122d123644585530919096e299882b0b1a16aa0e5c60d0bf6039c12d81ca8cb31964223492f88c20ca427c8919913e246424045318cde19ec3e386330b5e14c415e492d85961202493c50b124d24ae15e89050a711ad61538519043e1ad42d749218b1a2482494c36b074d249e0ce889e924b0a9c10f82bc8c7708a42b8851708b20a9c15488b1091e18ec3d382fd0d361a24462882a919f0d5c0a7822d119e1122491c373073924862c787de923f10c44408301059e0c4248ec409073d16a62c785a890570d5c415447b8ab211ea48dc4c910c122b60c488ac912b0fcc1fc88949233008c17946898d1214ea3e9c7d305791b0e15e86c31049245e1a984af0a7523c627585368d9310242ce460f8aea0f5c307468f8f3a0e3a344c68909191a2e246868f0d16190c36483a70aaa23c2430c57710c117c605485f08bfb0f1c0a6822900720d4c25780e70bfa17ec2f7862d0ce614ec15e85a7089124562da887892270514071491189fe166a487c33f0911243620785b50b39242e452853c908f0f1c42345e78bce19d2484c197034e0022483c56b073d24162f7862e920715dc1e687b48f6702943d980e70bf2186c3ce825d00221932480c18d04b91ece006800f0f6521d6129887491ff16f42c384b909920c1a2f8c1890be2156c2ac87b38f66097247ec63b0c9522e60bf88de8be3062445c448f891e12340d885f105f923ee1ce839f0b97008417a40cd819e03342e548f985ca12142b383a091ef162428b85710b5223d63db853491e708f416448f18ae610c42d442cd87820e4c46382cd0fbd23be2ba84970922084e10981ba90f315dc43c486f834a21ba476c4650cbd20de2de835b07ba11523f2c5c1106d1ad63db853a87731f9422240e187720fec2ca86b50d761afc331865b0cee0382475c6eb11d302f400448e78162098a1b7c3c307f60dbc2ca46978bce1972070c3fb06d615cc21888570752038422343918786215a1b7c6bb0cb60e4a092c36f0721047e08f8125088d13ce325845d0b910c9627983250d2d09d628e85aa82d308fc0b4827488031004472c4ed0b29236622e88d891c7119400441c9839605940e448e183660722468c8c911a213a431a48df89d21384239865100020dbc04e839091bb10ac2d648db8a1e0cb246cc17f08ed223629e888d06ae17a246bc3f3088d2356198832f0725234e10e853b0a7a080c23981c6912f15e425a889687c310c4069436d86da0fcc21783e08c4b0dac1b7862501a50ab62c884330559223629e853706a22232155c591055614642d548d1919211f416b8634913b0a9444e48cf914a14ea466c08b018d232e22485330b5d2326270845b08ed231e1b683f3071d231628a84e10a6d0ab615685ac91870b8425a8480918311dc0e38457035a124a45fc06500c2090a45ec7b70a6d22ee27c859e917311e434386850c42176c12e855d0c9922de30f85db0c9922d631487c70b5d22ce21980d291630a9c15485ce915f142c2cf48ad88b2128c23b484b81460ff442585f90f3a20e2455c72d0b220a9440548a9830a11da0a1c14d02861bc2453c2850e150e2e114814d07160af2438c57710e11fbe3f78536914b19dc35248a38786028c1fe838e91431644405489f88c212cc241489d8b22222a1c5c6310cee18b432085fb0715226e40587409133124424b82130a4d225e1818461105212441098527037613540b58482912b027c056879a8f7f16a43df83a68fe3088c27583530fe1224e168847891230fcc1fc8650911f19fc34e87c2911b145431a480b8ae6202a445c5710a2e16aa444c3d1106920ee25682d11075221e28084bf0a81221625d8492910714142d04881885e10cc3ef40338066052c073487f807212bc0e5487d86de0e3a43dc6110c8d21e61e7858690ef095c13848718976) (ReplayFast.packedGroup 6 0x11fe0ec804b00fe1ac408a8133106506d60a688030dad012e358858104a6076400284c9009606d40fc81f5047a11fc0b5816f099e256e2b6881d09360dcc18246b183b20014264825300ae014419682b308d619a409982b512ba08540f984dc836b076400284c904a6063c33286b100ae0cb4235866912ba2692025c1d9000a256c0c786b1009606d433489a58266019a086c10d0ef9267e14a872e933b0a54399499b8c9e1b0e11486c292b700140268253101e0764264827105820acc02881f9047a256c0424991800a132420e898d0b3d256e19d83608b03158c2c08108901f065431e47af8a1a0cb2084c1d9000a132412983430a8e0cb443a846b0cd20a8c099856d0aee10e43d78833021220dc0fc817b032a13f427b8665021207e426f880f059615dc2ba878d12b610443ed810308a217043a585890e8a11f433e87c71322265e14a873a93231cd4445873292b71e340fc84df0e9616243a2847d0cfa1f1c44dc89b0e8521463c6885091e71bdc37d8883852a1c22086c72d052a1d42084c10d02120e7a419c20910651e36441878d0f0e129c3c4478d894612ac3c648838e061c1c24f870490a31c0437f87030e0e1c1423e87c9104920de0ec825312ba07d4419c2330569203e1ce810b07411ebe172880e8687076400284c904a621d41a1819708ca257440782eb065a13ec33481fb02661eba407c465032e0e74243841b09f60cb21a1c87503b200144bb8343073a042c334434383b2001417a8341067e0d0c0fc807f041208cc08c87f182660ad23b1c7f1095612bc3b147f18f1212b43b34797852a1b5a327c2950e69189e31382950dae1cd439485fd0ded189e38486e30ed2189c3c845b98f0a1cbc14a87528a8f0b7c20d839c837305ac0b881b90d6219b22a2c2e7017e0e82295c59b068a1672281c117023601d402c44198812106419644c981f21a84407449987ae1e4a1b1c0a9071d0d7e04e887c845708ac10e8880851722ec2cf8509065906ce30381b281c30b443f8408f811e0b0407082650e460a2c070835e846f0a3c3a540e1811e254c0a9823706c603821b7c29f0e950d8e0eb827d01f2041411ec64f03f1023e0708363133e038411e808f0566014408c879701f2193a1b1c5bf11e50d7e04788831339055e36c873d0d161cfa070c70d132e1d2c05ec29f1331023e4cc80e10226055c07080bd0b7e023c11e88f303c60acc02881150f2e0f9c1a2832c82af02f42df815701c1077613686d883571a2c3a24157851e0a7c39c870d047a23cc27b81db13220aca05ec5bf01c2254c083815b017a078c15981dd04f902f6070895302a608dc0af874302ae1b64083813f07e225e439f83c3015202f426f81110bf219c4225834d0356151c10a820f04fa078e1478738835702a426484cb0e7a20cc37c41118f3a1eac4ad40bd82be254c0a98237020e04440ad80bd035615142a084c906c506ae10a820f03f209f414540bd92a6054c11b80e10672151410783470225023e1328723011e02f43a58113853e1c32087c79d10a503863a580bd8b72140a047c08f0e7202f4282899b0e9502f604780bd047a043c08981f903fa05b400480b10b7e23cc106826b03c606ac26c8836811f02f411e811301c207e40fe81d9001202c4047825503ae076c0ec826b035620dc29588630aea15b2070c09909be14141a2850109ee1d2c3a2832d0b1212641f1840b07ca101c0ec873f0e86002405780890db20dbc07082d10e821cf42bb8850817b08f40878113000a02f405b80bf003e005439186d90e7e07f40fa850109ee1d142df88f3041a09ac0f186f905661a2c1af873c934703e413d49a189ae09e24cfc997133b1d2c39c899b851e26661328722932f16e44cac59d0a07166c281840d09ea0cb2435c37b10d5264e14d86ea932301440fc498f830e05f42e4442d84a611a40c7842c8f6b25e41cf400386e61ed4498813912ee000c06b491980f2073a327c5070c9d14860ed84f70a4213721f7c0f907dd23fe2b3848091cf15d448c47f1830a1fc246ec7f911fd0f261b983c88c77129c31d48d38956234a3f8c4af0fe1215e2a788dc874f15cc1d34823894e208a420c3c310ad0d6e264835a894312844204837847a20da128c25111cd0db62c7836c91871184461412980c204a23c1c9650f05263627e88da911315dc44448838b72220a1aec05106b91fb62d987ec9317076c13f496185ca0e8248fc4fd0b3523d6394897f0e591dde3b1897f0eed199e31682bc85030eac1d685670ad60dec06b87c50d52226409b828087d304ec1f4843481f703ec12a800700060cac333896104fd190647a85ae8a6b13e42cd414b89520d4c1e3858909ce165435b86bb0d7a1afc21986410bde19dc29a844b0a2a14640a5891e9233118424888990652135448c49898596137c1b7468f8d1e0e324c3c431126526162b583aa9307062c27587f289df139c3a284df09de227c4c0c19d0e1925fe2528517077525f61aa814f089525ee07b811a85ab0b3c16a879a874f10c44058555074d25e620d840b065925de1d0839f067e0bd2140c4d905011f3627383fb0a6e1f342ca49758ae20a9c28f85aa8a73137c29c414786760d9a068c14707fa0342443c58909ce221a4b9c2a3128d25c61f8859c85ef0d0417b496f8a2612524b6c751044a1c5a4b5c74f044a))) (q (q (ReplayFast.packedGroup 6 0x3b40ec800509920cb433480f5010613dc0ab81bf040e200c0dc807a840f001426481d901da200c3c684ab009a1d520dcc17b03ea08cc3aa81890e4d01ee0df815709be00142648875054604340ec80ed1006081c39381b900f61d5a103c1bf000a132426f80ed03b221d4151810d1006013410342c18e8e0ac64af8589128219f2103c745040e1fcc3a342078cfa11fc3a341bf800a132419684f70e91055e00284c9065a13dc0ab810d0c9e03b40ec800509920cb433480f510ea11ac0df4157800a132419684f701da076433480f5010621d42358803021a055c0bc81b90dee06fe0ca883682f30adc2c98179032a23ca0bcc2a303b207d410c831682af0014264832d01da076433480f5010621d4235825302ae081c0bc895d037d090e3c381890e65081e07681d9000a1324196866901ea020c40184f702ae1e3408682b709be21d4151817b032a01ec4ce4157800a132419684f701230134048846901da076412982b102ae07d40bc820704850ac6026806300c20ad443a423d8c661ee20dcc10d052a013439d4157839a013604886f904a6076407680050992200c0258091046607d40ca823d05820ac40fc81b908d2001c2ba85c10f2a09b415980c7023a0fc440e831d0ec60134042856d069a0da418c81570e890c66398872b0dae1ca401c83c505a21a3a160c2b1009600140ec80ed046607d40ca84c9021a164c18c82c0863b15d44424319868e1082158c953056221d2162c0a907f60f0c2ca86c10d76188432d885285830014003811d04da031a0e6c10d032a073211cc5730e5908d6419827884630fc43fb4209821a07364cb872282b312ac44788ac821b00142648107131a1d2a084c3450231041e0ec80ed03f208cc129827904121fc413f41038b8a177a076c6b110e902460db842c8107199411c823080f7162444588bd0d8e08a433f895f0ea9012e129880f03b200142648581132226a402583d70212159c13c827f046a0a8c358813310060734048817b02d601ec0fc84df06ba020c09f810702060e9416581590b0e0b0418c8439021a11342dc8851063a0b144cd80ed0eb10b1639982950ead05662c0804b04a6203c4c881d907ae042413c82350ace1ac40e6809102d626a413f813300f607e41ae8083058a170c0ac827086bb12ec307853f0925020e00284c904a6203c4c889a900960f5c08481d904f208d413f81330d62200c2b381cd012205ec03d81f901060d741518439072a0e6438086ff0e061c243838705133e1f244af439980960f5c00284c904a6203c4c889a90212076413c823504fe04cc35888030ace0734048807b03f2020c1ae8439072a137c151817b07361df43bd87790b120e64445439b863a1d242c48399133e222c3c043998d8e19fc3a3895f0e890e56208844e86bb01f41ca431d8f0a1cdc3c8878b0f1e20943e488ac81db1d4c39387550eae03b44cf408380960f5c084825303b209e43588343135209fc099807b03f2137c048816b0b02159c0e680050992200c407823513220c741a6833b065a1354041831f093612741ca835d05460e641cd87850f221df43c784310a2e19021cdc7410e86162440586c70d9619fc2f7874710261cd4456878887331c0437f87090e0e1c1421888f6872b0a8c1eb82b3028e10e420884510dba0e5218bc7030e0e221c3824083862e124c184407b87ae01fc104806700f6020c1a1831d86460c7425d83088123012c1eb81090ace094c0ec82790d62073413f81331352203c0fa895d00fe08cc033807b01210d0e1cd83990239024604883d904e107360ec8253031e19940e6817880970764129804b07aa0d0c2b3827904fe1ac409984cf031e199411c895d00cd133e00284c903b2094c02583d5068609e43588803101e08d42b38411135226442c08549099d200e0cb87af03f5152612981d904f209fc09984390a9201fc104844f0106019a2a4c1d904a607e40fa816b12b5133e15183d5099e161c2a483951006220c37b48038546200c32787909007200c4ce878e900708a43708731110e1cda370c2950e9511fe3e3858911150e564b287270eb61d5437d87570b12222c076c7c91045012e4d489910b02094c0ec80050992012c05d83db0686159c13c827f0d6204cc11a839501da07e40fa87af02d611fa36ec74b0c4f0a54391447f87b6256c267858704da170a076c13300fe0824033807b012203b21cac6b103b220cc332423584a6076413c827f02661ac400284c9046a08f2025c04b10e906d62c282c8809726440ec86b1009608641048233100604cc0338239046a11fc0fd817b032e06d43a987590dba1d343ad87550df6139c254887f06a61bb20dac6b103b211fc0fd816f02f6012c03f8803026608d41048067047208cc10c89a913221604129880f000a13242b682a30b861b840da86270c5218bc04c87c70bde047420d8395065a161c26e849d0a2604344d3853b06a6267c3b449a78f22267e2c4880a8dc3267c3c2447f800a13243d784df0096200c09982350412019c11c81d904660864151899104a6203c23f8099134e1b843a149a7934e1d4a4d4c373079a0422370c1b50c5a18bc2fd85ef0dc21cf41a989a50a791b8638386e10f7e1d9a4d3c7490e7a0d4c4d2853d0d4e18cc39d81b5836a0af24d2c52d0ec612a4381480383b219a23d7c4fb0f5d) (ReplayFast.packedGroup 6 0x15441cd83cd129a248c04c802105960bd418a83410c8e188412e8189105e1e2a1cdc5730e810cde3a083cd05e6161a18cc73d0c1e1cec179c5b70e950b1e1e587928357081c39d856f0ae215cc08981ab0e8e1d041e687e7058e0b0c150828f053e1bac39c870d10ea0c644bc86ab03b613ec48481f683571d1c3a0874b09660f342db8586822715c43a3873f022614b42a785510ade02a4179846109660cdc1e181ab0736226424884d5113e12040bd82cb116e09721cdc57307330c0c3a041ab85e611842598337078606ac089852d11ce0be43f4873c835702a42a7855103550cde17984b303be044c296856f0732239c18283370e850e663f2874285e702a40ef81130ae60bcc1cc874b0e8a0d762a68551031212ac27387a304b90bce3a2868b0e7906fe1f8859e8357191c31f86210f3a06fa089c2070ae615c408987570ea21d3c3ac81ab079e0f443a9874d0d161d54179896712221d6a179c0a90a9e154417941ab81521d642a7855102621d6c0d587550fce1e0c179c3910cc20a7c310871104ba14040bd889e835702a40e080df0a9e15440c4868b04ba1d3430f835d0bb60e443a941138ae21d1c2b8857303561d2c3a087490b7e21c439f84b90b7e1cf4345874508c20bcc08941ab8e8e16dc1cc87490e7a1cfc48881aa86771e2419d8766873316dc4388740872b15341ca4397895611da1cac4eb095622a21b4c4bf12850d8625c887886bb0c0c1ad42f7813202a417b434985061ce21a3c7d911f50d0e14986ee86771a2c3b8433185261bc2195c29304290ca62b6846105ea0d042cf432786061f3a18cc94d062f02cc05f800885ef1de44a6876e841305342a783630cc2196c319867304110b061e681308563119c29042358b661bca09dc32b103210d409d827d0467076c38642158e961cfc20e86ea8413111c2d282bc840f0adc0efc1c101be21da0e6c447066211220e5c3d10d31034e2fa80d2837f193412e82cb10cd06e6168864c8213042415e419386a612941fd893e831f014c08d4179829a08a42578039039624ca0bac9510fbd055e4c7864a82530dac21880d0824714f44528932821b05c40dd4109920a14ea076c36d0d3e2232036c4e90ca100ee036814100760f7c2e740eb834a217a03dc14f0ba1011e023805984d61cea023c74b00f6011c2b18561056e094c0768059032603ac4ae850909f20ad4196813b081a0fba076c2530d1a09e407c81df065a15fc2954059809a011c3fc85770ac6158415b808104ce094c2968005054601642cf859d09be15ec2be8109073a0d0428881df0cd203d4076410989be0adc29681070212048c094410785ee0c6c3e8807d028d016629680590546013402385770ac20adc0408253083e103419681df0cd2137407a84df01db0ad44ae817b0e8a1d1c15b85170fe6127c33e86810f8e1a7c2d78537044a25b42188718808f094c29680470b3e107c083846b03be137402c827881d711940754047808e02062da8079882e167202cc2150a51011e129852d056e055c08381df04f219a407a846b0ada0cac0268267000a001c26f84f901020dfc17b8059056a018c0a3874501da1334430804707a2165c03c4059856e001402c4081856e055c08384f903be19a407a825304f211ac2b6832b009a001420e87d70102016602c8063056902061b983090a5a04340a38361008a020426683d706860c7a086c3730612013415b8005021a0bd41a18397099a0c84137804502c1055e026826704a60c9c295841f0b6a167c26f850906920d0419d810d0ada05d40b7817704f209fc07a81570b0a0e720abc2b702ae03b438d82910e61055e0028007099a011c063811d02c201fc48c40ed856e04a424f851701da08944b5871309421a0434f871906a6204a076c49f0a6e1a7433f815701da1c54250871282af1cac250872882531c7439989690ede1e043b2818b107e12a41a985d28247145c091872f0e32089407641238a2e23d409480ed02461c5a094c2b7044a048c4b6410d856e099c13785830b0a01e41b98309063604243a3810d044a25b438c812392fe1c4a086c10d11ea1cba086c51701da1c32084c7870eee1dfa03cc253000a001c063837f023a046c094816110321f1403c83ad06460c1a083c04d04ce094c0028007065a03e4206827f0a0605dc3de826f018d03b62758983093e1fba075c1930f9502464c186810d3e127c27582250f8501ee29684690aea06dc25e849304d61d2c2ba846904a615b4129881d08d2094c2cf83e5083e0cb40ef866909ba148c13c80f50569013603d804d020e141c04840858246038a041c88f0fe501ee0268329021a001426481d901da200c03d823303f207d4283817b0a4a020c151874905821d12041c1d901da08cc0fa819502d601340fc833b068e012c0028007042e19b44a98085023a03ac063407b809a043400284c903b203b4401807b02ae05e403f81b9031e020c0fd80f5021106e603d86f882f3076433281f90df6141c0bc415780f60764076827d01ea020c37c407b80f601340ec80ed039a07ec283874880f707040ec80ed04a614b4104819503ea22fc11a404d820e03b40ec8005099219a407a808310ea0a8c086880302ae06fc03d87030df608cc02681f50e0a05ec158407b83b20014264832d08d601ec0ca887501da19a407a883680f7)) (q (ReplayFast.packedGroup 6 0x63a1edc3030af212d4230889702d60f7a1e9c5651309035605780d485830f6c16043b584521f4c49942c18e861cec23f83d3076a1bac39f874108620dac16082ef84d21c8a03dc14100f506a60d18008833306640d440058aea12cc00240d584aa035417743d9825a0ad2109c0f907b105ae24b849102d6084a240c24d0ad911fe13485850e761c8c14a874b0b3a166c148812b08cb13f4386400588c223bc24b800502d61b120d4c1a900111176152873885df0dec177444f92ee008c1d0444d85ca131c18f40bb8176216221cc8ab0e490fa61f4827a885b10bc46b434386861cb220fc5ab12ea146c440440f8fda1bca0aac15500cd0f9615d844687bf13fc260848287b3103408b43b38efa002414c81a30e2d0eb61fe80ab10d10e76218892886bb0b4433f879d03120d721cac7210e6e0a643854391900e229c392435d88f20cdc41d845b08ba225219bc2d10cfe1e741d988388657050422343218966239a18cc51511210bd6060880c818702d406180088473007411c42ef81ee025a160c0ab01a10846202832c83bf1fac2cd859d09f21c34095829d0dd507761788043834e121a00ec043003a0772021c01d0db209bc02141bf8a9e0b441e0838c808703a439d8043052a06ee3a580818526020437540e98ae21d1a021c6f900861d0c1cd854f093a12cc25c84bb0e8a1d2439e8189052a08a41a982930e9603a41e082d105ee1a1434085db0d3e0e340df853c8087010c37c801d0db20e6c1e9856f0b0e06ec2b7801d0db20e6c1e985870e861d242e182290b2608443a281890956018c39e8353052603a41e082d105ee1a1434086170d3e0c4418c891681d31cfc10a81de80c70f4c181881b092a125c06a80e908ce11a40048321063e149c171806306cd084600e86d907360f4c2b785870b86118441482830e720cac2b6825504a60024177892f05261bac148812b0581010e37c854d035a010c24e84b3097212ec3a287490e7a062414a8229038e1d2c305867f05ee11dc149821510b5010e00e86d907360f4c2b78587008606ee2d986e08087007436c839b07a615bc2c381ad0df21d242e1822900861cf40dd8745031224e4305867f072a0bdc149870d0e7e0bd437541bb835a010c00e86d907360f4c2b785870b8611841418739065615b412a825303760024105821105de24bc14986eb025609f407c828a86570dcc1bc892f065a0a4c28486eb065304ac2cf40438df21d24114801d0db20e6c1e9856f0b0e170c2a68303112e1d140c484ab1272182c33f847908ee0b2c26f859f063e0c6c021886c864f12f4266830685ef153417b431985f225ba17bc4ad11250bd61e6824386e6090a177c0dd05e2165c01542ed8a1e107c2cf42e78e9e0a543b9412b881a107c1964075822e046c095807502c10b1e1b983cb0a8d082620d8208858322bc386428185ce0e920dfc4df037d0106207804080070dcc00183b084af0b9447f8498848710742cf80dd073a143c17a423186e60b1a0e7c50d039d082605f82ed0749073e0d382ef0911041e20e841903b61b9a00cc19b039e006400a83a481bb0e74010839e80830e741cf85990b95007600e81070e95007600e85730e820f3439f80a9079e1d0c06e86f90ae21d1c2a7854b0081041e00e80dd0df209ac2c2873b020e1d2414881138b3614143864107803a15cc3a083cd0e7e037437c826b0e760f3c3a1858512e2082200ec0dd0ae615c43a387410df212f400e826b0e762454370401d82261cfc05480dd0df215c43a3854f0a961d0c00e874b00830fec1c8865b052a0a8435d873b0dd6165404784ef0e910076089873f0e860f0c2b8874701ba1be425e85730e82037c2a7854d0ade04c413587490e76082414183f107fa1ce4375859f09be007439e82910e1a249c3a284a90461007618182811032090c0838041063e008400e811a8487118445d8898846306e416887f484130f0c2a783630cb619cc33085dd0c6602a406e8551029a249441e82090f66039c225811f045a253a107c20f0a4d044e06e857102261d1c37c8749026209ac0d5c9970e95044e06e81130df209ac39d81ab0822081e14986ea8357037437c85710e8e12f4135873b0ade161c089852d0702170c2c9832a822715c42b980dd0e820dcc06f856f129a0e7408987470df212f42c3826b0e7606ac2da86e08357037437c85710e8e09ac39d830b129a008429683730ade170c14187390652023434a411386e61d1c39e83031261037608982070ae206ac39d87470ae61d041e6856f0e9216fc06e41df879a0dcc2a68551129a0e7404c82cb0f4106ae0ef81ab038215cc2b882570a9a152c29682c104861e1c3c6835d09ce0bdc118847685830e6c2b98207022606ac0ef83190382037c2a6854b064e0c2c4d2874503120b02193c3270b82183c39e4327864e1cf218cc54d0a961d443aa818909560b061ae84e7013211dc118894c83bf044c10385730ae215bc3a381df05820cdc25c874885831d443ad82c10eb1077e10381130356077c18c874b068f103c3a143198ae615c43a3831906160d1c1cd894d06e60f341ce802105ea0d04417874a868f1d443ad875306e60f342da840f068e0e720efc0df040e044c2b88747063200e40d5838108760f1c1a981df075a0e6c3e7821505f202842ff88430fd10eb60e0830b134a) (ReplayFast.packedGroup 6 0x10b416c818787f20d44225417d81f2021c01e40cb878602a4463814d0452061c0be87b90c5a18bc31885fb0bde19dc41e80e7058207141f883f90b3e137c05b85370196091a05bc93501aa02dc10f843d12550b6649282bd01aa10cc465400f829a0f0c054861b0f3a043c12e826f07f21b3c36685dd0c8619dc41e800f01cd0b060928625071d09be463825d10a6155c40b83f90b5609262198934848f000418c423f88c6120a109c9210fbe24d422d84d2837300dc004418d804a1b62096c59f0a1e13f419680f90426046c02881f102c204b413e410f8c36043a081c00d01520d8c1c9844b0c4a0c3c038817d0f61017e05488c7029a0d8c092855500bd021e2fb85fb0f8e18b43398086807b06341e180a9029a039c01e86290f8e215c0dc403d829a0f0c05480e7107a06340c082bd124a08fc366867712661ec401e80cb020508fe0c683c310ae232c0dc866e80bf017c2d5400f84de003a106c20d080619ac2e6858d0b5a16ac219851d0bd9003e2ae82470492193400785c70b8a17cc31b82dd061e0c34224839d116506e60dc864d007a11bc2f0823f0b1a18d2137c55d048e09240dc864d05b2171c2f085f3007a016c1f08950841b163c21785ac8413130c244848305d2238a0b1c4bd08d2058a100c5170f4e1f1c24641e186ea24720dbc74703631d243a0897f0e79063e4d0832c82eb1aec0a7c6810cb611ec1c6412588660caa02fc2bd0896080402f4073829e0af4039844a813f027c092402584de00920b1c1b7092d00963a180250e75056627384ab0b2a1a0c4aa41558aee25341d082e5060e240c1d881391289050612a856c820f09540044025804a0bba025c04b0ad60dd41bb800904f2082432440258356009417740bb8ad60dd41bb807b020e076c46d859e80f709e403d827e804b009416080ba827f1fb43a4413b8682144205dc2910e1a0a4c37580bb0f820dd44c6413588d203f6129856c804b1cec01286f881ab24d449085aa816f16bc2d6858f1269021e46582bc80c7027c43e402580c6009203dc13301f9019628b8229086210cc15e81090c520d4c1ab83510f4e1f1c2478553083d018e14982ee807f08a428b88b5057900ee12a87a8806f095407b898b0659009639f86eb05820094043842b08621d042bb886b04d21c8c01b83c1088210fc39e803b054611742d380af0e9208a4032874509560a4429d870d0d3601343d38009027e02dc03d403b869202bc3a4822905220af4386862d0c5e11fc30685ef0e8a24e425581ad0a76018c28b8746806f10c43a082690e4610ac2bb886b086610bc01d82a308ba169c0578749045201943a284ab006e1cf4148870d009a002405b807b07a60be4181874708b218ec1ab868880770d243a0857710d602bc3a4822905221c3423f804d0e8a00240c484ab001602dc01b873d00761a1c34888d1027e18e403d82fd026a1d1c4a4806280771cf43a4822901be184401d8939035a06c40318746806f12ac1ae82d106a618fc34e83150a760c4401b85190a2e0c02012c2c1004a021c1e0873d076e1d041348723007e0a8c22e80d5015e1d2411480650e8a0a44386804d0012002c05b807b048a0504348813f103204ec095818e82831d2425581890c42184449c81ad04ba027c1c1838900c61d1c22c8159035e11e427084e9000219f4328858f047d018e2bb84bb00c501ee13c827b03b6075c07a812b02a9019624c845c807f0edc3a083c101be0a44141870d0e7211fc02680d50e8a0024057818900161d2411484ab00ca1a1c36788c90b5a16bc01f85530b1e14643158479057a0b5c03d4065895608a4319803b057a110c35a403f8cfe186c2d688170aa60fa412e403b845218cc30882bd00762172012c2c100ca1d1401f808705de02bc3a484ab04520a9c1548189004a0fc41fc83f30b3e137c44686a70d3a1a94308867f0cee21744648174804b062422e80af0e9212ac11482a30d560a9c15483e50cde19ec33886750c421844148879d0cfe17bc429885d0e1a232404c809f015a0e1c013804d071a002416582d700a6009405c827d04f203bc122836d105613cc29d85a30abd04fe1e982f9060604d43a340b983b607bc19440af8b66265201fc08705de0a440c482830e1a1ce402687ed0e9208a425580b9007e0fc42cf850f09fa0cb407c818f00121a8405786ab04fe045c10683d8807f0134223803f027e0024057825501ee09fc08b81db025502e6337867b0ce21f1c319867f0b5a16bc15e858f0a32053c46881410bd100fe02980b70fda1d24223844512ae04fc1a6873d023a00fc09584fd105a166c01185830645019605c8065010f06ac177406588ba0a8c06f82690e46126c3a0808707e20a2c45788bb01f209ec13e856b04a60fbc0f08065086d021e1b5845d05461aac15483e50cde19c4331879d0b620e3c04f80ad010e17cc2e3816300120a44386822f845e22ba24dc45d04d21c8c24cc47f09230a4438644878b66244205cc4870e960a6438681ab05121c8c39c80b901d5121e134872305221c3428582830e7211fc2cf87ed0e820fc4095874906d6118c0ed822909ba144c2d785330d8e1cf43ce84c3125a0e3223fc50b009a03542cf8009045f04ac0d380531059017e039805f04b61864117407b80f619421f4c38908f10f7e34c87fb103215ac1f4418f816e)))) (q (q (ReplayFast.packedGroup 6 0xa5c05cc0e1015e093413c85590a5a0894064808b017223ac2cf859d0dd6099c0b8817709be207407c86f9051615fc2c18745092612ac0418746819308942ac80ef049a09e40f282630dd6099c0b686ab01f21be441381990bfa1d1439e84eb0956020c0648747115215d425d845709021aa41bf40e18ab203bc126827903ca0264053809d04c602bc375826702da089435586f9104e06643a280e109d612ac39e80830e8e15d425d80c9115211f446082d70c120db427940c98cfa1a040764001852e00041428738800302bc0008099029a0f0c11282bd016e016c0a740b7829a0f0c04c862d0bf6038c3188677030e10b431487c701aa099c1f8859f09be03240a686f9005202dc1c58747019e1cf40d5874081ab18c433b814d0786049409f4001800202be3a480af0dd500061e1814d044a0af431886770c5a1834315867f0a5a099c126826303ca1bac37c802900020e2c3a3857f0b061cf406a859f09be207407d87450956230207dc19901f60a2a06ac3f10256111c2338431073205aa007c18d07860194012800f05460a9439c824d0ab209e440c80350202028c06a808b018a1c343e281a30036099c0ed80cb0fda03ca065c70d0b3a167c2bf85850a1e0cb41f680ca81e71eb44108423117e0d140fe40d5849a098c38687c502da068c0f780090b3602542bf8585019704a41d78740806b093413c8559006a022c386887511d502e608586ea806b093405c8262801f063403280cb01aa003c01a810280b7053401982270bf6199a01ac59100b605341e1822d057a18a431687c70bf622842d5889d0b5a145421580f301ce038c01980350192099c37e870503961bfa079c62307e60fe41fe80a7013a0e14448864b0b92180c12580f302d1003e1f887390b3a09342d9859f001e05341e1822d057a18b42fd81570066053a0abc3f10b3e09341fe809902c103560c6806501960fe41f9816501aa040a0a7c2670df1035613381570c521f1c15682ab01a9003e007871f029e0134131825111d1059639c816507fa059a0d5c3d107bd059e38681670dd505f637286f502cf0134058c0b111d105961fe83f10e7209342cf816184c61c34375804d03e6068c4bd8008829f003c38f81ef0f322632065c0cb078605340818133845a0d5c42482bc8197099c0658739029a04cc0a74157829a0af411486f8829f053409782bc82670f0c31486310f8e19dc0818591128e10bc0c3803e824b10cc09289470ce21e7442a40cb8266032a09fc3c3089610b4314862b0c5a1f1c3ce85fb009d04ce133812f8df208a408140cb829a0f0c15e86290c5618b431887c70f3a17ec33b81250896032c1ab810281970f0c225842d049a013c04c80a30196098c05c8278809f0f0c073839310aa235402740cb878610b412680990146098c0658103030e0352081c13f0e19032e0ff82b5026609fc05cc70d01721baa027c30f007e01b2000c2250202053415e8971078605343188677030e10b4315879d0c2a18a43e38225024a112c1ab80d5007e15542c6835f0b360e3c32884df014e1794000804f03a607a204fc4ad066d01be1978333029d01b61ac86550ca618d42ec858d04e90196005872280bf0f0c05488c706be055a005c00b0e7500fe2d582490b5900f604480c6805b00b4073400b801606aa014c029007d002e005873e8053129c03240118c6219dc31487c7039a0834223400b80161d0a007c3f107fa08d42ce400b85260a44005800d081e1b9a006c0af0e91002e00682b905220a4c0c6814d05061ce41e180a9001e17e4338869d01ce1bac15186ab07860534008842d054e0aa4386804d0012002c11780290e8900461ab89510022112a014c5d100522234462806c805312a425587b0801f0a44149800f0dd500461f885a70a72167a007c18d05061ce400682a30d5600941e180a9001e01a4386804d05da00240058053002205ec416812b065a03e413d81190ad6058409783ee80231e74463861b021e09741f883f9048a155c2ad86930b3e09e432584df03a21454269400f85061ce415186ab078602a43ce88c7054e0aa4386804d001e0024005822f0e8a06043ce82a705520f0c45885e90c26237c0ea85c904260fe41af400f8f3a231c30d810f04ba0fc41fc82450aae156c2cf893504f2137c0e884d30fbd003614986eb001a04fc248400d831a0534141873909220bb41e180a900221b3c36386cd0d9618cc2ee879d0cee249415e80e7045201bc0078259029a0f0c05480e7001a231c41e805f07e20fe4457859f0e8a13f40c0832d019a03e412387408023063405483c3029a0a0c39c849105da00441168357057a18ac316862f0c62186c3ce85fb0bde19dc46380e70066112c01a802907e20fe42cf84df125614f428b85150c96191434984b104ba0604238809f0b9100460a683c3038a0a441e180a90c361e74137825901960f0c05488c7029a0044316862f0c6217ec33b883d01ce017c1f883f9115e167c3a284df09fa02dc19684330079017e00683c301520b04081816702ca087c28c82048023032c1e180a9118e0534492801107e20fe4457859f01aa1d1427e843302fa0cb201ec0f9007900460a68925078602a402f838f072619ec2aa80110bba16ac2d680e70a2a10cc16687b0848f00f41bc842b07dd040e0a683c3024a040a0e2c62b0ce2) (q (ReplayFast.packedGroup 6 0x8e0118008804b01a406580650e460adc00e81bb0049028e1ba832c80cb032c032407186e60f242bb8915064e24c2032c6d70f2e1b8c00e80970dbe019414186db0102007404b86df056e0a4414986d50da2013418b812c80cb107405b40378052106c205803680bb05bc06140018002025c00e8722806b0a4c391402789b605dc2364001829e017411481c10192034c000854d0ae203a41cd8743029a0f0c01a838b0f721cf4315862d0c5e18c425d83db07a20c0c3ce867f0bf618342f786770e8a00b40c3842d0956231431a8607004e11d445c8478804f12ac165831f0636009c1a688d300e100d606480d300021d0c051805d0b26037c1c082a305520a9c22e8065017200d2051c05d0786153c11480a31146034433085a50479034e03c80c9812e0074391814f0e96003c02e852d012e1d2c14d82b7073603a4064829900b6170c3a1887107161cf2064c29b0dd6093407482a3134603243a284b308c20a6438681a501a5032602e829b0452032414c805b0e85017604b801d00b9016e02d86ea809f088c02740fb878e05e2079c3b7075903c61de894a81df15c410040ed896624ba075c4c304ad039e2ba816281cb093c40740e384160432070c149045a0af2069c7af0905025e00080d30102025a053c7490122029c3864097812e0356133872281a71b741338096819709a436c40b18b6a02c204bc097000201e62da80790b3a166c29586eb080a0cb414b8464818b0a8c22e824d0ab209e42ce859b0a560f9c26b832c816f0a4c36840b18b36167429584f90421029e2cd859d0a5613f410840978e960a5402e809701be027e15b8270812f000404ac29905120a6c39c899300b71c34126804d00aa016c13080f9080e045c0ae880081070f7446e835a80e71c8c14c828905361ce437580a70e19016e375870d009a01540d182610012016c4bd8057006d01c60e488e080df05f442f406d809a047408b805301ee0022034c29500bb0bbc36c405b880e105401b40558dd60944475885e809f129c0c284eb010500fe01f8191033e002201fc6f503460654004402981ee01d44bd809700ae0df401b40018e8601740a7805504ce01a4000817b009e01bc39c8591050e00fc1318569049e053400080af00da0e2c01486290e7a1d1c3e384bb11de0c0c44d403f80aa01bc39c82870b22013c03480990786016c05782290f7218a406a87c707e60fe401f406f80aa0f0c034800102f60934131809900b6013c133806d01aa0ff405b80ae80db1ee40f3812e809f013c3a54069856e0094000804f00cb0a94151817b0e720934133874b0df21564131806900da05ec12682630546156408080f9021600d4145806480db02643e2808b10321b641e182a50e720a8c1c082b70dd6031414b801b0e1a20b407980ca80d314b4243810300cb06143a2404f809e017615b838100c9013e0008055078605341fd858902f6099c02e829b0532251c144842f0e720934131809902fa013c02d80e701aa17dc2fc85fb0f721f1c3ce81110ce608a42d5839308961344239832f064901760bd845d049a0a6414d816704c5015615b818c809f0f0c02d81c301aa1ee2000c2b70702039415b818d056e0e04027800b00021c8c01283c3054a1ce412682a307f6099c37c80550cde19ec33885dd0f3a1eac1af829905361c34375804d00ba00cc04c82630d5606a202ec3fb05321c3414d85890b2a0aa415382a50bd21804078836d00ba1004357405d8dd60534152873905520a9c071806c80ab099c37c83c3029a0a9439c82a307f60e04229844b085610c41a687410aee0174037874900e201a44be873d07a2015414c870c80ab09342ac887504f21f140eb81db075e019c04a83ed01ea0024196842500aa141c171834a80e30a64038870c80df0adc29683530192170c0374071854a1ce41e1814d049a0aa415382a301c21d243a284bf11da213443780210012022c2ac405d87860fec0a6844b069a099c37c82a50e720aa41538219044e0884114870d01c21d243a284bf00b9013e15b818d056e0e0400580010e46099c027405d834a02c2027c3c3029a16241fd894708660a2414d86f900ba013c337867b0ce21f1c31987ab0b561ee42ca85130432089c114821b09be1d240718541097e1d12027c3c3029a16241fd894708621d0402787490716061c069806f8e7a22243a2404f85361bac14c870d05121ce4296804f00db029c3a2405d829a0fec14d86eb05321c342c482890e720f0c4a384330b8614b40538745009e19ec31987b9044e0172027c3c3029a16241fd894708660a2414d804f0f7201cc02ec21b01c5013e1e183fb0b120534225806f128e10c4219842f0c5218ac316804f0f8e1eac04f85fb013a1654036805d00e10396000874a8163140432f854303ee075c43140a7809a02c4075402d814e00b2027c62d0bf618ac3ce86290f8e05341e1805b009d01c61e183fb00e1034e2c48947085e04cc273803f100a1652038c42d0896038427884e500e2192c06980e481c70fec2c483c30bd21804070866f0ce21e743d5835f0b2a03c427884e506da1f7a070c5d10cae0fec2c4842d089601bc3ef835909ca0b440ba859480df13c403785e281930fec2c484e7095616543e686bf0b4e19dc229400f85121ce2000c743031a0194007800105460a9415482a70e72) (ReplayFast.packedGroup 6 0xe425d83030dd600a42b3837b092e0f7c06b80e3026e09e2014c3030ff60eac49887c50272251403a400b8e96002c313401785ca0c7c18d807d0092005c00a88f8801f012c01b400b807e002c3a5839b004a037c2c4828905320a6c39c80f1049a037c15b87430e1a1bac0a683bd0862030402a80e50346002401483f112e61aaa006c56708d20342005c0950e95000e2d988088003003c01280df0002017400580030aee0dcc00687cf060e0c9c0168461124e06841c8813500fd00b601280df001e000402e8003001a0f343e783070262002c2bb802d00d21ce2016c09d00c900361e680708007002c02e8001001e00940018079001a1ce4243800d01960a0c016400d890e1314182800d01a9000e0058003001e0094020802e80d30a0c391402d805a1ca4397814d08721f8c040402f805e16cc4ca8065840e1c8a017c02d0e7a1d2411c87410e8605341a984311266021c337867b0ce214c433187c70c6619fc35a889b0b5e1c8c3a280e1057a154c2aa802f013d0106005805d0002003c1ea85b500ca010426585630b0d01961ea85b50082158c2c384bd0e461d14053874680bb01bc005c26700031be401280df056e09c40368001001e002c1e6802501be0bd4486805d0f9e0c1c25984610ffa1aca02ec90d06e615dc24087cf08c20c1a005c001001e121c005403981d20192005c025001e0004058800301b601a43b8876b045212bc1a980cf029a042417c851706421dba000c6f90002003c296800a800300940368003001e01e402e87390072032c00080d3079a01cc40680990bfa033201cc0390e7a0f3417a80bb01be1d0c06782f90f9d017606f82b700ba09c2039c14304520af4318867701ba0f1c067893305f201ca06ec3310e5d00063b180db0002037202ec57701be00e41e683730902039c02e844e81cf15dc1b9824d04c61f3c0618135060d00e63b180db000201a43b8400180720004114876d0ed61ee40a683c706a6211c31787a5076a042416784730bde10cc217881f126901e603c800e81bb0cec39a40db8eba00043b340d5836e1d0a036c003001e01b401240d385061ca2066c2830e5d032e14187348193030420e82630ad616742c2839e81770a1c37940b98b6614ac2cd859d09ea1024196409f8a5e11dc1d481810199020639689870e5d01b601f890d005a1be439e87410e86053421883b5001702bc14b81028007003c01280df054a1ce4001800b098a099c036857700de24541b987cf060e118409a81a100ff041c2b6406d8472025c391873f01021d0c03685b303bd01b618284c5036e003623081a100fd002e012800f054a1ce406f82b700da009400782a50e72037c15b80b904e1000e06f800b04ce00342bb806f079a1c8c001830702620274103406f80de1c8a006c73d0016099c04f872305720aec1498081005a1bac20e800d0b3e1d143a0874306a6137c25484311216112204fc26704720192036c06d04e1002e06f800b00da027a04ec373083a090c01b859f013a248a020c5b50081027607e846b027501b61518559018a1f142da85b30b0a206403486a306e61cfa005c0b90e7a02ec391808100160274006400b856e08e4040800b05260d0c03686e70dca10c43f680fb0de502ee148872281730c14151824d018a09e42da85b30afe160c0718743036e125c24a84db041d02763a186f90e8210c407d406d8dce1bc405d85b507aa010202ac24d0c79003e007874a805b01543b08055077a1d7a007c06d005a003c14a829905361bac391870d049a0304426405b852a016a03fc57501ce01fc004405b81aa016a03fc3770281016e007802501be0adc14c829b00b609c2039c42b120501b615b806d00e60074005407380e600b2036c06d005901be00e806480db02dc1b4803f87360192016c02d0e9500de064839e805b0a543a58745005a009406f82b705120a6c39c8037007e0f341b9857700de1bdc1ca86e9009a01b404e8307064e161c2e182b112f203243da406f85360a64133817d089e01ba01fc0df007e1c8a036c04d07aa104406583770096002405f819b00a601b408d807f10e500fe14d829904ce1b940be806f007e03dc33c80db026e1aaa01bc2890e720a6c016802501be0adc0e0803704e20dcc1e6824d0dd6030405c40d181ba258a067c2290e1e21143dc40378e460c1414d829901be034c07886eb006e1cf4218814d049a18f406080df056e0efc06780d10e1a1d1c3a4804d034615d425c8241001225e40144037849a18f406082b7102201340d180370011033e067874281e3093415b87170dde013431e80c1006e0eca069c29b0532016a068c4ad09ce08a41a98122819f00e41de8431029a15cc2c484a305f60eec28d851f01a20d3c1aa80d3126e1f7c06780f081a70dc41fa85d481a311242f38312819710443ed80c981ba02cc00440b9889e18f204ec3cd0aee000a02ac3c7077e1dd2016c2b7005a007404b82e6805b1c8c13380b9004a01942a6854f00aa1cac39887370e521bdc3978039078a0b4425683fb029a06fc34786610cba196c1a785dd0f3e19cc3df802d05ee11d4216809d02fd015639f874b0a9e00943a286f90e7a1d0c1e282d107f60a64425838d05121c34375865d0e721e7c02682f702f6015205cc0b700ca16f40748361073502de39f806980021d22032c0970e7d))) (q (q (ReplayFast.packedGroup 6 0x1baa07ac0f50dd5041608286ea81ef03dc3754043801e010a097c3ff02b903be1db80ee800f094c00340e189560382071c57101c501de078812e80ab0f0c02a402d8ff200b2034c07700d1031619681390189047608e86ea822f045c375415d866a0cbc35b4157811e1d220aac40d0dd5053e20586ea829b0dcc1e5896081b7000406d40378dd6019401b40e585220a7407286ea8187030c37540b5816a1baa021c1890085023e04780f2822704d420c408f8a5a023c132872302260526150874a8227099439185bf053a044a0a3c26b0df1050e14f872282830a3c391813f8002099439d412f825e120a09dc7eb0e1903ae075870c82732634386413783ba1c32012c0250e19001e003870c8097012c3864135923e1c32010c0210e1904ce4c5870c8263073c386412f8f5e1c32096c8030e1904ae484870c82531ab43864125909e1c32028c0510e19048e0f8870c824307ac386411b83da1c32088c4fb0e19014e029870c821b0764386410b83f61c32084c1f90e19015e02b870c820f14343864103834e1c3207fc23b0e1903f60eb870c81df0ff421880ee81f707d438640e1844623c2043c02307460382017c02f010d02e605d80b881e7000439d40f1832e1c32073c185095a088c1a980e681df196407940ed87fe2392071c45f01c503ae2b5837906f609e443a800903b6073c19640e9885e16a202ec05d0e75006e00d80c681cb039439f40e789d61bb443f40e58e76107402e404389ce010a02dc13901a5010e4ac84ab0cfe016c1cb847d11b20b6c2ad804281c706bc3ff405b89ce12bc30d867f0f56256446c89551192016c16a402b810600aa05cc0b70b0d01961bb80088073023401c400f87860fec054818909ce003c03282c4805f02e4017800481c30acc13c40b9805e02e418240df8306088c43f887b0e1d0376017883481b709b439d407d80fa01cc40a40c5818a1682007c4e7001d036621d842681af10ec21040d588760d9a069c43b086903462288742819f11543a140cd880e1d0a065c4050e85032620a8742818b104c3a140c388221d0a060c4170e8502ee2e0874281730f3c3a140b787aa1d0a05ac15f0e8502c62dd8742815f0d14487407b8a120242025c19d009500be1ee8742805b025c01785868017002c49d4025805a2424012404d867e0ce4191400780fe02143de8006807f088c01f4007800e0764026807a81030dcc040856c814f01cc041848481471ce4001c0030dd5028639d808f8dd6023c3a4409f8142244a025c04b0e8d00360068746813b05ac3a34005800a1d1a015c02b0e8d02660768746812f183c3a3409591de1d1a048c8c30e8d022e44f8746810f1f9c3a3408588d21d1a041c4b30e8d02062bc874680ff15d43a3407d896a1d1a03cc4970e8d01d6245852480e711843a3407189160c22037c48b037901b6245830680d30cf41b24043814a2402010c5690d420084021400f8d7e1a1400740658bb6215202ec5b70b39016e2c583f50b2901561fe88308097118425b404787d603fa020c08901b100fe0c181c68073022c13d403587ae005c3fc8834805f0f34182402d811602344c540298ab60e5a013c3cd1245009627d823e803324f423b400f8b2a154c1cb400d8b321424015400b82420212001c04d0e190006000800b001a15dc1e88267001e009c00187230b260dcc3a482830e720a4c375804700230e043758215006d003e005826700dd0036000800d0aea00fc01380030b26002c1eb82670e461d240328291083a1c341418739008e167c176803709fa028a006c00100161334184803f07ae009c486800d05ca121c226831b008a21b40a380ea801b0034013800f006a02ba007c0290e8210c401283bd0e8a1d1c0068723029a000401f80270b260f5c1cd80970016133428b849f0122233c386800f00ca20941498011083a1b2c15e82830bd6086439c87d5008e06b4176803700320dd4016400f801a1c8c3a380910e1a009c2c98001007e0f5c1cd80970546117443a82930dd608540074029807e009c4868742804f1b74006c26700171be401280df056e09c4000800d004a037c01480390f9e0c0c1eb83730016009c444823102aa09842cb80b50411009e0128029001600e4000800d005e037c3e783030e860be41b9878d004e1d2411487b90c5203bc3a3400d804a037c15b8271000200e41eb800b0df201042458131001a012c012814d00020c2c3a08749077a10c411487b90c5218c433187c70cee0e9c2d7880b039a0bfc28a858f11f9012e0148742801b00e4005800105461174126827901c6003420c846709b20c72006c24d07ae04c4006859f103a0c72020c039001602e4012800100720f5c014800b0096107406080c903c20e9412f82df0b3e1d0c0a6804100a9012e01280df000200e418480170052050c3a1804b00ab1d043a486c30e8d012e000803907ae002c151845d004e1bac126827906ee0a5c386887503b6030c004841905010106151818f08b9005e1eb84c3002d009e00582a308ba031412682790afe009c24040398002002c01f80b7005f16cc48d40298016000401280df0106243405b400b8e96009406f82b704e2002c014828905320a6c39c800106e60f4437580c1058e15144a6840b005b1c3402681b880530adc000800b07a2016c2bb802501be0a2414d8739049a) (ReplayFast.packedGroup 6 0x66003800b07a206d40f1812500ca03d4019827d0082048409e83e30095005604487b7018e018404d801501560354191400d8232045c029803c800f002c047801907ae001c00b800d0089001e0028019001601c4013811102ba053c05f80b3000e008e03b8008803703e4089801b022d003e0ad815302c20acc0928096801b043c00780870045001e028832c800b03cc00285b704ca041c391829d000a020c2db800d000e00b404c803e805b00142db82650e46041c14e8042800b03cc13280048057051407740058e46052409f800701e6036c00280bb04d600ba002c0070e4600b4015814302de1b8c3b48059000a1c2417c80de805700b403e86d90e9603cc39180a90b120a3c39c802b0206029c4c4808a8057020c01d8055010e015c004802b005203dc19f8118805b1c8c1b78723010601cc016807b007608dc39c403b8d4201fc0398133020200ea03ec0070e7d01ee04d8103013d01e6055832c80cf02c40834055800e01cc02a406581fe0acc065405d819a0324196405581d60312019c16500660452025c0af01ad010e03d80e1007f05542ce402d810e0242011c04300a900460ad8153056600fa003c0f3000e01fc041807304d616dc2c3802d013a025403c80bd0109001e09f872306de004404380a1000e04fc3a581e30e45001e011807f00e6001c004803b80760cb2011c05d0206029a008c08300fe04fc07980b90e4601cc03e808b01f6012c01580eb013a019c0118065005a0c142c28081011a024c12a89070d461ce41f180d9051e0042089c0f902310006471800081bb03740004111829a0002081c1030001043e4c08000821304ac000410782760002025c04b000103ee09b800081e304b4000407780ee0002075c0f1000100ae0158000805f00bc00040e581d6000203ec07d0001038629a8000804b009400040af815e000203dc07b00010016002800080e701cc000400d801a0002010c0210001022e04580008107020c00040a7814e0002048c091000100d601a8000802f005c00040c58d72000205ec7dd000102ae09880008133026400040a591120002050c1110001027e242800081370ba40004087820e0002033c2eb00010176178800080ab1224000405188c60002021c2e1000100661728000801f131c000400b89860006000873f001e04fc391814901e6002c2db81130031003e07980c5001d00662db80e4801f051c3a5800f13321d14251857108b201742c48173056e062405084e700320a3c28b83970f92049a007c99900a20adc00780a08053054c0ad81250566019c07e80430211003e0b9805d0b12002c3a2828f0e72028c05e800f0e820ef4218802907e201540a9815b024a019c15980fd04fa041407b808701f500a63a284ab09ce062402e8589000200a40ac85950296026c052812f0d760b6c34088d880ab002c070405180021cfa019c0510565003e1e68373129a0e841f882cb02b100060478749027e1c8c09a828d001e000439d85b70e8a01740b983c302ea12ac09f87230be20b5c09a814503120ff4055810f0ce20fdc2fc8033013e047c49a80550d8e1a7400e87bb0a6e0874157825a826b003c000873b018b16dc0058170801f1d2c02e874502ea04fc3918173001e055a02ec1390e7e036c3a2813900021cec00580c500ba04fc05d872304d604d400f83f10df2062405086d9015200a200fc0b502820afc159805102be05ac08e8277003e03ea0a0c0b5019605a209ac05d0237050439c40298b121d1427385950d821aec310868100520972065c11b0249031602e813f05421c8a02ec0010e76002c05d874b00ba04d406580c482ef03d408c413981e6266409c828f0e7205dc0058179017e02cc0bdc0a3001105e605a80c301c105de15081398016039e3a583470e9602ec072c82f0d9204e2070c0030183047408b805301ee002205ec0b3017e002204bc0fd042d016e432805b075501660008058807f019c07e827c8017025c000873b13321d2c005829d0179002e000873b04ca055c0ba87450e46002c1c080db007e039407386e2807f00fc39e40bd8002013c39d403f80021cec4cc829d007e025e00080bd0e7500fe000873b007e1d2c027c0b10182167201fc00b02ae000439d874502ea013c17980968017000439d82650e7e05dc0ab81730e8a1c8c0c5801d09d60f0c0548175009e17c416b803f04ba155c2ad83970cfa1a1c34286810f8e17742ed869f001600cc463893501c105d60008174807f062c275861f0c3a176c2eb879f0bde231c01f88d901c2234410181b282ef00043a28157095605d60a3873a82e7036c36c4043820a09f200cc4e709560624353869d0c4200641ff804280331eac33f801882ab055419641718b3616740aa813882df023c3c8416182a605820b6c255020105ae0af88cd023905a605a82c882cf015c08c4165822a09ec02986a0823703d408d412381f2057c08c82b3024609f20b1c5ef0d2d05860ad8066810b02140b9415f80a2046208dc119023609f2099c0030011011618f831b008a035202dc05b0761017e054879d00be043a080c0f70265036608080d8822b0454375411982321baa060c0c10dd5032606486ea819b0334375415382a61baa028c0510dd5014e02986ea817f02fc375415b82b61baa059c0b30dd5015e02b86ea82bb106c37540f981f2)) (q (ReplayFast.packedGroup 4 0x141e3872306a6145c00e8589002209ac37c873f07f6064c1dc84e3000a0f1c28b822b00be1a7448b401780021cf2003c005011e00040368007036100562db8106802300142c480ed09da058c35e400f800a145c3d387c701c603a43cd40078aee0dcc1e6805b12620e7a000c265000216dc0838723000e003614e804e800f1c8c00380010b6e0294136800d0db200ac3a0400d8002002e2db859d01c214ac0aa4007800a000413685b7014a01c4003873e80031d2c4cc82a10001001e13580168003036c000874b04ca1c8c14f800b017609ac01a82650e4603742b2856100f60a3c39c817b003e040402e400184ca1d2c0a1874b0e4600040028161011e09ac14787390052004407e80a101f20414078807500de003a000c0070e460004151800d05860292006c0050b12055c44586d90e7e1d04363879d108100063918147051e1ce40e08019000a001c005800d00e2000421480d70f5a15a403d86a08003001c0058001004a005403c80c7025203dc0b340158072006a000c117023a03dc07c80530002008a006c007001615dc0728027001a00cc00a83af07c6035c069804d0156018402440158016023c00a400d84fa0434072800d00420eba013c7c501ea03e406983ae804303040128021065a034c02b81768043048c1f5802104f5) (ReplayFast.packedGroup 3 0x79826501b61c8c0008005000600343a540038286000600280670e961c8c150800500ce1d2c0028001023602ec139801f01460324066832d014205b411980090212014c0854001811e001405d80b700021c8c15080e68003000405a80c301a2033c034811d023202cc05f8047000600da002c0050e460a74391829f00161d2a002c00502ae005c25283530a2e001c391801d056e005400c86e30dbe162400883c107f6064c13583b909c61b4c219842f045618d432589170c0a1a6c34e86a50f3a19dc03182a10fc2003c4c7815100620b4c056806b002500660ab8017000e006400a874a8033)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h30 h58 h60 h63 h64 h91 h92 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u124 := (R (R (R Z4047 u27 27) u60 60) u91 91)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1139 7),Z2346,Z3443⟩,⟨(R u71 Z369 71),(R Z1499 u125 125),(R Z2588 u122 122),Z3778⟩,⟨Z652,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2792,Z3992⟩,⟨Z873,Z2117,(R u124 (R u92 Z3088 92) 124),Z4148⟩⟩,⟨⟨(R u65 Z70 65),Z1193,Z2376,Z3570⟩,⟨Z452,(R u30 Z1519 30),Z2650,Z3829⟩,⟨(R u7 Z713 7),Z1869,Z2833,Z4015⟩,⟨Z906,(R Z2167 u122 122),(R (R Z3210 u94 94) u122 122),Z906⟩⟩,⟨⟨Z183,Z1228,Z2442,Z3654⟩,⟨Z485,(R u92 Z1638 92),Z2685,Z3879⟩,⟨Z768,(R u101 Z1937 101),Z2907,(R (R Z4042 u27 27) u91 91)⟩,⟨Z970,Z2234,(R u124 Z3309 124),Z970⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1328 92),(R u121 Z2516 121),Z3715⟩,⟨Z547,Z1750,Z2754,Z3956⟩,⟨Z809,(R Z2058 u103 103),(R u121 Z2936 121),Z4107⟩,⟨(R Z1072 u69 69),Z2299,Z3352,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1163 71),Z2361,Z3508⟩,⟨(R u65 Z415 65),(R u30 Z1504 30),(R Z2593 u122 122),Z3784⟩,⟨Z683,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2796,Z3997⟩,⟨Z879,Z2132,(R u63 (R u57 Z3106 57) 63),Z4154⟩⟩,⟨⟨Z152,Z1200,Z2381,Z3614⟩,⟨Z456,(R u63 Z1563 63),Z2659,Z3833⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),(R (R Z2857 u103 103) u127 127),Z4022⟩,⟨Z910,Z2193,(R (R u63 Z3232 63) u64 64),Z910⟩⟩,⟨⟨(R Z188 u67 67),(R u57 Z1245 57),(R Z2460 u64 64),Z3663⟩,⟨Z493,(R Z1656 u94 94),(R u124 Z2690 124),Z3883⟩,⟨Z775,(R u101 Z1941 101),Z2911,(R (R Z4046 u27 27) u91 91)⟩,⟨(R Z995 u28 28),Z2250,Z3321,(R Z995 u28 28)⟩⟩,⟨⟨Z334,(R u124 (R u92 Z1436 92) 124),(R u121 Z2529 121),Z3733⟩,⟨(R u92 Z580 92),Z1754,Z2765,Z3962⟩,⟨(R u1 Z830 1),Z2064,(R u121 Z2943 121),Z4112⟩,⟨Z1099,(R u101 Z2313 101),Z3384,Z1099⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2368,Z3515⟩,⟨(R u65 Z424 65),(R u30 Z1511 30),Z2641,Z3792⟩,⟨Z693,Z1839,Z2802,Z4002⟩,⟨Z892,(R Z2141 u58 58),(R u63 (R u57 Z3118 57) 63),Z4163⟩⟩,⟨⟨Z157,Z1209,(R u63 Z2388 63),Z3618⟩,⟨Z472,Z1581,(R Z2671 u60 60),Z3866⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),Z2866,Z4028⟩,⟨Z924,Z2220,(R (R u63 Z3236 63) u64 64),Z924⟩⟩,⟨⟨Z287,(R u121 Z1271 121),Z2484,Z3670⟩,⟨(R (R Z514 u3 3) u27 27),Z1726,(R u37 Z2703 37),Z3939⟩,⟨Z779,Z2025,(R u57 Z2922 57),Z4071⟩,⟨Z1023,(R u124 Z2257 124),Z3328,Z1023⟩⟩,⟨⟨(R u7 Z341 7),(R u92 (R Z1441 u91 91) 92),Z2557,Z3759⟩,⟨(R Z620 u5 5),Z1758,Z2770,Z3973⟩,⟨(R u65 Z849 65),(R u57 Z2076 57),(R u63 (R u57 Z3010 57) 63),Z4136⟩,⟨Z1112,Z2329,Z3390,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1182,Z2372,Z3550⟩,⟨Z440,(R u30 Z1515 30),Z2645,Z3823⟩,⟨(R Z702 u94 94),Z1856,(R u63 Z2815 63),Z4010⟩,⟨Z899,Z2148,(R (R Z3205 u122 122) u125 125),Z899⟩⟩,⟨⟨Z161,Z1220,(R (R Z2434 u103 103) u127 127),Z3644⟩,⟨Z478,(R u30 Z1608 30),(R u124 Z2678 124),Z3875⟩,⟨(R u71 Z749 71),(R u101 Z1933 101),(R Z2883 u64 64),(R (R Z4034 u27 27) u91 91)⟩,⟨Z956,Z2227,Z3305,Z956⟩⟩,⟨⟨(R Z296 u69 69),(R u30 Z1293 30),(R u57 Z2490 57),Z3708⟩,⟨(R (R Z543 u67 67) u91 91),Z1732,(R u101 Z2742 101),(R (R Z3943 u27 27) u91 91)⟩,⟨Z797,(R Z2034 u39 39),(R u57 Z2926 57),Z4075⟩,⟨Z1054,Z2264,Z3336,Z1054⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1495 u94 94) u125 125),(R Z2565 u58 58),Z3763⟩,⟨Z635,Z1765,Z2784,(R (R Z3982 u27 27) u91 91)⟩,⟨Z859,(R u121 Z2102 121),(R u121 Z3039 121),Z4142⟩,⟨(R Z1126 u94 94),Z2340,Z3433,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1148 7),Z2354,Z3449⟩,⟨(R u71 Z370 71),(R u30 Z1501 30),(R Z2589 u122 122),Z3780⟩,⟨Z679,Z1799,Z2793,Z3993⟩,⟨Z875,Z2121,(R u124 (R u92 Z3096 92) 124),Z4149⟩⟩,⟨⟨(R u65 Z71 65),Z1195,Z2377,Z3589⟩,⟨Z453,Z1553,Z2651,Z3830⟩,⟨(R u7 Z722 7),Z1870,Z2845,(R (R Z4017 u27 27) u91 91)⟩,⟨Z907,(R Z2168 u122 122),(R u63 Z3226 63),Z907⟩⟩,⟨⟨Z185,Z1233,Z2453,Z3656⟩,⟨Z486,(R u92 Z1639 92),(R u124 Z2687 124),Z3880⟩,⟨Z770,(R u101 Z1938 101),Z2908,(R (R Z4043 u27 27) u91 91)⟩,⟨Z982,Z2236,(R Z3314 u127 127),Z982⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1339 u94 94) u122 122),(R u121 Z2519 121),Z3716⟩,⟨(R Z569 u28 28),Z1751,Z2755,Z3958⟩,⟨Z811,(R Z2059 u103 103),(R u121 Z2937 121),Z4108⟩,⟨(R Z1075 u69 69),(R u101 Z2304 101),Z3353,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1167 71),Z2362,Z3509⟩,⟨(R u65 Z418 65),(R u30 Z1505 30),Z2594,Z3787⟩,⟨Z685,Z1818,Z2797,Z3999⟩,⟨Z882,Z2135,(R u57 Z3111 57),Z4156⟩⟩,⟨⟨Z153,Z1201,Z2382,Z3615⟩,⟨Z459,(R u63 Z1568 63),Z2660,Z3835⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),(R (R Z2858 u103 103) u127 127),Z4025⟩,⟨Z914,Z2217,(R (R u63 Z3233 63) u64 64),Z914⟩⟩,⟨⟨(R Z189 u67 67),(R u57 Z1253 57),(R Z2461 u64 64),Z3665⟩,⟨Z494,Z1712,(R u124 Z2691 124),Z3884⟩,⟨Z776,Z1957,(R u57 Z2919 57),(R (R Z4048 u27 27) u91 91)⟩,⟨(R Z996 u28 28),Z2251,Z3322,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 Z336 7),(R u124 (R u92 Z1438 92) 124),(R u121 Z2532 121),Z3746⟩,⟨(R u92 Z586 92),Z1755,Z2766,(R (R Z3963 u27 27) u91 91)⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),(R u121 Z2944 121),Z4133⟩,⟨Z1103,(R u101 Z2317 101),Z3385,Z1103⟩⟩⟩,⟨⟨⟨Z61,(R u71 Z1174 71),Z2369,Z3519⟩,⟨(R u65 Z427 65),(R u30 Z1512 30),Z2642,Z3795⟩,⟨Z696,Z1843,Z2806,Z4005⟩,⟨Z894,(R Z2143 u58 58),Z3158,Z894⟩⟩,⟨⟨Z158,Z1210,(R u63 Z2392 63),Z3619⟩,⟨Z473,Z1582,(R u124 Z2675 124),Z3868⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),Z2869,Z4029⟩,⟨(R (R Z943 u3 3) u27 27),Z2221,(R u124 Z3301 124),(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨Z290,(R u121 Z1279 121),Z2486,Z3689⟩,⟨(R (R Z519 u3 3) u27 27),Z1727,Z2722,Z3940⟩,⟨Z787,Z2028,(R u57 Z2923 57),Z4072⟩,⟨Z1024,(R u124 Z2259 124),Z3331,Z1024⟩⟩,⟨⟨(R u7 Z344 7),Z1447,Z2560,Z3760⟩,⟨(R Z621 u5 5),(R Z1760 u97 97),Z2776,Z3976⟩,⟨(R u65 Z851 65),(R u121 Z2093 121),(R u63 (R u57 Z3011 57) 63),Z4138⟩,⟨Z1121,Z2330,Z3424,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1187,Z2373,Z3564⟩,⟨Z443,(R u30 Z1516 30),Z2646,Z3826⟩,⟨(R Z703 u94 94),Z1865,(R u63 Z2817 63),Z4011⟩,⟨Z902,Z2152,(R (R (R Z3206 u94 94) u122 122) u125 125),Z902⟩⟩,⟨⟨(R Z163 u3 3),Z1222,Z2435,Z3645⟩,⟨Z479,(R u30 Z1609 30),(R u124 Z2681 124),Z3876⟩,⟨(R u71 Z751 71),(R u101 Z1934 101),(R Z2884 u64 64),(R (R Z4035 u27 27) u91 91)⟩,⟨(R (R Z964 u67 67) u91 91),Z2228,Z3306,(R (R Z964 u67 67) u91 91)⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1305 30),(R u57 Z2493 57),Z3710⟩,⟨(R (R Z544 u67 67) u91 91),(R Z1734 u33 33),(R u101 Z2745 101),Z3944⟩,⟨Z798,Z2054,(R u57 Z2927 57),Z4077⟩,⟨Z1058,(R u124 Z2265 124),Z3337,Z1058⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1496 u94 94) u125 125),(R Z2566 u58 58),Z3764⟩,⟨Z644,Z1773,Z2786,Z3984⟩,⟨Z864,(R u121 Z2106 121),(R u124 Z3083 124),Z4143⟩,⟨(R Z1127 u94 94),Z2341,Z3434,(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1151,Z2358,Z3470⟩,⟨Z386,(R u30 Z1502 30),(R Z2591 u122 122),Z3782⟩,⟨Z680,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2794,Z3994⟩,⟨Z877,Z2124,(R u124 (R u92 Z3097 92) 124),Z4151⟩⟩,⟨⟨Z87,Z1197,Z2378,Z3610⟩,⟨Z454,(R u63 Z1557 63),Z2653,Z3831⟩,⟨(R u7 Z723 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2853 u103 103) u127 127),Z4018⟩,⟨Z908,(R Z2169 u122 122),(R u63 Z3230 63),Z908⟩⟩,⟨⟨Z186,Z1235,(R Z2456 u64 64),Z3658⟩,⟨Z488,Z1642,(R u124 Z2688 124),Z3881⟩,⟨Z771,(R u101 Z1939 101),Z2909,(R (R Z4044 u27 27) u91 91)⟩,⟨Z986,Z2238,Z3317,Z986⟩⟩,⟨⟨(R u71 Z330 71),(R u124 (R u92 Z1433 92) 124),(R u121 Z2523 121),Z3719⟩,⟨(R Z571 u28 28),Z1752,Z2758,Z3960⟩,⟨(R u1 Z814 1),(R Z2060 u103 103),(R u121 Z2938 121),Z4109⟩,⟨Z1076,(R u101 Z2307 101),Z3380,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1169 71),Z2365,Z3510⟩,⟨(R u65 Z421 65),(R u30 Z1506 30),Z2615,Z3789⟩,⟨Z687,Z1822,Z2798,(R (R Z4000 u27 27) u91 91)⟩,⟨Z884,(R Z2138 u58 58),(R u63 (R u57 Z3116 57) 63),Z4158⟩⟩,⟨⟨Z155,Z1202,Z2383,Z3616⟩,⟨Z460,(R u63 Z1569 63),Z2663,Z3854⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2859,Z4026⟩,⟨Z917,Z2218,(R (R u63 Z3234 63) u64 64),Z917⟩⟩,⟨⟨(R Z191 u67 67),(R u121 Z1268 121),Z2482,Z3666⟩,⟨Z497,Z1723,(R u124 Z2693 124),Z3885⟩,⟨Z777,Z2011,(R u57 Z2920 57),Z4067⟩,⟨(R u92 Z1001 92),(R u124 Z2252 124),Z3324,(R u92 Z1001 92)⟩⟩,⟨⟨(R u7 Z339 7),(R u124 (R u92 Z1439 92) 124),(R Z2537 u97 97),Z3756⟩,⟨Z594,Z1756,Z2767,Z3964⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u125 125),Z4134⟩,⟨Z1105,(R u101 Z2320 101),Z3386,Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1175 71),Z2370,Z3528⟩,⟨(R u65 Z431 65),(R u30 Z1513 30),Z2643,Z3803⟩,⟨(R Z699 u94 94),Z1844,(R u63 Z2808 63),Z4008⟩,⟨Z895,Z2144,(R (R Z3179 u58 58) u64 64),Z895⟩⟩,⟨⟨Z159,Z1212,(R (R Z2432 u103 103) u127 127),Z3620⟩,⟨Z476,(R (R Z1604 u91 91) u127 127),Z2676,Z3873⟩,⟨(R u71 Z746 71),(R u37 Z1911 37),(R Z2880 u64 64),Z4030⟩,⟨Z944,Z2223,(R u124 Z3302 124),Z944⟩⟩,⟨⟨Z292,(R u121 Z1280 121),Z2487,Z3690⟩,⟨Z523,Z1728,(R u101 Z2729 101),Z3941⟩,⟨Z795,Z2029,(R u57 Z2924 57),Z4073⟩,⟨(R Z1044 u5 5),(R u124 Z2261 124),Z3333,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z362 71),Z1473,(R Z2562 u58 58),Z3761⟩,⟨Z628,(R Z1761 u97 97),Z2781,Z3980⟩,⟨(R u65 Z853 65),(R u121 Z2096 121),(R u124 (R u121 Z3027 121) 124),Z4140⟩,⟨(R Z1123 u94 94),Z2332,Z3425,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1189,Z2374,Z3568⟩,⟨Z444,(R u30 Z1517 30),Z2647,Z3827⟩,⟨(R Z704 u94 94),Z1866,(R u63 Z2821 63),Z4012⟩,⟨Z903,(R Z2164 u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125),Z903⟩⟩,⟨⟨(R Z164 u3 3),Z1223,Z2437,Z3651⟩,⟨Z483,(R (R Z1631 u28 28) u64 64),(R u124 Z2682 124),Z3877⟩,⟨Z754,(R u101 Z1935 101),(R Z2885 u64 64),(R (R Z4038 u27 27) u91 91)⟩,⟨(R (R Z967 u67 67) u91 91),Z2230,(R u124 Z3307 124),(R (R Z967 u67 67) u91 91)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3712⟩,⟨(R (R Z545 u67 67) u91 91),(R Z1735 u33 33),(R Z2748 u125 125),Z3945⟩,⟨Z799,Z2055,(R u57 Z2928 57),Z4105⟩,⟨Z1064,(R u124 Z2266 124),Z3339,Z1064⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1497 u94 94) u125 125),(R Z2567 u58 58),Z3775⟩,⟨(R Z647 u69 69),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2788,Z3987⟩,⟨Z866,(R u121 Z2109 121),(R u124 Z3084 124),Z4145⟩,⟨(R Z1128 u94 94),Z2342,Z3436,(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1161 71),Z2359,Z3500⟩,⟨(R u1 Z389 1),(R u30 Z1503 30),(R Z2592 u122 122),Z3783⟩,⟨Z682,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2795,Z3995⟩,⟨Z878,Z2126,(R u124 (R Z3099 u122 122) 124),Z4153⟩⟩,⟨⟨Z141,Z1199,Z2379,Z3613⟩,⟨Z455,(R u63 Z1562 63),Z2654,Z3832⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),(R (R Z2856 u103 103) u127 127),Z4019⟩,⟨Z909,Z2191,(R u63 Z3231 63),Z909⟩⟩,⟨⟨Z187,(R u57 Z1244 57),(R Z2458 u64 64),Z3660⟩,⟨Z490,(R u92 Z1650 92),Z2689,Z3882⟩,⟨Z774,(R u101 Z1940 101),Z2910,(R (R Z4045 u27 27) u91 91)⟩,⟨(R Z992 u28 28),Z2241,Z3319,(R Z992 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u124 (R u92 Z1435 92) 124),(R u121 Z2525 121),Z3722⟩,⟨(R Z572 u28 28),Z1753,Z2764,Z3961⟩,⟨(R u1 Z817 1),(R Z2061 u103 103),(R u121 Z2942 121),Z4110⟩,⟨(R u30 Z1087 30),(R u101 Z2311 101),Z3382,(R u30 Z1087 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1171 71),Z2367,Z3512⟩,⟨(R u65 Z422 65),(R u30 Z1507 30),Z2616,Z3791⟩,⟨Z691,Z1831,Z2799,Z4001⟩,⟨Z891,(R Z2140 u58 58),(R u63 (R u57 Z3117 57) 63),Z4160⟩⟩,⟨⟨Z156,Z1205,(R u63 Z2385 63),Z3617⟩,⟨Z467,(R Z1574 u27 27),Z2666,Z3861⟩,⟨(R u71 Z740 71),(R u37 Z1906 37),Z2863,Z4027⟩,⟨Z921,Z2219,(R (R u63 Z3235 63) u64 64),Z921⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1270 121),Z2483,Z3668⟩,⟨Z500,Z1724,Z2696,Z3886⟩,⟨Z778,Z2022,(R u57 Z2921 57),Z4070⟩,⟨Z1019,(R u124 Z2255 124),Z3327,Z1019⟩⟩,⟨⟨(R u7 Z340 7),(R u124 (R u92 Z1440 92) 124),Z2551,Z3758⟩,⟨Z599,Z1757,Z2768,Z3972⟩,⟨(R u65 Z847 65),(R u57 Z2074 57),Z2999,Z4135⟩,⟨Z1109,(R Z2325 u125 125),Z3388,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1177,Z2371,Z3540⟩,⟨Z436,(R u30 Z1514 30),Z2644,Z3816⟩,⟨(R Z701 u94 94),Z1850,(R u63 Z2811 63),Z4009⟩,⟨Z897,Z2145,Z3198,Z897⟩⟩,⟨⟨Z160,Z1217,(R (R Z2433 u103 103) u127 127),Z3632⟩,⟨Z477,Z1606,Z2677,Z3874⟩,⟨(R u71 Z748 71),(R u101 Z1932 101),(R Z2881 u64 64),Z4032⟩,⟨Z947,Z2224,(R u124 Z3303 124),Z947⟩⟩,⟨⟨Z293,Z1288,Z2488,Z3696⟩,⟨(R (R Z540 u67 67) u91 91),Z1729,(R u101 Z2736 101),Z3942⟩,⟨Z796,Z2031,(R u57 Z2925 57),Z4074⟩,⟨Z1051,(R u124 Z2263 124),Z3335,Z1051⟩⟩,⟨⟨(R u71 Z364 71),Z1487,(R Z2563 u58 58),Z3762⟩,⟨Z631,(R Z1763 u97 97),Z2783,Z3981⟩,⟨(R u65 Z856 65),(R u121 Z2100 121),(R u124 (R u121 Z3028 121) 124),Z4141⟩,⟨(R Z1124 u94 94),Z2333,Z3432,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1191,Z2375,Z3569⟩,⟨Z450,(R u30 Z1518 30),Z2648,Z3828⟩,⟨(R u7 Z710 7),Z1868,(R u63 Z2824 63),Z4013⟩,⟨Z904,(R Z2166 u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125),Z904⟩⟩,⟨⟨Z182,Z1224,Z2440,Z3653⟩,⟨Z484,(R u92 Z1637 92),(R u124 Z2684 124),Z3878⟩,⟨Z758,(R u101 Z1936 101),Z2887,(R (R Z4041 u27 27) u91 91)⟩,⟨(R (R Z968 u67 67) u91 91),Z2232,(R u124 Z3308 124),(R (R Z968 u67 67) u91 91)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u92 Z1316 92),(R u57 Z2503 57),Z3713⟩,⟨Z546,Z1749,Z2753,Z3951⟩,⟨Z800,Z2056,(R (R u57 Z2929 57) u58 58),Z4106⟩,⟨Z1067,(R u124 Z2269 124),Z3351,Z1067⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1498 u94 94) u125 125),Z2580,Z3776⟩,⟨(R Z651 u69 69),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2790,Z3991⟩,⟨Z868,(R Z2112 u97 97),(R u124 (R u92 Z3085 92) 124),Z4147⟩,⟨Z1129,Z2343,Z3439,Z1129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
