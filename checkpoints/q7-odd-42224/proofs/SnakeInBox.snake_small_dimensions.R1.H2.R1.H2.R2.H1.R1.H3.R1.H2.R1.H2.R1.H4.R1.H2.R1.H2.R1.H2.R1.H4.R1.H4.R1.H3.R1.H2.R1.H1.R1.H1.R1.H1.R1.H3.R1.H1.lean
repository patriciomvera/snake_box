import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s898171 : Store4 := (node (node (node (node (node (lf 155653) (lf 9224218816401005428890) (lf 141304358772929) (lf 155653)) (node (lf 29138736029701) (lf 1613893) (lf 15033491552) (lf 29138736029701)) (node (lf 53328528777241) (lf 68725987057749) (lf 1884212) (lf 53328528777241)) (node (lf 97318390292645) (lf 16846282987) (lf 2080982) (lf 97318390292645))) (node (node (lf 13221568645) (lf 103916399599773) (lf 3408153) (lf 13221568645)) (node (lf 7895918115861830975622) (lf 1794253) (lf 10201464856) (lf 7895918115861830975622)) (node (lf 123708011454617) (lf 123710025195735) (lf 13893058618) (lf 123708011454617)) (node (lf 12819226795) (lf 140203773485287) (lf 12819226795) (lf 12819226795))) (node (node (lf 10268778629) (lf 140200686117047) (lf 3162443) (lf 10268778629)) (node (lf 120407194837147) (lf 1712335) (lf 11274715176) (lf 120407194837147)) (node (lf 125905692598437) (lf 141302345474265) (lf 17047224384) (lf 125905692598437)) (node (lf 106114751733905) (lf 16980549861) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 927837191354318982) (lf 141300197744825) (lf 3441021) (lf 927837191354318982)) (node (lf 8117414157133615939732) (lf 999917878962077846) (lf 12215222316) (lf 8117414157133615939732)) (node (lf 6789194545579406164104) (lf 1099008066820260004) (lf 917583) (lf 6789194545579406164104)) (node (lf 855785096552431766) (lf 9445872513900345131196) (lf 855785096552431766) (lf 855785096552431766)))) (node (node (node (lf 1597573) (lf 35738222026797) (lf 3252619) (lf 1597573)) (node (lf 86321931657349) (lf 15369543813) (lf 2080903) (lf 86321931657349)) (node (lf 123705863954589) (lf 139103322218715) (lf 1597622) (lf 123705863954589)) (node (lf 130303739125901) (lf 68727060930661) (lf 138553498501216) (lf 130303739125901))) (node (node (lf 73735) (lf 139101174472861) (lf 3375413) (lf 73735)) (node (lf 1261025489527685140) (lf 1925339) (lf 12215091228) (lf 1261025489527685140)) (node (lf 11476983971) (lf 140202699612375) (lf 125356808634426) (lf 11476983971)) (node (lf 16040583343) (lf 7584194641) (lf 16040583343) (lf 16040583343))) (node (node (lf 11342585993) (lf 105015911309471) (lf 3490133) (lf 11342585993)) (node (lf 981871590655615122) (lf 15101206733) (lf 11274838056) (lf 981871590655615122)) (node (lf 1026913085091496068) (lf 8302034753247350751392) (lf 15033983072) (lf 1026913085091496068)) (node (lf 12550824099) (lf 16980598971) (lf 12550824099) (lf 12550824099))) (node (node (lf 11879456905) (lf 141300197630113) (lf 10201653272) (lf 11879456905)) (node (lf 4228112407) (lf 14564384921) (lf 13892943916) (lf 4228112407)) (node (lf 828759099802173576) (lf 1099008066820014244) (lf 2080975) (lf 828759099802173576)) (node (lf 101717107875993) (lf 9445872510601273245884) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 1597603) (lf 68723570860085) (lf 3514795) (lf 1597603)) (node (lf 1252017190627065862) (lf 972891882010476680) (lf 102264782405656) (lf 1252017190627065862)) (node (lf 88521223381137) (lf 123709890863261) (lf 15033876576) (lf 88521223381137)) (node (lf 6936768500368374268044) (lf 139104127639725) (lf 17047519332) (lf 6936768500368374268044))) (node (node (lf 1368199) (lf 35738356244527) (lf 3506485) (lf 1368199)) (node (lf 6789122479188201341064) (lf 14027432133) (lf 14362574876) (lf 6789122479188201341064)) (node (lf 29140078370853) (lf 1585320401457348640) (lf 17047175226) (lf 29140078370853)) (node (lf 62126769446957) (lf 2007219) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 95117487743109) (lf 140200551833775) (lf 3514795) (lf 95117487743109)) (node (lf 121506572230805) (lf 14698602707) (lf 11274977320) (lf 121506572230805)) (node (lf 127005875314855) (lf 15504023779) (lf 16913031292) (lf 127005875314855)) (node (lf 169328347742228) (lf 16846250171) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 10134659219) (lf 9445602264933595480224) (lf 1491079) (lf 10134659219)) (node (lf 10671579287) (lf 14832853203) (lf 15436447788) (lf 10671579287)) (node (lf 102815948431523) (lf 130857387475110) (lf 917588) (lf 102815948431523)) (node (lf 105565532782744) (lf 140203773386943) (lf 105565532782744) (lf 105565532782744)))) (node (node (node (lf 4630585349) (lf 68723570810925) (lf 3162383) (lf 4630585349)) (node (lf 118209782161559) (lf 118761216049288) (lf 14362542104) (lf 118209782161559)) (node (lf 123705863938193) (lf 1135030266232520860) (lf 16912924796) (lf 123705863938193)) (node (lf 8707709976289488437388) (lf 139104127393965) (lf 16912449648) (lf 8707709976289488437388))) (node (node (lf 9740061023700435124228) (lf 106115691405471) (lf 3440961) (lf 9740061023700435124228)) (node (lf 7969822190145161576584) (lf 15906611405) (lf 10469900316) (lf 7969822190145161576584)) (node (lf 95119098552483) (lf 123710025212113) (lf 125357211287616) (lf 95119098552483)) (node (lf 106114751783081) (lf 1859795) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 9961593105864873607174) (lf 1581121) (lf 3187075) (lf 9961593105864873607174)) (node (lf 121506572181645) (lf 186922681532436) (lf 15436415016) (lf 121506572181645)) (node (lf 1384489) (lf 15772442787) (lf 1753167) (lf 1384489)) (node (lf 7010591510958326464662) (lf 208915598770236) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 1220629) (lf 1614019) (lf 1695879) (lf 1220629)) (node (lf 14966841503) (lf 9224371956933029675162) (lf 1490996) (lf 14966841503)) (node (lf 1053944579064422562) (lf 827433) (lf 15302574180) (lf 1053944579064422562)) (node (lf 7010609527555859234970) (lf 1153061708313116862) (lf 7010609527555859234970) (lf 7010609527555859234970))))) (node (node (node (node (lf 9518817198302440767492) (lf 9224227823600260169882) (lf 141304291885280) (lf 9518817198302440767492)) (node (lf 46732801155093) (lf 11953940561512599404548) (lf 1884295) (lf 46732801155093)) (node (lf 35736342700049) (lf 53332555767837) (lf 917556) (lf 35736342700049)) (node (lf 97318390292621) (lf 9224444023324234498218) (lf 125359358771296) (lf 97318390292621))) (node (node (lf 11074183301) (lf 139100906021037) (lf 3490073) (lf 11074183301)) (node (lf 1253401) (lf 1925325) (lf 17046896664) (lf 1253401)) (node (lf 123708011454609) (lf 140202833862875) (lf 12482936890) (lf 123708011454609)) (node (lf 16040452267) (lf 140203773452463) (lf 16040452267) (lf 16040452267))) (node (node (lf 11342520453) (lf 140200686117039) (lf 3244363) (lf 11342520453)) (node (lf 102814874558611) (lf 1695943) (lf 12215189544) (lf 102814874558611)) (node (lf 125905424130181) (lf 123709890896033) (lf 688195) (lf 125905424130181)) (node (lf 12550856883) (lf 17114833147) (lf 12550856883) (lf 12550856883))) (node (node (lf 3288473609) (lf 141300197728433) (lf 3506557) (lf 3288473609)) (node (lf 8117414157133615939724) (lf 999917328870719638) (lf 102266124582956) (lf 8117414157133615939724)) (node (lf 828759099802173604) (lf 1062975421309026468) (lf 1695856) (lf 828759099802173604)) (node (lf 855784546461073558) (lf 9445872513900345000124) (lf 855784546461073558) (lf 855784546461073558)))) (node (node (node (lf 1204359) (lf 68723839311931) (lf 3350935) (lf 1204359)) (node (lf 83572884127876) (lf 1026932878448541828) (lf 92369177608216) (lf 83572884127876)) (node (lf 106113677910169) (lf 123709890977949) (lf 1695926) (lf 106113677910169)) (node (lf 130304007577741) (lf 68727060930605) (lf 17047486560) (lf 130304007577741))) (node (node (lf 188423) (lf 864795044787617948) (lf 3391797) (lf 188423)) (node (lf 1261021641035644936) (lf 1053962173398220994) (lf 102265050841116) (lf 1261021641035644936)) (node (lf 8338730055520019054755) (lf 140202699579551) (lf 15436562490) (lf 8338730055520019054755)) (node (lf 1450033) (lf 2056437) (lf 1450033) (lf 1450033))) (node (node (lf 11342651529) (lf 140200551866551) (lf 3539285) (lf 11342651529)) (node (lf 981886983952621714) (lf 14027432081) (lf 13087604776) (lf 981886983952621714)) (node (lf 100616656707747) (lf 9445746397716005191840) (lf 15302418532) (lf 100616656707747)) (node (lf 12550824083) (lf 17114816747) (lf 12550824083) (lf 12550824083))) (node (node (lf 11879587985) (lf 7121298999747529801888) (lf 11274616839) (lf 11879587985)) (node (lf 10805829783) (lf 15101272217) (lf 11543412780) (lf 10805829783)) (node (lf 828759099802157192) (lf 130857387704518) (lf 1753172) (lf 828759099802157192)) (node (lf 106115288604825) (lf 141304358887615) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 873787397950718084) (lf 35738221977645) (lf 3547567) (lf 873787397950718084)) (node (lf 100615582834835) (lf 114362498449544) (lf 105563317338136) (lf 100615582834835)) (node (lf 106113677893785) (lf 139103322218653) (lf 15302312036) (lf 106113677893785)) (node (lf 8707709976289488486564) (lf 139104127590605) (lf 1884272) (lf 8707709976289488486564))) (node (node (lf 1630343) (lf 35738356244511) (lf 3522869) (lf 1630343)) (node (lf 7969714099905612644488) (lf 14832771277) (lf 123155772080156) (lf 7969714099905612644488)) (node (lf 29139809902597) (lf 1585320401457250336) (lf 13087801408) (lf 29139809902597)) (node (lf 62126769446953) (lf 2056419) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 95118293082253) (lf 140200551833759) (lf 3285391) (lf 95118293082253)) (node (lf 121506572230797) (lf 14430134419) (lf 14362673192) (lf 121506572230797)) (node (lf 127005875298467) (lf 15369789603) (lf 2080963) (lf 127005875298467)) (node (lf 1387141674136010772) (lf 16846119099) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 10403094675) (lf 9445602264933327044768) (lf 12483354682) (lf 10403094675)) (node (lf 12819095707) (lf 16846135515) (lf 11543642156) (lf 12819095707)) (node (lf 129205167038635) (lf 1071983720075411622) (lf 16912449620) (lf 129205167038635)) (node (lf 1531963) (lf 1153061709118554334) (lf 1531963) (lf 1531963)))) (node (node (node (lf 4630814725) (lf 68723570810909) (lf 3260687) (lf 4630814725)) (node (lf 118209782145171) (lf 12175328519692063703106) (lf 123155503644696) (lf 118209782145171)) (node (lf 123708011454621) (lf 1135028616763637916) (lf 2080950) (lf 123708011454621)) (node (lf 4228259887) (lf 1135037413930598604) (lf 2080880) (lf 4228259887))) (node (node (lf 92918464454789) (lf 140200686117051) (lf 3547567) (lf 92918464454789)) (node (lf 7969822190145161560200) (lf 14832738445) (lf 138548935098396) (lf 7969822190145161560200)) (node (lf 125905424130211) (lf 141302345490653) (lf 15436611648) (lf 125905424130211)) (node (lf 106114751766697) (lf 1859763) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1302673) (lf 1441187619047702576) (lf 3375485) (lf 1302673)) (node (lf 121508719730837) (lf 999917878962176198) (lf 11275206696) (lf 121508719730837)) (node (lf 2751766537) (lf 1876069) (lf 1753295) (lf 2751766537)) (node (lf 855785096552530086) (lf 208915598639164) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 29138736029715) (lf 1630403) (lf 688135) (lf 29138736029715)) (node (lf 8191210140627843104918) (lf 1810525) (lf 12885426228) (lf 8191210140627843104918)) (node (lf 1417261) (lf 925737) (lf 1884374) (lf 1417261)) (node (lf 9224227824150620029098) (lf 1148555359906676926) (lf 9224227824150620029098) (lf 9224227824150620029098))))) (node (node (node (node (lf 1106053) (lf 1548349) (lf 3187075) (lf 1106053)) (node (lf 46732801187861) (lf 15369609413) (lf 1106032) (lf 46732801187861)) (node (lf 53330676293657) (lf 68725987057693) (lf 12483739706) (lf 53330676293657)) (node (lf 95119232770189) (lf 1941613) (lf 15436873824) (lf 95119232770189))) (node (node (lf 13221666949) (lf 139100906021021) (lf 3522841) (lf 13221666949)) (node (lf 13745439023113) (lf 1794255) (lf 92369446043676) (lf 13745439023113)) (node (lf 11208532131) (lf 140202833862871) (lf 14362820666) (lf 11208532131)) (node (lf 12819226791) (lf 1076488969238724782) (lf 12819226791) (lf 12819226791))) (node (node (lf 92919001391241) (lf 140200686117023) (lf 3391829) (lf 92919001391241)) (node (lf 120409073885339) (lf 1827023) (lf 102265856147496) (lf 120409073885339)) (node (lf 125905692565637) (lf 141302345474209) (lf 1597524) (lf 125905692565637)) (node (lf 12282388643) (lf 16980599019) (lf 12282388643) (lf 12282388643))) (node (node (lf 14026940557) (lf 106115288670369) (lf 3539325) (lf 14026940557)) (node (lf 8117414155484147122316) (lf 15101272279) (lf 105564659515436) (lf 8117414155484147122316)) (node (lf 792726454291169416) (lf 1099004218327990436) (lf 16913129596) (lf 792726454291169416)) (node (lf 106115288719529) (lf 9445872513899808129212) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1335431) (lf 33539064504365) (lf 3416479) (lf 1335431)) (node (lf 85771907383428) (lf 15503909063) (lf 94568200896536) (lf 85771907383428)) (node (lf 123705863954585) (lf 139103053766813) (lf 1491028) (lf 123705863954585)) (node (lf 130304812884133) (lf 139104127639781) (lf 15436906596) (lf 130304812884133))) (node (node (lf 1122439) (lf 1135011022429847708) (lf 3424565) (lf 1122439)) (node (lf 1261025489527668744) (lf 6241755205) (lf 105563585773596) (lf 1261025489527668744)) (node (lf 1351717) (lf 9371954918371161129118) (lf 12483166266) (lf 1351717)) (node (lf 35737416622121) (lf 2007267) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 9887797112474236461060) (lf 140200551866543) (lf 3408225) (lf 9887797112474236461060)) (node (lf 1286173) (lf 123709085556881) (lf 11274936360) (lf 1286173)) (node (lf 127004935774371) (lf 9445746397716005126304) (lf 1884355) (lf 127004935774371)) (node (lf 169328817643556) (lf 17114816731) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 14027202705) (lf 9445602264933595545776) (lf 11275395112) (lf 14027202705)) (node (lf 12819112095) (lf 1794139) (lf 14362705964) (lf 12819112095)) (node (lf 58827831877675) (lf 130857387704486) (lf 15301640276) (lf 58827831877675)) (node (lf 105565532897432) (lf 141304358756543) (lf 105565532897432) (lf 105565532897432)))) (node (node (node (lf 1089541) (lf 35738221977629) (lf 3178761) (lf 1089541)) (node (lf 100615985504407) (lf 118760544960648) (lf 13087473688) (lf 100615985504407)) (node (lf 123705863938201) (lf 139103053652125) (lf 1884342) (lf 123705863938201)) (node (lf 8707709976289488486540) (lf 139104127590573) (lf 16913318012) (lf 8707709976289488486540))) (node (node (lf 22541666164741) (lf 106115691405495) (lf 3359035) (lf 22541666164741)) (node (lf 7969822190145161576596) (lf 15906513101) (lf 125354795368476) (lf 7969822190145161576596)) (node (lf 55528894308389) (lf 1585320401323032608) (lf 12885590080) (lf 55528894308389)) (node (lf 97318524526761) (lf 2056403) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 95118293049477) (lf 9371810785588483047582) (lf 3482023) (lf 95118293049477)) (node (lf 121506840682645) (lf 186923151433796) (lf 123156577386536) (lf 121506840682645)) (node (lf 127005875364007) (lf 15772475619) (lf 688207) (lf 127005875364007)) (node (lf 105015777091751) (lf 2072701) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 10403111059) (lf 9445602263833815416992) (lf 12886007872) (lf 10403111059)) (node (lf 12819095703) (lf 14832853147) (lf 138550008840236) (lf 12819095703)) (node (lf 129205167022243) (lf 925797) (lf 2080852) (lf 129205167022243)) (node (lf 1414164371881811994) (lf 1153061709118554302) (lf 1414164371881811994) (lf 1414164371881811994)))) (node (node (node (lf 10000343173) (lf 106115557187757) (lf 3326223) (lf 10000343173)) (node (lf 118209782210711) (lf 1695949) (lf 125354526933016) (lf 118209782210711)) (node (lf 106113677861009) (lf 1135030266232406172) (lf 105565599039546) (lf 106113677861009)) (node (lf 12819243183) (lf 1067481769849749676) (lf 17047715964) (lf 12819243183))) (node (node (lf 9731907717) (lf 106115691372719) (lf 3178821) (lf 9731907717)) (node (lf 1269787) (lf 663631) (lf 17046929436) (lf 1269787)) (node (lf 125905692565667) (lf 123710025212065) (lf 12885819456) (lf 125905692565667)) (node (lf 97318390276241) (lf 1728691) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1433745) (lf 1441187619047702560) (lf 3391869) (lf 1433745)) (node (lf 121508719730829) (lf 999917878962176150) (lf 138549740404776) (lf 121508719730829)) (node (lf 3288670217) (lf 7315693637) (lf 15033172047) (lf 3288670217)) (node (lf 855785096552530070) (lf 1711436585126035516) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 29139004497941) (lf 1728707) (lf 1106004) (lf 29139004497941)) (node (lf 1318945) (lf 68725987057755) (lf 1753140) (lf 1318945)) (node (lf 90673421238059478307651620) (lf 16040960235) (lf 1753200) (lf 90673421238059478307651620)) (node (lf 9224227824150620029082) (lf 141304359002337) (lf 9224227824150620029082) (lf 9224227824150620029082))))) (node (node (node (node (lf 1335429) (lf 35738222026805) (lf 3227907) (lf 1335429)) (node (lf 86321931657363) (lf 13758931077) (lf 16912539772) (lf 86321931657363)) (node (lf 106113677910173) (lf 68725718556701) (lf 12886392896) (lf 106113677910173)) (node (lf 130303739125925) (lf 68727060930667) (lf 15033303136) (lf 130303739125925))) (node (node (lf 7231862348606289805445) (lf 106115557073053) (lf 3457325) (lf 7231862348606289805445)) (node (lf 18143619768329) (lf 1794243) (lf 94568469331996) (lf 18143619768329)) (node (lf 11476967587) (lf 140202833862815) (lf 123157785346106) (lf 11476967587)) (node (lf 16040452263) (lf 1144045712696787118) (lf 16040452263) (lf 16040452263))) (node (node (lf 10268844169) (lf 105015911309487) (lf 3424597) (lf 10268844169)) (node (lf 837756402579759250) (lf 1958095) (lf 105564391079976) (lf 837756402579759250)) (node (lf 774711505958748292) (lf 9445746397716005191888) (lf 1753283) (lf 774711505958748292)) (node (lf 12282388627) (lf 16980599003) (lf 12282388627) (lf 12282388627))) (node (node (lf 10805715081) (lf 141300197695665) (lf 3383707) (lf 10805715081)) (node (lf 8117414157133615890572) (lf 123709622509721) (lf 13087637548) (lf 8117414157133615890572)) (node (lf 828755251310133384) (lf 9003074083391570215076) (lf 2080847) (lf 828755251310133384)) (node (lf 106115288719513) (lf 9335178535360133824700) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 1597587) (lf 33539064504349) (lf 3449251) (lf 1597587)) (node (lf 1237015) (lf 118761216065732) (lf 12215058456) (lf 1237015)) (node (lf 123708011454623) (lf 139103322218701) (lf 1753270) (lf 123708011454623)) (node (lf 130303739076749) (lf 130307900350637) (lf 15301738596) (lf 130303739076749))) (node (node (lf 1237127) (lf 1564735) (lf 3473717) (lf 1237127)) (node (lf 119309428007061) (lf 7315628109) (lf 10469670940) (lf 119309428007061)) (node (lf 29139809902627) (lf 1843297) (lf 138550948364346) (lf 29139809902627)) (node (lf 35737416605737) (lf 2007251) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 86321394720901) (lf 140200551866527) (lf 3490145) (lf 86321394720901)) (node (lf 121506840682651) (lf 15101206673) (lf 13892911144) (lf 121506840682651)) (node (lf 100617059377319) (lf 9445746397715736690848) (lf 1597552) (lf 100617059377319)) (node (lf 169328817643540) (lf 17114816699) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 7674638256168252833928) (lf 9445602264933595545760) (lf 11543830572) (lf 7674638256168252833928)) (node (lf 14966595743) (lf 14967087323) (lf 125355869110316) (lf 14966595743)) (node (lf 102816082665643) (lf 127008761233574) (lf 1884244) (lf 102816082665643)) (node (lf 101717040758936) (lf 140204578693311) (lf 101717040758936) (lf 101717040758936)))) (node (node (node (lf 2483101701) (lf 68723839311925) (lf 3178765) (lf 2483101701)) (node (lf 118208171548823) (lf 118761216065672) (lf 13892780056) (lf 118208171548823)) (node (lf 106113677893777) (lf 1135030266232520908) (lf 1491056) (lf 106113677893777)) (node (lf 8707709974640019669132) (lf 130307497500845) (lf 2080998) (lf 8707709974640019669132))) (node (node (lf 22541666230281) (lf 106115691405487) (lf 3408193) (lf 22541666230281)) (node (lf 7969822186296669536392) (lf 14832738501) (lf 15436316700) (lf 7969822186296669536392)) (node (lf 55528894341157) (lf 123710025212121) (lf 14362869824) (lf 55528894341157)) (node (lf 106114751783085) (lf 2056371) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 112711552966797) (lf 9371806279240076607646) (lf 3449251) (lf 112711552966797)) (node (lf 121506840682637) (lf 186923151433748) (lf 125355600674856) (lf 121506840682637)) (node (lf 8486285992611741450374) (lf 15504007331) (lf 1695828) (lf 8486285992611741450374)) (node (lf 105015642742935) (lf 208915598770268) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 12013756563) (lf 565315) (lf 1597575) (lf 12013756563)) (node (lf 14966579351) (lf 14967070875) (lf 17047060524) (lf 14966579351)) (node (lf 1053937981860438178) (lf 7584129065) (lf 15034138720) (lf 1053937981860438178)) (node (lf 105015911211163) (lf 1153061709118423230) (lf 105015911211163) (lf 105015911211163)))) (node (node (node (lf 11074084997) (lf 106115557187741) (lf 3277079) (lf 11074084997)) (node (lf 6715326495144419672198) (lf 1679555) (lf 15436283928) (lf 6715326495144419672198)) (node (lf 123705863905425) (lf 1826911) (lf 13087752250) (lf 123705863905425)) (node (lf 16040468655) (lf 1135037413930401964) (lf 16040468655) (lf 16040468655))) (node (node (lf 92919001325701) (lf 106115691372703) (lf 3342661) (lf 92919001325701)) (node (lf 102815008792731) (lf 778319) (lf 94569274638376) (lf 102815008792731)) (node (lf 95119098552453) (lf 123709890961617) (lf 138551351017536) (lf 95119098552453)) (node (lf 106114751766673) (lf 1126034062429536434) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1302663) (lf 1441187618913386528) (lf 3416479) (lf 1302663)) (node (lf 6936696433977169445004) (lf 972895731106496662) (lf 17047027752) (lf 6936696433977169445004)) (node (lf 97318121824393) (lf 1099008066820260036) (lf 1884367) (lf 97318121824393)) (node (lf 828762948696850582) (lf 9445872513900345131228) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 46731190542357) (lf 1859779) (lf 1753223) (lf 46731190542357)) (node (lf 35736342749209) (lf 53332555767885) (lf 15301640244) (lf 35736342749209)) (node (lf 90673421238059478307602444) (lf 15906726059) (lf 16913186940) (lf 90673421238059478307602444)) (node (lf 9224227824150619963546) (lf 141304359002305) (lf 9224227824150619963546) (lf 9224227824150619963546))))))
set_option maxRecDepth 524288 in
private def p898171 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16e431d81d303ba04c411a84c4812f025c0648202845b1004192834f05660b3c2d385aa8407130c0b3c37b0a2d037626585b70949032604b816701ba03240cfc4c702f70dec29e40c982f60f54200812103ce090413780c9076e077404c819f058e0b141fc419f82f60f542a38446819309040f38401024209bc13983f707ea0ce419b8327033e115c03480bb0172036c038822d075a032404681c30406001c0bb40dd812e059c328821905f6124c2458401048203741fb83cf063a124206ec3250931025e0b3865102f60f5404b80dd05aa12542498469092e09040f2833d07ee0edc1e785a703b60c440a7822d024609ba19ec33d064e09cc19fc1c10b990b560f482d50242090430d827303720cfc19c833708ad0cfe1fc83f7058e0edc1c081db02a20e9216ac1e90a6e14ec17383250132054416e83bd03bd01160f48045007e16e412981dd03b6024c2eb425384a2094c03042c1859e0d3a06ec40106820d1424981e908ea14cc29b853b02a2188a04bc167012e1004283409782ce194406e848f0a0e05ec1ea850f067e0d0c0f580970382011430d8275017608ec06d822c812f07ac1a182c105aa06e402585bf005e025c03045ab8bda0fda06ec651091e059c0bd8507024207ac06e81c103720bac22bc34f058a0c9c030802f005a02e206ec3d5024207ac1398275047608b406e84570a160b5222bc04500dd111e1e785a7062208b216ac1eb04e609d411d8243048a08b403080db05a90eb615185aa85ab00bc01680b082cf0bec0b3853d05aa0e7e1ba853885ab16c4263853b0a6e195c283416787aa05ec1cf82fb0ca208640b384a107160f74216846108ae111c0968137093a0da414082d482cf0f540bd839f053e0bec2d882190cc204b40b383ad03ce09041b48281056e0c5c15482a5079a0bbc1fd865b09b6121432c83a5033e069c0b145a38386087c0fe43ad82ce04b410c8369050219721b4c369075a0d8a0b3c137025a16c426b81eb0b42168c0a8804b02cd198617d821908590a7e14f82a7062d197e0f080310b72022400f80b08cbb145c32dc38b07ba118422b844705a90e7e15c839f05520c5a216c42d039916c610c842d0b610c76216822286330c7415083188cb305440ed85b90c33010c30c465782a2188232ac02f00660b8a329c47300c1194610c8083039e0bec04184148c17073c216c42d0c160f6a327c13902e20642326c1710255184e1d686128c97014c08880e68b9f07942e7432d85be0b84168832c8c93073c20ac41505ad191e10b85408b67020c05685b3039d191610381ce8c870f4430f464184220f6a31fc0830159108e0a785cf011e02a42118451086218d40b1429580960a5231ec30105ad18ee10881ce8c730c042c54239847202fc0fc4425837e06dc03044138826109231bc3990c4d110e04d81de8537110c14d4615820a02a22f9c3c30aa615a42f98615072618c2317c3750b2118561e185530ad216042f983b30756185426f83790c5d18561d985970c2a146a31ac12d03a118ce04182d88c6316441ba859a8c5f1644316c28506bd18ae2cb860f0a3518a60a581da8413082412d462780ae0662312c4510845088e10685b0823f088c0b98196821b043408f46238132077c05a80b9003a16e2310c3510b8d1026082840907b1187e0e1823503f9187615c837f0555032603982f50191186e08e81c103d609ca30cc14302cd05160a2813d00250c86190861785a20b6a25cc0fd04b912d625c837506f612d425284b706a212c42548615851a184e0a8836e8c230a34170444180d6067c0304405880a110414d460f81321762306c2070399182e22b84608c130fac1d3460784f209fc1b3460587620eac029860287d3115c22343e587ca0eac1f445f785d617da301c24700c202fc12481fc848f05bc12345fb82de17ea2dec3ff0b79180614682e2848f091c0fd45ff864e0fda127c505041a1382126c24d049e01821e4c3c9079e100a2fec32507ed16e60e285b88bf702fc03045f982e208022fbc115016517461e483cf0b3908de11b85d0836b06d403045f5849607722f9c3c5078e0aaa2f8c22907c517be109820709c517b6121824500c10cd618083348bd708d40ee45e9829e01822f3c41505b113d6109821709e917960a0816a8bc7072c0e480128bc30d441af45df89b20a3426945dd82a2059a215c1d3081b103421545db87860f7a2ecc28d05bd1036206843704bd175e0a580128bab09041fa45d384f209ec14a45d1847201822e7c14f08ab08f40f0419d8026052c0e281d881db06740768060884f115421345cd837201822e5c297052a0ac414545c986ea136a2e3c28d06dd16ee2dd84448b8b0f041ca83e08b8716a421b45458a8a004a2e0c51f08e6004a2dfc2eb024202e22dec3c307c11026204825e889f114422745bb88be11322dcc1c7002516de188830b055516d620984328b6710ac22f8420882b1044218411f823e018201cc0590072106422c8414883b014c0cc440b80b2102c20e45b182620732091c10f024601822d7c40f08c11046208844888bb06640ca812702f1102621b840788be1172001c0030812101a2d6c45f088916ae154831a881f103c21645a988be10aa2d3c3cb079a0aaa084c119021201822d2c227023609c22d1c58d06ea164a2d0c51306ea145a2cfc1b104b5) (ReplayFast.packedGroup 6 0x13a41ea80c9010a037625f80bb86f613ca042c1e7038206e40308095016200fc0af85b903b1017e12084f68043036417d802100be021405d83d5063206dc0df80dd040607cc07d810f04ca034a0b7c09d03b903ee1ea8319040602ec0df82fb01ba070c06a829d01f5049e1db83f681770bec05d808585e2098404284aa817702ec1ea820306320bec10e81c305e60c6c15c82bb032a05bc06a812304e2100407dc2a509790356017803103c503461db81da81770bec120823504c214c202fc021095a014617d82a48043036401080d5044e01440dd81b7037e037402f80bb058e0b142b4840107f102ee18882fb01760344200833481a303ec24280d100c103ee3208465087610cc31d8083024d03462a780fb0b3502ee08d81e704de10041a0833b09120344030405f80a206fc06e805f058e14842b48401079e0fd202fc051037e0374113805f08ee02ec239405f80a206dc0df80dd00be079c133831100c2060c28f853101f7169c2ff405f844e046c02881b7037e0374137840106820cec069805f01a2060c29840d381a601840e1802f00620762068c09501f6034405a40dd848212242b482d481a714843294051844e046c17d80510b4a09ac20081e503ce15a419a830b05f60604041831d025a068c298804101a611dc2db40d381a604b406680410c0a07fc2db80dd031204d4303854a834706640c885530c3906062488495017701042db4051845e089c08d82fb00a20844320845b08ca119c21d8435086607d431d80bd00f2020c06f80530176125c23482d48177079c13a8341017602d401680990ab60b52028c235044e0c2c17d852108e6147c16a805300a21244041831d025a066430e819080a308d4290847305aa0f5402840d581aa14f206bc1c30442009a06ac0d900d30dd429c837b0a7614dc32b84c68083070c013c3d102e607ea010c0d900d2008406a81bb004e0dec2364027837e06dc0dd83d5068a0a7c17d806105aa009c083834305d602540ee85b9011201040584027836e06fc1ea834500c20b54113829f0386009c301823905e60ecc1d5861d03020c5c15b83670c5d0356010806901b20bec06a802f0062035c1a184890482078206bc031005e070c11a81e281ab0084034822707aa0d1414f80d905f60354116834304d609b406480d7022e041c201806105d6053c0ed83b70b7204fc0cc81910c3a068c17783fa868707940f382eb824e020c305821106f61312093c37b0915008603483d5068a0a7c06c82fb024e12141a181bb036e06fc29684db00c20b54108810705d6182c21681e7012a01e409a85930162163c1a88020868703640348127044e08b41ea82fb06860324175434384d6079c175c52d05d6128219ec531066b0bac25142b38106182a116c22707aa0d1414f82fb04820b5408b80530a620844305842d00f204b406f819903220bd430e4127890a049a0a4c0830639049e1ea8227046a070c179831705760ae415b834505f603540dd81b7037e136c0308603020e02fc11c83b30756037c0c0807906ce0c7409a858e81ab0f54113823503860bcc18b82b905f6189c09680d504d6079409380790639049e06a8227062e0aec15c81950c4e049c159829f070208b419a8148863b10540e8406980d2147417d821107aa182c04185370a760c74249406987aa036423a8541004f08840e18345053e0f3c12581fb03fa180c17981710c3a033c06880d301860c5c00982b705660cd40c08069004d0cd60cc801f06850bc610d821109550bae04182110c150a7611d8401043a0a7419e40d5822e03541c0422d81be0664061814481b3141c06c82fb045a0a9408d84a8830706fc0db82270236018411b80bf03fe05cc0c185b701be003c004808a845b143c28d850908e2142c11642a584360216042860a853b10041e785fe84c31904232843b086612d4042863a84070a74152831a80a30bac06482cf008e01bc1a1805300a20bbc1a782610b7e02ec038808c81b3025c283820309c20f5414f831905f6089c28d851708e2144424780830c160b5c10884450892141422f845104761134231843107ae07441bd85a107520e1409684c306d20cd40dd82b701fa066418b80d906c5080e04b84e10a0e0bc40dd820285e3141c1ea80c905e20c64113845384d607ac101441b88a6106a178c2f108e20f541a285ab8bda146a178c3d5063203240df804700a601bc159831705e20bbc287851505d20ce222bc38503310e0618c8227068a0e04067810700c205bc0ffc1ff076e07e2223c199070a0f5a1c0c29f06320d8c1c083dd85720c5a1c0c345053e0c641b183170576037c2fd819486c70bd417980df00aa178a179c2f305ea07f21a2c29d054a0c5a1a1c06f0576014c18d428b84f20a2a116c2e504590cf62f68061036e09c219cc28d05b50cde1e882aa824305041a88362804307741d885b90cbe00841b2411383ba076c04a85e88193044c0908318812f025c064859a8473087c11c40c985f619441ea80c9012e165c19b8581063b0ba4146831d062e0bc417782da866f16c42458499091e0dd40a886210939032604b8651094603242a0431d856e0acc14740c9812e160404b84890aa6025c06481eb009616fc04c851a85ab08fc11e806081930bac09082fb04320e2c1ee8465087610cc10181e7013202e405a804100f2)) (q (ReplayFast.packedGroup 6 0x2ac014823106f60004041850280030dec12d837900020f042c7400186f208142f983df00b2140c0db8431082218cc01a80010a7a08a425a807f0b36161c2be82e500d100062f983df00b206dc2d484370862189427981af054e0a7c07f8103035a0824119800084b717cc1f183c106f2163a119c22f0aba159c2fe8558835f06bc27941ef84ea09c412081ee805300a4118c37b0a5900a601480ab86f61282048c59b07fa161a02cc3950b1d01160ca8189077d00de15e82bf066500d616b82ad05b100a60148083006900a615280350c8a00a4218803702061894056403586f6140a014c2070c8a192421885a906f20dec3128411086e0b6415681ad0ac2000407f823304b900060148059008a10f420f8157000200d404880aa835b06b4118825a854f081c08285b302ba0a7a152c37b0a7a0ffc2cd42a1872a0f041f341d9810619120c5c4cf0012004400781d8818308a425240738316109407380e300e60304004808a848f01cc045417f85ca0b6a0bec5c3039905b60048246809b05fc0be804d02da101420b402b8b86096a014c02b005202aa14fc645040e103214ec5c304b90a5628580110012003c101407f80fe0c0c16b427d86d60dbc0d380848447002413e41b781060a0c11181d1040a13a409a83e507c613bc1e283c7072600240db42838106073a0dbc00f002206da13fc3b905b508260d7820884fb004400785c0848f0044123427b87420daa13cc2210839017e0b8805f0021009e0e58027001d09de1e982f88347072c0e481a284d303141e9818084cf165c0a981f2849302fc12481fe84cb070c12583cf03f5098e01d806e84c308dc03080bf03fd095e0e4820082e7155c0b881730012091e007823c830b08840c2423f85d218aa009c485002508b6240822c843b121c10e420388e2080a0fcc47503f108f623e854483ef11fc0fb41f5890607d20f9c48903e5076623681d8836f11bc0db423988f208e20cec033033908e623b82aa80230044155400980120aaa007c00f0555004e2a78012845b1524009421d8aa2004a101c509002507e6299801283ef151c00941f58a9a004a0f9c553002507662658012836f139c00941a3854e004a0cec27b0025065613e8012832709e4009418984fe004a02cc45908320162089c1e9022506160e186028307174c2e54039805200e20c0c2350b45047e1c8811e82bf070c123415784ee0a0a048c02b012105161638440814300bc050409f805e027a06ec03102ad025e16383a4810b0b1c1d3406988020c941a54023819e008c25a405b851a0a52022c41b00b1008e034804500460b1c16282c30ad209041fd855f07660daa011c04500d2089c010805b010a008c13581e5012e09c420080bd89be02be1bd859a8047089c11e823f05aa014c07180e700e6022c065800700460aa40574097810a011402d8069044e025c120826b03ca037410880bd01061924180812989aa043e1bd8586817b126c05e84a081bb149c29680bd86020d0a04bc63906790216022805b00d2089c0108235012e070c00780090116039c0298603079e154a022c50b00b601a41138021010a011424785050106084431d851b085210042338271086a08bc2f681f500a602f40714045810a016c03482270042011406e8270810b016c0348021010a123c288850501f7020c076c30104221922057c179032102160228509091e14440428083015d01161138045046d016e034822700b6142c0f3826b048215a202dc069044e00841ea805b03ce09d41358241046a08f411f82d500a6192c07180870112032c15082a9054e11740098609073605141a9819102520db42cb40dd8802146a06dc37906f6163a02dc069044e016c22940af825a034a02dc069004216ac06d822700ba016c029864b04ae038c03c808701960bdc06e8511080209d4057834a81bb0c0430582110a09036e11d851a81a70c0418e40c980d603b204bc1c30442035c04280d300ae061415580c503f1021606480970109036610d83070c150116029804501a7039c07180230186022a034c50700d214f2067c3070549025e1108057012d0216110808501ce038c0c880c501860dfc04582ab003a0ad403740c98442064c313819902e205cc02a80130556178c06183d303f902ee0b881fa812f01540c485e303fe07ec0628336810b088407185fb0321017e1e881fa80a3188429c40458442038c0fb81908043025c06c802109ca011402884a6808b032405d80c9008a098c17d805f010a1234041860b0422138c0e182f309d211bc07d84bf038206e41e48061017e168a042c4e708de13a402f8045019209a413380dd038206e40428061010e022404a819c808b032417d805f09d211bc022848d0106182c102821109c6070c17980cf097e02ec07d40cf83ca09ac07e8117020e108c03040458192011405dc40109ed011606483d503ce13a423784e7017612fc201804509e205440b440c985f6017c27480c9091a020c06d80cf0c1602ec10884bf03ca07040dc826f020e034a07dc2fb091a052409a84ef025a0f5418b82b705720da2067c2fb00be0324246808301b613a427383d504da09c40f2811b019e12fc3058149042204b409a84e309de070c30f81ff05e60ecc1d5861d062e0adc1b340db85f6081430540c980be0f5406481e704e609bc06d84e708de) (q (ReplayFast.packedGroup 6 0x10dc2d484070006073a03dc5990ae606cc0be400780f6001a016c07b0059092603d833e81e701ec079409580f60252078c07b01e1044603d811081d701ec075400980f60022007c07b001d004603d8010819301ec064423780f6094a110c07b0499044e03d8112821b01ec086412380f6048a0c2c07b0309018603d8060821301ec08441ff8b2a085c29d405f80be146206fc4f704321672065c0df01ce0bd406541c98986095428b41a589ea14fc10c84e4807b00f414382cb0531068e0d284bb042e12b20b1c6470b39009e03d8041004e0024022413b8276058a0cbc0830c29063e146861282fb103414141278512049a0b8c17d04bd04f610b8134827315e41ca84ec8257070c0ef40ef8426167a03dc07b0256133a03dc37b0ac5000e077807b0005000607e8000825704ac12d855e825f0c4c11283e48257157c0a8850a800f08dc00340578ae2140c250821d0b0d001e110805702e204ac124818f001a001c0d1813c825704bc110800d02e2015c09581ff04ae03241308139031e065c05f81c884c304ac26142578c9e13620ffc12b044205c402b81ff017e063c261425586ee144a095c221001a001c0d1817100ae04ac06d412f846e003400381a30022088402b8171025e02fc0c7813c846f08840b8800d000e068c02b812b01b60534261814d0442003400381a302e2015c09581b5044205c400680070346015c09582650b2208840b8826506ee166a0e4c2b901c503ce0068007034603cc0e4826b0b3107260798171001a015c11081970272001c0d1812b01b6136a079c221001a001c0d1817100ae04ac079826506ea144a079c37b01e604e426f40f38442003400381a302e2015c0cb826b0b39017e10b850680af003400381a30442015c079805e829b053413041b58b92135a0c7c00d0c9e06f40da413d84ae04ae09e8197071e099a079c171001a001c0d182210392015c0298011046e09341ac812f07a203cc0c28255025606a40c7838284d70e641c8801084cf0e5c008425789b216341bb859283f70f8415c83e28183135426e83030181068e11080c507a6068c2fc4175862617cc1f14133818a0a541e8820b03f605d4101412f87a2095a001c133025e000a0eec1e703b909860e48357027219320e0c0c504ed06de1dc81b680bb01740e04223879e0f2c1e6822284b70b0c1638370805b079401640f183ca03c20bcc00702f102ee11080ba80bf072402f423385d2183a113c3510c590636113818c8463099c28d405980b213ca115c35504f5088e2908222843f15a400485690022003c0f9421d8602085c15941c1812e0b3c1a7834702320eb20dcc151011905be11a81c303b500b60a8828d005a0dbc0e081b902dd00b60a885c707760544016416f87760b540b7806081cb088406180e48143071c050420d805e00c40ef414f829e09440ed401f82c6007c0b441eb837a00ec09f816a82970714314407580ea07aa016c02d03b605a402482d481e3070c11a821f03ba076c0a7814b041a06ec0e0806104c203c43218176843714ec0d884f0841b087c075826a805b00b4018816883d703c405040b586460f341fb401d816a007405c419d838a067200cc2070031069610d82150a7d050e0e3844282770d440a1813b033a0dba0d0c28d06e104ae0d081a5025506be1e681ae812b07ac0e081b905aa018404a81e083a70c1410d807d0c1506661d1824307e9055e0f485dc828b10dc2d481ce824f0d441e0835e81d7045c07541078a561494282852d06f6041c0a884c4820f0dd40ab40eb820e0182053c24104de09b40758144814b0294053829d039d03d6082825e813f0c9416d82e1076a0b4c04f80f507ed03be1ed83d9055e0bf414d40eb81d603bc093419186a200541af812d0502179c0e94179827e01540cc819106fe05e20f7c0830c91049e09381dc82230b8416f832d077a03e40b740ad860601fc2dd8330811b0d441b74081817202dc088808c803704142d9401984ba170c14140178102005c05684210b5216b40e8801b0c65005e00b801903dd02ee105821d039202ea105c1cb018607f2104c1c30bd507be2f381d0826b0e2409a83d90b5e07320ecc09b05a617620b6c40102d906fe1bd852d06f600042b8837b09420dec1bc85030b1e164c041821106a218ec305859b0862103c180841108c2161c319857d07b20a04172828d064a0e1416d81b7875e0d7a0c6c1bf0839055e3108528820710fc0ab40cd8afa18842c94073864a07ba026c20b042213ea00ac35106c1000600084db0002131424584d109ba06dc1ba84d709b20f0400a84c70916134426f85f300e60f8c21882290822129403f84d30986135401ac2410bf900561a883c1098a130404184c9099a09640ec8207086210bc20884270bbe18cc01a84df0be6130c13d836f05020f8c1ef815306ca06341c28393025a051c25f822b031600540d880cd05da0134081829e83df0b941a541b789ba06dc26383ff09bd06de26e84db06ea135c26c83c106a2130404181d9040e10c4208863309be0a041fe836506be13540968395020a10ac0d884be835f0b441df4073899e1344245846d09be13041418205041a083c1f284bf094a0e641c8807303dd000600081ad86f616620b6c325069903fe2b280110012003c10e4001800200a2034c55702d900a61bd85708003) (ReplayFast.packedGroup 6 0x8541098207095e13ac29181c304ca053410581fd01aa08f40628185027e05cc0de839904f1010e16981cb01ca030c1008071030e18041f683e4806b0794078803102dd009e10282110432141427083cf047605341058202803f0eec0a8836f003e000a010c50f0af615fc0a883c3042a081c25885250496070c0108026805304dc0d88170804f08940fe402180ea078a00cc0830002023c04d8197008a108402185a90c6a0592008c6310b0200042cb86570a35000e0e3819c8003000400884df09a6130c120800308020c942fe83b50031000e00884d10022135400181d3094a137c00084c30482020c06983010c7a04b432483e9040a084410c8461098a12fc1eb83cf0386060405f815f070a03540c680608007004426d800300270dd426b40038022000426f84c309b213741ff800309a609041e183f70652062c1e081fb09a2081406081ee8023000412c8013004e00a401a80690042004412c8021080215ac2fe83cf0ada148c10881350ae101a60008035005201a412081c880d301dc04180690add01de0008013004e00a401a80c700d215bc06c808a80d3004c0008035080200a406385fd076e0c941fc83a303920354091807280070f2c001403580fe00a60138013000209640578401006a0f2c1e6802907de0904122824308e20a540308123059a1434010834c8053009c000825900d2008401440698002004c0578401017a0c941fc8035079a0f2c1e783ab076e009c05180690106036404583a3019a035403b408b880212dc08d807280ef100419283f90746022a034c401064a0fe42b7850d00d20e8c06a807702460d3205ec0270002096405e80210ad502f601380af006a0f3c0008013014615ac04180d90962046c0df40358002004c0578401004e096401a8021017900d60008013015e028c01a82410476090c066c4710117048c0df40358002004c05784010bfa073a013c013000200d40458401019a14642ca857f04820c942fe83b5004d033620083c3018e0c942fe8241048a090c238812300c20b3c172834e818f0de42bc409f851a027a045c001002600d403fc3790b2100d603f8401019a020c01a83ab07860f3c1e583cd0a3216542bf84870a5e03fc120832507f20e8c091807702da0bec1888649041e12ea03bc2b50562178201ac401006a10041e0808b000e035c19285fd07e60904122823b0a2a0d441d0829506120b440d782f900ee031a06bc4010a1e15ec12085d5016a0e84007400787820c3c00340cd819a0f0c2b940358a3200d42bf40cd880202f62b585fd00230904286400f8012003c00881f681170c4c2f8407f8b3a00562cb83510b02146c1728621051a076413e8231071a049a009c0290106004c00a805d01b212ca02ec1d30969005606d80af0052020c00080150b0a15dc288858904820ffc1e183c10baa0fdc1d0832900ba07ec1c982050bb60bec324405d801e0024008822c802b004c0148083096a040403f844b0b6a104c31f815b03a1004e06d8001005202f402e8013021e0f3c1d5808301a603ec09882230a56138c1cb82268027043c0008029017a017412c80210106028c06983010c7a03ec096864908960fa4102841308c20f5c1c2837b020e056c1b4823b041618fc144828501fa022c07085930476082c00a857d076218840998153002501761ea80830a36162c0d980d3060218f406f821106f204b41f485310b22118411a826901ae0f5c10f838500b902f606d80af0002028c06683ab07860f3c1e583cd0a3216542bf80ff090e02f2066c0af00520004066859507fe08a41e085c507c613c417d813102910336057800106a206b41ff8229078217142de83e303f60e341868239001e0024008814703260d9205ec621044e05541ee80eb037d02962ca858503a612da003c3930bb5000e1d085d4800302f40018007098e134c19284d10002085c1418431081e1044230863307b20a041ae838509ae06dc00cc4d30bbe05fa000c00709a2020c00180bd09a6130c26380a309ba0f0c1fe85fd045e092c26282070c92006417d8000800f001c0bd4059838617d2003c003017a00a41bd8007042e0de41418431081e1044230863307b20a041c2858f0afa164c0db8325004f0b9419c4007817a000c1bd857d01b6001c2cc82e5064a0f0c2fe85930a2e03340eb8610800f0ff42cc40038252067c05e800309a206d410e84dd020a005c04184c308d613341ad80070506192400d814508620bfc12f86250822018c0cb8633014a040a003c3c3040a08541098207094a12fc26282a104960c5418680d70315000e0038003042e06b2003c0bd014607c406d800706f615c40828083003605140ae825e800f081410a8213040e01641e083c30a2a12dc278852b0542001c0e1824b062a0c34106802680b30f041ad83c301d20bec0cd8149025a0dec02c8014833715ac257828d062a0c34115806881d30f041ad83e706f60162052c0a504be066c074840a84a7085c103805f0a5e17440e183be849b0bec03c860a839f0dec2be40a7814e17520d9c59d036615d20bec02f02f906ce04183010c9105f601881e081eb162c18984bc80f706f40c2405d850a0da201cc0e9033600e202bc033064a17f41f9805d046d000e197800309ba087426840038146041403d8057043a06cc2aa847b0a86102407a8171070e)))) (q (q (ReplayFast.packedGroup 6 0xc0ef40238002128c2c0851b013200841bd84de804307a40a881e08037054404a40198656018200bc11d02160182008c0990411003e08a82cf008e0d2412685f680170264173832505c20b741da8056800f04341604005841a08dc08940018002001400380110802002c2bd8515064a09040f283f707f20edc1e580188017001c002801108020004051800f064a002c00b400f8802003c2874019829e025a00bc2e5013d003e0a8824103ca002c0f081db064e0282005c1510482079406883f6800f001400580070af6165c29d800f0b1a15bc04182830c9210c420782fb082210e42308633002e16541ae83d8802f0f0c1fe85fd00e608bc25c400f800e002c000800f0b2a15bc1418431081e1044230863307b20a041c28369028213c41c58592801f001c28a80050b2e15ec192800b07860ff41e0800d0bfa15bc12880830c920bec04b838d07bd001e0058005000e146c287850d050610c4208863305020b94146832104560a3c1648294801b0f0c1fe83f2800f002c003800d00020544002800f000215fc2b582830862103c20884610c660f64140838506ba15e409084ed071615f2006c00700020544005859d0b0215d41418431081e1044230863307b20d743108590800f00040a88005001a001c007c32505ca0a3413f836e800f001c117800b0a6e15ac2be8083028a0dd4077857902720f040c84007800a0ff41e185fd07ea02d42be83a1001e001c00ac3750af100362f985810002054400580050aea020c1418649001a10c417d84110c660a040c783df05ca0a340d0828f06420df4164821e801b0cbc0488375002a1642005c00b0a2a002c2cb857b000a006429d81ff040e0ff4295824b0bf9002e005805f0016146c10280050002028c1e183fd001a141c19282150426081c1f984a909c214141d0831302ea04bc1d7839903820a52005c0050002028c00581630032003400d824b0386035400b401b8036013410b851c8037012429f401783460694021832507f60e841d18109002e013410b802300f6147200bc1a50346081429f82070a5e070c05d818503fa015401d81bd018a01bc16680fe801b14dc10b802080170814002800101460f54005801907fa008419285fd07e6092c1d0801702ea0ebc32a825104960ff40068236802f01a410a820709550036189817502120f941e0834d059a01b4032839d01ce038c0bc824680170f54102832f0912150410a8213040e12f407a84f70a6217440a68185023206f402980e3018a030c0f9813f04c6047c166821e800b0004008800d002e15bc28a8585010609040f2814b000a006c32483010606165425b82290015006e12081e502960014102800b0b2a029410880350a55002e1ff83c3014d0016005800503e9005e00680110002005c2bb851102a209040f281e1005e00b200bc00d0022005c00d850d0106192417d83010606146425483ff078608a41f183c10b41006e00b800d002200040a8824103ca0784017801b0082020c3248301005a15fa00dc00102a20044006824103ca076c1db81e1005e023c00b83ff03320fdc05380f704520924030827301fa019c0b0812d039a12d4218807d0c4a02a200bc00d0022000410280170a1a020c00d851900ba034c180863d0432009c09683e909c2015423081bb088d006e0008011001a005c286820507fe0f0c00d823b049e17142d0401b87860ffc0cc84710a1e0fdc18f832b04920184138811701fa02b42544017840a054412081e502de07840ed802f076e029c1ff802d0afe0844292400d800200342c285770a2205442c383750c42160a006c00d003615bc00b853a8037006c0068507002e143200dc00d0002054402280170a6e14f41ba8050802f0a0c218840f0872113c312800102b2041400d819704be005c01b825d00c600e2022c00102a201062b8856b06ea18842b6400d802200041028019001a15bc29d851503fe087410a8213040e12dc278852b01e6092c0e18041041603540fe81f5030a031409f81bd0c6e002200cc3b307560ed41e183cf04a601aa006c0110002006402f815100860034022824b009e01ae29f804d0a39013e10e8049840e14ba006c00b000a0034243821d03f10116021808300be068c1028001008a14fc06983010c7a013410c812d07d214742728461030a0f5c0de805308ad011610e820709ea14bc0c280bb037a04fc01d8164808714d410b857280330814008800101460f540108045003207b428382150426081c25484e10a0a11c41108053037a05341468049045607ac0b5804f0086080a00cc0450022092c00c800b000a00340fc82070b8100660088045049601ac00080a307aa00841028011046e00040a8818f051a18840d0822b06de0fac1f883b907760d5c0fd83e105c60e740de801880d714d41038522808b081400080450a0e0854109820709521384282814d0416080c02a813f023e013c15085a0809f0c3418a8294808b0044051800107aa00840a88045051a0dbc1dd80d500020544146836f0776078c04e8357002206841d1822b031e1884102804f00c200640de817704ca17bc034c51d041e12b2027c00102a20044310818f051a0684115836f07460eec1ab81e3013602740c480610076013c00c81bd00d601b40bb829304ca0094065401980320e7c29e4021804214da022c2050a6a) (ReplayFast.packedGroup 4 0x164295853b009602dc05c807901fa0a7c0d585e50435004e004859300120dec26c40098046007400080090a1e008424740098012054400a8027013207a4009400980120056011801d0002126426981e902a20054120817d03b6006c00f40218042130a00cc61b00320fda010c2e9051a012c02d822b052e0ac414a83290c2d004e01281de8013009c01184db0046004c00e82e9001100560138023003a14dc269857d002a08bc1258525040e05440f4804b02ae05a409681ab0056183200ac02309a605440f480210296024c0fb86190029009e00080230916054424c8621093a0dd42504025877a08ca011c1cf004a0ba4011402581b6059c0e78023003a002604c828d04660764310861104560b44018815502a60cac0ca8061007a0022011c00101550076000851b094612242c08099003a03f40118541015e137c0f481510042050c0ef812b0192166c0e28531027607cc1038591007e00a40b0813f09ed008e0f3801702aa115200ec59b0b02000425182e90046009c01680010946160428d8099091208fc14681d90c220ee407c802506e608c40ea801c804b06a40308085008e0b3c15180b30522009414540278002128c2c0851b01320dec26f81e902a20074013808c805b000425185810a3602641bd84df03d2054400e8111004f)) (q (ReplayFast.packedGroup 3 0x142c9859505ba15bc1da83af077a0ee429d81ff019e12dc007823702260fec0f184d9034e04f404b80dd0b1a0df40928360800b0c9404c82e705ba0ed4170803307fa00342fe81a9000e08da001c0090af61454000849f0132165c001824103ce00440ee817d0a560edc0e381c503ea15bc00985cf003200fc00b83ff0162165403c80ec800700242bd8001093e0ba400480150af6000424f8515002615bc29d8597013207a402c852b040e006c03c8649060612dc04380890096060c04080030009005600480150b25006e0f48099009602da00ac0090af6000424f82e9001215ec000849f0a2a004c2cb809903d2) (q (ReplayFast.packedGroup 1 0x140426084ff0372140414684fc80030004004857b0b2e127c28a80030b0a001400584010012000c2c285970002127c2bd82e70a2a026419282e10066) (ReplayFast.packedGroup 0 0x2140c27c837b06ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok898171 : (runProg 5 (evenMask 217) (s898171,get4 s898171 0) p898171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h90 h100 h106 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s898171 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1498,Z3300,(R u1 Z5 1)⟩,⟨Z454,Z1712,Z3926,Z454⟩,⟨Z771,Z2341,(R (R Z4029 u51 51) u90 90),Z771⟩,⟨Z1103,(R u101 Z2740 101),(R (R Z4146 u43 43) u63 63),Z1103⟩⟩,⟨⟨(R u65 Z65 65),Z1534,Z3433,(R u65 Z65 65)⟩,⟨Z541,(R u101 Z1891 101),(R Z3956 u120 120),Z541⟩,⟨Z803,Z2409,Z4055,Z803⟩,⟨(R u71 Z1169 71),Z2843,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u100 Z182 100),Z1586,Z3661,(R u100 Z182 100)⟩,⟨Z629,(R u101 (R u71 Z1988 71) 101),(R Z3981 u90 90),Z629⟩,⟨Z903,Z2473,(R Z4078 u63 63),Z903⟩,⟨Z1225,(R u121 Z2977 121),Z1225,Z1225⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1639,Z3876,(R u71 (R Z333 u69 69) 71)⟩,⟨Z701,(R Z2221 u123 123),(R Z4000 u27 27),Z701⟩,⟨Z1017,(R Z2589 u116 116),(R Z4124 u120 120),Z1017⟩,⟨(R Z1392 u123 123),Z3206,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1502,Z3322,(R u65 Z23 65)⟩,⟨Z477,(R u100 Z1754 100),(R Z3938 u63 63),Z477⟩,⟨Z788,Z2358,(R Z4037 u27 27),Z788⟩,⟨Z1112,Z2764,Z4151,Z1112⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1542,Z3563,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1901 101),(R Z3963 u27 27),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z849 65),Z2420,Z4059,(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),(R u52 Z2871 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u100 Z186 100),Z1591,Z3713,(R u100 Z186 100)⟩,⟨(R Z647 u69 69),(R u100 Z2048 100),Z3985,(R Z647 u69 69)⟩,⟨(R Z914 u90 90),Z2483,Z4090,(R Z914 u90 90)⟩,⟨(R u121 Z1279 121),(R u121 Z3138 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z366 71),Z1652,Z3896,(R u71 Z366 71)⟩,⟨(R u7 Z722 7),(R u100 Z2258 100),Z4007,(R u7 Z722 7)⟩,⟨(R Z1021 u116 116),(R Z2593 u116 116),(R Z4131 u63 63),(R Z1021 u116 116)⟩,⟨Z1428,Z3210,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1507,Z3337,(R u65 Z33 65)⟩,⟨(R (R Z519 u27 27) u43 43),(R u100 Z1866 100),Z3944,(R (R Z519 u27 27) u43 43)⟩,⟨Z795,Z2370,(R Z4043 u27 27),Z795⟩,⟨Z1123,Z2788,(R Z4157 u63 63),Z1123⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1555,Z3569,(R u71 (R u65 Z126 65) 71)⟩,⟨Z593,(R u101 Z1932 101),(R Z3972 u43 43),Z593⟩,⟨Z875,(R (R Z2458 u44 44) u64 64),(R Z4064 u63 63),Z875⟩,⟨Z1197,(R u121 Z2934 121),Z1197,Z1197⟩⟩,⟨⟨Z285,Z1597,Z3763,Z285⟩,⟨Z685,(R u121 Z2102 121),(R Z3990 u106 106),Z685⟩,⟨Z952,(R u121 Z2516 121),Z4100,Z952⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z3149 121),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z1656,(R Z3906 u27 27),(R u65 Z415 65)⟩,⟨(R u71 Z742 71),(R u101 Z2307 101),(R Z4012 u51 51),(R u71 Z742 71)⟩,⟨Z1054,(R (R Z2645 u116 116) u123 123),(R (R Z4136 u106 106) u120 120),Z1054⟩,⟨(R (R Z1446 u90 90) u124 124),Z3257,(R (R Z1446 u90 90) u124 124),(R (R Z1446 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1518,Z3382,(R u1 Z39 1)⟩,⟨Z529,(R (R u100 Z1870 100) u116 116),(R Z3952 u43 43),Z529⟩,⟨Z799,(R Z2378 u106 106),(R Z4048 u27 27),Z799⟩,⟨Z1128,Z2799,(R Z4163 u120 120),Z1128⟩⟩,⟨⟨(R Z164 u36 36),Z1582,Z3616,(R Z164 u36 36)⟩,⟨Z597,(R u101 Z1939 101),(R Z3976 u120 120),Z597⟩,⟨Z891,Z2463,Z4073,Z891⟩,⟨Z1213,(R u121 Z2942 121),Z1213,Z1213⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1606,Z3866,(R u7 (R Z317 u5 5) 7)⟩,⟨Z696,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3994 u51 51),Z696⟩,⟨Z970,(R u121 Z2532 121),(R Z4116 u43 43),Z970⟩,⟨Z1388,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1388,Z1388⟩⟩,⟨⟨Z440,(R u101 (R u65 Z1692 65) 101),Z3920,Z440⟩,⟨(R u71 Z751 71),Z2325,(R (R Z4017 u27 27) u90 90),(R u71 Z751 71)⟩,⟨(R Z1075 u69 69),(R u60 (R u52 Z2662 52) 60),(R Z4141 u43 43),(R Z1075 u69 69)⟩,⟨Z1494,(R Z3262 u123 123),Z1494,Z1494⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1499,(R (R Z3311 u120 120) u124 124),(R (R u1 Z18 1) u5 5)⟩,⟨Z456,(R Z1735 u36 36),(R Z3930 u51 51),Z456⟩,⟨Z775,Z2342,(R (R Z4030 u90 90) u120 120),Z775⟩,⟨Z1105,Z2748,Z4147,Z1105⟩⟩,⟨⟨(R u65 Z69 65),Z1535,Z3437,(R u65 Z69 65)⟩,⟨Z546,(R u101 Z1892 101),(R Z3959 u63 63),Z546⟩,⟨Z804,Z2411,(R Z4056 u106 106),Z804⟩,⟨(R u71 Z1171 71),Z2850,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u100 Z183 100),Z1588,Z3665,(R u100 Z183 100)⟩,⟨Z631,(R u101 (R u71 Z1997 71) 101),(R Z3982 u27 27),Z631⟩,⟨Z906,Z2476,(R Z4085 u106 106),Z906⟩,⟨(R u121 Z1274 121),(R u121 Z3132 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z340 7),Z1647,Z3878,(R u7 Z340 7)⟩,⟨Z702,(R Z2222 u123 123),Z4001,Z702⟩,⟨(R Z1018 u116 116),(R Z2590 u116 116),(R Z4125 u120 120),(R Z1018 u116 116)⟩,⟨(R Z1393 u123 123),Z3207,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1504,Z3328,(R u65 Z25 65)⟩,⟨(R (R Z490 u90 90) u106 106),(R Z1763 u106 106),Z3940,(R (R Z490 u90 90) u106 106)⟩,⟨Z790,Z2359,(R Z4040 u27 27),Z790⟩,⟨Z1118,Z2768,(R Z4152 u63 63),Z1118⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1547 u90 90),Z3564,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z3964,(R (R Z570 u28 28) u44 44)⟩,⟨Z859,Z2427,(R Z4060 u51 51),Z859⟩,⟨Z1182,(R u121 Z2931 121),Z1182,Z1182⟩⟩,⟨⟨(R u100 Z187 100),Z1592,Z3715,(R u100 Z187 100)⟩,⟨(R Z651 u69 69),(R u100 Z2050 100),Z3986,(R Z651 u69 69)⟩,⟨Z945,Z2484,Z4092,Z945⟩,⟨(R u121 Z1280 121),(R u121 Z3142 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1653,Z3899,(R u71 Z368 71)⟩,⟨(R u71 Z736 71),(R u100 Z2267 100),(R Z4008 u106 106),(R u71 Z736 71)⟩,⟨(R Z1022 u116 116),(R (R Z2641 u116 116) u123 123),(R (R Z4132 u43 43) u106 106),(R Z1022 u116 116)⟩,⟨Z1437,Z3246,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1511,Z3339,(R (R u65 Z34 65) u69 69)⟩,⟨Z522,(R (R u100 Z1867 100) u116 116),Z3945,Z522⟩,⟨Z796,Z2371,(R Z4044 u27 27),Z796⟩,⟨Z1124,Z2796,(R (R Z4158 u51 51) u120 120),Z1124⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1556,Z3570,(R u71 (R u65 Z127 65) 71)⟩,⟨Z594,(R u101 Z1933 101),Z3973,Z594⟩,⟨Z878,(R (R Z2460 u44 44) u64 64),Z4066,Z878⟩,⟨Z1200,(R u121 Z2939 121),Z1200,Z1200⟩⟩,⟨⟨Z287,Z1598,Z3823,Z287⟩,⟨Z687,(R u121 Z2106 121),(R Z3991 u43 43),Z687⟩,⟨Z958,(R u121 Z2523 121),(R Z4102 u63 63),Z958⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z3150 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z1657,Z3908,(R u65 Z418 65)⟩,⟨(R u71 Z745 71),(R u101 Z2310 101),(R Z4013 u120 120),(R u71 Z745 71)⟩,⟨Z1058,(R Z2646 u123 123),(R Z4138 u106 106),Z1058⟩,⟨Z1447,(R Z3258 u123 123),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1519,Z3386,(R u1 Z45 1)⟩,⟨Z535,(R u37 (R Z1888 u5 5) 37),Z3953,Z535⟩,⟨Z800,(R Z2380 u106 106),(R (R Z4049 u27 27) u63 63),Z800⟩,⟨(R u7 Z1137 7),(R Z2800 u120 120),(R (R Z4164 u63 63) u120 120),(R u7 Z1137 7)⟩⟩,⟨⟨Z179,Z1583,Z3620,Z179⟩,⟨Z598,(R u101 Z1940 101),Z3978,Z598⟩,⟨Z894,Z2464,(R Z4074 u51 51),Z894⟩,⟨Z1219,(R u121 Z2943 121),Z1219,Z1219⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1628 u28 28) u64 64),Z3873,(R u71 Z320 71)⟩,⟨Z697,(R Z2217 u123 123),(R Z3995 u120 120),Z697⟩,⟨(R u52 Z986 52),Z2541,(R Z4117 u43 43),(R u52 Z986 52)⟩,⟨(R Z1389 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨Z443,(R u101 (R u65 Z1698 65) 101),(R Z3921 u106 106),Z443⟩,⟨Z754,Z2329,(R Z4019 u90 90),Z754⟩,⟨Z1076,(R u60 (R u52 Z2665 52) 60),(R (R Z4142 u43 43) u51 51),Z1076⟩,⟨Z1495,(R Z3263 u123 123),Z1495,Z1495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1500,Z3318,(R u65 Z19 65)⟩,⟨Z459,(R u100 Z1750 100),(R Z3932 u120 120),Z459⟩,⟨Z777,Z2345,(R Z4034 u27 27),Z777⟩,⟨Z1108,Z2753,(R Z4148 u51 51),Z1108⟩⟩,⟨⟨(R u65 Z70 65),Z1536,Z3439,(R u65 Z70 65)⟩,⟨Z548,(R u101 Z1895 101),Z3960,Z548⟩,⟨(R u65 Z840 65),Z2414,(R Z4057 u43 43),(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),(R Z2855 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z184,Z1589,Z3708,Z184⟩,⟨Z635,(R u101 (R u71 Z1999 71) 101),Z3983,Z635⟩,⟨Z909,Z2477,(R Z4086 u106 106),Z909⟩,⟨(R u121 Z1276 121),(R u121 Z3136 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z364 71),Z1649,Z3879,(R u71 Z364 71)⟩,⟨Z703,(R u100 Z2254 100),Z4002,Z703⟩,⟨(R Z1019 u116 116),(R Z2591 u116 116),Z4129,(R Z1019 u116 116)⟩,⟨Z1425,Z3208,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1505,Z3331,(R u65 Z26 65)⟩,⟨(R (R Z491 u90 90) u106 106),(R u100 Z1799 100),Z3941,(R (R Z491 u90 90) u106 106)⟩,⟨Z791,Z2365,(R (R Z4041 u27 27) u106 106),Z791⟩,⟨Z1120,Z2784,(R Z4153 u51 51),Z1120⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1551 u90 90),Z3566,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1910 37),Z3965,(R (R Z572 u28 28) u44 44)⟩,⟨Z864,Z2432,(R Z4061 u120 120),Z864⟩,⟨Z1187,(R u121 Z2932 121),Z1187,Z1187⟩⟩,⟨⟨(R Z269 u5 5),Z1594,Z3759,(R Z269 u5 5)⟩,⟨Z652,Z2052,Z3988,Z652⟩,⟨Z947,Z2485,(R Z4094 u51 51),Z947⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R u121 Z3143 121),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z1654,Z3900,(R u71 Z370 71)⟩,⟨(R u71 Z739 71),Z2276,(R Z4009 u43 43),(R u71 Z739 71)⟩,⟨Z1032,(R (R Z2642 u116 116) u123 123),(R Z4134 u106 106),Z1032⟩,⟨(R (R Z1443 u90 90) u124 124),Z3247,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z1512,Z3351,Z35⟩,⟨Z525,(R (R u100 Z1868 100) u116 116),Z3947,Z525⟩,⟨Z797,Z2375,(R (R Z4045 u27 27) u51 51),Z797⟩,⟨Z1126,Z2797,(R Z4160 u51 51),Z1126⟩⟩,⟨⟨Z155,Z1580,Z3589,Z155⟩,⟨Z595,(R u101 Z1934 101),Z3974,Z595⟩,⟨Z879,(R (R Z2461 u44 44) u64 64),(R Z4070 u106 106),Z879⟩,⟨Z1209,(R u121 Z2940 121),Z1209,Z1209⟩⟩,⟨⟨Z290,Z1604,Z3830,Z290⟩,⟨Z691,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3992,Z691⟩,⟨Z961,(R u121 Z2525 121),(R Z4114 u106 106),Z961⟩,⟨Z1372,Z3158,Z1372,Z1372⟩⟩,⟨⟨(R u65 Z424 65),Z1658,Z3910,(R u65 Z424 65)⟩,⟨(R u71 Z748 71),(R u101 Z2311 101),Z4015,(R u71 Z748 71)⟩,⟨Z1067,(R u60 (R u52 Z2658 52) 60),(R (R Z4139 u63 63) u106 106),Z1067⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z3259 u123 123),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1528,Z3390,(R u65 Z63 65)⟩,⟨Z538,(R u101 Z1889 101),Z3954,Z538⟩,⟨Z801,(R Z2381 u106 106),Z4050,Z801⟩,⟨(R u71 Z1163 71),(R Z2802 u120 120),(R Z4167 u63 63),(R u71 Z1163 71)⟩⟩,⟨⟨(R u100 Z180 100),Z1584,Z3632,(R u100 Z180 100)⟩,⟨Z599,(R u37 (R u7 Z1962 7) 37),(R Z3979 u63 63),Z599⟩,⟨Z897,Z2465,(R Z4075 u120 120),Z897⟩,⟨Z1220,(R u121 Z2944 121),Z1220,Z1220⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1629 u28 28) u64 64),Z3874,(R u71 Z321 71)⟩,⟨Z698,(R Z2219 u123 123),Z3997,Z698⟩,⟨(R u52 Z989 52),(R u52 Z2553 52),Z4118,(R u52 Z989 52)⟩,⟨(R Z1390 u123 123),(R (R Z3184 u58 58) u64 64),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨Z452,(R u101 (R u65 Z1703 65) 101),(R Z3922 u106 106),Z452⟩,⟨Z758,Z2332,(R (R Z4026 u43 43) u90 90),Z758⟩,⟨Z1098,(R u101 Z2729 101),(R (R Z4143 u43 43) u120 120),Z1098⟩,⟨Z1496,Z3293,Z1496,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1501,Z3321,(R u65 Z22 65)⟩,⟨Z467,(R u100 Z1751 100),Z3936,Z467⟩,⟨Z787,Z2348,(R Z4035 u27 27),Z787⟩,⟨Z1109,Z2755,(R Z4149 u120 120),Z1109⟩⟩,⟨⟨Z87,Z1540,Z3531,Z87⟩,⟨Z551,(R u101 Z1898 101),Z3961,Z551⟩,⟨(R u65 Z843 65),Z2418,Z4058,(R u65 Z843 65)⟩,⟨(R u71 Z1174 71),(R Z2856 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u100 Z185 100),Z1590,Z3710,(R u100 Z185 100)⟩,⟨(R Z646 u69 69),(R u101 (R u71 Z2000 71) 101),Z3984,(R Z646 u69 69)⟩,⟨(R Z911 u90 90),Z2482,(R Z4088 u43 43),(R Z911 u90 90)⟩,⟨(R u121 Z1277 121),(R u121 Z3137 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1650,Z3881,(R u71 Z365 71)⟩,⟨Z704,Z2256,Z4004,Z704⟩,⟨(R Z1020 u116 116),Z2592,(R Z4130 u63 63),(R Z1020 u116 116)⟩,⟨Z1426,Z3209,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1506,Z3333,(R u65 Z32 65)⟩,⟨Z493,(R (R u100 Z1865 100) u116 116),(R Z3943 u27 27),Z493⟩,⟨Z794,Z2369,(R (R Z4042 u27 27) u43 43),Z794⟩,⟨Z1121,Z2786,(R Z4154 u120 120),Z1121⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1553,Z3568,(R u71 (R u65 Z125 65) 71)⟩,⟨Z588,(R u37 Z1913 37),(R Z3971 u106 106),Z588⟩,⟨Z866,Z2435,Z4063,Z866⟩,⟨Z1193,(R u121 Z2933 121),Z1193,Z1193⟩⟩,⟨⟨Z284,Z1595,Z3762,Z284⟩,⟨Z682,(R u100 Z2055 100),Z3989,Z682⟩,⟨Z948,Z2486,(R Z4096 u120 120),Z948⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z3144 121),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z386,Z1655,Z3902,Z386⟩,⟨(R u71 Z740 71),(R u101 Z2304 101),Z4011,(R u71 Z740 71)⟩,⟨Z1051,(R (R Z2644 u116 116) u123 123),(R (R Z4135 u51 51) u106 106),Z1051⟩,⟨(R (R Z1444 u90 90) u124 124),Z3253,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1513,Z3372,(R u1 Z38 1)⟩,⟨Z526,(R (R u100 Z1869 100) u116 116),Z3950,Z526⟩,⟨Z798,(R Z2376 u106 106),(R (R Z4046 u27 27) u120 120),Z798⟩,⟨Z1127,Z2798,(R (R Z4161 u51 51) u63 63),Z1127⟩⟩,⟨⟨Z158,Z1581,Z3615,Z158⟩,⟨Z596,(R u101 Z1936 101),(R Z3975 u51 51),Z596⟩,⟨Z882,Z2462,(R Z4071 u43 43),Z882⟩,⟨Z1210,(R u121 Z2941 121),Z1210,Z1210⟩⟩,⟨⟨Z293,Z1605,Z3861,Z293⟩,⟨Z693,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3993,Z693⟩,⟨Z966,(R u121 Z2529 121),(R Z4115 u106 106),Z966⟩,⟨Z1384,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1384,Z1384⟩⟩,⟨⟨(R u65 Z430 65),(R u37 (R u1 Z1666 1) 37),Z3914,(R u65 Z430 65)⟩,⟨(R u71 Z749 71),(R u101 Z2317 101),(R Z4016 u63 63),(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),(R u52 Z2660 52),(R Z4140 u43 43),(R Z1072 u69 69)⟩,⟨Z1487,(R Z3260 u123 123),Z1487,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1529,Z3427,(R u65 Z64 65)⟩,⟨Z540,(R u101 Z1890 101),(R Z3955 u51 51),Z540⟩,⟨Z802,Z2382,Z4052,Z802⟩,⟨(R u71 Z1165 71),(R Z2803 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨Z181,Z1585,Z3641,Z181⟩,⟨Z628,(R u37 (R u7 Z1973 7) 37),Z3980,Z628⟩,⟨Z902,Z2472,Z4077,Z902⟩,⟨Z1222,(R (R u121 Z2945 121) u123 123),Z1222,Z1222⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1632 u28 28) u64 64),Z3875,(R u71 Z327 71)⟩,⟨Z699,(R Z2220 u123 123),(R Z3998 u63 63),Z699⟩,⟨Z1002,(R Z2588 u116 116),(R Z4123 u51 51),Z1002⟩,⟨(R Z1391 u123 123),Z3205,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z453,(R u101 (R u65 Z1704 65) 101),(R Z3924 u43 43),Z453⟩,⟨Z764,Z2340,(R Z4028 u90 90),Z764⟩,⟨Z1102,(R u101 Z2736 101),(R Z4145 u43 43),Z1102⟩,⟨Z1497,Z3294,Z1497,Z1497⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p898171 ok898171)
