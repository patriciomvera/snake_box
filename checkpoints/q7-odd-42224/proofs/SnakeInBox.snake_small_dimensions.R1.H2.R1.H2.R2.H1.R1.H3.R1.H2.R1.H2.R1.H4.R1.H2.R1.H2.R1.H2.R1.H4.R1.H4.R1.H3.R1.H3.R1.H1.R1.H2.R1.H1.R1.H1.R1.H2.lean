import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2480239 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 125357748158536) (lf 1204357) (lf 1204357)) (lf 96768433094796) (lf 1761367) (lf 140203907735787)) (node (lf 1243039678521868309) (lf 64875347238962) (lf 68725987057755) (lf 8523800631)) (node (lf 33537319477269) (lf 35738356260897) (lf 141302345441441) (lf 141304224555201)) (node (lf 11342749859) (lf 15705260236) (lf 62129454227497) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 5973401685) (lf 508966138500743216)) (node (lf 117110136283269) (lf 9076653869361651925142) (lf 121510733455517) (lf 8523833435)) (node (lf 14966595743) (lf 1153027620231119024) (lf 15772442787) (lf 3326251)) (node (lf 8412526037914533249156) (lf 1712209) (lf 128108474212521) (lf 131951865233436))) (node (node (node (lf 10537246853) (lf 139654889193596) (lf 10537246853) (lf 10537246853)) (lf 106114751733905) (lf 6510288921) (lf 9445818464107209818288)) (node (lf 1253401) (lf 864792845495894168) (lf 69825498701915) (lf 141304224653533)) (node (lf 106113677910173) (lf 125907840311429) (lf 1044961022799544484) (lf 3211615)) (node (lf 6979715113) (lf 1080978823225868432) (lf 15772442795) (lf 105565196386356))) (node (node (lf 14027202705) (lf 33538661720085) (lf 1794139) (lf 2023635)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 53332689952801) (lf 140204578693311)) (node (lf 8265006124671624773784) (lf 119310502125705) (lf 9076843046387410583718) (lf 1736788)) (node (lf 8560081976655523119240) (lf 414379549934633028) (lf 139104396091621) (lf 126456051843126)))) (node (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (lf 129753781928076) (lf 64877494992983) (lf 140203773485287)) (node (lf 99516339626131) (lf 105015777091763) (lf 53332555767837) (lf 17114783975)) (node (lf 86322065875085) (lf 35738289045536) (lf 9445746397716005126304) (lf 1157564759124213952)) (node (lf 15369281699) (lf 7315628109) (lf 7584161865) (lf 138548666662936))) (node (node (node (lf 110512261111941) (lf 131956428636256) (lf 110512261111941) (lf 110512261111941)) (lf 11879702697) (lf 53332287348761) (lf 132507192107185)) (node (lf 87421443301523) (lf 106115288719541) (lf 123709890928797) (lf 16980599003)) (node (lf 12819095703) (lf 1153027619828400288) (lf 59930162520101) (lf 3350935)) (node (lf 100617059377319) (lf 123709085556937) (lf 1080992019110232232) (lf 100066832859176))) (node (node (lf 1302673) (lf 8855301943827497287824) (lf 119311441764505) (lf 974947)) (node (lf 5905842201) (lf 549473243426603034) (lf 140202833862875) (lf 139105000063196)) (node (lf 123708011454623) (lf 127008023060679) (lf 531485236149411938) (lf 3211631)) (node (lf 128104447402149) (lf 6107603027) (lf 68727060930667) (lf 123157382692916))) (node (node (lf 14161191059) (lf 29140413874196) (lf 14967087323) (lf 2056371)) (node (lf 7969822190145161576584) (lf 8523358271) (lf 436899747296051232) (lf 9445881521099733975230)) (node (lf 11208532131) (lf 128107668971721) (lf 62129454243941) (lf 1884262)) (node (lf 1400875) (lf 119311307530389) (lf 16980517101) (lf 109964048269376)))) (node (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 9076798002144061571270) (lf 1144046262788341934)) (node (lf 99516339658901) (lf 105015642841255) (lf 68725718556701) (lf 16577781943)) (node (lf 8117288054694580748428) (lf 141300197744825) (lf 6913040483) (lf 3285391)) (node (lf 15369314469) (lf 14027432077) (lf 132506789404901) (lf 100066027552796))) (node (node (node (lf 110512261243017) (lf 131956697071716) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 53332287332425) (lf 132507191877809)) (node (lf 118208171548823) (lf 106115288719513) (lf 139103053717709) (lf 2072701)) (node (lf 1318945) (lf 117111747322053) (lf 486445941139456036) (lf 3162443)) (node (lf 127005875298467) (lf 123709085556881) (lf 7315742819) (lf 117659019165736))) (node (node (lf 9731940489) (lf 450611) (lf 123709622493385) (lf 1007699)) (node (lf 119307280507029) (lf 4362575925) (lf 140202699612375) (lf 572024230805094494)) (node (lf 106113677893777) (lf 1646665) (lf 128108608643239) (lf 3219847)) (node (lf 97318121808009) (lf 14295916691) (lf 68726792429645) (lf 138550545711156))) (node (node (lf 12013756563) (lf 101716973740181) (lf 14967070931) (lf 1126035161941164210)) (node (lf 120407194837147) (lf 106115691372703) (lf 123710025179345) (lf 141304359002353)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 7584161895) (lf 85772107743256)) (node (lf 15771984035) (lf 121510599237781) (lf 15906676941) (lf 125357211287616)))) (node (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 16040452267) (lf 9076798002144061472918) (lf 62129722499121)) (node (lf 117110136316053) (lf 135802505322663) (lf 123709890978005) (lf 8389615723)) (node (lf 990879889489035404) (lf 141300197695665) (lf 15772459235) (lf 3277089)) (node (lf 12148056197) (lf 15906611405) (lf 132506789404841) (lf 117658213859356))) (node (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 16174686377) (lf 48933972287513) (lf 132506789224625)) (node (lf 118209782210711) (lf 101716973658265) (lf 9298167940976811344076) (lf 68727664771132)) (node (lf 53330676293657) (lf 117111478853765) (lf 128108474425541) (lf 3293515)) (node (lf 1035927981531652258) (lf 132505178546321) (lf 16846266603) (lf 131952670539816))) (node (node (lf 11879456905) (lf 12282388643) (lf 1008925627905638600) (lf 679987)) (node (lf 101715631349909) (lf 8389107765) (lf 1144037465621446814) (lf 572022031244836926)) (node (lf 123705863905425) (lf 468422745127460932) (lf 131407143297191) (lf 1474612)) (node (lf 128104447385737) (lf 1744981) (lf 16175177963) (lf 116560447045686))) (node (node (lf 29139004497941) (lf 99517749035156) (lf 16846119067) (lf 974935)) (node (lf 119857371906203) (lf 140200551833775) (lf 123709890961617) (lf 141304358904001)) (node (lf 1351717) (lf 181426532859980) (lf 7047274537) (lf 105563317338136)) (node (lf 15906201741) (lf 990910679573217428) (lf 69826572574823) (lf 139650862661696))))) (node (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (lf 129754184630436) (lf 531476438982516818) (lf 140203907735783)) (node (lf 86321931657363) (lf 64875347238962) (lf 68725718605909) (lf 7986798679)) (node (lf 51131384602653) (lf 35738356162593) (lf 9445746397716005191888) (lf 141303419248833)) (node (lf 99517145063587) (lf 7315529805) (lf 7047258185) (lf 125354526933016))) (node (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446953) (lf 48934106603545) (lf 132507192107241)) (node (lf 6641530511650192507012) (lf 9076626847213796245654) (lf 139103053766813) (lf 1040507)) (node (lf 10671579287) (lf 1153027620231119008) (lf 1053968771944571042) (lf 3211569)) (node (lf 96218610196643) (lf 62128917192781) (lf 132506789159081) (lf 138548935098396))) (node (node (lf 112710479093893) (lf 132504104607913) (lf 5973286937) (lf 9445818464106941382832)) (node (lf 2147688468) (lf 4228358195) (lf 69825498701911) (lf 1153060609606910172)) (node (lf 123705863954589) (lf 125908377182341) (lf 1062975421309026468) (lf 3318163)) (node (lf 57177826205732) (lf 1080987069898653840) (lf 9224444023324234498218) (lf 109963242962996))) (node (node (lf 7674638256168252833928) (lf 270245118056103956) (lf 6376104027) (lf 2023603)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 436900847076180048) (lf 140203773386943)) (node (lf 8265006124671624773776) (lf 128106595147913) (lf 9076870068535266164902) (lf 1753174)) (node (lf 8560118005452542083208) (lf 414379549934632980) (lf 132507057823949) (lf 131953610063926)))) (node (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 129754184581260) (lf 122610110881991) (lf 140203773452463)) (node (lf 117108525670547) (lf 101717107957911) (lf 68725987057741) (lf 17114783959)) (node (lf 121506572230797) (lf 35738154827808) (lf 9445746397715736690848) (lf 1157564758318907584)) (node (lf 125906229436579) (lf 14027432133) (lf 7584161833) (lf 139648178307096))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 12953460911) (lf 5973401673) (lf 141303419363561)) (node (lf 100615582834835) (lf 101717107974313) (lf 139103322218701) (lf 17114816747)) (node (lf 14966579351) (lf 1613893) (lf 59930430971941) (lf 3178821)) (node (lf 127005338443943) (lf 132505178579145) (lf 1080992018976014504) (lf 105564391079976))) (node (node (lf 1433745) (lf 1466419) (lf 123709622509769) (lf 974931)) (node (lf 48380659310612) (lf 549473243426537498) (lf 140202833862871) (lf 140754468831452)) (node (lf 88521223381137) (lf 14362935495) (lf 531485236149411938) (lf 3285391)) (node (lf 97318121824393) (lf 6107619411) (lf 68726792478821) (lf 125356405981236))) (node (node (lf 10403111059) (lf 270245118056103956) (lf 14832853203) (lf 1859795)) (node (lf 7969822190145161560200) (lf 69823350956087) (lf 123710025212113) (lf 9445881521099197104318)) (node (lf 11476967587) (lf 128107668906121) (lf 7047274597) (lf 1966192)) (node (lf 19999309867) (lf 121510330785989) (lf 16175177933) (lf 116561118134336)))) (node (node (node (node (lf 11074117765) (lf 131955623329876) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 8191327264458147414166) (lf 1144045712696983726)) (node (lf 117108525703317) (lf 105015642841239) (lf 68725718491165) (lf 16577650871)) (node (lf 990879889489084564) (lf 141300197744817) (lf 7181475939) (lf 3227925)) (node (lf 99517145063557) (lf 14832738501) (lf 128108608659657) (lf 105563585773596))) (node (node (node (lf 756688309946753156) (lf 138553766936676) (lf 756688309946753156) (lf 756688309946753156)) (lf 132504104607919) (lf 6510288981) (lf 132507057856689)) (node (lf 118209782161559) (lf 101717107875993) (lf 121510330736797) (lf 68726792364093)) (node (lf 35736342732825) (lf 125907840344261) (lf 468429893160960036) (lf 3195211)) (node (lf 127005875364007) (lf 132505178579089) (lf 7315742763) (lf 123156577386536))) (node (node (lf 10805715085) (lf 12282405043) (lf 123709622493337) (lf 1007667)) (node (lf 88520954929289) (lf 4362575901) (lf 140202699579551) (lf 572024230805094462)) (node (lf 123705863938193) (lf 468422745127460932) (lf 131407277777063) (lf 1245208)) (node (lf 128104984289445) (lf 14698602707) (lf 13429734148749317144652) (lf 139650057355316))) (node (node (lf 14161240211) (lf 101167217918116) (lf 16846151899) (lf 2023543)) (node (lf 120407060603027) (lf 140200686117047) (lf 123710025179297) (lf 141304359002337)) (node (lf 12013854883) (lf 8560262138234951729288) (lf 62129454243913) (lf 92369177608216)) (node (lf 129204361715875) (lf 119311307415701) (lf 16980484301) (lf 126456722931776)))) (node (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 9076798001593970114710) (lf 508967238281003088)) (node (lf 99516339626117) (lf 135802505322647) (lf 139103322218715) (lf 8389615707)) (node (lf 10805829787) (lf 141300197695649) (lf 15369789603) (lf 3178789)) (node (lf 15369412773) (lf 14832738445) (lf 128108608430249) (lf 123155772080156))) (node (node (node (lf 10537279629) (lf 139653412798566) (lf 10537279629) (lf 10537279629)) (lf 12953460881) (lf 5973385241) (lf 9445818464107210014928)) (node (lf 819742003801809042) (lf 106115288604825) (lf 8265136760400524181660) (lf 563017030879117372)) (node (lf 1297089471455658008) (lf 125907571875973) (lf 130307766132901) (lf 3342667)) (node (lf 1384489) (lf 132506252353681) (lf 15906726059) (lf 138549740404776))) (node (node (lf 14026940553) (lf 12282388627) (lf 977398781112287384) (lf 549504032302579762)) (node (lf 119309428007061) (lf 8389107741) (lf 1144036915530088606) (lf 141304358985951)) (node (lf 123708011454617) (lf 119310502125765) (lf 9076870068535266394310) (lf 1490998)) (node (lf 128105521225897) (lf 51132995624981) (lf 139104127639781) (lf 117659958689846))) (node (node (lf 46731190542357) (lf 101167217803412) (lf 9224371956933029675162) (lf 974903)) (node (lf 119857371898002) (lf 140200551833759) (lf 141302345474257) (lf 141304358772929)) (node (lf 55528894308389) (lf 1794253) (lf 57731273269289) (lf 109961363914776)) (node (lf 11879620749) (lf 972894631594852500) (lf 1648379043718709350) (lf 116561655005256))))) (node (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 1062946280492531852) (lf 531476438982516818) (lf 132507192058031)) (node (lf 99516071190675) (lf 7919296562) (lf 68725718605853) (lf 7986798647)) (node (lf 51131384569877) (lf 35738289143856) (lf 8302034753247350751392) (lf 1157564759124345056)) (node (lf 125905424130211) (lf 6241755205) (lf 7047258153) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 125359358771296) (lf 92919001325701) (lf 92919001325701)) (lf 167133284016168) (lf 53332287348809) (lf 141303419363565)) (node (lf 7822122132367603810436) (lf 9076653869361651826838) (lf 123709890928845) (lf 17114833147)) (node (lf 12819095707) (lf 1153027620231053472) (lf 1876069) (lf 3260721)) (node (lf 100616656707747) (lf 62128917192777) (lf 1080992019110461640) (lf 139648446742556))) (node (node (lf 13758603405) (lf 132503030800529) (lf 123709622509781) (lf 9445818463007429755056)) (node (lf 48380659310612) (lf 4228358171) (lf 1576312652513886294) (lf 140754468946156)) (node (lf 106113677910169) (lf 954875284611965060) (lf 1062977070777794724) (lf 3309933)) (node (lf 97318121824421) (lf 1728595) (lf 1941613) (lf 116560312827956))) (node (node (lf 10134659219) (lf 32988906012708) (lf 6241869907) (lf 2056419)) (node (lf 7969822190145161576596) (lf 1564735) (lf 436900847076180000) (lf 9445881521099734106334)) (node (lf 8265006124671624741008) (lf 119311039013061) (lf 9076870067985174806694) (lf 1835104)) (node (lf 8560118009301034123400) (lf 396363501956268052) (lf 16175177957) (lf 138550679928886)))) (node (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 11879702699) (lf 119311441649815) (lf 1080995317913796782)) (node (lf 117110136283283) (lf 105015777091751) (lf 68725987057693) (lf 17114783927)) (node (lf 121506572181645) (lf 106115691389105) (lf 9445746396616225063072) (lf 1157563658807279808)) (node (lf 12148088997) (lf 14832771277) (lf 62129453998121) (lf 92369446043676))) (node (node (node (lf 110511187435657) (lf 139653010145376) (lf 110511187435657) (lf 110511187435657)) (lf 16174686383) (lf 48934106505241) (lf 132507192074449)) (node (lf 118207768879251) (lf 101717107974297) (lf 123709890863261) (lf 17114816731)) (node (lf 14966841503) (lf 55531042054213) (lf 59930162274341) (lf 3195205)) (node (lf 127005875314855) (lf 114912724066449) (lf 1925227) (lf 109962437656616))) (node (node (lf 1433759) (lf 3691421747) (lf 123709622509721) (lf 974899)) (node (lf 88520954929301) (lf 549472143243821082) (lf 123710025162911) (lf 2089087)) (node (lf 106113677893785) (lf 15436677319) (lf 64878166204514) (lf 3252619)) (node (lf 128104984289447) (lf 14430150867) (lf 68727060930661) (lf 126455917625396))) (node (node (lf 12013723795) (lf 32988905898004) (lf 16846135515) (lf 1859763)) (node (lf 1269787) (lf 8523341879) (lf 141302345490653) (lf 9445881518900173848766)) (node (lf 12013838499) (lf 8560262142083443769540) (lf 57731273498697) (lf 2064508)) (node (lf 11745452195) (lf 121510330785941) (lf 139104127590605) (lf 117660629778496)))) (node (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 11745452199) (lf 9076798002144061571222) (lf 1974385)) (node (lf 99516071190661) (lf 100617327796375) (lf 105180088500219139439820828) (lf 2056315)) (node (lf 990879889489084556) (lf 141300197744801) (lf 7181492323) (lf 3326229)) (node (lf 125906229469349) (lf 15906480325) (lf 128108608659625) (lf 109961632350236))) (node (node (node (lf 900803498022609028) (lf 139653278580836) (lf 900803498022609028) (lf 900803498022609028)) (lf 12953460905) (lf 53332287332377) (lf 141303419314385)) (node (lf 100615985488019) (lf 106115288703145) (lf 139103053717661) (lf 68727664902236)) (node (lf 53328528777241) (lf 112713432342661) (lf 486445941139210276) (lf 3244363)) (node (lf 819750800968704162) (lf 132506252353737) (lf 16040960235) (lf 125355600674856))) (node (node (lf 14026940557) (lf 12148170915) (lf 119311307448473) (lf 811091)) (node (lf 101715631349911) (lf 8389140541) (lf 1008928926708973726) (lf 572024230804963390)) (node (lf 123708011454621) (lf 57180510822468) (lf 128108608413863) (lf 1277980)) (node (lf 101716168319113) (lf 14430134419) (lf 132507057873125) (lf 105565330604086))) (node (node (lf 7748434236364146507923) (lf 101167217918100) (lf 14967070875) (lf 1040503)) (node (lf 120407194820755) (lf 140200686117039) (lf 123710025113761) (lf 141304359002305)) (node (lf 15235080355) (lf 8560262142083443769480) (lf 62129454243881) (lf 98966247473176)) (node (lf 128654538793122) (lf 121510330671253) (lf 9298240007368016167116) (lf 131954281152576)))) (node (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 1777753) (lf 508967238281003056)) (node (lf 117108525670533) (lf 7010591510958326464662) (lf 123709890977949) (lf 1024123)) (node (lf 10805829783) (lf 141300197630113) (lf 15772475619) (lf 3309861)) (node (lf 15369281669) (lf 15906480269) (lf 132506789388489) (lf 125354795368476))) (node (node (node (lf 112710479126669) (lf 138554572243056) (lf 112710479126669) (lf 112710479126669)) (lf 16174817457) (lf 6510288969) (lf 9445818464107210014896)) (node (lf 963857191877664914) (lf 864792845495992488) (lf 9298154428528259072156) (lf 68726725247036)) (node (lf 1297089473536073756) (lf 125908377247941) (lf 1062977070778040516) (lf 3211601)) (node (lf 57177826205732) (lf 1080987069898653896) (lf 16846282987) (lf 139649252048936))) (node (node (lf 11879587985) (lf 819754100241744018) (lf 1008925627905540248) (lf 2056439)) (node (lf 101715631349897) (lf 35738221977629) (lf 1843297) (lf 140204578824415)) (node (lf 123708011454609) (lf 110514274869385) (lf 9076870068535266394278) (lf 1572928)) (node (lf 6789194545579406164104) (lf 46734814781461) (lf 15906726117) (lf 123157516910646))) (node (node (lf 46732801155093) (lf 1499191) (lf 1810525) (lf 8523800679)) (node (lf 1286173) (lf 1144019871287591070) (lf 123709890896033) (lf 141304224686305)) (node (lf 160532187643941) (lf 1925325) (lf 7584161893) (lf 116558433779736)) (node (lf 15906250917) (lf 990909030104334484) (lf 1648386740300103782) (lf 117661166649416))))) (node (node (node (node (node (lf 10872832132) (lf 138551887888456) (lf 10872832132) (lf 10872832132)) (lf 129754184630412) (lf 64877092331602) (lf 140203907735727)) (node (lf 117108257235091) (lf 7919353911) (lf 68725987057749) (lf 7986667575)) (node (lf 88521223397525) (lf 35738289143840) (lf 9445746397716005191840) (lf 1157564759124345024)) (node (lf 12148056227) (lf 7315497029) (lf 57731139051561) (lf 131951596797976))) (node (node (node (lf 110511187370117) (lf 126458870415456) (lf 110511187370117) (lf 110511187370117)) (lf 167133284139057) (lf 6510288983) (lf 132507192107217)) (node (lf 7822230218758660702340) (lf 9076653868811560468630) (lf 139103322218709) (lf 16980599019)) (node (lf 14966579355) (lf 9445602264933327044768) (lf 59930162520133) (lf 3326257)) (node (lf 127004935774371) (lf 1513271052884082760) (lf 1049465172316979368) (lf 98967321215016))) (node (node (lf 918820095555379332) (lf 132504104607889) (lf 119311441764553) (lf 1007735)) (node (lf 5905784852) (lf 549473243426603050) (lf 123710025195735) (lf 140754468946140)) (node (lf 123705863954585) (lf 1026932878649892996) (lf 1892455) (lf 3162479)) (node (lf 92919941079177) (lf 5839167571) (lf 62129722712165) (lf 117659824472116))) (node (node (lf 10403094675) (lf 32988906012692) (lf 4501428942933745877018) (lf 2056403)) (node (lf 7969822186296669536392) (lf 4362592311) (lf 436900846807679008) (lf 9445881521099734106302)) (node (lf 8265006124671490523280) (lf 114912455598217) (lf 1908841) (lf 1867876)) (node (lf 8560118009301034107016) (lf 414379549934518292) (lf 139104396091597) (lf 139650191573046)))) (node (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 122609976533143) (lf 1144046262788374702)) (node (lf 86321931657349) (lf 101717107859607) (lf 68725718556749) (lf 16577781975)) (node (lf 720662262378037388) (lf 106115691389089) (lf 1859683) (lf 3187075)) (node (lf 11342749829) (lf 15906513101) (lf 7047028777) (lf 98966515908636))) (node (node (node (lf 110512261177481) (lf 126459138850916) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 5973401625) (lf 141303419363505)) (node (lf 100615985504407) (lf 106115288719529) (lf 139103322218653) (lf 1144052860663447770)) (node (lf 8191210140627843104918) (lf 1459212463857270853) (lf 486445941139456068) (lf 3227973)) (node (lf 100617059360931) (lf 132506252353741) (lf 7449976939) (lf 116559507521576))) (node (node (lf 11678236816) (lf 434227) (lf 119311441666201) (lf 1007715)) (node (lf 101715094462613) (lf 549473242755448858) (lf 140202833862815) (lf 69826438225983)) (node (lf 123705863938201) (lf 15436792007) (lf 64878568865895) (lf 3187075)) (node (lf 101716168335497) (lf 14698586323) (lf 68727060930637) (lf 131953475846196))) (node (node (lf 14161207443) (lf 101716973740197) (lf 14832853147) (lf 1728691)) (node (lf 87421711769747) (lf 106115691372719) (lf 123710025212065) (lf 9408965512754617893054)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 57731273498665) (lf 2080894)) (node (lf 15772016811) (lf 121510599237829) (lf 16980484325) (lf 123158187999296)))) (node (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 12819226795) (lf 9076770979996205891734) (lf 62129856946225)) (node (lf 117108257235077) (lf 105015642742935) (lf 105181121531399715726917660) (lf 8523849851)) (node (lf 990878240020267148) (lf 106115288670369) (lf 15504023779) (lf 3211553)) (node (lf 125905424130181) (lf 13758931085) (lf 132506789404873) (lf 116558702215196))) (node (node (node (lf 900812294115631236) (lf 131956831289446) (lf 900812294115631236) (lf 900812294115631236)) (lf 11879653521) (lf 5973385289) (lf 141303419314353)) (node (lf 118209782145171) (lf 106115288703129) (lf 139103053652125) (lf 68727664902204)) (node (lf 53330676293661) (lf 125908377215173) (lf 130307766132963) (lf 3260747)) (node (lf 1035923583082487970) (lf 123709085524113) (lf 15906726115) (lf 126455112319016))) (node (node (lf 10805715081) (lf 12148170899) (lf 123709622395033) (lf 811059)) (node (lf 119307817394327) (lf 4094074909) (lf 1144037465621479582) (lf 572024230268092478)) (node (lf 106113677861009) (lf 57180510879817) (lf 131407143526599) (lf 1376296)) (node (lf 128105521160357) (lf 14698569875) (lf 139104396091627) (lf 109963377180726))) (node (node (lf 1220629) (lf 828761849185206420) (lf 14698569883) (lf 974951)) (node (lf 86871888846994) (lf 140200686117023) (lf 141302345490593) (lf 141304358904033)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 7047274569) (lf 100065759117336)) (node (lf 11476967565) (lf 990910679573217476) (lf 1957999) (lf 138551351017536)))) (node (node (node (node (lf 84122371432581) (lf 131955757547606) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 48934106603593) (lf 508967238012370992)) (node (lf 117110136348821) (lf 9076653869361651925158) (lf 139103053766869) (lf 8523833451)) (node (lf 12819112095) (lf 869299194036617376) (lf 15504007331) (lf 3309867)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 132506789388457) (lf 126454307012636))) (node (node (node (lf 13758505101) (lf 139654083887216) (lf 13758505101) (lf 13758505101)) (lf 16174686353) (lf 53332287234073) (lf 8892402629997261095088)) (node (lf 963870386419851410) (lf 833265998702641304) (lf 1826911) (lf 141304224768221)) (node (lf 88521357631641) (lf 117111747289221) (lf 1062977070778040484) (lf 3277149)) (node (lf 6979657764) (lf 1008921229187940496) (lf 16040943787) (lf 100067638165556))) (node (node (lf 14027071633) (lf 1482805) (lf 1008925627771322520) (lf 2023651)) (node (lf 119309428072601) (lf 68723839311925) (lf 53332690051105) (lf 140204578824383)) (node (lf 7084274890716363292816) (lf 128107668906183) (lf 8781695141208057757862) (lf 1638472)) (node (lf 8560118009301034123428) (lf 51132995510293) (lf 16980484331) (lf 125356540198966))) (node (node (lf 46732801187861) (lf 4161200178) (lf 53332555817045) (lf 8523800663)) (node (lf 18143888236565) (lf 1581121) (lf 123709622460577) (lf 141304224686273)) (node (lf 160535408967717) (lf 1925339) (lf 62129454227529) (lf 117657945423896)) (node (lf 15906152589) (lf 990910679573102740) (lf 132507192090855) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p2480239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27da536c2b510b929ae24483e294d3061c0034a67878e0f8a532c54314c70cac1ac4a618cd2297e0ca82b504e529760cd827894b70e5c2a14a59833609ca52bc5910a7d29560cd854294a701ec5164a51874a13a2527c6a50edd293623e83e6949702dc151489d84a219ec44e4a4585a62912524c66904e5291e33d87e68e6b1cd41bc4a4582660c1a521c47d146129061e383e0947f14442974a3d8cce197451dc0b3082d15fe196857f0a6928e609c80c4941301ac5044a3780fe28d62448a30946714cc32a83e4946310c419683e6945f02cc1504a2d826a032a515c32b07cd28a621c80ca944f19dc41d4a258cca168429f4a2382f209a2510c5950a7d287e03e83e4943b1bfc0b34a1b80fa09a250cc20901da07a41664a17829a011408c4a158d9617cc4b84a1381a607724dbc9710d4e199c4db4a11834a0a7a507c33d0a851cde39f871186f21c4439b4a0d808a082a505c21502e207d2504c12301f5281e22180c6940b0cec2a04a038c9e14c24e3c5170b2a271a500c9d9032e27fe0f1853f0a820e5400783449157051c45549fd8b1a27ee1d2835693f302cc15149f78d961b144fac6a710dd27ce28b868f0692164c2b049f18b2a077a4f7c67f0d2e25e24f6c1670d8a0e4c4b849dd893e27724f5c15704820aec19349e98b9a1ada4f3c19703c5279609089e380ba013a4f0c19d0312001a4efc33d07ed27761e783fc93b7145c19b85930a8127660cb83430a81216e301868910b6156c37284cb0695275e058841493ab180c3448643136a0bdc26786ec93a717fc28e855a93a3131c4e7c3d308212736057804e939704c418349c9879e0fda4e3c1850a7d2716118804e938717940c8853e938317544dfc5190a7926f604b83fa9377009c19c8372936f21d44db49b9865624424a1c6a5128526de19883f6936b091c119804e93670ee4027473180ba084c027470f8e1e1cc41bc49b181660d2420b49af8bf2130c36b49ad849e0b4413249ab8a2214c24d4c34f0b360d2a4d3c6970d6d059e36586c70bae179c4b7416182c201240b349a5824e11d426b49a3878e101236cc07d08720146133865907c900260ef81e10566002402880348daf1b6432386d69343193432986d4933f181c1188642930308d44c0499d8d020bb4141499b8dfa21ea4ccc6530d71265e23e83fc926f0ad449b4995866e14f24c9c24f04d1264633286c8931f1a4c15048d78dea235a4c6c51b0a7d262e39983789313094c13a49878d1a0a824c2c6f31307132c34586e89177096445d4981830207724bfc09312fb12d41e683f892f7093c135c2d704d525e626186d492ef1a4c3e349758cd60fe24b9c273011221524b8c6a712df1aa41c0496d876a115c286496b8de624e24b4c2f505ee013a4b3c1e502d2079a4b2c1a50545258e0d4804e92c30b7c3c4495f847206440f3495d830a078a4adc5170a79256616e826c92af061c13c49558336254e2f7853e92a319dc33c87b706921ec24a7c18704e525362f0853e9297063411c81e692930e541c986c2928f06b40f149458d4a1b0a4a1c6030dcd25061a4868f082d24fe003808707a20fea49ec69d0d7124ee2ac86ee92731a9446d4937846a06340f34935866e1502499c1a303c124c648887ec925f069412c82a2925b0bcc34686e6925714442b585329253094c13949278352247648e82ef124b198c1524923834a096414e49218422247e08f804e923b0bbc14e491b845e06a40f24919845e013a48bc18304e524561e783f8922719ac28d88ef07f5244621083c707c9243e2f2823d076a1c0c322490d85c21af2485c68b082924261a48560920f0234476490584ae240e0428274920308d40c682b503b923fe11a82390fe923f61e283e491f717bc36248f988aa021c07348f7891210cc1f348f58cd21b22479c2b905761f02478c3b50a1923be043800691db0f4403a48eb8de61fba474c7cb0b3a1f3a473c7ad1002167c40248e5856e0ae43d548e38b420ae40ca81e291c3090c32148df8ea21cca46ec4a907f1236e36286c70bbe21d246cc4b50d8d235e35286c491ab129c1fc48d3879a105a468c257011a09d2467c489119b04dc27248cb81da0b22464c3d10ce1231e28b85950ab9231612b88c384aa001a460c12300d602ea45fc133061522f60c5819f000d22ee12d800691730f3420a48b7896a1b2245ac42f0ff922ce1e684109163171435b48af810e0f441fc48ad89221ae2455c159009d22a62bc8802914f12441f148a5813e09e2451c47d0d6922860b881b8913f08f4192489d85ce0a0a44dc14902ba013a44cc5110a95225e3428282912b05e4132489386560f92448c5e5033614fa447c17b04c9223612782669117082c103816b03e9222624c8887894a0e02442c139060d220e1dd8508910300ec105487f826e0c1a43ec2b5064121ee2f486c490f3093c1324877849a099a43ac49f10e712c41c04871849a09a2437c49b09560e02436c4a70d8521ae34e86b690d30eec122864290cf0aec194486584a20a0a431c69d10c30b5435b485f80fe099a42ec18d04e5216e35588598d5a0e0242bc1530286013a42ac1830326001a429c599035a0792428c32d07c1213e251884d896e0e02425c42708821dfa424c80b084e2032423c33707ed2116422882f0ae220c2422c57d0ad620da421c183000d) (ReplayFast.packedGroup 6 0xe025f5c5c50a612fa62a0853f072a0d125f3c6890c12156a5f2c8250b0a1eca5f1c12300d602fa5f0c66707f12f7e1dd86f70c892f76304851d0b852f6e11a82bb063d2f6611e8703064922d65ec88b50ef52f6621584430efd2f5e5ea878108861ffa5eac441087a1dea5e9c413082a1a3c1a64bd18a3219c25e7c399072a0ff2528c02100c5262e3da85cd0f711d4635e86b7090a124c34c87348e9f19bc1fe474d8f1a05ec3ce455f8abe197c2b147438bb20e02394c43d14a11c9e39487268e431ca439047158e521c521bcc74306f11c4e3a687128e8f1d444c5472d8ea21cb239cc74f0e8d0de639c8378964b0acc59249d58df627525a8c43114a52c162108a6694fb129453e4af98b462be24ddc6891609267622a89ba92af09544ab495f84a226724a7c59f12bd246e157891a921f167448748e38062238a450c255129d212610a88a08e972d4442440a7814e1d2a5e6c2f30df20c9a5e4c5f911312f1654f86b897771bec26585068e970b643a58754975f0b8c5a3c49115fd2bc634783490ab52a8e1a48aa28f1712445a340a7975e1d7412f83d916522bc4053831f055e2f2419286fb0f161a5c12782d9153a1adc132807700fa17140bc8b830232044c5068203007601045dd478b97021e2a053c2ef05e22c5401d81150232019c05380fb0006005c1bf8bc497932bc45e44bcb80fa2c025e4cab5153a121c03e878091bf13143a0c37911be1d025e3c67b05092b1633d8ac4978b07d41004bc3804207725dfc32d06a92ec62fc86d295e31d745d782b1063e2c5401d82ef165204541788af1010603ec1bf8bb911152ebe3ae8baf064a2ec437d875b148e2b125ddcbbf1776013a5e0c5850b1620c25dfc0f101de0e0400389e1177b07c41014bbb83de07b41c080f3000d2ee62e28bb2976f121c35a4baf96522eba5dac0771197232c0894bb38d3a0b6435b4bb195da1d925d7c2e5153a01dc08980ed049e1a7416c82c8975b01dc54e4bab8d3a2ea2490c05d1241286650c81149753121c35c4ba78a3605da5d2c6650ab92e8e32b8530974302dc150493b92760a9a5cfc53116d3195c134474b89222da2318c4cf0a1218c43754749847e08b402740a981520f5c03a473383e205da392c4bf0da917ee1bc85fb0e661d443a447198e4a1d2c38c4b9d884210ec3bf4b9b8d2602e41504b998cd21ba25cbc24f16fd2e5623684690dd12e4e1cc839b040d2e4617186b896f710ec5bd4b8f85c62bd25c6c669053d2e2e127885e971302cc2094b87806203aa5c2c6970d692e0e3b9817b0f052e061278b7096ff01f41334b7d871a0e643204b7b80fa2a5a5bcc17b10612dde2f2854496eb05d45b9c1730ce12dc603e8b6f85b2099a5b6c2d916792dae15f832896d301fc57a4b6787ba0f825b2c4bf09c52d8e37c86030c792d8628d854296bf1bbc2fb861a96bb17940c8854488330b945a644138826198420c410b8216081a5adc2e315fd2d6634783490831291e33a8a4696af10cc21d878096ab0e6425c4b53849a225a5a8c433084220625a7c6790cf61f6a5a6c24d05012d2e2f5864096930b941924b4785c62b6a5a2c5970c06190a5a1c3c7084201fc1f149ab82f626aa25ec0fd09792d0630085d90c812cfe03f8876967b09344474b3b80fa0f8a59cc07d14cd2cde1a48410966b0f1c21083e0966707c42e14b3185c6099a597c17b04d12cb603e83e687bb19541ee8532965702b420a485f85c6217a594c47d15692c9e0598414964b0a8414f80af12c52c8e0d4829e9643190c3228b1f87322c762da8380963715c42c4880296330b942fb86d2962f11ac2348410944f19d45134b1585e20bbc027485b8df6164428b89d5075e216a454c8a90b1e15dc3db48a991521eb2589c07f14cd2466120891896230be417d804e961f02cc07446ed8056018a375c6ed0cba1baa586c6b9161719441f04b09878e101a583c3a50c412c160d5860b0ab92c0e2ce853c93cf00a44f34b018c9a099a57fc6970d712bf628b8ae495f7268c40f4af9848a2bde01781e495eb26641334af38d2e1b52578c03b02960462397c74d0e5d2bbe01881e495db121c55a4aeb86560f82574c48715cf1a7435a4ae58d12180c2ad4ae38d12147c3384ae18bce1b0a493c2af124d2b7e20b841907a6135a56ec23506412b6e03f8ad9952a099a56bc4b515ab0ff41ff83cd08b92b4e34e8ad1891a1ae2567c2b504f51cee39d8378959b01e41334acb82f616040e14ac98b8a1b22563c24f05a2099a562c24d05092b0e33083f6958312d41fc4abf80f22a2a0e7c2a1039e0a9a55ec3cd088e0fe248fc2a30542086c48f4abb890e1a7416a86b8957310541b0841a956f0a740e38276956b0b6449e4ab387f619bc13c4ab184a609e2557c2e5054d2ab613b8aab8cde0fea554c07901952a9e03b80ca954b197414f4aa380620dca550c48707c52a7e32883e2953b0b644464a9b865a28fa54cc3a506b12a5e1348a958cb20f8a141c68705052a4e11d822b009d2a4621f8a50951f10fc5164a8d85ce2912545c2d704cd098e127817b04c52a2604c8274950f0ff4542c07704cd2a0e0bd8a8180f209a253ec66714f929fe0bd89ac94fb14341c583f694f7049c07d4a79808a082253bc2750112026c5344a75844606f2539c67b050129c60d6829e94df04dc18549f78dfa)) (q (ReplayFast.packedGroup 6 0x17342e78c3d0e3a10ec03b807b02fe0f241f0832b18e61d543b38cb5196d31ce33d867719ae322c3ef87e10336145c2a1471d8b9e17342e4848302ff097c1bc871d02fe06fa289c5130a5d2f6633a8cad10b719ec33b8c73148e1f7c3f187dd0fc20d4442d47e7995a31cc32d8251195a1f8c3c887e70fba1f5c5ec82f5190e31b2656c2a919160ca411e883e8e431a7435a8c3d00ee0f7c6568720995f19542a6472188761a7435a83df00ee121c35b82db0eaa1d9c1aa8cb518e632e2165cc9f0d3a0b2c66e86b8860716bc65742cb993e337c3ae843b0d66123c24184910d3a338c61e80770eaa044c076873b01921c840e081eb06060b2a671c5cb187a01dc449876699c3121c3b24cdf993e1a7435b8cdd85aa1d7264cc4cb1931336e11e80a699b3121c57f4cd581da044a664c6910a3e06c42ae43118ea6327c18887611986331e5cb875899870b643ac4ca185aa0b643e04311993e32843b0869d19860c4466386b8998b0bb43694311862233123a2c2ed059d130638187648623332416d8cd5187a01dc2608ccd0df2332c4af8cd1062209ec0bc81be8ba7174c1bc8744898301dc16d82ff0ba21dac37c8cd70ede0b14233c73b0e4e089e11381c0858b1a742608467058a2bca66bc675148e1e9465accb50231335666482db0d3a16bc2e58cd300ee30f2669cccd0df2332c33a86d305ca0bb4668c23d063e0aa4667c7df18bb066c62e825504f1332e3d28ccb106933363d08831199704640cd80411979332634e86b5198f121c662c7650e061daa661c8590eb933061e483e0997f022404d8ca51433146c00348938336315242cc43b0d3a0b5435b86b90922121c1c4848310b2031c1ed87650ed61bdc3b7867505d21b5420388de90b3171416a869d0b5a16bc2e58caf197e330c42c883f0f4a066c62a80890136330400348598dee1e840cd8c550112026c00382550a3609cc449854305820f1432c868d143219c41cb885899871e6c624882918aa32ec04d8cc18a36150c29f86370b3a28341a24cbf9062209437b8834995f19d417486d29943327c6508caf0ec132f64628278996b00ec1548b1519691cde22187fa892b1cdc24a498785e6261a65dcc4b0f3532d613d81fb063d32be3ae8cb5195d32e603b8cb7996232a252cc2a904a6296265ac43b018e01dc62c8cb119672f1c3ad4c5d8f22066c62e81188e571c3c3954cb184962972639c67b169e291c3ee8c730fad32be3b3869d0b9a1ad461e807707be32b662c852f0cae32ae3248ca9850a1d6a653c43b019132962e286b31456150a651c5170b2614fa650c2230381224e62a854300ee224a64fc73f0ead3276179898299370b941834c998896141a64bc4c3134532561e986709927257c3f24c9185ca2c5436a84bf1105323e1548c29865230a41914631864a18c44da4c8d8cd209e2645c2f305520c8a644c4cb0a11321e26784c9009e00ec5f84c8580820072641cc570fc91cfe3b6873f0ec1320601d896898ff0ba4168888498fb0ba411182d106092e0e5c182648e7f1cfc50a4c7b8bc21b0a63acc7718e931e61d7850898ef17b41c04c759062179c1c04c7388962eea638c7cf0bc21f2a626c5e9189931be33c89a298db0ed42844c6b807625a41924c678cf61efa630ca4f0d8d2e7e0bd8b9e98af094c15482728e7f1cfc3a9487f85a621fa628ca0d07011c460228380892f1c4424b4c4b811230ee04d80068e7f30dc61e807700f61cfc6288c3b1896315462b86fd0f4204640898957008a06640ff80070d9203cc353838098af20a43cd81190bd231b261dc07718ae318462c895f1875315e2c5807705fe315a628cc5118a6162c62b88ea8e7f01dc39f8c6318ce31aa630c79318c20464636c6c9008a25c2635c0770eba1bfc62c8c6992be1f8a633c6cd09ba18543858c5918cb257c3ad4c638876317e09c80c88e7f01ec03b8a4f0e7e1b2463086f50f4a317c08c4c618f2631540ff811898bf255c0ff8c5d8082316e003825704f1316612982a904e91cfe03b873f05fe162c62bc22318aa05e40de4c5584f209ec12982c098a71bd4380882c91d723ac3fc4c51989e20fc37e882c989f1bcc3788828989b17bc418473f8ede1bc43b5471187c60e141f244978e221cfc24b4c4b8e021bfc4144c3982060f8a262cc39098931260cd8824988f31143fc86f10fe9311637a86ff107d310e3e986f50f8131062f786c8987f257c3df4c3d8876031a61dc7d50e021f7261cc3c908c60f8a61bcc350eb1119e1e4847f0982119a61ac43b186701f40634c31940e1fa24c8c9910a8530be0cc827a985b0ba436a4c2b85d2302a614c2f11369309e17286d2984b17e433e86d08b8f171c289853098470a8c18882a696070ccc5814c218666164c29e4c1f809a01241244c1d8d4e176c3644c1b85d2291260cc2e50bee1b9a60bc32906460bc4549496f8bbe17cc4b786c6982b17b42ed838098271a8c174897898230a7c151812900ca02f2535c43500f629aa607c6a312f130360cf8a0498171a8c5d84c09865614ca603c2130c193016196853298070ba418249798cfe25e25d8c67d176130063b88bff8112001a5fec5110a992fee2c681c297f317cc5fbc5df07012fd612b808904e92fce20a83d307012efe2c38bbe97e3046408a808901f52fbe3358410942b28543634bed8be6) (ReplayFast.packedGroup 6 0x35362e686bc9a9712346a4c2e300f22bd26a1c6891a8534362428d0c9a8f11f43654beb97d621b24e6c69113992da61fb83f9065601dc5b485329a8b0b8c4d34d438c160bd43734d4185ba2b6e219848915b5251e159894693ab0d244ea4d3f856602bc0744d3d8566214a69dc0eb023a039a1c3c5330a620e1c1974051865a10dc0284d39854619bc48549438de21a244a14d378cae223a69ac6a50de21b1a699c59112b50c462c883109a6312dc2f386c89a5f082c10085d903e934a60a88d289a5b17fc28e855c9a5708e45064d298282013a4e1c517138526ce5a28d211365349e179868d06460c845cc87309a4b04c40624afd8b222bf2683cd070d6d0ece1a483b29a47132c37b86e49a43180c34486e5025a1b9a68fccaf0805347632086eb0776133c0274d1b80f60c0a36cc32d0db1346611c863c9a2f099c68186b89a2b05e42a04d1380fa0b12688c685085a0a1432c840699bf092c66f4d0f8902343634d86b89a171ae435b838909021cd2684c13101c1341e327852e9a0b01e41364d0380ee340623e83f899ff2e8c13249ab8b9a26aa5ccc11d02422e6266ecb1519b931761968c5c99fb05ec29a4cfb82f209b267cc07704d933de2e486990d6d33d6005801703c533ce10582010b7607d2678c3cd108d33be20a82a3043604b417e4bc98ad219f45e44ced88fa1ae2675c64f0d6933a6335865f1475339e04c8aac99cb0cac2974b9997320a82671c2590d2206c41534cdf82f209e266eca930641139e1d284e699af105c208812b00ca02ea669cbb119a3193c2a44ccf897e139a666c413082e2b7c337812d173532c6658853c99970f341fb4cc78caa1522661c51d0ce132fe04b83fb001e039a65cc49f07f132de19c89bc996b01e45474cb180360d122c6c3a50b1a187a656c6a9093e1b1a648c151191709041944c5d80fa3172644c6a90d8d321e2f086c513da199429e4bfb84462fea640c5170ac131ce33783f8929b167c4a64c6d88aa0fea635c69d0fc9271612289c498bb05ec5b4817b0a6531261fb83f9184f00641a34bff894a0ebc286417382e606d25ecc4990992141a4e6c2b1162a0a7c15081b313992bae12982ad05450ece34980b311a508fe11f83b31695299e19b89110a81275626588b2922319ac1fd490f8cfe130c36848bf8cfe100a449c23d0651216e196858710b314bc32a83e09077120c35c47e7833609ea3e4cc3b0f2118c605b83d51281119e0448278886b088c45f43038846299a165c6fb19110b1621a8aa085870944176889682ff0f5c12b8670827b04f464f82c30ec21d4c2c582cb0d3a162c2bc858f0b0a159c0bf872108ce1f9c1628b970d6e1f0c3e687c90b8a0ed4381863b0a1227542fb84bf0da21f4a162c5670cea19e442d82c50ace0c0c17986f90c611f9e16c87c3121e1f22233c7cb05b2119a390c69d0e2f330c5d442c5858a20b2233cb970f950b2e5c087ce858b19cc33a8679144e20244118517076a112c1a4855b13a20db42ff833307010b0e09e858b0af216142b382c3101e204c18888108587327c09e858b0af216142b382cb0e421a742c585790b1e16142b382c3058a159c11e832506520b9415487e7100220bc3ef84670cf62f941da8c6d13aa190c25f871710691f9e0cd88910bca080c28d8519042e07d2233c82f0fbe19ec5db85c50c7a17dc30186d310690b162b385850b1e15e42c582c30e06159c1628be50ffe209c62485e519450b1611e86f9090e0b140cd88910bca2ddc105866d0a2e146c00a82791076001c57f808905b61e7a162c487047a1be421d88350cea2bfc5c282db0f3a0b1423385af0ba60e1c1f3807712be32d4667446785b619d434e8cd30da601dc17282ed08ce0aa418f42c3906220dc28b88050d3a066c16185410b8a17742f8832b176e20a438e8ccd00ee244440f838108961a3c1a489d08f0b01dc62c42cb827a162c2bc85850ace0b2c390c7830f0a0c443c342cb993e0b2c09e47178bee1b42181c8190ffe209c1a48afc859716142c785790b160b2c34e85670e3a1ae435b84870906123c2e282c30e2e1c8442c87e70ba60c0c41a48598336224c4488b770a2e146c00c8bff0f3d1f9e2b38801105e2f941da86030c751c8642c87178fe21fcc188c51711210b0e4188805058620da165c2d50fe21fa43f987f50bca0b0e0cd8ca2827b1d4c3b0813d198e327c09e8cc282ff3284663413d8ea61d8464f831108760b2c39085c502fe1c7409e8c3d00ee2f6457580770e3a1a741618717184e333a38bcccd04fa29646568cd119222092161c69d0e3a1ae438b8077199a1f9c2e982c5195a332c1618c2784a20a123f3c077199a0e1c1f08659191e32a238bc0770b5e1f9c38b865919510b0e3c882c319a12bae3258aeb18e52f6603b869d090e120c24783db17b2174c3f3c5af0b621c5c32d825119621f7a38bc2a9195a309c19144678fbe31743ef8791033632fa161cc81023104f621d871d187a1a7439085c500ee04f42e885cb0ed61c5c35c82ff08ce0f2463583e10a4e0cb432d87e705862bcc25f876518da1d7a635c69d07920b141f08cad0ede149c32d82510f22046411e8c6a8e2f192c33a867b0cee335c1f08cad0fc20cb43eb86030b2e08f431e413d8ba2172c243848305fe10ec3a38717027a032238ec69d05b622b20bfc5c50b92))) (q (q (ReplayFast.packedGroup 6 0x193450d4e998ffa202c62e881a9d2b20c474a88049d2f00541ce83448b0316042984e9598ba204a749c37f093e3a32626cc4d0bca20f2748c33707fd3a3e2f7881a9d1b20546db87a29d1317a436443878c920e1a68ac2e91d11287e325864d00fa287c134832b1a293a2e1968a1e9d130b441834e8785ce0c12742c07f158d3a0e11a80a69d030b8c4f44e7f82f20cac29a4e7d8b9e124c35e4d0585c6341273dc2b7151139e60ad83229cef093c5454e758562053418f4c398132395a080c101187139ce0488e569ce306ec09e4e6f8ca23092736c18b033e39ae1e880069cd3025413d4e6782e206d2554c1351551399612982ad04ed398e05582a29cc311f40894e5784a6395a517c693145d397e25786ca9cbb0b9c43f4e5b85ca221272cc0991caf0ab413a4e55865a2c3270ac18f1c29394e04f8c589ca305ec0df4e4f8d2622ca726c4af0d8d392e407807d0f050a1e417817b0f9909fe143864d04fd392616f8cd89c8f2ca43d34059865a201a019c05900653916109860e969b19ec5a64e4385be1f52720c2e506092de63dc8b790f9d38fe16f89a69c7b1f3c11187a6941f06242f88a0e9c7717742f883809c731f3c5d887cc9c6f173429a4e35867202741fd4e338d8a0e6436348f591ea09e2718c6470d6d38be18d813c9c5b10cc2438e2b99d635642988e2980ee389e0bc827a9c4b055409e4e0f81fa2fd47078e2298c312bc6304e2384f609cc12a87c89c430e2c1ff4e1f8cd2364270ec3430e9d383e0cc88c51c1e09d270dc643071e18f270cc5831aab0cb421b8d549c2f062c13c4acf831a2b3a70ac0410415384e0c6827a9c230ca4191824712d117562ea853e9c1f02245344e0d8b8a228a705c12501f538262eb83809c0f175c3624e0589962cae1ea8b2a9c07194c1324e018ba2122c35e4dff8d12157c2ad86650a3e24b46a181b49bfb178c2ea83809bf70ac41504df9899611342834df78be2150a6fac1871be706640034285849a1a141424df18bd61d0a6f7c9110a7937b62be861e9bd7127c3614de9857600ac0704dcd81220adc13a48a780f6229a4d8c69313612e663468b9891ab0f3446a4d1d8dee34726e2c2dd14dd1a1e34382868787065c1e14909855e2422648c66b1b9926ae1578c908aeb15d44d549c38b22270a500c2dd1a091cfe0dd873e93cf279c50049b1889e26c248dc2af12352b4e16d8ad297330bec5cc4d2b8bd634aa41dc69b10752f0e1278abe977b17745de4a9b846e2f0a14ac663052915b62b68a9a9b4716846d14d918df236426d9c68d1b65348e3458d2294771a4c51d4a578a2e295a233c25708cd308628b8c209607178c5814c6f884231ba525c693149534ce3498dc498a7178469948eb98a623aa5eec6ab17b92f9e28e8be6977b06245de4de782e206da6f2c47d07c13016288856d1809378e32f8be89bc302540c982769bbf34ec05f4ddd80ae00da6edc05b0065376619b83fa9baf177c3624dd587160f02663c12d08e2135a2b9c573198e101a6d4c65f0a7d0f0e2d0833b1b520f0c2a24dcf835a1a446404d878482361a6d3c5ef04152f0e0c78bc29213166c34881ad069224242b08241045e373a484c1ad0b36369c48449e78b42279a6d3c66d0cbe06b42cd8da6937f0cdc2d089be9ba702746e4c08b000d32466e48c91162932062ca8c809ba30b9460742958cde0a5420d4dcf8cda2e6a48dc91b035208bc6e7800d03bd373e025803512352e6e58a8b9b009d35ce6b9803503c537361fb83f9003201940034dcb896e1b2a6e4c321064608bc6944dc78006002c67a801903ce15041078517037137161ea80b70835342e6ab8d0a9b8719442014129854604a414f4dc180320d126dfc6970da136f600781dc9b77096c05e4db987a2215433782769b5b27641a18dad0a3236de25984a10701339667283fa9b6b0fec1fc8393068d36ce0d482f9053d36c60ef800d03c936be0c781e6942309645084dad93b202746d5c66b07f932be65784068d771a7435d4881846e22026d4c02906760dc2091c06b0245369e14f81e5005e2c526d2c5f9121d368e0148da1832e079a1e1c38f0785367e34b8bb09b3b001c48bc255122d366e23e86c69b1b17e433f8d8c8e4f1c9c39d4d9986920dca6cbc2ed181536561fc8d93811a001a6c8c2f50c0e1b9a2b4c5cd0a2215a42984d8b84b6362a6c7c5cd176d362e58a8d8b009d363628885690a95362e05a82a09b1300c40f34d87805e079a021c08f008604426c2c5e113da1b1433285428247048c05e48d5888a23526c1c4c90d5a1ba25c8c697091a2e426c0c25903620a8a6bfc03701d135f6072800b01d135ee2aa834c9af3000c0db430389220c0a6bbc259000d31762c38c5c9aeb000400281a09ae7077c02c81e29ae301fc03c877c9adf0b8c16e87f69adb1a5c5684a4b84b6292a6b5c1971ad306140034d67906a202440b8a370fa5359616f892584460c1214ec9250539358e08d89e28ac71a3c2cd83490ac510fe21f80ca9ac3121c5508d590ca232945d44c95842e086c0bb4a5b8d5a1a2c64a439d873a296a6afc257056e240a1ebc3d700ce11ea478c45111e1357619c8ab29ab708f41054d59953e1ad26abc6990b961ada6aac3e50caa14ba6a9c3a509c50a9615d8241045e2c5402780af0549354605588f89a9f02cc349844911a5) (ReplayFast.packedGroup 6 0x180426888d9100610fc03b8ef115aa12cc1c0443f887e04c444f48d985e61be437484d1079a3a7c2ce89d51dbd05ce33d86790cee00cc06086470ce6145c46c8afd079a05cc33887e304b6096400382d90686027478786b89507098c22086790cee2a0c40e83cd13fa200c55fc44705b23b12541c26301fa145c4bec8d9088219ec33c867312fa0f344fe867116523bba4bec9fd0ff9236616c8d9a84c73b8c55f82630ed9235e37c86031259098e019864d11b2098c3cd8a831049098e01988d90cf619dc220897d11ae3c5c01986f516ca01e47608603125a1f7c16b82629d8301e4547880496cb1e843c882f31285235e2c588d700f22cbc547880091af00cc37a86491d821e7429885c511ad25f601988d90cee25f44178b650f3d25f601988d90ce63b0c223834919e222cc5e084d10066236476183cd08821bd433d897d026a3c6c760879d09622da2761c6790f32206c5b2c079165d2afe77180330c9a2d947618abf0f453b0e33d86790cee00cc3398f2308823b9c7614f238dea3c7c41388190fba0bcc49686e91e43182426883809d873b0c0194f1f89623c762f689449d871bd433d86770d8e12c424f8f1d0f3e04d47614f1d97863c6e1c087911e2b18244964ee78cf219dc78a8ee69e330cdc28b859318a6265440f8c15079a127c74f4ee7904e20641e68e9f093e3b9a78ac6771e2a3c5e554879e9e2b0cdc326851713b6164c0bc899504d2176c2f680771e2727741c04b658cf619e433b80c10ce603f446c882b0fca20e441082f30a2e376c1e68671100e05cc12d8259107a001c1d28343013a0ff423e8e8d0c121bbc2208b6491b31bd446c4f119bb619c412d8259000e2ad41a1809d1e1f11f456a4eb38c923aca786c4b518813c2e75580069b23146c33841739b221be428b86030b2219c42ae892d02e537fe19e85f10a8933c637c83490c06165c6ff49d5848e0ee459048f18c06348a019c03313aa1ebc03e88f10f5527560198ef71dc619e43d884450f5625ac3dd82df1dfd00ce33c86771dee3b8c3398cf1083a10ec22180330fe61fb43f589d50fd13bfe1e68ec480470e040278023000d33c677b8ee3006633c43f5807d1dfe1fdc5b7c64d16dd3c162c98a1e9dff33c43f586750c9a1bcc5bf8ead85ae31843c94cf18cf21fb426586770fe619cc22288b306921fa42c78a0700ee01e43c984a91d5a0d5259bc44b166d00ce78280329403178436248f185a22c02019cef71dc603041bb803305be23c46788a0109961bdc16f867b0cee2d1440887d90c06348c37586ab0d5a2c4474cc23f0701280633c86770c9a2bf45004cf18cf2207c4098b45879a111476248f185be19e433b86470ce623c437b83b5168a132c2258ced0a052d1633986770cf223c437b825f0c9a3c2c500c88f103523c640f881319e220da019c3770cf619e433b8ef71dc6030412f86731e1200cc4788b45102a20e4410883d10660f34222860302f6348c50086ab1d1a3a9a5a2c6770ce61a945a286791d32207c2f4886c91e33c2433c86770ce623c440a8839104233c622889d491e319dc33986a511e22d162658cf091e319e433b880b169e207440f8451094e250c1da88f105f22d144f2850280673c240198afd09963bfc40a87e5107220f41e684450a2e1644301890b0dd60a5c2ae4eff89961a94678c6e519e22044301881299e31a9425386c695fb0d2c40e8afd103d00ce7848f0b08963bfc0198cf110793bfe77f881099e3112c2538cf09e17202c40f845100653c2637986f710790dde111858b038100ce19b83b50b3a0ddc1b68033069e0f342658eb707f6242c0058065014500ce4ed8b45001a00ca783c2df04cd3c1632682d116fd3c0e33b88111e033a6c4174eff9016204c1a48afc9dfb05ec77dc2d904c92b962cb8ae49df30ce41ff4ef78eca3bd43ae4ddb879a0cdc2c9844706920dcc1b68e351bb53bd609c8ef388820322778c33d07013bbe3eb879504b2096c0038343013a0ff2776ce9f1dd70fec23e807715e9366e32385930a2e22c44ca44e5897e366c2724ee98b1e162c402497d879a1924062807700f225f41fd879d0e9a3022773c349079a3a7c2c984b117ce0e02772c591190d0cc619883809dc719d43b74ee18a2e287a76fcb110dd21b9c2698607009d3b763268ebe9db71eec76d88069a4f349c4964edb9066317440a4ed9949e236276bc64b101a10e44124ed5901a12bc3cb4ed397961fea763c07706563b1a768c5170322150275ec1791d793b3e0b481b49d17191c4f4443988723a2a766c6a511f53b2e35583809d93129c6134ec788fa0ffa760c17b0e9a3b044194ec58c8e193468b4ec390061e7c03c843e9d831a9446c4ebf96fe205275ec5c50a7d3aee111830a9d73191c5684eb789523ad61e68e9e919322ec4644d998a2e17944ca48518c96121c428433580520cd46cc4e439c861f925fbc4a317ed11be087811908de03ea759c17b0b9a14c2758c7a90fbe3a6c3ec43ad934a1052011c023066a0eb41bb4eaf9ade1e8c16f87929d5b0cac1ff49f19ad627c26b9c5951ae53aae1fb801907f13aa648c831301720a72613c3f707f225246134d738a2e35ac4f38d7295932b24297447388e619c2753c64d07f23a9603b82689d470b644f44ea186360c541504e9f888e211a597c64d165d3a764198e9b82f6)) (q (ReplayFast.packedGroup 6 0x1bec060898307d338943cc406d8cf6030433983e905e62d3c3ec83cd00d90fa633c86770df619cc4c186e90dce207439e880b099e182c19e874d09e62a7403b807907fa0fa43cc474d91361d3205dc4110a060ea41a6406d888a132c48586fb13060bcc17b82f50176226c0368bbb17b22f4444343e987d2013c01e81188e9b129428683b1009d0b2e14381730cea0b2c53e874d102d29f633a8a7d0f4a19d433c8823088a199c46e807716dd29f6326807916610e1e3268b30859705cc14386750c9a0b2c5b88816859719d433c8823144e145c5238673079a1114338825b04b2001c16c83431dd63aaa143c173006619cc14382cb0df619dc33c867b070e1f9441c882105e6132c4c18d830dd6199c355860b0702226c4168b371db520b62228a7c870f19ec37d86a5070e132c4b5898305e60bdc17a87df0fb2317444d804f0fae0edc225850a870f19e4326881b02f616141c38a1b10150e1e35286fb0c922faa165c03302e60a1c33a864d108220d433c817b10460b2c50d88168597129c1e684451d4d0a1e32686730cee19e433d82870df60e1c03e882d0cd21a9435586ad0fca20e4410838105e6132c375860b113624b416584ad15152a0e16b87a2925b0ec41c7838b009e256c05c8553054d20b637d867b0cf220b437d867b0cee19cc72688d90e7a132c4c186e505e60bdc3f085170c120e0424d83d314b611ec03880f68e7b1bec33c86770ce62d3c40e82f3125a360c39e48d989563c721c3c679070e199c35286ab0d5a205441083811de2111425283f6870f1bec33d8679070e20b63f28c9d10410e1e37d867b070e25ac4c182f30fb10e1e37d86790ce6202c5a78f1f10da0bcc2ed8d8307010a1e33a88410e02293c47d41738c9619340b9807d070e0a1c6898b310f350a1e416838702e601f43268ae30cee05cc1438f01050e05cc03e8a83050e23644164287905a19ec33c8677006619cc143882710321f7441582f30dea1a941314a1f89a238cc1c04287905a0e1c0b9807d006619341438a1f15c71a94545ca8b0f45287e50f87a314d72d444034a1f8876192c37a86c708fa2cea143c173070e0a1c33b864b14d61e7a143c28702e520b61c381730cea192c4168a6b0f490e1e0b983870e9b01f45b742c580fa192c162438782e61d341c38a1f0d4a3a7250fc173070e287c1ec8f02943f0e1c0b9807d143e2a0e5978832943f0e1c3a688d980661bd40b9843b00fa19ec33c864b0ce62cbc40d87df05e624b4374860909a22cec23e8bed0d950e1e3a6817307b219ec33c86770066030446c86650d4a1aac356882b0fca20e44108381070e201c33b88390876287c4fe8591107923663a68033150623644154a838e9a05cc21d867b00662b8c54188d90fca201c46b89fd10792b8e33b88d910712a0e3a6817308760f6433d86790066030432588d90fca20844f981b31a522cec23e873e91b31bd447d474d82e601f433a88410e9a2cbc41a474d82e619d4527882d087600cc17f874d101223ec4fe8c468e9b289c143c51708763c120b9c03301823b8c0b986a50d561ab4143880d102a0e046a5879705b2191c32682650e5a1adc0bc81410b8a2a4c506438793e630840d98b551a5204f2143c64d050e0e1c46c82d90e9a01e454e474d8e9a099246ccee302e61a941438bc30f450e9e1d38838870f3b8c0b982870d4a275441587a308822aa2143cee302e61a9433b8287070e20e45b2882e870f0a1c77181730c9a2a0c1c38efd10490e1e333803308820e1c5b288d915c52d963268efc95c72afc323883110020b644cb86f90c061adc19585c506b208f41d08640957f163c2c28800870f2b8c55f838695c719e43268efd10352afe33c858b1d662afc40d4a839dc605cc352876c850f3b8c0b986ab0d5a3bc435286670cca265c14349d58d561ab477889978cce2a7455a8077132d236622089fd0ebd0a1e77880fd07023a341fe809d0116283c00341739dc600cc0b9880d050e1e5c6a58079102a2cbc37a88fb101d0a1e0198677102219ec3ec88d71026162c3248287101e05ec7598531102a171437a86cb1b9624b4251873d8c120e02143c0330cee204433d87d911ae204c2208679101603043398287102a1cf44fe87fa8e7b27cc0d98d290e5b2ca409e400d8692164c28b83d307aa001c1c0833b18420e3c2a0800d06e10a1e17986f504c724b43748e331e4105ce33b8263050e05cc1d3c8271a961e7a0b9c26302e60a1c3968ee30cf600cc1d387dd11ae20a21d3c67b1a960e9c3c8472d8c8e1cb43cd8e8110491cb62c58d4b1d661e72143c17304c63b8c33d867700660a1c41387dd104a2f9446b8eb310510a1e0b982630cee097c326872d050e3bea396c26302e63b8c33d88d90eb60e9e019825f0c9a235c5bc8efa870f1104019825f0c9219343398351088e0d2467888b3178220c45bc84bf04ca0e1c298872d0ba21acc39e83a709c525f633c8b4f11ae207a46cc263088205cc771858b1d6623644fe880091b319ec2c58eb30fbe19e440d83cd088e18c471a843f800e0964571417384c63b8c0198173087e2f0c3cd443f8cf619dc6a5879f0f22145c46b897d0f4105ce131867b0cf219dc060867302e6209c40c87dd0a2e0f34788417384c63b8c33d86790cee00cc0608673150605cc3f0881d106e0bcc37c892d0dd2) (ReplayFast.packedGroup 6 0x1f52010c28701ee05cc1d38673006606b42cd83490ac219b415380b9016e147c77185630c16001c0278021066b08dc19a443985ae1e4a1d3c0330882192c16887e908721fc42ca8ee0866b01f4019864d14460782143c67905a21fb20b9c2d10fd503de77180330c8e03dc19a86770cf61f8417982af02e620bc143883905b227a441b86f904860c82143c0330cf619dc31087e082e70cd433b803301ee19ec3f082af0dbe3b8c06087bd10720e9c16c828702e620dc1218bcd0b3e246c6944173866a19dc77180f70cf61f8441384410f7a20e436f82d9050e200c06086470c9a2c6c1d2826700ee05cc35c47bd8c4200ca3a6c5db0a851b7e33b867910390cd633d833501ee3b8c36f874d0eb51ede323864d04ca3af435b474d8066191c3268673035a0bcc157829d053e02e448c82d904ce099435c807702f211f40ee874f001e22ea36fc67b01ee3b8c36f87e50dea24e236fc0331dc603dc3b68621855e0bcc37a8adc881b06b46d888ba866b03dc77180330182191c3398679169e06b417982af053e0a74334866f04b61e6c4be80bd103604ac37486f51d46208207bc75d0cee03dc3b44287879a111c19b8eec81ef19ec3ad8ee30c42180c0198599050e03dc16f80c10c8e193433981ad066a15742af8bd70cda145c20687ff104a160c13286b70a5a0d52206c3cd05be19cc09c8ec5060e103455746218cf61d6c060867300663b8c143833517ae06b41e680f705be191c62f882913d220942ca851719021e6c2ae86690dbe3b1420682a6866b06b41e684470c620d242cd84110ac22f9c268851f000e0cd41c0428781ee0b7c33c8ee30066191c3398b4f103206b46a58799058a206c4f4881f050e166430180771a5a157c2ae834b0cd636dc1ebc3f906b60ff2162c6731b360d2c64040f78cf619e433b8ee3006619cc16287f30fda1f543fb86a501ee1fd42cc86030f7903de16280331dc61fdc3f786730cee1fcc33d87d50cf21fb41e686a50f361fc40d680c10c92191c326874d0fd20e942c487b70d921714310852f0c3614c4110832b0bee05e456a85f30bbe0e04268847b07ae1bbc076812501ee0b9408482cf03d208023dbc47d096a1ca409a87928f37165428b89d90f6d0b1633b8ee3058a0b443cd88390de2221c2f48944910f19dc32684b5159a1e7a3cdcee305a219ec3cd87dd0fca396c4a1479b80663b8c3cd83cd0b32180c1688673035a34b42ae855f0cca1ef44158139160201dc03c84f3060e0fe4172840b0ddd1ef63788edf048a17a431e479b8b32180c33c8b4f104206b435286f11286157c69082f9069627144d942c58cee0b14168879b1dea209a3cdc3cd0cf63b8c01980c10c9219343398ef50fba20ac41481ad0d4a1d343ff858904ce01dc03c879b096a2b5c19587bd159220923dec5950a2e36b43dbc8bb0ce11d361e684470692166c4a084110ac22f9c268851f10e6324239ec73d1062160c402473d8b1215f440044f387b221d474642c58cf219dc7718033018219243268673169e206440e8821103e06b409c86a505a20b141a587fd19021624394881b04ce11f403b8ad506562b22162c6790cee207401986490b362c0403b80790f3212d4162881b0afa1b242e285f30bbe14bc1c0832b13b90b1628b8337132a277460a428785be2c0209ecef10a8101b61ea8670806719d43268673006601b43de86770cf219ec3db87b10f520bcc09e86fb0996360c4c183870dd60e04352860b0f76226c16c882d04ce01f43d7413d8cea01b43de80330cf61ea417986790f6219dc3db813d058a1ebc14387b505961ee437c860311ae0e1c37586ad09a60e044da8997072a0e2c32042cb8c8e3a8a162c06d0f660b1409e428780da00cc33a87bd0cee1edc33c87b10cf61ea416587b90f6604f46a5878d0182376c14342cb85e61be4301859111ae0e1c37586ad09a60e044da8e1a850f04f416c806d0f5a1ecc22080c10c9a0e942c4826700ee2ad40b9c47d14c62b5209ec06d006619d43de867b0f5219dc3db87bb0dea0e1c33c87b10ce60bcc3528a1f0dd101b61438b2900d902ee4f4881280db00cc0b982cb0df601b405d82f305ea19ec5a784cb1136141c2228eb0817700cc0b982cb0df601b414380c10c8e19dc05d84f309961bac09e874d00fa2044751873c8e9b0304019817300da0b2c33b80bb0df613cc26586eb165e04f239ec17300660b2c37d806d017613cc26586eb0c16180c74a889b193104f609e882e89e719e440d8e9b101502ee37d86731b060ec426589830dd61aac05d8380876319e43b140bb8cce132c37d8445105a02ec305889a870f1aac78a42cb80da05cc33a864d106a05ec1c382cb09522a043d243878cea01b441a8e9b102d0b2e33a8679104611142c2817b0c9a09a4324807718120ffa036c28702e600cc16586fb00da1aac35683870dc20bdc17a8381009e226c1d88b290a110e1e1438b29006605cc165838700da1ab435586690cf619dc1438673170213ca09ec60b027913ce1f486fb09961bac40887d90702182c496889b0a110fa62228ef119950e1e1438b29050e19e4165806d05b21ab43558667006605cc060864d09e6202c03e838707d113ce7788a8680db0a1c594803302e60b2c14380c100da0f6427982f5027b226c09e44f3850e00cc0b982cb00da01f41c383d90cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x19cc771858d0fba1a944bf87910db61f8c030c6030de2178403046db844637122c6c3cd137a145c0598415117619c435586db0dc22a2c67188ee850f3b8c33c867710160a1c2c68afd1e32366c410458d8ce619e47718287103218541118b3110421c346cd87fd1d8a35943338c190b192cc6111867910323b8c3528a6f16610a1e14382df05ba2084598cf0d0f312c6e14380330de623ea580c5dd0a852b8e0108752923b0ac40a281b312392b5e16c8ba880db096c0364ad589360e02566c2b3035a1f8445d82a295930acc0d6829c937b0d0c4de4aaf835a0a92545c3fb07f22e547784a8789a6013a540c1ad054a079253ec6ad09a21bba523c343144f06742a1414582ae05140274a1f87420d624f8c00f1b69279e2cc8d1893671ab426886e480c3145c2c88c5315e218ec31e894900c20efa440c09311020efc2598e2092a706444a949ab81ca03ac058802b009d26a60a5804e84c3192c32483e504c214ca4cfcbf70f1925863238ba892bb06b441b804f0cda24e6305879a92371a9430185910bc23b7c31d88eb80c218f246ac5ef0a85214e326826490a306c42b0483796222c9201cc1a512b900760cb80390039058e0258162906b2f4477844318862214200fc01f01d5209e016804e904b1f7c72187e51d161f8a3f0c025056606b414e82a3081a33d43dec92101c11c0e2ca89e68b0f00946be80e71242005c0ee44398b5e17ea05dc649065a161c299403392c21de2010c6730066008405d86770cf61c0c37d84390dbe1f8426582f3055e1ba437586690d5620da21cc0bb00421c0c37d867b006619d4060864d0ce61ef426582c5104e209433d8673006602ec38180210df603043de84cb058a19d4413864d08722b343c848278df6132c162882705b21f92413c6fb09960b1463082d70f211ef637d8673104e2d3a381c6790176008401986750182191c3398a47144e208c0d689090e0620e441a88d511d6205c22283cd0f7a21044f4883f0b3234b448d889b10a62ffc263838090a724242cc891b11360abc0d68bd3017224644298db1006a016c28547bd8cea23ac40b80330176291c010870311aa1ef2475c675006602ec52380210e062f2c46ac2d713561e9241cc2af035a292c4848d728e07291c1578a27035a19e44118a4b05fe1374323870311d63aa441f884113e20b644f48834906f36cc5cd860d113609045e64827835a0bcc15782c5053a0a7c2678dba887311140aa84a917750b160d682f3055e2e3437440bb8c9a02ec1628677104e0b1433b867b0fc2008451386df099600cc3398445079a22cc20a834d017210e437b85a3076a27142818499164110e61628021144e19dc4b58839087220bc05d8e8b106d10e616286770cf61f840108a270dbe132c05d80330182097c32686730872209e5bf8810887311141e688b3082a0d3405b83371d6e168474f83fb094a126405183810a322762162c0bb0c9a0b1421c867b104b2dfc3ec481d8d4a1bcc3724439858a291c05d80210cf625ac21c87e48fff180c4134439968a2d3a162c0bb0ffe10e41628033035a00843268673103a132c44388d50c063afc412864d12722dfc40949398066165439b864d1da616241328e3102f217142a288dd86560d5246ac6730066008440e864d118e209c76e882591aa209239bc43b0e6d2356323864d04ce27a403e8812904f166441348258182392c133481d8cf220723cdc56513521572162c4390ffe02ec01981ad00420b1422283cd1d8a20921f4c3cd07d21e6a412c0210c9a099c1e6844500ee01e446e87a2858b19e43238821058a206c412834b111327a440f85990c06157a412c679058a206c41286031d16207a412c59b0cf20b1440d86730aba1994745881f0dee2092413cba51a450fa6356888907d120961da8d2110d2267c02744398ffe02ec33a864d108210e433a86791046008422286791dfe208a3ffc0bb0c9a1ffc41282e505f60be44138b7f11a924b62ca85170a82065c6b588bb00d9235605d802109ba191c326804f04ce01dc03c8ed50f2e0b240a98cd4910f112c2cd834917de158240ec64d1039209e4b58020904b19e401086f30d4a02ec326867313061b9c6c18609070217cc436881d96fe202a401c6090a3a15923ffc6750176193421c87bd8cea19e4411802111aa01dc580443996fe205a05dc0bb02e7097c0b940bb804219d405d86f318c203de168843881770b443fc402180663b8c07b86770cf6008405d88110fc201f458082af066a0b6441c43358dea1a9469340bb804219ec33c80f70066030405d88190fba06b41578a4b12121ffc6b98ed6817719ec07b87bd066a1ef401080f71dc600cc0608673035a0bcc157829f0cd2096c46b8803179619e432388151016204c05d89e91ae6203a401c673006606b4771802105e60abc14f8669053a1ef432686f51a861ba40958919009e0c9c02b889503b91ef607b867b0ce600cc7718679004211043ad81ad05e60abc14f86691a4e1bd41d3807d0c423aa4692831e8c430b6441043a785b22052010c0f70c9a0084406807d04ce0b443f740bb93e6158c407860301750cd65e587d8804300843268b7f01ee1d82010c67700420b443f9428784be1a940b9c2d119421fda010c67b050e03dc0108173074e3b8c5888033035a166c0178334804319ec010828785a2) (ReplayFast.packedGroup 6 0x1884334838712fa27a440d47b58cf2008c3d881ad001a2084010877f1dc6191c33987ed05be03c41a58c811112206a021c0210cf2010c3bf400d8cf600343398ee3169e00843bb80230f521a943da87d50dea350c15d8145105a0bdc48c8328905b27ac54386e88f6b003433d86731dc62d3c01187a9105a1f8c01087770c321f5c3ee87b507621f7a416c6a50c0616643788d21138a386c4d98e090c791ed62c1843d004219ec3bb8b4f0c9a0e943da87d9101b0cb41a947b588920f344bf879105ba04dc1338d030e51186622783490062166c5518be706ea0e2c1c084d1139d0ec628b859512a500367718ae3066a2b8c7718673076202cc0068287056606b452582a304b21862396c2b3035a3b8c30cc0070b1b2a6c588443f8166112465f8006870f19b40d6870311750a1e0118756801b2b8c1d880b300463b8c56489430f561ee43d9800d0f6a15f414387ad087a0e941a9832b065a1ebc224843e850f02cc6718ac900463b8c3398951089e26c46a7863116b219bc3d78007097e134c1538433004e06cc0278287119e1e32006c0231dc6250c0598ac90f721a9432686730a2e163416887af086600343d68589074a099c132835302f20cac1ef854309c6171425f8b5e81e300c42cd8947017705e44d640438cf2008c3d881ad05663b8c3398ac9142202ac057800715362572011c0f10176008c77180430cf600845a787770fca11340ad8b29177503c60118ee305e6008433c804301761bec3398d8301e20ac473c40f18df60e1c17981bb0efe1e241c084cb13061bac305889b105a1cb2021c0bb0cf6186402187dd0fca0b644b087d905b22d3c2248efe808718640118ee30ce60bcc1588043016637ec48e86690cde235c4d88ee90dc1010e771802305e6186415880bb0cf219cc41080f10cd21aac3568dfb139a0a7c1c080ab1412055c0d880070086202c19f8996808719e43268b2910be010c3cc40f18cf202ec4108819101a191c0788ba9101503c633c80bb1042191c406864d00463b8c4be89e91036145c40c82f30c3219cc6cd834b04ce01dc13286b902f211f424688530f3221bc0a68e75022603c4549480d9dc6008c1798619017619e43398621016637ec33480231dc6235c30c867901760bcc15886210ce602cc6fd866f13623ba448e86e1863e192611081c08b1b11242c64619817606ec010864d0f120b6430c8b8307df00843c0864707de2754771461980423b8c011867b0eee02ec3c482d90f02191c46b878713d21e0c13183ef97521df2131c517004219ec3bb86790efe191c3268673079a19c412d825904ce001c03b834319da0ff2088c0190a8102ee0888ee300461bd43528d43037619ec324867304c60cd447d87df0b0a05ec46d87d9165e01fc3c880bb0a621f5c2e283490d96213c5ee8e6710050cd6158833484c7044477180230dea1a9433d80210ce61ddc179826282233b8c01186f50d4a19e40108b4f0efe0ac469340238042008c1d88111089a1d4a088c1110eb909864b087d882231d9401182d102222b8c1d8844915fa1d82088c9fd05a20ec4011867b004204443bb87dd0892246c3ec41118a2e149477186a50d620b441d88023083a192c32686730222112422786e104ca05e41308c4d0a86295c195880d10250986326826502f21d943af85ef074a2992088c5171dc61a9416880230c9a09940bc85ef1946150c22f83ef1881008e771867b0cf219d4326867315c6008c13087ed0faa132c70280b31216104c3378667079a0f4c464893b0fd622ac17d8b1101f62a2c30c87f71652217c13385050f2601dc02a81108c33132c40e86090c312a2e0b986f31d59098633d8ae304c2008c0b9875b0ce63b8c1d884cb0166242c209866f0cce23c449d82e5124a1daa464c60b05f21bba437cef11bee0e02429c517100617740d8854306862324003426180462b8c77186730d4a1bcc13084cb0dca182430588ab10de37e230cc4cb0de622ac6fc84ab17e5098601182d10cf20984429881a84c33b8c3798ecc804719340118a8b0fe205ec130817304c909860118a8b0fe205ec326826104c910fe35283cd07f6025c043843e84c3008c54587f102f62b8c59887eb04c202ec3f4426195161fbc21980230fe205ec2c28ae30cf21fb433d87d501663b8c324834916b233a425f8ae50fea2cbc130853107be138c30c81c2966319e43f6897f01ed2a2e01189fd85a227f2429c17b10a50a1e047828693fb1934030c26502f61d9a011c64700c20ec454587ef1662008c5d487f6804701841d88a8b0fde3b8c571867b0faa008c4fe87e896633b8c571867b0faa008c3f4817313fb19d44fe87f5188e3b924fec43313f9246e21985171dc6192c32686a504ca05e42f7891a95170184168876515162bf64b0876c804702cc1a489b10c62164c4f98b5917ce0f4c0d981b109a6008a545c7651dc61a9435885170a4a192c326843306ee09940bc8c4d1237150c195880d9bca3102370cee90de2246a143c14b01c501865718ee30cf619e433980610fda1f542c687ea80c32b8c771867b050e1b843ec880d05a2018440a867b0fb2145c771800d0ff62a2c3db85911025018640686a5001a1fec545806110252a2e21e89fc801b0d244d8859313e62f9c0d8800c8dc32b8c168867b0ce63b8c2c683cd0dc23b143f246e18cf6)) (q (ReplayFast.packedGroup 6 0x113c1a682fd025a106c333862e82e30344227834d08921a4c06d80df02e219bc12d8259083620b44d288ab021d05c6224882d0ff2037c06d80d1089e0d34349872d07d20a9c0b4817102ea18ba396c6670d4e235a317c67107a62fe436486c50406213c385862f0b850fa6162869305ca0a343f7872d0f02236417e812d024a106c1f4866b0e65236610b8211192a080c33585b711af106c4d283e8919717bc5b0478182de05ac0ff86c9109e1e042e147f988921fe4416c3ef0f1e20b43cb47f981b60344227834d058a037c06d86930ff222ae02080068ff31fbc23782a7009a06da3f7c46f024a043a270c4c318dd034627087ef01a2395a3f7c2ad0f6e1ef472b47e185c22d1a3dec085012a001a270c4e105661f843e087f90fde1ef43c988ab110d23262448b1291570acc0d686910166112422782a30fd61fa41c3848900fe28c43f847bd8fc21fbc3fc84e105661ef4443c7ed0d4622223f0c76509c2221c3e9881d056606b4348841d016611242278a4b05461edc3e287c3000e0e1c3f087cb0ace16641968a990f9d1ef615981ad0166292c56487b70f7a001a443c4e105a21dbc443889b98261d8a444c4c3035a1a444bc86d105ca17dc14f866d0f35221e15981ad0d2202cc5258ac905461edc172824b060e099c09880771103038401280068f7b063c04780250f7a0772270c4e10eb90eb606b83ac89c31d9427084550ec2107443dc44f10df2c243b1486d8fa21e3c434c48d10bf0b8457f485b9a8233643d1485387de1e3a41cc83910a304dc68a483998261e62416cd410ea9158e1c985629007200c3634825904a2bfc1748d1509be2bca412cc131041207660987c690071b242f4870a89c313843b747ff89ae106a3dbc6911b011ed63d382df0f751e062fb86a30da51cb600286a70d52382c1f44061849e0182381c5170ce20f4c60a86c50d921c2c25b85628ce70cb45b38a308c9b0b540b987d08c9733643b644e189c20b443ac46199bca1b22270c7570ebe10742c786a305d21b5418384e106ad158e62985e1068a006c52b455f8e161b1c362847d0946171442d8c150f9631f441842cb81ae0b2a218c083081f023c00343ef85d221fa164c6a3049e0b4417482c887d3213c08943ad81be0b2e0a5891e858b0f5405b8075134a34ca143c277032636d2131c25b07aa02dc1d6807484c31a9c66142458a3e2142078cadf0826049c090810e80870234050800680671bc443d402391f2039c04b88bb004325940034009801219dc3b4400d80ee2b1a004c67b004219cc7718023001200345a787770f52132c226861900861f8c01982bb0df6056c5dd850b071a322c1e04043889a132c30185990dee23c43ff88690dd6199c10d89d7009d00ce33d800d0faa19cc7718b4f00421ddc00484cb0c9a185401980430fb22094379881d05a2099c305807f11561e442578df88087003433d80330fbe19cc7718b4f00421ddc01187a90c32002422683cd00861f947218e8a80871a943798ec8806719ec00687d50ce63b8c5a780210eee008c3d480090a2e165416889bb115600cc3db87e48067132c379881d11b237e43048ad4801b00247718673050e06b400684cb006602cc159844d1a7100ce3398ee300120a1c00684cb008606b43ff802100661e1a021c6fb058900ce010877900861e0c078878900663a2a078c0210ce60a1c0d68009001a3b8c26588870ef6192c323864d0d4a1bcc4b589830efa0b9421b832d05a2099c03b8d7105920c1c1f0877101da04c47304043804219cc14381ad0012003477184cb110e1dec2c486470c9a2c6c021878901e21df421b82670d720f7c1aa40f1835a231c30483e8808706b446386090a2e132c44386a50de625ac49686e911b20d141c087030512296a006c28700123b8c33c80210ce61dfc021881f001a0bcc37d8ac913d602bc4ae4043835a180c2cc86f70f3621a43368836801b19e43f682d100421dfc14381ad0ce603c41a58c81103600347458820801b19e43f680210efe010c172800905a2191c326800d1016099c03b807f0f32053c25788ca801b3b8c00486f30d4a19e43398287035a1fb4010877f01e20d2c640880308a6129c4368c27079e2fb2004c0231dc619ec3398009169e1ea4122800d0fc61be430182430b322d8c70d89b30e85003633d800904c21f7c00682cb0fc9098633d8009001a1f9416c87dd04c219ec0048ee3169e00843bb80230f5209142ca85171376051415d800d0fca191c22483cd137a26ac04980870f22001c17188b1138d091633d800904c609143ef42638cf600240068e430fba19cc7718b4f00421ddc01187a90c321f5c3f286470c9a10c44f487d90fc6112430185990472099475c86b702f21e442e288810c7d091633d8009001a390c01187a90fca145c2ca87b680131ed40068ee30042191c3398287035a002417982af053a0a7c05988390cd21e243c188d705b227a43c34009850e06b43da8673001202cc1598ac914960a8c12c872c80130a1c0d687b5001a3b8c01086470c9a19cc3c4803304c61e0c4f487870c06166469685630abe33242ae86650cda0fbc58882f9048a099435b81f502f21714004820487df1bbc20782a684c7003401087890f020fbc13189610ef91ed600680231dc619e401086470ce61dfc41087b1056606b43da82f3053e) (ReplayFast.packedGroup 6 0x130c68f401d80c2008400e80cf0c320d3c3b380310566168401c837506e60cec00388bb015603a402f891e8c3300c41598021016624bc0b1879d081e1f2c6a0880e881f02cc1e688f9087d058e1598031016603a40b182b3006202cc07482a1053a19bc45d81a9082a27946d140cf80c20acc010834d035e226a00ec0610042033c00e876687df0acc0598027125e103a00ec2b30062157c2d08039000e0fbc047834f1a7600722afc0ab0106039a1f7c431004d033e03082b300420d340d780cf103620bc40084c3084e2142067c0610566008406785ef0abe1c2c1f7455f8322167c4a78d2b16ee00941a243ef91f61b2c35386a910990db628c85c286c7088c60141af81663332030c76500c21d72067c0931005018603080cf010a025415688f0819f0184067864d035e192c3aa80930ec1033e067806100ee0db2078c79f1021033e03080cf01260ba443f8754819f02cc349806100ee033c0108761105a10cc0478083000e1da467182e5158e1a8c36a84bf082a2d641e286670f860f941f1832d08fa1fe43e540618eae395c1f7875500c22074078864d104903c6030802110061d2c437876080c30084030864d0c9603c43b04263887a1d7a078c3cd1a022bfc3b64061804225fc3b08433004202cc1b1882d01661a4c067802100c21f3435182e90daa12fc20a8b5910720f143e187030abe1f2c2f4832d0c31018641686930042098c05980cf05a21da441c806112820d245ac80f1198e0104671800680c31c0c03048398cce1a5420a84bf185906be4a882dd035d0d7669b8532819f1d94067875c85fb0f14202421b8866325a013c693016633344dd80e7004e0d32067c21b019e008417e80770132025c1ae836d98262b1c3e3435d8d2602cc1e688bb19de0a8217ec21b019e151c01082fd1352262432688250eb10bf610d83d9019e151c01089a9131220e440e4289866e16741b6421b8512033c44d802101661a4c666891b0a8e0d340598693105a023c04180071176003415082a30f4e086c0ba8169185615e417e854d027e144407488e90f960d742a04289819e0a244c485470042304c41689790f8d0a26067876104be151c0108433051225e464b876292f302cc4bc89bb01ce009e01388ba93771a4c05989b381ce039402b891e93633abc6b649ab81ee2232067c0cf0eb9214e25a8be10d91033e06782ad135600343e2809310a526ae06782ad0a8e00844d587c518261f1c4d4c0b3135126ae06789ab02e600843b088250166151c4d449ab819e00844d580b310731d8440188389357033c2a380210ec2200c41c89a98d26234c1e6834d082a0fe41fd846906ba135c09080e2900712d45f0880292a321a43e84943891a2bd20d7cd6d0ed9033e3ae81af019e01dc1568547004210cc00686a305d2304c36a8e390f8e12fc3498415078a199c55083e30fa211f474441af835e1d72317c17319b106be6098763055a06bc3ac43638d2619bc4a18414835f0ab40d7828987b220b20d7c3630042151c4bc8951004e22ec0d780dd01761a4c13180b30512151c34980b31c9201340108979054e06dc6f381750c5e0d742a08767134b14443f7c56b0a9918be3498a3b147a0f4c4be89ad0c5e1eec0bd883285131a4c144828d025a1054335800702ee07c45f980450fdd06be010854712f2254401380dd01761a4c13180b3104e22ec00381af054e32543358ab9134a135c234811292fb38ec29f43638042151c4bc80b312a20d8c20984bf0ace15343278c2c92a30084059895101c525e60598693069a28ec56f84130cde0134024813f198e038c1538d79006d0086010876e846f06040ee8229845208dc0274163823e058c17e496b85a60b443c74965800e00941658229031e06a40ee43c390aa09ca010c0210ec9007619d801d078627146d149618106001a0b8c85504f5008601081710566395c48b87bc90a315dc68f402180421d72165c025011e21ec070813f009d008601080b301a32204261876280430084068844f08aa304c40540d18042220406884c310a21d8a068c881098612fc068834d02e21d8c1598693083624bc33784310595214622487c510a21e5a4a8c1311a2921ee015814b01c11c9e09f89a88043107443d80208e4b258c14e42c58e4e0892010c3d908b202cc34980d102e2107401082c500ee0ba41a6872507c61224563878e8e4b0f14328872508350b1606883d908b202cc349834d12a20b124aecd09060d0b160b882b307b21164059869305420a8c10d81a501a20d341628007004a038408f82fc8f3f1f346a0879e80430f6422c80b305662574041808f1aee1a4c010495d87b211640598693069a0b2c4a8c66f0836250e25f88818d4630b2165c0b30d260acc15182cb058a0694440417182e224ee1568253125b09d448dc085012a23c6450800691b317943a4820a91af08546f341718eba05c43b2472d8f2e2e4440a41718eb21dbc39684490ec21dbc0b88e490ed905c60b8875c915712245a147f98d921b1c2f0870a82e31d940b8876e8f0306bc0f68ba682e305c4059889a82e31d940b8876e8e5b10743b183e9898610220b8c89b01a21a4c224844f069a05c41f486690cde096420d882d0e5a0a740db804d09ae128c401472d897e0b9435186d487d31124416869302e20a8c06882a1043606dc0ba81691bce))) (q (q (ReplayFast.packedGroup 6 0xc1c110813112da142c24d84bf0dae17dc39686408fc30dcc3b54719855a24b2112c13b17b20dcc4cd878682771d9c3f082e917b213741128a7f02761db2112cb370eb104ee1b982df060a0c1c112871902751f867428b370fc21f425ecc6750d9a0bfc00e89030ef9252e018894a86bb05ec1ae4bd784a60ab45174bcb8b5e174a5e0c18d05812eee24785d28fe704cc3f94bb590ea1b1a5d4c33107ed2d5e33386a70d522d5a21cc9a715fe0e242318438974b103c1fe4b938bc614f25c6c5af0a2a15225c1c079158d299e53383f896f3027408c4b7191a237d25b7ceab1b29299e7558dc88797118c1e584028bab14642ea485b866e168449a885b14cd2d9e04b8ef896cb0d0c04b83fe96c7145c2c88a570a7a09145afc01b000d2d662f48e5e96af3bc41fb401f812e007a5aacbf90d912d4601880251b692d1e00780ea968b02540cf8276966f2cdc3a94b3b8aee15ac4004b37966e39cc3aa4b378d4622b43b64703904202cc3c443738e060dcc03e8b3686e71d644fc82e9166e01dc4bc8372966f30f43814b31802e001a4c7c2ab131d108e2118b08965f04445f4469f8cea1a7a381c67505d209fc3814b1381ee1e3a381c75b16260b4430a82e912061c0c589830702621a7c3aa84af0d46093c5da8ac6963724ec3ac4b13962627e2381c7031d0a2c4e4a887588e071d4c16982e9060a185449d8e851c791a16342870295031a445404acd8d222b322b7c6850add20de346883695fb1bfc64348cb8312232a24bc697092d2b962198d6095030abc5404ae3837638ba4cdc6fd1335034633e80d095bf19f442640f1857203c221fc3cd087d2b362ca8acc8ae71a0c2b94899832e371a2b7c56f11312abe3488aae933f0e644cf4ad58df2384205ac25b0169107e341841e9583115465b4ab9857237821d9c44707652ace2ca8ed0954716446cc4aa182ae37a2507c51b141d26a634989a891131374444464d85fe193253ec68b14f909163488244953f14946264a8b87b23a4a207c397081d085610a8e66950f25443ba4a778172013a538c133018b01ec06246a1865629da34fc76d0ed60ba416a86970da629c435b44978d3e1a84328849694ef11f459a49f986ee1d5a1b1c2d506c52626247898893eb1a4c4fc499b8bd2266c4fa86ca93af1e8c04489d694e3185c18240b5816a03bc03a4a3d8d2e1b4a456c2e11159107e1e3841f08051b3e42885770d9e153a4fec69114e126360c5898c93cb0434251884f17f207c410449d798761e8a4eac7e505561eea4e7c0150689240e36682ff1205271e53b82729377067446c49b18bca19124d4c3d5016e10520e1c58f038526762e586b49313174435a497f97260e6c5be82191115125e24b8a9e9207240c3b2497984a60aac13a495184a6251e155885c9207318c48149238d7e1cfa48dc5e70d95240e00e875291f317dc31f472f8e5e0cba2b1cc7b0ac6314a464c5190a7d226e25b83858be61b2210dc385043522262208b570ef921b619b886d13b5221e19b8ab310db39b41fd485b812e244a00ec01d0edd21362fc8cd29087095c04282768e9b14643a6483996520fe2143c3cf197103c604c80f107a209dc0ca8286905f026415c8e12905b01dc13d48258ad62262339c4330b0619ca401c8f310061f020b8c2b901222fd40b8481d832236a2408c2b9100721740c68e6911891fe63c887f917ea21523fcc79117ea388a325c0870c95109626184251aa51fce17083068f9b127c778479f812a30ba3a5c0b108251cb62eb8bec8e0715e42a746198b26145c4aa42eb85d621fa2a5cf13081f00541a343ef98261f6a1e1c27504f60664462437384fe1d6a10dc3890a69007600e8c64835f066413c416385d609fa030c95f0fa900866da801b07f500763b780610042007412982b3120600941598d9c81e3026413b8de1108503462fc854b0c9e3092010c02100c20acc00e80d104a60f0a068c0850156039a00ec01d0ec9009e7378404803b01841598021003a009c0b187f70f8203444d8879281a31fcc34b806105660084068834f0fda130c213861910a202ac05787e904361fac078879e81a31a4c1b9402780c2008401383ef081e1d8a013c01d004e034201cc18f000d009e03082b300421a4c0598027035e0dcc497834d00621c0c4368eaf10b61cb200ec0610566008400e803902c70fbc44340398f82018415980210fe6058c1a787ed0986109c42887e900721e4c3a5866111561fac65b87cd00620acc07488f9000e248c172811f135e03c43fa474b8566130c21388510fd223243f5874b0f9b02ac057840501e219443cfcc250fe91d2e01882b300451c0e47c864b812e001a01cc4c3084e00e230cc2b30986109c42887e9006203a40a5813f1ba21c9201ccc6f080a1fac1e2803882c71fcc15980210d2606bc1b9834d0d2600840b189a50fe1157e2ca8d6b128d103e21384c30042018415983ef1b86222200ec02100c2007444d83ef835a1a4415980b314962b244978587000d0dd640787cb1a821e721b9c2b3004e020c1f740f18062168c4e2899d01e1033e01883370b420dca01cc0931581007600e86931135007600e80cf0ed200e42138762807315ac01c876281e3259c00340cf80c20acc1ba80b3019e00c400e892f081e2694078437580c2033c01882b30042157c1f7889a8073) (ReplayFast.packedGroup 6 0x167c4d848838d5203ea42bcb7118ad20c66ef80e6905706ac49c4829803609e240cc8bd13b51f761e88df282db05a40b6829e8f9305640a2801c8e6319e42bb854c8dbf094c154829e8ca3178c32245e7879e0e022e0c5dd119115b612d8ba08aaf168c0c8833716ed145625f840886033bc45c94225830a077a0bac66107f900f6112876f02ea0c0401e41938d0e1f1a0bac2250a2a064c0ba8ca68a2b1db416a803c88cf33ac29844238c9e160201ec225007a1dba181c07b0605107e47e8670820f15b4403403d807a04cc2e0403d807a041c442876486b7305463a85d7106100f6112803d0de631843aa403d807a30da138c4bf083d06be41d864f0a22145435c8bbb0d6d00f608385e708461e8c2ab825304fa0d6c23388210876041c060827d04a60d6c1ec8925107a3c241838305026208840d782fb162200f473883bb093a2d041c041af84e206ba233c10707b203042ab84cb0d1a249441e8f090ca20be458888571ce2220c23344238846179a272c9510f19108e27287650eaa0f6406084230e621f2436f4731820e0f6406087308847094c21187568f930be442b8e710f6711f449e403d86f600f2398c731139639c2398c69519d9119e24e8ecb08cd1b766768e70807b12b401e8bf08ca31a2c4c18d8317ba3b2a2f3c75b04a2041c53945c1820e0c1a2abc88510551396083888488cf1b943008381095a31e2211c979055625ca083c107166d0f8e4a485ed12b5041e08382d1172e041a1b0c67910dd0c061698754820f041c1808ca686bf09e45e0827484df226c1c0410784de041a1adc9d5138d09c635586ad070220f433c8f0917b212fc4d1426f8cf2108a0d7c68d1e122c6a085c2e70fc9041e21d82e705ca1ecc08387c70fb6042c40f81af0f3204cc75d89510f6106be085881f044a094c0c9881902723aec4a387b083271bcc630410b844a1a3452786f10dd21b9c25f86010dba1e6408588cf1031042e3788d830702179c2558944820f1ecc3ac82e5044a293c4c282e7020e042c0bac1390ec905be1e483e282170b9408581931d761d5a085c225149e26141ec87dd02161e4403d8a38821726143ee81391d761ea407e87f9021619bc462826f04e205bc427830b0442177c70a416f8d16030436485f30bbe0e04268847b1182242c20d845f06c20d6c642410b930a1f7409c8ebb0f52042c427830b044206bc2ef818d0406119c0f88006821703f44c287dd02723aec3d486150d16030436485f30bbe0e042688a7d07a6296c23d80f311822154485841b04f2117c2ab835f06c21f24306817504260782083c2e5044a293c08381390e61041e17282e709ca064c1128a4f130a19441ec82ff0182041c0b08c9f044a293c1ec810b0de229c43d0410b930a1a2c7198b950975041e129810b094613441e98a5b193e11ec08380f304f205bc0d780068217226c129868b07020c2c08580b717f206bc41486c8821708845fc81af0d9220a404483d50ce201d42e0810a9053001c53489e512ad1b763788d311a6a1b9c5ca86dc8e6326143458c4f0e6220a20c9c2530d16263c1558a11016e001c0c98aa704ed13961128a4f130a1a2c3f187dd0de204e427286e894531e8c256882a8f732a9c13c47b38ca21db2398c6e90dce38cc26886dd8c020e02328c65105be2e5a328c759166e1ee433486511336251c4fc46518ca20b943d98a288ca32f9c3b587b905ca1aac35683810ca21b7438e87548dbb0ebc16a87310dee1a541ec80c1095a2f6425f86dd18de1ec473881310d6e1714320822106151cc633486ab0d5a1a541ec82ff01820aac6d986b90d6e11f42e28be90e620ebc1c047318dee1bac5ac85090a062e640af873108b6168c5ef4be9899e1b744e28d1c8ca31aac3568381087619445ee875497cf2f9c17387e297cf1ee435586ad0d2a0b9437b82d505ce0e041d7871d0f221adc5ec85c5099e1b745f2c7490c812f7637b84cb17b30ebc2568b598dd6142430388569107215c25688828f731ee459bc2250edd1ee6172899b05aa1a7436f87b88f671a7416a868d07b2030435c847d090e1c7465381311ce21ecc1558a11031a32ec13d47b999c21ae236fc69d05aa094c21d86df194e04cc3dc89e916b21d9a3dcc13101821a341ec87a10d7211f47388b370f712d660cd8279169f01dc0634b37855628440c68c4b04f51b7e346843b0dee260c37386030dbe21ba58dc6e914ff12fc6374a2985ce2aec3ee49f7969e21ba4cdc2e70eb522b64e289f6835f026c0d748a7855609ea328c8ad0ca2229a481c5d10d79089611289030ed90896112867505d20c1c098830506e60f64060869715fe269c369847d0906123c2d78e710589240e33a83731206266c3b5422585a619d44818373044a1e8416a899b0f45089633a890306e628a4112876a94530b543b649f7805e018a16ec2e105b9273e0988a2892db1ed42cf85e5032208e41058b7712970e5c4e747e186e61dac5ec80510fc2252a4acccb10a7d252e3b682e915fe123c24186970cea0dcc02885250da62f2c4d347e18bc227da36bc2b90b46252a028c0510ec1058e16887ce80a3058c02842dd85ba1f42028c0510eb5089637e8b588277120c66040518ece089409d82e917b21f8458d80510dfa2d643aa405180fe0b7402886d70ebd24b603f89588daf0ed422b86fd060a)) (q (ReplayFast.packedGroup 6 0x13b43b243af875e1d92252c4a50ec912b62568764895712ac3b243a987521d9237bc6f70ec912a62548764829f053c3b2415382a61d92257c4af0ec9114e2298764894f129c3b246fd8dfa1d92379c6f30ec91bee37d876482ab05543b247018e021d92228c4510ec933be3b284a708a226dc363401d8de21bf400e4ced844637b2675c5ed180533a634783490ac10d5e2c7835695df090c577435788860d5a441c883009e017408a498f8a32263a00ec009003a3bdc3a94ce382f63412670c33708aa244a66cc17b14f5335e6fa8276985308f41588c2899ab19b41a1874f1c1a150a211c5cd08461ad2669c5cd02f62322666c2d51d0d332615b879e998f12fc09749698df225a2509c1450352284c493482d905a2f1243ec23510f93316347834919ad330e0bc8a7a9983168c6c44cbf84b6398a232c46513591d462ce89348e5f15f435b864f0a5e1af473e875109221cba56ac5a1140925ce128897292d32b54190815712d132ee03580e490db11544364ab784a60ab44938aa1028a2c5455b80e09503166c0188a80997319a46fd4af9835a0abc1218af9162a279242dc33710b6033c0c28197069e001c1e6808707f52bbe15d8aee996f145c3384cb1815e271a653c2ed1761328e40c808d10d92b8e15b8ae290af0aa442b4c9d9142010a080c30902020c1264cc3490159325e1698e86992b178452b4b45855a094c5a24c918c061b924a0c44712812d06505820090ab001c42a8b40990f01dc20e8286975321d45d449b188aa26c2642c14501d12b8637f8ae09903147c34882590ce131e603b89dc8047008c1a68d4e98eb093c16b826498df351c54b4c63841a358a614cc2906420bbc0a24c61962a0c9a4f5c2f313d530a61588c2898bb0aec189891918a702bc14e4b198bf200244c14a69856606b453449e396320a7a08ec323041e04744f14c4f9abe001a626c2410dd9312e34882a698770f343478670986f083c0da4c2f891a1af2603c8bb01660ac46be4a3b888e10423ffc693147602cc22687fe905717e42b945478a8e301a3b4c82b0ed12886510876894d329a43b449e593ca1da240cc8190ed10f8e1f18768985b34f43b449d393a61da25b1cb630ed127f64fe8768984f373c3b443b187621da2436c86d0ed1158e2b187688abf157c3b446198c321da21d9c3b30ed11ede3db876884c309843b44aaf955e1da2463c8c70ed10e1e1c38768881b10343b449e793ce1da2564cac90ed1247648e876895672acc3b44245848a1da2540ca810ed12b3656687688f371e6c3b448d78a8e235a551caa30ed130866b98768921324243b4431186221da24e1c9c30ed12bc6578876892b7256c3b44c1999c61da252bca570ed130266298768939b27343b446318c621da2601cc210ed12ffe651876897ef33243b448a98a8e22a24edc9db0ed127ce4f98768928325043b441b383661da20d5c1ab0ed115662ac87688aab15543b441a7834e1da20d8c1b10ed10d261a487688c0b18143b445538aa61da2305c60b0ed1182630487688bff17fc3b4451f8a3e1da20d6c1ad0ed11a2634487688d1f1a3c3b445998b321da22cac5950ed1166e2cd87688b4f151c2d346918d221da22c9c5930ed1165e2cb87689093151c42441b78a8e06da306c5470c1906e62a381b88acb15943b4455d8aba1da22b0c5610ed1156e2ad8768908b151c42246038c061da2308c5470c2115462a887688a47151c291451d8a3a1da228bc5170ed10d3e2a3834e8c27151c30945a58a8e16921a6c547069916462c887688b53151c2d44bf5864a0c8c11a82be82df120c0b74b3f85ae2cfa5f9c39107811f9e15b87e69603066c28c8b0097e319a436347e1807a1f825f7c2e316792fae0338a5a97d30b6c4354405885610125f3c03101662c3c49381448dc30ac43704bdf82f621e25eec69d13d109be13785df116d2c9e3498b2697b30a1c5aa4bcd832223525e0c14501ae249a067c455019d2eee03f8e76974300c415d81e6961f113c5874b999de2232a4a1c2e3128527ae15782430df22f3434689eb028a387c41b4b97804a3682112c1a504492e564b886c497270f3422483f8971b093c1664b7f8b3a2652483c257120d2de634d84810d692d6623e85c517092cbe13d82730cda2cba5a0c0a104f5248e3588922966f0ca419182f112312c6e2488b04962304cc0644aa785a63aea541c04116f129f603c887785c621da53dc24f1df529ce3348dcc94e338ec5b0465b8dfe1b121edc3db0cb529a6018859b03c5119612782d916fe1a741278009156a355c35b8389092a14a4232865a9443145c51040238062112415986930166008a4e8c00907a610444e884d10039296e23a8a7a9473002412786a30cb527962cc840d13f902b61ea80ad082d272e1798bd6938f35f46bf49499b6a0fec00089489363216c2d089d91ad1268e4d182d91505268e3e882db0f1d267600486790f8d263e19b8cfb0a8519fe12c8176804f19fc0134985878a101a4c1c6a3198925ce34e865a8817102c1a541c18af607024a4c00f1061251e34c899c8c2f0ee4321443985d20b5434b867515e61b4c18289a70c2e10e230fc6b70d720e245c685d286e30dc41d0861e928b1bfc6c249399b56150a485c57d1c6d23f62e688c99c061ada44dc89b0f8201dc0bc89929137005c0468a68910b) (q (ReplayFast.packedGroup 6 0x10dc46e439d8e021b2a0edc1db0a76293c35286a70cca1ac44a289710bda0e742a1853f06560ccc1c986cb0e02159c34a865d0cd219941058209046a2a4c11d831d06320c4c72281e9141616a464f81290aca093c1a580b1138e1074205812f01da1d143eb8a990fc50c1608b811914123a820edc53b01b21aa4353866503b60c141c087c10fd617b41ce824f0a860e4c27b826700ee01fc3c98a0d14f2045c631811889ef1a9c07b86cb0416082400e8c1f041a07d40028882860b076c29d80d9149e1aa4353866503e2178429f87610fc20b4c6c28b130c6e31420f8c1630f8a1ebc63e881283b707c40ed8665129a14ec52786a90d4e1a5432e83810fd61fd42f68543144a28841a087e9060a10dc5d882e5105628443f6856d000d076e332894d0a76036452786a90d4e1a540f883810f821fac2f6853f1442076c18282b30ef201f450689aa83e319944a6853b01b2293c35486a702c60e0440985ed185628820b1c7e106e6058a0b0c7c50fb22c6440940d981b225c433285ed0a860e4c47a40d992e219942f68543072614ec3588a490d96036453082b70636327a06cca4f149219944b885ed0a7e150c1c986cb03e205841c5839d0d4a1a5406c87ab129a288415583058fea329c3ea41f192e217b433281610a76293c33487af129a297c510881318561faa0b0c66512e217b429f854307260ccc1c5832b073a293c29d866903e20224042806504e601dc35286950cce1b2c57189230262058427b850117a622d418280cb0ef90c1603b80d9126107c6527853b12e217b433285430a7e0e2c199839300ee0e74352869514921b2c57181f101b21fa41828779139e248a182c2ad00c1036633a803d0ea6036c06c82e90daa082c25f86370e1614120f8c9710cca17b42a18393149e14ec29f8019000e29243658ae303760e7435486690fd60ba410582210c6e07c418282d30f2d14ee35486a70cca3bc429d8c770a8514ee5ab853b12e212c436586a70d523bc469b866707fa2ea403b87951136288c3808b99000e374c043878f151e1dd25d4c18b1b25226e4b884b10d4e1aa4778866707fa226c0bc89ad12e212c435386a91de2199c1fe8d37149e232c0038dd3010e1e3c60d87748f2b1a9c3548ef11a721a9c3548ef10cce19942f7854302f234dc5d48b99000e0e0425883fd011a022c3e18c750f292e6635386a917312ea635386a91de219942a18d37179a0f6435286670b2616745d48d3103160e042588d269a6f1aa43538667002e0e0425883fc9a631aa433386a7175216742c98ef1179a0f6435289710962001c1fe808d1a4f1b2c3858a231a612f3635386a91de219945e64b578d4e1aa47788d38814703f40514a238d4e1aa4778866710ea0ff403b866512e217b41278a230a851c4635386a90702349c3888a1d0b511c465ab86a70d520e042f686650666150c0bc871096af293c35486a70d2a19a45ab83810efa34f42ce8d3709560ea43808cf09a7b093c2f685a9003a372c3cb82d704ca05e44a24b578d4e1aa47788b571a7319942f7853c96af1a9c43a86a90d4e31dc52786950cd21b2c38086ff0b5234dc5ab8eb508aa1dfc6d287869a6f1df440985f905861f641588bb1121e0b94517880a8e23293c35486a70cce34dc3888d3505861f6269bcd2707011c4606086a90d4e197433386690d621b2c69a8c9f049e2f0c75082690f2e282403b8711022d34d61fe8077132534c652786a90d4e1a541c087c509621b2c38086ff0f9e16a42fc8eb5121e1f1a693c4b10ec111ce1db836e820310841e3810088e311c4239447788ee11e433841f18a36307c69681f107020e7453c8d27022907c639981f1041e082401d82489a5b11e407d4d27983e01746934d2b8eba0244694c03d0ea5349e0f6804e978b10cc2438bc49a4b11345c44d23876e05742854d218896104268fc195108534760ad80e49a330ebc25285029947114465149958b26145c4ca4a3b869228ea02fc50700be140a689c6a71c0d342625586ca9a0b0ed43224d038cea1b42680c38b070133ee25386c699eb013c4da86050c8533c622b815b0a191b3e33e86ce8e5f173439748518cfa214266dc2ff19b5326617f8e82989b1a7475144058d061012180c37b0601284e15d8a1290b7115442d4ba988a22ea25f3c683080522b602488ac95df168c5774b67889e32624c1c15718991a06340898296bb0ac45f34b37855e2cda4dbc451136d1f2602587c88ecb167c5ae470588aa2d9a00ec6ff0039137626e87048e131374384445989ba116222fc4dd08bd059626e81648977137425d44b989ba12e222ec4dd08b91c2e26e870a8e1b137438643bf89ba0efa1dec4dd0779058626e816089af137426b44d589ba135226cc4dd09b1142e28587648a0b14143b245098a121d92283c5070ec9140e28187648a1b14343b2415982b21d920aec15d0ec9050e0a18764828f051c3b2414982921d92263c4c70ec9127624e87648937126c3b2449989321d920adc15b0ec9111622287648a0314043b2444d889a1d92225c44b0ec9115e22b876489f713ec3b244f189e21d9227ec4fd0ec913e627c876489ff13fc3b243bb87761d9227ac4f50ec90ede1db8764876b0ed43b244ef89de1d92275c4eb0ec91336266876489ef13dc3b244cf899e1d92264c4c90ec9132e265876489db) (ReplayFast.packedGroup 6 0x3843258458802308bc01c80d1069a2f0415182b3063e2c5417882f3005613740ee81e7034a0a5c14c85a501c200fc008800700d219c429b85391322021c22c8a610ffd004600c801114a20ef41c7838d132108be068803917820a8c159824307ae25a458a82f1005607740f381a5052e0a642cf863501c21bb400888ef069a116400380691a661ffc1bf852308e1034615980d104863302068c03916ba0d3c22a80311782107415182b31156088448c822f0482317418980af106e2c940d281cd01c2197c03b80d1103e208c40584310ae217e43cc8371091228aa068cc5700ee02bc01c82ff056603442b88845102626e42a040d189ba210406882cb12c122ae22a8b5d006200e45e082ff05660c7c5d081dd05ca2c5417982970b42069455084dd18ae1b3c60788419886205c21888408d9f207c3678822908322ac3d246cf9792206a068c4c301a2204c3d088ab0f9d138601c867716111036517841d130e13742298817102a1fec409880b0d2e1b3c5d842a385660a8c11a81dd14260a4418f42a5907a2104403882b10410a8e33182a303960a92151c02b162a0acc149ca13063d00e615981ad155e00e40ee80250056076645d89cc80732abc15980390056076420689cc807306040d682b305261a4415180ab00710a4e12c825b09c2055c1598a8105262cc40704a8189c2055c557876985660c7a270caaf0d220acc4e68b150cda19bc129825b04b22b245af80af0166013c3b4831f0166157c540815b029a03345e083fb09c2359c3d244e18ec213843e387990ffa28dc40d405b87fe3754024805b01d6038c4578b93056202fa541c4a70d52277467d83470a022a0a638c89d0fc5051e0ac8147009d318e01e83d9149e00fc0284c6182b20edc2854c5187a20ce40034c1388a22f361da850c97971dd416c87889753114c25388ae970f115c5c34b9b894e1c045f086c697330ed431d43d785762e6217ec2fd07ad2e66121831e972f08bc0a2465b8f9e31c432d4b5791ca1de415a877295ab065c56a47cb8a2e14fa201c4c30caa100a067c7c50eea1e9c3e180cf0f952d4e018845501d52d16260815b064d28ee1578701166e28ec0a4891906412cae1578243165613041904b2b898228ea3c8c7bf1c1e1e42591c3af06892c8652788da8b630b945a945af8b6216bc54b4b138d262c545918b9a939f13044e74917856a2156468891710a92bee26088928f932c3c05987c9123d2ade71384668463095413b41e3832a0ae40018025172e2d140f18231037121ee04280ab156d02d6055808310f602d40274ae38572347a556c4a70d85157e56680ab0abd2a5e2bb8548951f054c027438b8a7a0e2c31d432f89920cba53cc5a304862c82466c4bf099610f44664a618d26126c23483d3162e106c059845e94bf12ac36148518856130c4284a498976056a51dcb1502ba2cda512c34b0ab5288e0cd8bfe94370b6c6864a178742333a508c51717fe3a5c2a142178416080c029811f823e085a506c37b06fe17d2505c2db134d2806213880a93ff05240ae804e93e300fc63d48e38a2e06542ca88e313fd27b61dd850a939f0eec27f8c608d770b6c35d4217842e013a4d5c5a31a09264e4e286428bdb1a442f6438987122f2a4a2c49b126312ac1c047f9809232c23c6c02d162a28ba395c099056e008407589f115591c46260815d029233d209ec5d502791b561e78499108d13de19b8eb5138205821d6c03f14010e5e12986910ce10cbe3448c90860b1a3c1e68a3a841f1cac19741f18132255a0edc7f90f7d058625280d989320e0205dc32b18f100fe06c80bb031200fa05dc19d01b100fe01f875d01b2066c35386a9149e0e0400380bb0a7603640ed8161037619d435286950cce19943e281f105d21f8401e8b0312d61d4c1a684b7008a10c408b811905861b54077814f0f7e130c3c641db833606443d3416183b6293c0dd85ef0d4e1aa401f83810a761a9432e86690f8a07c43f0803d18120b4c5898753072e0e4c4f684310dfa045c08c895f182603bc3df87c709ae0eb459540bb8176036201fc6a90d4e0e0401f853b03b617bc06c8179149e24c41078161132635c43b8807d0f2d09ae2448a9682c305e4354865d0cd2264c6e5801d00ee0c140b0807d05861dda107c931113600fc13581bb01b2197433482b1128a02cc05589310bde13dc527803f04d606ec06c81790d5219743348711084e130c1074711849e31d4134879900ee0c12107ca4f0cfa17bc06c86950cba19a433286d5184a0b9414f816d11062d7c107853d06421c4400e8afa928b0ac41518dfb05de220a498c1db0eb100fe0ed87590bde25c4498853b01b205e435486a70cba19a401f824f04ca0b5c3cb8ea5060900fe1278c7504d201dc03e83050ee22734025803f0476222a182c4b71b960114182493183b6248e44d875891eb257c3ec489b849e0024654488382d206da3c6c7ff0f8d1d161d7850c84d709ac4b846bf984e06b4525834a8bdb06b4463426b84d6064406c426b8bde14ec0ed80d902f21e9c3d7824f0bda372c3c6807f04d517b606c81790a761ebc12785ed0d7e1d123f5c5890f591e5658a8dfa8e8b093c1348c7500ee285c3c645ed94361dca27bc7011a11102e0ae8b1483b7066c06cc53b01b2076c35486a70702199460a8543066614fc3e187c50ace)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab412989b281d30cac50f40b58c9a21aa042c3950d91008e215882a801b0acc060876301661a4c497817101f2008c17280e9089e1124006834d035a2b3452589f515d60144003824b004a02143e9876301661a4c074844f001a0d340d682b3125e292c003858d00450216133807712b900363b180e908920564011825b0566292c0d480b5010a01dc0598693001a106c25f82e501f205c4094818f02222684133418f8f8a1f843e9412982b21d8c011825b0566292c0d480b5010a04a4074844901f21b34088876103921e3a0acc76301661a4c159892f000e1d8c059815901f205c41598025032e0b2c0c78131026e038403b8095111a1e3a0cbc763004a03a4224802301f20acc06081a905f208440ee819700a21dba0c7c0f90ec6063c01141c98ec603a4227875f02b2122407c876302e203a422487e101661a4c006841b119a1dba006c7630cde0f5434982b3016624bc0038ab913ea06a4165802502b2008c17280f902e20c1c098813701c200343c740e9804603a43b1813101f2063e0b88c9a81d3008c3b180b3056603a46be8031005622ec4fa81a9035a0724027415980461d8c34980b3056611340c788bb13ea06a40d68159123e013c15181c9825a0d345c4415980560564074418f8ec61134011869301660acc6be858702b20a4448f40238ec61a4c05982b3145e19bc011844d117610546be84cd02b21c92011c76301662b2401181258a2219dc3f7402380461d7c21e812480471d8c0598ac900460acc14e81a9145e19b45eb80f900622c3c39388bb15aa0dd2092c0f90ec602cc5648bd700460acc14e81a9145e092c33686930ada05c4497875f069a0a5425f8125000e1f14165818f0f2d049609282cb000d0496467878f000e1e745d58025032e099c3d18077129a03843b5813109cd03e6008875c816b0acc05983d5016a01d4699812508ea03e20b8c2b30d2602cc49781c902e200443e082b30d2602cc4978011039603da0b8c2b30d2602cc49782d302e225ac0e5c12912c905c60dd817109c907263de8978838f2b5400341c5877e190207fcd15059203fc563418f9a821d82088c25b022220dc3b7412984b60acc4fa83d5035202d2088c76f00560034055825b05661a3415082d105ca2572069c2b30472034400381a50302077a068c0251b5d00e615985670ae215dc2b588051002253c0c8802b004a00e4003825b106e202457187c300221fa40dd80d101a625b400e8d8481a302ac12d802b0566021c47680d1039e1c9432f80f50279034601582b301a204944b181de81a71f843fd40d18156096c01282b3138a072c09481250cc2378c043807480730acc11c82248023004401c81d10566071c06980d08073004415981c5007202cc3498a4b054a24bc59840398072004414d80ab081900e60e282b3066a24640f280390022073408884570c6904460e681c50566148c0e480ab053a0b94152808300ee096c4c3887b1782063c1ec803905fe0c4c59b811109ba26bc42041cd838a063c1ec8aef08b22caa0e4cbc1038a0acc19a891903ca063c1ec80390022001c117819703a60da422c83bb0b49071600882b3035207140a281cd0391074e0098a50839306a40a281a5031e0a9403b81c9166e138421882f305ca00440c8825f0352051400881c502f20bfc053837103a600e433b86ff108a213418944e18022005c0d2843109c221ec00344e185e60b9401c87d30d462ec43e78b2b0dfe268c5d587d086e325ec3d141d392f61e920e4c011035205140e9418f839213840c78371000e21ec05587c5054a01dc0418797002214de0bc897a83a707143b4418f89c200440c781d289c30044159816912ce246419ac2f118a5074e27080068393004415981d3031e07246a88536862700440bc87cf12f61e8214dc2b30625072600881d316ba168c2d0818f0392202c409880f066a0a6a1ebc4db0a090cd6008817900720acc2b488150302001c19a80ab102e374414e429b856600440e9818f02b60a8c05583d683a700440e481d300720acc14d85390d9e14dc0cb80170026169415289eb0166205c405885102b62d140758b15139e1bb2367c0390566096c0558a4b053a261c40582e5102e21443518b2b1762204a31ac1910b4914e61b884e10a6f001c291c18100210a6e00887fb09c2148c00381970535148e008818505351386055808705490a6e00881d3056613843308523054a008414d8bc1063d148e00b808707ad138600881c9056632fc206c37107af06040034371831e0042189c92719090a961598927028a03820e3c0110566071c0158b1505390a8e018845701d100460088b37172e284a14cc42b052f15dc149c677195d073614b831e81a300ac1174011802203440d4814505660734074802b039608be58a831e839b03440d48145056602bc14b8919063d03461598c5d03ba00ac58a8292804f109c261802680232f0420e80390566004422686fb0982115c229870101a20c7c1728b15005607740f381a5052e159c0708077054a044421881cd0ff6204c4158816839b2c6c3d28adf0f41044640f8c0b10450346008870108a6115c26086fb089a2f0420e82a300720acc48c824118ba0c4c0578b25039a072c070840d0cbe03440888de281a300e427086ce80232f0415182b301a2004448c824118ba02bc58981a50396) (ReplayFast.packedGroup 6 0x2332414c8290fd9213637f884d0fc51f3607e87cc95ef1f0459487f695d718145754aef8012319a575c6630cda06ac2cc855c931714944c58be895c3273c13c8adf865605e4485409f813e1d5256ac0ab01cd2b361e684471bb12b2619b853913f928d62b489cb88fa29c23c6c25313961a4c3c647c980ee024451a8754865f0cbc3b7478d8f1a1f220a7c14f0ea9024e049875494cf1d547358a668e67293c39949b1807e3102499c3371362021c1e88c6c830b06144994ac1843a0782541ca83050d2ae62548754955f01e43aa435d8b0a0d72550c43b00f6031a39ac7350ea9281e3aa809f096a273a05fc35f05823272024c077140d00de01b8049017d05560aa8754951f173443146878d0e2082540c17b18e929ce17f82bb11ca1e9a538c2db127929861768b4c94af0b946cf4a55894a1422529ccd5000d294623e8ae69497291c0034a4984aa36424e4c66713910d661d2843d06b1290e2f28a5692830f344a0486b846a21aa515c07707be09ec0bc8e368aff15f42bf8e291aa9271e18c89c694530ebc5f24a258dfe28744d9823d0bd225fc5ca47ff8d621b1c3ff86c4917b145c01f8c5718b20e5c03488bc8fff126c2ef87fe943f08e44d5484589822112509c59f15f92816234838091df0ac460b814505de08ac190484f84d233f476386b48f2717a436288730ec2318c3ae879310e617a436286a70d52059c4778753056e29cc52488928f2717a436288730ec2318c35386a902ce28144a2884f0876294c3c94a0591de0e02439c5e90d8a1a9c354887302cd27f60c48a70844b111411280e90a1919460508a470cda29722f1c079111913de1d78650851311441da859d066e0a2429c84f713820e041a785e318050936126875a86eb342c7008374922717945bb853d1bde005c48949f58bd60e022bdc00d0fb515263c4803d102907962bd8548837306e40f249f18ea627ae3ad875d00221d5a290c521166517562cf85d491ab066c46a49e384a6231404a8776920b1f543ec803d0eed20fe4ab8905107d1e0e3c1880e939f1d3c3ee83fc93930f3c1f68b54938b02840cc8d5c937306640c38e6a8fbb255c3ee82788f071e0c3f849b38d4e375a4d7c2571be5268e38e8d2b0f2526860c38b5e932324e43c3483f8f3e001a3d0c6b1102625943fa8991107e01443f08a9f1026318c36484af05a61e824c8c6f312ca1fd4631873292cb1c04467473392ca1cca4c3c4371ca91cce36286cb0d4e25121c6c5210e6507ce2858507071a0f020d1c521034607cc0bb497b88920f344578f0a8e2b1c54040496f8faa00343d5496d8336026419b895d160221042a141118132255c088827892d70adc3cf81f1189d25a61288bc692cf093444bcb49112d2596363849b17f1206e410881b0fda3a3c01f87010d89258e44e87c092c30ed42ce8644927f38ec49f495d8cd62b04670493f8a86291c0c4893e929f056c15b8afa929b20844038eb5102924e615b8d5f199223c2497c4a507011de644e8778923f095c0468a5c91f7095470b48ef8be61bfc11e897f143923ae4af877691a739ac1c3c25b0ce105c60b88386919f233c365896f119f12ac4a289711bad233637e8dd687171644150c5e30715047608e82a09183171452a419f833e164c502485388a2211a31ac63510a522ce44e877690c31a5c43048ad88c61252455c32b039d229625386c890f719dc41244c5876a131240ec59f103921ae2d0819117411cae226815b079a1caa426c95f18891f3624e87fe8ac730244f887cd0ac521161da8cf09083376474883cf07320e023c1c03d0f0520de28f800690531dfc01e880a904700fc47d41b992ce06e240bc2d505a63a32404c1b3009d1ffe1c084ab14511d0633b8cd0870f0e1c4fe45ed8bda1a440d6838713c50dc60988370898b051c285416f82de1d042624563807e158a35fc6bf035a30823f7c03d0ee91f4e2588ae08f1f374c3c747a58e021e8e11a83288f3b25c45564799888a22ca3cbc7b10ee6353c3d747718efa11143bf4769801a353c3d8465f8f121df43ba8771096a197a0edc77703b60ae43df447f88fe0f820edc1db0f511cd601f84af18811c9e0a18a8e8e4b0ed459146ed91d60efa073c0e51bba039a272c2530cd619841e683d1079e22f429f85431de20cdc1a18007069616a40d884e5174d1b5633386a70d520cc41fe45bf87fa16fc1ff46cf8d260a5232fc09f0e9e063445246358a0204622feca430d9516fe1e6845c8b4b17e434240bf87a20f3405f459b8c2a23fc2d1863c8b1b1c0467745878b9a15f4683456d828e14122b4c3cd088a0fe229cc4510da9014601e80508a47199c4db803f174913962df856489c30f342248bd287730ff45e783b8886323045e9440d8a5e144c28885fc877320a41a343758d321a6c39a4371897e1412189c58f037d0b2e01f8cb6854b130419182a50641047608e8320854b05244da4171835a166c0b842a3898226aa14dc451088a16ac512429584b23642148c69d0d6e171453d8a9d156a05e403b847d127108be00e86c4844b11146654211949e33ea0e9c4a708a22dbc62883fe83a30ba418341cf893e27220e6c4531a39072e26089ff064d07261dc88ac832f1114469418f803636f20b8c2af05e22c5448c8af682b311dc23d412986961592088c4531752129c5af83fe81f3)) (q (ReplayFast.packedGroup 6 0x1d5208ac1150ea9045e08b87548287050c3aa415382a61d52257c4af0ea912b62568754893b12743aa413f827e1d520a0c1410ea900ee01d8754821b04343aa404180821d52047c08f0ea9027604e87548137026c3aa415182a21d520a5c14b0ea905360a68754896b12d43aa408381061d52045c08b0ea902260448754812302443aa44b389661d5225bc4b70ea90426084875481df03bc3aa40f381e61d52366c6cd0e15137636684dc8e131b3438446af8d9a1aba383c6cd0e0d135e36684d689b31b3426c46118d9a1842309c6cd0c25183e366860e89b71b3426d46ef8dde1dba372c6e50edd1ba6374876e8dcf1b9c3b746eb8dd61dba267c4cf0edd1bee37d876e8c1318243b742f785ee1dba17ac2f50edd0be617c876e85f70bec3b744d189a21dba269c4d30edd182e305876e85e70bcc3b746078c0e1dba300c6010edd180e301876e8dc71b8c3b746f98df21dba378c6f10edd1bd637a876e8d131a243b746ad8d5a1dba355c6ab0edd1a2e345876e8d1b1a343b748b9888e22e2427c17b109d0f5e1eb850c87e7096c1f9497d85c230ba4b6c37d12fd0b7e00082de8d7f19ac4e0468388ca1afa2d7c6790b5d100e33e84028b131a0c54b4097807e025a0f2c68303c90d662c483588f1b0ab43c6493388aa25b21c5c5170715131622b84c4926306244be447f879211fa0edc1db0f51078e2cf81e291c70ae447144438886032a45bc18d16451e060c4878082e30abc0b8419f8a2e067a01cc03911510a8e12182a2910b115c630484785a2334a10bc921042d207611c88848fc339ac6ca436d8d4e0db23d0c51916251c9e24d8aae86b714941ad46a58bca207219ac2b106691a3e3478b668d37110c3af405180a21d8202ac05517e518d63f087608bb7145c65181288a7724c4361436d8bb60db2264c0f70f4112a64ae893288cb0034613840106950b7e0438ad484df1c9c3aa4045808a09bc3b6803d0ec2030429d80c284df09bc62f82de86ef01e406342df808a00f43b08ac705be0b4467b837700f22ecc2e7849515691026264876e84df011401e8761083a110c22084090ebd058e34980b9099a1052022c767008a1194137404597061d5401e876101820b4412f87670d4a12a4127826f0186058c35483810be6011434d8a850c691a9663f876e88cb00f43b080c10d4a030a204c2d10a7238ec42384a9094a1d541c08079131d09be232876c81871d4c45b826f0812032464380c2881304e409984090ea922de1378753116e17a43b585ef079e0dec3b78b331dea226c5e48c81166e0324063813300ee2a0c3aa4b37893e0f3c20e8443085e1d7c75587630c62001a599c753116e17bc3b348b7916e2e0c3aa426f84de1d545c18752870b12c41c24a83850e11445414ab39a521d820b1c6a70bbe22dc3b0803301ee12bc0b186cb0de71bcc3b746df97f6201a08ec2a904a6047436f4aaf8e023222180c37d060122b6456876c80671d6445687610012093c0198ca90866002401e8753155e27e2019c76105a21f843b7876b00661db2557cb09001921963df82e715de2192440c675110100ce6318032915b2aec3b0489590920812421c77d1a961f12407c3a50b12298c55946f78572063442144df89be22b234dc5f31b95196637b876e85bf1dac16f80c10512203c45a80090ec61d7c20382990cb2225452144659dea093c7838aaf01fa1192204c6cd0de63b621bbc69b007a0b7c68789e90ece0ddc35c846308120b7c34d89e90ece0ddc063440980121d84204880f0ec50dde1bb84430ebe107416f8d0f0d36118401e86b90d6e11f42e288470f5e16840c88545066617041c044cb89961dba598c2bb0f492c961298e7a954b19a455243d78de60f5a0d0c1a119e52c8e11a82008ddb1bb431d47dd8cde1f72237c3f918e61f72124c3cf08a612641fc405d8416307c106824903ea01741be837f08de12ea08cc1190ea9044e08987548817112c263850a854b0aa42608c8f08160a9245fce530ea910a62618429117d2c4e2ee8a4687e702dc1e6847708e201d41f989a8960708542e1435b86b637f441e4ad78d2e2b5a556c6ff0f25128e251875481f303e473280ab137326844dc83fa955701143aa47cd8f9a1d52487c697121d293607b880694971d8432687e0894312843aa49c1866e2c0c1e789c10701240648082351681025e60a8aac803f1a44008801f028a055c0d989cd0cda19bc2b28561137a18142d5401f812e0ac400f80eb139a003c555485f88fa12a442f87548863131c218847a944f0abc58949df894a277a4a2c2db15fd246e1d48380919b0cec5134847908e2b2433583d11495203e03b8079157215a23cec5490fed1bf63ec87db06061dda2ebc1ef0b8512ae32286410b4e18121d6c07b00f21f1207bc6fd01ee126c0b340f78dfa0eb407b86fd0f2503de48d85d70dfa12ac4a2837d0f3a1b2c2578a1f119a1dbc3b0880f00a203dc3e0491b8dfa246a407c8cd0ede203c3b080510f822f7c3d549458dfa12ac526891b8702251448d4a4d919a1dbc37e837d0bae1e74407876100a21fa452687930f81293621b832d0dfa2c8c3aa807f149a1b2a591c6fd095e059a407c7f100a2203a255c4ab0dfa344a58dc43b00fa31ba255c38109562872433c15b10cd2bf63d5803d0f5d233646686fd0bd2251436548cd8d4a) (ReplayFast.packedGroup 6 0x11a426d86e2842b04b431e84fb0c7d06d65ac80dc8317092c513412d81ba171423e8b8501ee1db2083cbc30fa1037607b8659025a037430381b508d2126424e84c5020e062c2a441078cb20374303812d036a11a4262849d093203dc08383b515ee0854205850b083a1d8423e828d10421f4459c8788851b11f459487c71a361dd20dacb1f01bb19641cc80dd0aa20c3a06ec12d0cb211f4146846908da126424e832f0dd61b9428f834f0cc60dac0da876108420eac5208b05065601dc1af83b508ae142c1b780dd04e90eae096828d0932127432c84690dd60dac0da87610b8a11f407b8af705ba2d0c35e87d0836b04b4146846d0cb211a4375851f11c208540da82f7124226d44428b6a86d7171423e80f710420dac3f68b29036a1f1a1b5c0f7121a2082118c133157108564ff82f5042904b62f287670cb20e641188b3b0b062afc3018551025a1eb2118c75f04620dac21b876086d70dac196876086d7171423e88590ec10c3e265868b0dc90a96265868b0f31085626084ef0bc227fa0dac2a508fa171410a81b501ee264c17a8b8505861f9210ac2e5061a0c3c10a8921056e13041188761076a11f407b836b0f1237c424e840b1a3620821b5c215020e13041da8643056e0aa41188761036a0e6423e85d9070211a4236849d0816142c3728b9d06d6198c03181ff04f201dc140c6770dfa2a54140421584620ed42608215081637c2146c3990e8506d62ec8399070208c43b084fd0756164407b894f036a171423e849d170a1e24419880700f638620dac4c1073206d41c0846d065d06d634484fd0756166431982310982041c1cc80f706fe16e41db84bd0dce06d4146894089fb130408383b50b2e18121d5c3ab056e15bc26081070b8a11f407b823d0c860e8427e83bb064a24845c287890f760d5c40346238e6e10dc3bd43ab8982041c1d58605847a190a1d5c4c1075515be2608107056a090c32183ab89fa224a118c5d907320362083c5b502c216d41cc83810ec2127430281070ade0adc15482ff0bee171423e83ab04622d5c34287768c0b041c2b782b7056a0aa431385b50c4a188c2fb83990b8a03dc3c4838113ca126424e86030e221d8410a807b0816201c70c85e5106515be08385b50bee0e6407b8605055a0ae406c856f0fee279430185e500a115be2da83990c5218143128107055a189c1cc85c501ee12f423482db134e181c0a389f70a150eae2e2847d164d08c603d843b1ab1062e2e2847d121902960528007031608c2083c56f054a15bc129860515120eac2f2860501ee16d431283990b8a1d8402886070c061aec4198df108d2131408346bb88fa1af41708629893a0e021d5c5e50ade18142da83990b8a11f407b87f707021fc4234846b09321d841d58b850c0615ac715460581ee16d41cc85c508fa0e0424c849d0c0a1aec3fb4605921a15222b7c5e50c5216d431183990b8a11f407b8a010ade281410e8993070212643b089050f0619ec69485f70fee2e1441286028adf28042f285b50bee0e642e2847d01ee18144c9838109321d8448287830ade1eac3fb8685164f2e14301456f8bee00f402887730ade180a302c5f701ee18145938606940318a431185f70b8a11f407b8a01043a18143038a05164f2e144f24a01828e2802502c18d03bd280631385b50c4a0e644fb8a050a1527de20e8453089a27dc3b049e58f761a143f2499393fe2bea0dcc21f0c2606e4015c02b124125060aa8328804302646dc802119cd248617b82f5009d23862d183b509822382096c5990d121b9437384eb025a264a36cc551065e0e0228fc6590a3d178630386ea8a3f1a3437244d3898230a21cbc517072d0eae20e8421164e1fb2182c68d05e61ba210ac761056e11f407b83050b8a2e1410a807b0f110c161cc849d0e8508565c28b05104106d651286890df2180c10a83ab16fa190c2a886e70dca0bd423484eb1d9e06d418284b88757180c37c8689136a30dc17b851f0dce1bac2ad86ad0d56134c1c0834b07560e6431d42158c061be410a823d16f9085610a85518d5a0fb63558380842b154430186f90d1208543728469070217642e1430584aa0c141f6827881eb1f5c3df87d90fbe1b643bb40a9870203d4054425d800609722b1c43314010c1628f8b7282572504095830487c703dc01f85630bc216441f185ff0dd919ce15d814d0651185e25b86ca873703dc37f86cb08fa0e6c33981791ab50a762cb8616846f0abc12189e483bb1fd407b87f6834b069422a8031046e07740578d3f12420a7245cc3cd088a1a2c26588b917a5021601d81148033103c08b8019010a0d1a5cac03b02312e0e2cb8b9896df103c08c4b6788a6024c55c83f896bb16445bf86ec969b1074210850709961fb25a4c09317252d0604e8e6a885b10b41aa4b3781160274003491589422452599c09315720ffa591c5bb04152c4e107852e915717145fc88ab19f92b562fb84bf0dc92abe20b812b8256135a54bc4b712fd2a0e2fb86ea876f147430486e50aca132c1a5402f805e0edc4e0c03b00c5263e555820a92ff128c1c0487b96121fb23b7c08f0106001a3aac50700be050c0274271899609c43f644f18bb22f9225dc45109e2190425d86448e1717dc43d86028977169c30140fd81fa12ea0afc0fd02bd029607e80a4808f03f4023410f821e))) (q (q (ReplayFast.packedGroup 6 0xbe437549a39572196460983b508a2050c0a98503009e10244cec60709e2249e4fa8be48957268c62a43b9877212aa467c47d0f9a2904355830f10411ffe3798cfa83d707ac3b68a4f0de61ffa45cc4cb0a160c3c1d085f719d9228e2c281bc904f1bcc467471f8c12170a1dbc6890d560eda0f5c1eb0ec2209c38f876a904f2ae40a786591826046a38fc1eb0ec2114c1d589268d67267445c8aee87bb19641da850b0a1a133c20484ad025a0e043008be486f3228c08c41eb8eae1d740a789ed0cb207ac22b83b50a1a142c09684cf0e922f9430388271382013a0f5c9f7012207ac0bc827b055a0b3644e875a83d727dc048876710c622740f58e570fad07ae2e885cb012216140a7832d086e28cc09d853307ba195c32783e106f211f4359871f022603b40f582cc93ef1d9c4fb817b0eb127de3ac835d85a20994136835d07be26624f6c75d053e1daa493c7670b9a1d7405ac6b101690a7e547876681c7141c07184cb17c505262fb830e817b0abc05e823509f902f617986fb055e0044346814913fe06a4493829f154a096c18284cb017906d60da850293270ac45a2422d845a1d244c7c4cf098922e605988b892ff10dc3c5490d8652238619188d385ee2a4a468c235055e0c7a08dcab908a6024c08d4893864a133c549412b896a0f3455e812b013a1aa464080068b6f0b9437045b58b6e16d4578487f8be6263a06bc0d7123921ce49086e88ce708d433948598d5237aa42ac2d715b120fe20483048d971b2c08c4833829a0464070810f09462822412c2b7012220fa146c28d0a19205e37c82b7029a0c8c19482f71369200628481b50c811fc626383808fbf0c9427a86408f0717dc34286028e97027c1d58ab9139e11445b7474389662aac08c473992420c7a386c8d10e1a027c4ab8df28e37305c0a0815119b91c460a8804e8e1f0c84191822b13fd1c36468827b04e60284461470382ba322a365c1550112142452d81148d77051c4f6804e8d4f29bc22944ab809e1d24255468782662a9a323c0f3022d18ce36286c71c66177c4bf46298de21e4a103c75d087203fa009c2070406004c02345158dd6133c4da84090a2a1f0c1da8df10c81189e1d78b4a8a2b1bac26587c70856267428a428385ca248417983bb0f7e142412884cb05061f1a302c155113d178633a82e515e612fc28483bb162a30fa067c42b0842033a289c6ab0dd11406179868d0dcd0fae1f58343117620d2206c5190312291c46989e087471a2449085510a010cfe3368c0d118908c622684cf0e9504e6048827a8037181400d8253007a1d8409c84b5151a1d6a09cc60504aa095c00381990462006c12982d5027200f40858a45102e0c24020822106732c8c10042318036181423e8253049632a4323867b0d721f9209cc03d0ec204e4118401b807a1d84302825504ae001c021874f0672387400d87670b061d7a00dc60504aa00f43b0804304ae001c70e82530c521814129803d0ec2030412a8257000e19bc7558627008638743a7833900360cfc5af840f06560bfc3198c54867f0bfc38684450c520cfc2f087e4867f218c2e68c708037189c17f803d0ec20304302825504ae001c021874f067e2d7c19c832b0cde3aac20e8e1d008a1ac400d86f30de21cf43b5817d153220020bec6690d9231542e285df03761dac29a8513070205f4230871b0e721c3c1d1840d0c35189e5f886270ed918ce11c8255041634bc2e28a3f15d5189e302803d0ec2095412b80070086387412986270c5322743ef46278d3a0b54302825704aa0bfc01e876100861d3c5af80c1000e387419c840f18aa27a43b582391162082a312c09d06721d3a302c0450eb1178634382e70fed16e634486090d562c0c2b245978d563bc22b7c55b061e0d2a2a4c09d09e60462291c2470df20c9a280c6030df21b9a27ec2f30df60c9a047c041011e046208ec68d05e60472270c78910421c0c27044fb97861e22277c4211611136e4b487e4838f0f540e340ff8eda006c07f43ef896a1b2207fc0ff0eb1046e5b78b3281ff014408d80ff0ed6007443940ff85fe185436680ff096a074e36386cb195a1a9c5f6411b808a1d4c02880ff08a6129c088866716cd04460498bd880371db40e982e90222014400d809f096a0fbc26d8cfb0fba0ff41fc840f0235136e334866707710fbe25a88a50d962f84291811b8a02046200dc051013e12d408d875300361b24334866717c20bae13a83fd01be2dba00dc051096a0bfc00d8667079e1b1c39686cc8037027c1fe83f9179e103c1a381190036037c13d416587721b2208dc1390182014404f84b505fe0c2411089cf081e046408b811b02ca012c17585e90d9a2852175c6c90d4e222a088c2e903a61db443f805107de12f41c083850cd2044417544bd8d4e177c45243ef80a2129c1bd83cf1892114c175439981320e643a9418384aa060c13c42eb98361d4a0e9c76d05d6014422881d30ea6306c1d542eb8eda074c3a9805105d6199c35386a907020cc425883fd1836027a175c1d30ea6014417f8c1b096a1b1c36485e90d99074e02884550132255c72b89c508de1f740e98007096a31b412b832b04f205e417587df12561a3c1f7446998721f92205c89d0fc90eae04f8ab908dd0e6603b809f0266110a1b5c1bb13aa2152197c3f51b810a36096850b0c82) (ReplayFast.packedGroup 6 0x182437340db8ea6131454087d080b31d9c3dd806b098a1f440bd815b04fa1bec071881500b20c943878a93099e1bac2fb86850d12182437487cd0d5a141c284838101b60e4408c405982b61bec17b892105ba2a4c01d87cd00b22214403832d086e301430488ce80b311f426584eb1042018c210802d00b229020c9c06b0ece064c25d84c505b61a743b986fb13d21e1c3c1823d047e27fc17a85038dd61f7c2048df0847f08f437d832505ee08fc49044c58df6056c15b890c89771d5c3b3819300d613fc25d8bef0df61f3c3c1851489771bec17b892115260574540836b86d61f3a1b3c71d0ec1064e13e806b0df60bfc3b3815501c6064c1b38b5711c225021b3c6fb02aa12ec3878325056e08f41b3876a89771bec0aa82f712422a4c4a082b706ce1dac1b5c783047f0eec11f84f1100210241c043678b9a0d865288e70832701ac13e80e30ece064c3ab42dd82aa1bec17b892105ea2a4c16e83288327055437d819306c20c9411e8b6d0f9d0d860aa827d0df60bdc49082f515260ca415f82dd093a12b43b58783077613c41c042dd80760464042808301b6296c3aa41938b0a055437d85cd03260c94108c221152618742678a828327173413e81550df60bfc17282f705ea2a4c19482bf04222b9c0c9847d099611343aa42118f8a0e9c59e4193814e064a0dac09908a61aac0b08be0828713f454984cf015e32e418240e380d605543a586fb01c60afc5fa88d30651038e55c806b02aa1bec229809302362ccc286811306ce038a099c6ab0c190486158871a80d706d40a181b50eba01ac108804506c204841b587d082431d741088767036a01ac25d80c105ba1dac32c812102661a6c06444bb8eba084400d8045018206d403583dd8eb20e3e4a8835e86c322743ae42118ea608443ac81b50d661db43ae82d1036a114c035876707ba1dac32c8239134a04041b0838f0bb21b621eec58713d23534195865308fa2a141ff41218242176450f435f813e0d7a0dac82703690d8630185990c8506d60da81eb95661d720dac76700d61d743b681eb036a1964547876a836b11342658761151e1dac11c81b505aa0d8424889870ebd0d86265844d05aa053c1b0850708fa261a0dac3b5036a26aa1b0c76b07ba1d7a0f5c1eb0cb21dac547876c83d71d8401e87530ec207ac006842106c107ae0f5876c87bb053c22b83dc83d712ec1708491130e13140c682b903d61dac36b87fd084220b2262c4bb05c212446a6876b0472261c44d86bd0f8617144d544bb85f20e7e44d886485f3063415c8138859b25a43ea4211902201aa0afc6790cf625ba080c60313cd03e604888e504f501ae0358756817f24ec3d3406b81f20b343a9875d00d602fc37986590d0e20f205fc76701f20b343a9875d020201ac1088687107a1c2c166810100d61d7407c82110ea602fc343883d0d1a057a05fc76700d61d7407c810102161d4c00d80be859b1d7403582f9059a19643b542cd80d61d7407c82f9073e1a343b584bb0cee180c0afc2cd02bd12ee3ae80f90ece01ac170858505f20e7c3a981330ed61a3418382e502be2ff4301415f81f2040403586e70dd6154426784bb094a1d1411f815e873f22cc4cd87f285f31d9c16ec2e117b9048622883b50242346406c8502859b0be417d804f07761ffc20486de82431024497812081f304043ae82dd08a603e4166435d8926240a07cc0990d1a03e216ec06b02a71d9c085ca810eb104063ae8761007a1d4c3b0875d00d6040437986590ed61d9c0f5876c820304043b0875d00d6054c08584c90ed60b741ae844d099617dc303860313ca2e24262834c86bb249c22684cb0d160c3c33386ad082a37c41c080b11451042e111835d0d16132c169810b149e3904374410b924a0b945eb810a86bb1ccc16ec8210cf213ba0f5c2e109223532080c7670ec21d7403581010de6263c37982dd0cb21d84248876b130e1cba080c7670eba01ac080868b099611340f5892d0fa2293c264830f0dd2087c0a388b883d7132c3b3876105c212441ae89870f861af439785c503d61daa080c75d0ec21d9c035839f125a1f443e38a4f01ee38f408082e513461a3453f86e8934703dc71e8c970f7d24b64968760931f1f44496c17b12590e7e3b0849105c20d744c387c70d7a1f0c39785c50ed629fc0f543318c0e27020f5c3b503d613143038be48243304c1da812102be102402987ff0c020e0419885eb073d249e3558601061d1ffe2788e988dbf147c37586ad0d560bec49344bb899e10243a48df1097509fe172827e89ff17345f443b98cce0c3a13ac09908dd07ae026898e82a71d8438e806a822f115c5e6406b80d61eac0f58773008a1e9c57e8ab9013e006c13a82c104fa1d9c0a1811713aa2b843b5406b83d61d74694876100d6045c05ac0b50eb1045e32c83b8816b01143a9406b8ece07ac3ae8d290ec2050c03580b5022d050e52787fe822f1d8455c883d0fa2027c2378c5508a205e436f40b58b0a05ec53a876a80d71d9c0f5875d1a521d8455c84ff003602d404f846f017e1d2c4e78c5508a21a340a181530656103c0bc89a1009e045c495806b05f206cc15340b58ed6173405a44ff89fe1e1c3ba809f108f273c56f8c5489ff211c3b5435d82f60d721dccab9013e11bc4d1874b0fba255c62a84ff0286054c4d783b89383)) (q (ReplayFast.packedGroup 6 0x1d9c52786b100b20be43ac803305a212d41c2809316921b242e285df19fe05e4789832b0a5e143c288868903920acc0d68a690f3600641a3840f0c1615246b1818e807b1d7402c8e5d0eba02f40be80c1008a00f400d83dd0ec105f6040827d0eba016430a8a4f0d6202f43b3827f07b212d41c2857d039209ac061818d071e027c32f832b02f9072652784b50d92177c2e283850ece0be40498381079e0a1c4ee832b0a5e072422a8019068e03cc12e427f8eba02f402c803305f21d4a136c433091201fc42a4261865a0d620a5c14b027e013a040c75d00b23bd404041f1874a139c56a861a81031db43ae80bd00b21d9c13080810ea62b4c17c875910c614ac4d64081915a1d4c13f8ad303e20f6417c875905a200241ba8713010205e4294889b0ebe15345344081810209b20f8c3d9050207c43ba818d12fa09420f8c3d9050225f40f8428185a21af435b848b0902193c34c8b1284ff1d4c0dd88630b96174414082f904fd0a061708a6f1a1e0b1213fc86307b21d64168843d06ea1c4c1aa80810a5a09b2130c29f0eb9094604f88a7116507c617c8758819704d403d84410195060e0c18c5a83af173457340bd817a1d5a085c6c5133e1b1a05ec10b017a01643b380f51dea293c3fa8c470c5217a43e0817b1636236c3b040bb8b0a12d436485c517f202ec3e0809f139e39fc62a40bb8b0a33f405d8b9e82171d7405e8a4f00b2075c3b0810b0c5209440f887870132395c72e87e283e302f4527875d03ae1d8408582510ea6016409b8a4f070a1d9c04c81f11cae1f7413f86c908fa127c3948381050211544e28c6d000e0cac12b827902f224ac34482608503088c3eb82e7061109fe04c82230bbe2ed4360846f05a61a9a128c385096a027c06f89cf0d9231542ef81ff1342191c1c0410b817a075c3b0875d0ece042c527826b00b21d9c25a83850d8e1b2437885c50bbe09443b5426b81861dd2128c2230b0a024c58388a302f60e043e184551229075e3ae80bd03ae18a4108c9f90ed5075e1ec875d006601620e5c43300fe09aa05ec0bd0eba3bd402c40bd8eae02f43b641298cd60f3409440bd8ea6072c3ae80bd00b2075c24682e11279075e16a87b301bf07c404c87dd08de0ff422a840f03ae04644d780df0271075e04c846f08aa1f7417541d58a6a119c195847d0e9d072e3ae80bd00b21d9c1ec875905a205ec46485cb0ba2223c1368d0f13321cec24687148393143c28886890ce103d64fc875c817b0164035c8ad0eb9016603580590df61cca031c7670afa1daa02cc76d00b201ac05e806300b201ac37d80f50ed6090c0e481cb064e013430386eb09ea1bec12186410dd6102413f41c980b203d43b5806300d6090c37d81c913fe181c28141c980d60ad415d86fb17e903d6031805900d61d9c27f86fb01bb08d42c3406380c60374035892102ba016417b891905e61bec0e483bb10021424300812d0c8a1c0c09682a305ca0ad415d81d712da1a7416d820303d20e04163849904a203d20e4c0630ed6052627f876680c70374035892102ba016417b891905ea1bec01d81c900c60eec4938509025a222a031c06b0df6016417b892105ea03740e4868b0e0600ec0ae89190ece1dac2be85cd0292018c1d084f90c36021408c85f700ce34b437240638076142403184ad03aa082c10085bb0be905263aa850b08fa0e8435a861b0d2a05220e4c91910ce00ec0ae82110776072414685091572116a108c03b12321d9c3b585cd0d3a1ad423e80850232019c07d837f141a222a06ec06b12421bec02c870300d61b8c490815d00b20bdc48c87670df60ad410882810d3a0b6c4f4876b0776190406e85e305050a060358059081224840ae82f7123200ec11f84eb095a018c0ea8339070108fe01d808517d60462108c2bb056a1b8c490815d17961a744f4823f0ed5038e5e1858680b31db43ab805900d6038c140836b00d61bec10883050d561ab417986eb023a1d9c2c383610f9e0e0430386030bd60ebc4ff85090c8a142c23e84a50b4e1d841d6844b160a1f1a1b0c17b05c621e2140c06b0df601640718211023a0d844ff842f0f9e181c140442f8ece01ac02c80e304221bec17984cf1526338c2c343618df60bcc44942818df60bcc28a421180d61bec10882810dd60d844ff832506d708f43b543618bee181c30586850fc50a0637d84cf08122a4c19289ff09ea0a044ce87e285031bec2678a93064a13d409880c9099e2a4c20484cb0df610bc40f87830fbe09fe27889f48423030403586fb05ca0bdc4908a9302ba08441b5827f0fc60eec2cc83611002142c284860308fa04b425d86450ec2169c03d844b050116661dd84090dc61ffa1b5c06b02ba2a4c37d803b0eb60dac3b5878307762f9406e86ca842324840ae82f71526030437d825f16d5038e3b3858500d61bec2e680e305e608445f4858684231bec10840e38ece173407184ff0ece161403586fb0422161a071c0590ece17340608be901c50d8620e8d230d35038e3b385cd00d624840ae80e306c106de6268766828702bc19a81b704b237ea06dc68d05e60ac40ad814280b3016406d87528b0f055419244bb8fc618040b04391939a133c3348304832705ec17188fc81b701ac37d80db0e1e0ac43ad40db85e61d6a02cc06b0ece064c3dd875301b6016216ec6890d56) (ReplayFast.packedGroup 6 0x6aa17ac7590ece0b3c2e680191c7e1d72167c019036f03fc3ae40f183da019c3b3811b08a603c40db82078b9a282c00c41b7840e0802033c1ed00321d9c03380ff0b9a2182033c1b700ce1d720f4c4bd094e04643a1854a80cf019c48b820080cf07b43a98bc31572226c0aa8019055e23441728b150d46093c5d8803b010a06b408c80ed00ce2a6c1678007106e07a40c0867e840f1db451d889a84031f440e9c701094e074a0dbc1b7003207b434b876713d225441758acf05b6027a0dbc759036e07b20f8c767179200620f6c2070ead057622889c503e2130411e8c130fc227fc0ae818703da080410185eb008d09ae00c876705aa218c174888118362bfc2e884df060d081e13580190482081a08dc14f023507460e8837111010b1e163838e85d7018400c42c780c20ba43f941d18f8219340e8426b8ed609ac595891704ff02543df426b8ed609ac595875a84d7298400c40298eae049400984870ece2bb40148a3100ee2b3c3ac402980260494576876b012a00a43e1826b0fad00a62d1824115f21efc0c682b5126e00a4462827284d7063462b42418ece087600c86751349049600c810d80a21d72009c0130ec1032e58b8aaf0821004e3b5801900a2087400987bb0f562ab43d340138ed623fc086801301961db43b3832d086617a450e86ff08fa1e4c1f38775073601ec4b8812480271d9c479880300261f443e48ace821b23fc3b58241019628943e8818d012a320a065c8ff0ed61fdc3e087530bd2063410580cb10fe01044b88183021a1b22120c8f31006004c40386d70fa1004e2f48012843b1dac00c8051043a1eec3d582410ed61bfc3b980cb021509063d586ff11de1ea459f87ab0dfe042a10ec76b00321d9c0288ac5043a28dc4f582410eb60abc38d801d0ed9097625f8d0284831d9c3fb87530bd2007403e85fc843b2b1400c805111fe10cc3b5821d18661d4a10ec21d002228943f2421d80321d9c3fb87e90faa25bc2f4801d0062130c2cd8c2d0bee15ac3a08d02821726cc08586a904fd055e10c8612823f069c4c04013943a1bfc4b6867315ba1e8c0ab811f002503c615a801101e21cac04c866f1291085e57885b519d2083e10e860e8257111c318812a83e313040aa8ab91825075626082b5048625020b2c0991b722d4209cc04302c904063d7877318721ea204ac95f0031016637f8c28807b022c003401980b20254569810100b2110409c87670b0a025400c803d04be1ac410b85cd15d225a4120820f0f221f640ea8179191a09e46358663118a1ad4020847d02321894098831b03e21f5a107c5850b9a2de41548ab704f6122c0bc890b0b8e083a0eac5cd0b0a108c0ea847d15c109062208b4e842f006401e896904821be43b54139812a016456980590032025401e817d0ece04e4031876b0b9a38b438687af159e07ee044809b11e105f615a875682731be40be87568203025402c8ad3012a00f400c87670202161410b85cd0ea60adc0488139029a05e45018379007607ec39c4217807a00644c888170ea5040602c8095007a006417f876716ae0724031876b0b9a38b417f8b5702021dcc3be81d7813e2b3a080c2f902022dc43d7403d8eb200f40eb80951a9601620ebc767012a00640eb81c9189a1daa107c313041d075e04a8767003233640b3c757055e226a0a2c1450476059c54941c98df208f40a2403d8eb21d9c04a8cd9007902f604080bd009a14040e486ea807b00f404a8ad300b1015e303863c807b025400c80590ece075c10b80570df21dac01e8c4d0ee900f63b58c4d029a1e9c3e28bdb012600f44908743077a00ec4c142178ea6006415d875683af1d9c04a801900b2121c10b80570df2075c3b54217890e085c55a8774842f121c55a8a7280af015c0a282350ee5015e0a2814d11c1014e0c68235056a21f41948921042e014c02b88b70b76240208ecacf056a031645089d6812b09ac3b6801900b21bd452789b30d8e025412e8875026a11040628760812b18a403180190ece1bd452786c5023a17141638179012a1d4a163cba3195614c2146c6890a3a18242ae426b84d61db400c86f5164109ae135876c850305ec0e5426b84d60a0414642a392d21efa146c28d053f1f145e1877c851b01642448889050e1dd41d68a2c850f35c442a428184d61d643b38a8105010a0e54087668503006414080590f4e09b43d7428185761bd43d18add02ae2482135c26b0ed909fe5fc8617070109ae00c825d949e1bd43194241823a1d6a119c1410e21076e3d780110fb1072633486ad145e13520bec2b5028a090448c816792420504191414586420ca40a88920824b059c36284a30e59040617f80f8818708cc19340959abe0adc13d8273012a230a05ec60701030ac4179868d028a148c0a1804e807b024c5a94019817a1d9c04080190ed617a43788125020100663ae8081017a01643b3803d003204dc0be80c312a206343bb801b08821ee2061c17d149e030c019417d818205f40c682b910ba278c13d417d8eb215f40048033149e0e140be8ac700ee0e0424f828713ba1b245c9841d065617142bd852f0caa101a0beca4f0eb2002409b857d0bbe1b2423e8729135a05e444d875f17fa29a200cc03d0eba020405e81bb0ece15f400c817d04be25440ed890500360e3a0beca4f1566030e06187588033)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc3ac8bbf0f1a1d7a06fc8030f55025600c809507b2014406f889b04fa27c206fc7670502008204ac0df012a00641ec8051023a1d4c096c93b0f81047606f8095023a1dd462b8c59055222840cc8c00823b037c04a875901f3024462c40df812a09f400c83d900a227c4050c7670afa394204ac01907b2014444d80950faa1ddc3df82b70f21019e3b38221159500a601084870ece10cc00c80290b0a2e142e885cb0d2e363c1ec8051037e089c296872308fe1d1a014c0190d2e0f6401087671b1e00a2010c0210ec20064033811c811b066404d827880cf1d9c033808d19b2037c0aa80a101f204b400c87cf09820484632412d856e2bec3b540f98142023400c86970ece019c4c480df02aa06ec33a80211ce211f43b5812d0d6a251c11e84c10b0e0b9451e85f7042a19041da83bb0c46169c58a875b0bf60f2409d852712e5028604680190ece019c06f8155004217345c2847d1ce21d9c0338019011a17345c280a108fa07c406f815501f21d640488253023200ec4e640f98032019c3b3808d0b9a2e1405087590032037c0338767011a17345c280a1056e257c3c840a18b0a33f41ef8b9e811b037c0468c350ea61db438081211135023604680df023624e43e8408d81be055403380df00421cfc257876c80cf019c04680df02aa03e408580a10ed6336c59587a68217319400c40a1811a03e43b380a1189a1e9a050c08d01be055407c8c990eb1023606f808d0f761c04085408d811a28ec3b6408d8032037c0aa80f90cea0084028813901422f6c20c808c82731d4c21d801901f2257c61987be81f3006407c811d8042043207cc0df003219d43b38155023a03e43b5823d0982253c0ea83250ee60b9421d8a3d15e617dc25f880107420ed43d68583101903e608e87670b9a037c0aa8019004201445c2847d0272239417c809101f215fc3d681131bea115c65d4139803204743b3857d0b9a2e1409c82a9145630f43a94139803204743b385cd170a04e415a814992be1ea209cc7530ece15f45158c3c823b037c08e811b895e046a08ec0df023a1eea06fc02101be1d8208dc72717f20e72083c1070ea5037e06f8aa10ea5037e06f893900cd040e2fb8be481bf054c38e80670032008402880a101762cfc04640bb82b6004415887bb0e02305a050c15b0f4e1f4447987a4811b056c3d48b310fc9019e09280218142019c0818ab90042037c3b58093029e114c046801901761ac408d8113076a03b416481d0804302340338021194204e2010c14908a202ec00c80670ea6006c010808d0ece16140dd810315721ac404f835f0fba31544e7817903320cac4958533068e1a44287837b06fa1abc338414980ce023407581398ece023405d83d90ea6355c13541038272114c0814139803202340108067020604e442f875c82731d9c2c28275020b39443ac410380321d4c60d80bb80ce1d72050c019011a1a5c3b3806701422ae44f480bb1942027c1298ae081770b5403040a1811a1d9c2e680190d2e019c050845308a227a45c2875305c2040c08284430fd102863b3808d00321a5c03380eb13d1023601087670b0a019c0dd801901fe07743fb8615011a1f0414184bd0272111422887ed0b563634050845301750286332865d014104e63b3802102f6129c5b488ab0cce2292046c067003203fc3fb84a703ba18540108767037612f4046844508a20d2c3f685ab1b1a018412982450d220284332866b027102862288445069600840dd80190536083c2b0408d80ce006407f87f7094e077401081bb08de01dc0508099011a001c3a988a113920b040ae89b702910576033801901fe30c20a4c1f11901019e03381491572046c422876b0292114c0ae816502ea1d620aec14908a6019c0498b9b0ed9019e0ae80670292114c0b280210ece2a0426987ce82bb057403380210ece052422981650eb62fbc3e789cb09820524229816502b600642f0889e82cb026415b8d5f137209ea0aec0210ece0524540815c80cf1d9c0a48067040e05764b58200829305940c98149034a074c0f4885703da272c0ae41ed98d200620f4c1650eb1069600c8ab902aa06943e7823d0982178419241d382ca074c42b875883a7074c475801883a7064c0e981e90fae01244e580210fae1a6c3b3858511ba273a0f4c7670032064c0a482db14360b0c340835d1aae17ea0e9c01902ca30fa0a4c165029206943ac41cd989603bc40441498292064e0b2820110ae064a0d2c1550e95064e00c81d319250596010876702f629ec0b2417580421d9c2c280190d2e05ec33a81bb07b2185421185cd032638dc2ba85c708fa086c2c0832b092a143c32b846304d2213c36880770bee05d414d418f949a20120b2c1650b1a1db20b2c767004205ec3a9869b00ce0554063807703d2047e189880680cf0a0c010c0190ece07b401080670f5603fc35885cd134e2e143da82e108fa027c06f884681e3021c05581cc80cf00840f686150032074c3dd87670d2e27a44c581550e960b643d3402183da00643b3802108a2019c08f80f10032047c07f87f7094e2ea438280070302018415981a4823f056c15d8b87006200643b3864b1792047a078c5cd134e03ae16d83ab194100860f686150ece019c229873d01e20b3c2e682f501320ae401081651b7203ac69d8db519ca051c114818f0a22) (ReplayFast.packedGroup 6 0xcf65bf801286771d44009433799d6004a199cc9500250cb62ca80128653231c00943239442004a190c51700250c6e4ad8012862b2cbc009431197fe004a184c59300250c1e4ed801285ef3a4400942f593e6004a177caa300250bae2c8801285bf27f400942cf96c6004a164ce3b00250b0e00c861e856f207400942b3906a004a14ecb6100250a6e2e0801285071d9400942818aae004a13fc959002509f65b2801284f726ec0094275931a004a135c887002509a646c801284c31d3400942479196004a122c9bd002509064a98012846f3bc400942299d6a004a113ca9f0025088e4df8012843b2ef4009421b941e004a10bc935002508565728012841f22640094207983a004a100cca5002507fe00c85d283e3296400941ed96ee004a0f4cbd10025079e00c88e683b7006447441d78bba004a0eac5410025074e2ce801283a30cec00941cd8682004a0dfc5f1002506de19e8012836b0d0c00941a58a7a004a0d0c53f002506662a18012832b151400941938a36004a0c1c519002505ee448801282eb179400941658b3e004a0aec3330025056619b801282a716840094127824e135a09ec7f91525048e1c6860f0ac9044e00986910a2e16441808aa30bca0d2c5238b631176274c04380ab11da11dc1c0410d8df61ab441f40d9802612842598e3b070215442068542819315a40aa81130232048c020803b162a3064003825b039901c623e8a71157100a60098171055e1a0a010c0130a2e043401087d10f1201c401487bb100e0324015813d0132036209ec7f7107a088c2c78b070b8a004c04c819b148e32f2015c311002500a6009809910d9008609e8021021a00a4015809902a606d4229824902a60eac009819b0a2e38ec52385431de21824538852108fa1f820a9cad3020904f6009802900420434015831100e2257c3ea87a906c61f8a038c0130336026428b859513b20ae457188c304ed00ae3bc87768053008408680130ea602643f34021821a1dd43df8963002630fc09e802108a6056c37d802b0052016c0a98be914e2171423e8c730a0e192c204818900e1054e00986890a2e04b471d8a4700e20624735867113be0fb2038c0130a2e150c3e58ef10b7235ec1db402b802616540c882350576079c01583268043004c09e87c30a2e008401487cf087a0e940a9866915a6024c0a681590e8606240ce800700e2044c08784a103fe07dc38f838082b3004c3d380290f9e162c09e87c30a2e056471d8a6482b3024c2508a630e9d054e5698013027a1a2428b8093029a1d0c0a9834b0aa219c40098517079e38ec2dc838082a7004c0498517079a112461d83fb122a165a09ec013132a276c22a85dd0312192c4204021802606ec43589c30f861f3c21e802080b7056c22980931572044c4578a5b00b6141209dc0130a2e26542c98aa3042d0436086876c8273004c34485170b22180c18085510ab630ec338834b07a22062096c6ad081212641e7815881b3004c48f895714ba001c3d086511c3a17c406c41119dea04443fa412b8026066c34485170b2a27646ff85c107021ab41e7817f1492001a092c09f0182047400985170b2a27640ca8182823b004c0cd809f18a9044677a8135091a2a443f4410d8eb20414569801319461a6c5a780ff81fe004a082c013013e03fe47d819b123e297434e8a5280a3004c0cd89da8053004c28b859106021a2430186f9074615442ae855b0dca012c123829d1d9e0d2c268813c8043004c3d3880f0f85006629280138052008400c801310d203fa014c0290ec21d740288105021a09f4060876700262a044f8410d964a1d62085c011056211241d980b305be1edc21f410591360bac028896b04fd03264b587d080cf04d4064406395a61f42028c7530026008409a8ef28027004c00c80510d6206da028c767043a004c02880190872004c3ae4051803203fc3fb401380521d843b3810b00ce12d445f8a1d00c6041400c876700ce004c5e480190cea0144010844107d2019c085801900a2008422084b5143a018c0098763025603e64fd875e81bf027c3c740138d620084009876b096a2872033c76d00521d843b3810b00ce336445f875880cf0904028806702161d5c594801900421104157871b09ba08dc0638b15062a01dc5ca40bf8f221ea415a87be80cf1d5c0eb875880a3037c08580bf0ea609f400c8029029a0ac407c805900a21f1440981db0d462ec41728067063d02fe3a9810b00420064090814d0562004405f809309ba316411e831f05de2c54178803b0232043c25080fb000200140d040df8052037c3a980510ec1037e08580bf0ea6008400c8121029a0ac4008809318b2137411e831f05de2c54178803b0232043c2508a0901f61edc6ba8d2e817f00a43b04051896a0534049811900a2103c4ee83fd0cce2d52028c093096a115436a811080530f64092802900a21db4050ca250ed5014600c83d9021a042c02880190cea1d9c01084330eae21bc5e4890904c21d7a04acc5718b202246fa405180320f64028875d017e028404a80210866031c3c28758817f028404a80190cea1d9c01084330afa031c3ac8ca9037e01dc66f4095812a042c08e80bf150e1dca05fc11d012a00641ec805101be04740858095002202fa08ec7530216025400c83d900a204b40858095003219d43b380210866)) (q (ReplayFast.packedGroup 6 0x1db4095804500420b6417980cd0012042c1a58029003e093c34e8d170cde0b3a014c2f3019a00a402f81390012035c3708370819b0024158845506ea0c1c0c4819d03fa39ac18f839d019a2472089c1ab065103c61db83090519017e00484a908c901163b6800902560084022805f01e21dac08f83750eba171471f40f18012114c34882eb022605d41b580b3079a058c0c484150e9225ec27684eb0c89017e022800902561c2402f876b01e2047e23280f481e300840048455060e1d740bc8189033a0b447358cf90739017e004811302ea0bbc0d940458eda017c2e2812b0012042c0898021008a351402d405f82560024085811306ea0d2c190840f00420ac445d804501e2048a022c4dd17220482004c21902ee0022014c3210df2180c0ba838b0a3500263a98021008a1d74010800904320bcc014828f021a1bec16e82c9046e00841908375033205e402f811f0f75017e11b805e851f086400482fd0b8a06fc0eb838717660a3c4038381196a0d641e786ad15160cac6408b370b7d0e1e0eb81bf0d220c841838189033a39ac1c080070d5a0e1a148c2d905210bf634883d906420dd420782fd051e201c1ac832b033232d40c48007166e39ac12d83fd0ce21aac74642fd8642103c34882fc86e31a4419087bb1772103c17ec8bb059e19c435586ad046e265a167c3cf1cd6086c0d8c1b103120e341c04009843205dc00441f9807e0fba0bbc03f02ee086c12c81b103120e342f38c8082ef0c8421f840f0d2239ac003813b84b60b2a004c0090ea50326348832106ea069409d834a80131db4010804500120864064875c824f05dc23b81f9022903265e18ab9175a0322004c753004201143ae80090ed9027612d83cd06e202dc699812700e900260108bb9001101460da809d0b7d00260108d4b00120864190840f00a211741a582cf05fa0f44045883885fb22ec091ccc30d220c8400384af0362048a167c69106420bac18089d3059e0e04045891480a30864010800917aa01440d98cc305f90dc600384a101160fcc2df42fd805204e4190819906561dac54c875e83671a4419082eb06020dac37681a5031217fc5af813b87e608da028c05109b9017e66181988013002402f878880131104183830906ea002410c8691064204ec17781bf03ae06240ce8e6b00be20841c080070986096c3388bc3036611b459b82fc86b71bc41f143138dea10ba13bc43f081e09dc25d428f8d120c8441e86f90c060bac1c585510dda1b942ad835b09a20d2a10cc12b087e00fc4528219033605e43a9843f06ea0ec414783130fae32d4199c4b507450c4e43883a300f212d2147c7a706261f0a10cc43f007e2294190843f033206842b38333043210fc1ba832b0642103c13b827307460a3c3bd8a990f0d0a3e55484b484ef10fc01f84f50d92001c1fa895684e71f0c1ac87ce82cb05943b540f39cd61ab42508915000e117407984d108f5086620e884b17aa0f3466284d6842706640f4c1d70701061e5a4876280b7114c0498ab905ee016a09cc76b1dd21faa096ca7d0f5104ae44d8020824b010408c405f82b20dd418385c502f206240ce8e6b170a11f469a405199860daa010c0210eb20fac02f80510222066c09280991cc904960cd88070fee0e6462a405f9872017a088c2ab0735017e02f875304a604e43488321033604940958111025a04a40eb86ab06e207a2094c237070206fc0cc405f84a6396401582130362061c3a980510e0e094c3488321024a086c257838d0222183c1c084ff02521264238844502c6017c02742138ea600ac0288697064204940888213081e0b6c45842138336094c6c982770ea609cc34b82db0d6e2bfc68685c508fa124c00385690696084c2d681ff086a1d72109c19b064206640db82530d220e0423b8907051e159430782190096084c023820482230144088427384a609cc15584390f5509ce5b8827287d700840f8875883671a4419085610ab606cc2de860e80270fac00943e387c6004a067ca190025006600c80ce867f0cfc00941c7838e004a1cbc397002502960528012881b1034009451d8e6a004a28dcb5d00250c0618080128a33277c0094097812e004a28bc7a100250a2614480128a2b1afc00945118d9e004a281c8cd00250d6e1ad801286db0db400944ff8bb6004a232c465002513e62ea801289ef194400944f5923e004a254c4a9002513c6509801289cf22f400944e59226004a26fc4f70025135e566801289a72b2400944bd9492004a25dc8d5002506160c28012895f1e04009419d833a004a0c8c191002505c60b88012892b21ac009448b8032206a240c95d002511fe52e801288df24cc009446793c2004a225c9550025111e30c8012887f17bc009419b8336004a1d8c3b1002510be411801288471a94009441992c2004a207ca4700250e2e1c58012880f37fc00943e9927e004a1efc931002506260c4801287bb2c0400943c99182004a1dec94d00250ece4298012874726c4009439d9bb2004a1cdc6830025067e0cf8012871f17b40094295852a004a1c4cda700250b2e165801286eb2654009437189ca004a148c29100250dae5218012807f00fc00942a18542004a0f1c1e300250d8e29c801286c300641c4435f8032196a1aeca1100250d565118012868f157c009434391c6004a1a0c85b0025) (ReplayFast.packedGroup 6 0xf84214880a814b000c052893b014a000c0048ab303e21e7400180c900121d840cd84aa8193094c34881ad022225e415582f51821029609c8003014a0024064811f02c61dac3ae810b13f104e6064813c82171194018834681930294001810b01921db40f982e3056200243b0807f178a1bec0ad84fd04760e4454940c98216002409c81f7019204e600487c50fa212444a2410b814a000c3ac876d00121d84594814d011e0ac417f8691014e08ac11d89cd1b1635da052c0a500121d840ae879d0ea600245c08760814b02943c487d10012035e61a8814814b02940fe81ec803f0b8c56d801e814b000c05282f30216035c37d82dd02fa1bec00182f30d2200242c3822b0476071c0d5845b060a1bac53b86690cce0a9c2ac841a81af1d6457680d68217000c05282f302e2035c390810d0df60b740858b2902aa1bec0d5891b0a11042e0aa80090f4e0e042568e7081e3055407840a5814a041c004810b053d049e6b88e7682172ebc3ac40c9975e035a052c009156602943b087f70f822e043a940a5814a0024001815502161d6406488150ea6188c61940c98012032464c811481931a5c33a8009074e2bfc23e8e7101921eba092c25b0247119c0cc410b814a0554001817102161d64004876d022b2ca47388b810ee5042e00488150f8a1ebc078cb291ce10326157838e814b035c3b686970e2d026e003805583a206740ca401f90862052001c01f000601541d886f3007e10fc07886c3093614ea042c03f0be6297a02ac01f000603dc004896500a71d843b583730eb901060cd80910081000e3b6820f003e248c632805300061314048816303360106044847f118a053c020808f021e127425680fb0702307c19c400380a6248c00f8c6500060b0402a80090ec2124419082db010a188c35e8b0d06560f22042c009033e032400280a480ab007c4918c6500a6000c0cd81fa8007083c04286fb02c61a2419080f1000609544ab8055093a12b419782de80ab055437d81ab0a12015408a84771a020b7a001c0890df605140aa80030112001c34e809b00820de2044c257011211fa042c30902aa1bec3448321019209541ef84770d5a102424e808510e503261aa81bf06120c840cd829b033e1a2400383810d5a05fa029c92300120cb40c681390012007c4918c6500a61d84085832d064206340ea8395065603242488b35105207a4004876109220cb4190818d03aa0cac34486ad07a612f4091862305b62c32064c0c904de042c1968321031a07541ca868905360e04356849d02fe049c003809b0249049e085818d064209540d3812680a71bec029420f80120d9a0fdc2c103f6315202fc17500bd07f60048b8b0ec107de5dd8814836735c443b416385d606cc0b141f380121f1438e87d083db002438e87c481e30c8430486ab03ae03c20e3c1550df606ac28341b38c0619640ba8b828357055437d84cf047e2a4c490858681e32c0c07840b1889a133405889c703e505f624e84ad070105de26083b5047a05d4322416382c60c843018659054215420b1c6890642180c32c856e82bb1fbc3e0413d8012292c3ae41238d120c842658349038e3482017c6fb046a0374017892081fb0b4431a40f588d603f2077c03f0d920024190831b072609fa02ec0ef025d007e07a8123003e0ec4015c02b00120c8421f819b0976111c1d1835d07260cbc1a2820912ae000402e40f581ea007c3ae81230056084207ac123003e0cb40c680f5065a0634004813985720d0c37b81a7000e067c18a40f580121d8419080f50f39048e00f8122825723dc0bc832b0331048e004811f80661d72014c7ed087e0e8c350831a803f00a4189801e82272b4c3b6401f924600a408980d70eda066c190821500ee0f0c23f895704ae2ba4001c19b00120c842e283c906ba082c001800706320c340e6801e81eb07540d0832b0b8a03d2089c0d708660c24344832103360d540ea832b067e0b2423f86ad00ee107a07ac433090e2c2c5db40e7856a29b456788a104ae083c00340cd82ba0652064c6890c16044a014c0e7019203d419080cd005103d600480e700660182073c0c9124610fc223803f0d921b140048321033612ec1ae8393065e0e2418c83c281c307dc1b6400f807e1b143648009064206644a58393068a0cbc1c4800f06320c740708a9281930324073802b0d3e1d72073c0090ec222b43fb862f0f81038605880e081931db406485c500121a5c5db87608193032407380f48217063419140f586420d54015819b100e1dac0cc832b06b1039e06489390192035c004832106aa066c10a835d00ee082c10483c312ae0c5c11581f5000605f41be84b91ce1035e0048760819b0bac0bd40c9801230fc47a8ad71925000e004832103320dfc1bd894b068a082c1048003045607d202fc1ed1296082a022ca6b0f1100de13e83f9106200dc073401f85ba0e02004c00902ee002421f8375003e01141ad832104ee0ec43b5889b0f821efc3d382e7124a0b4c1994045801210fc01f88a5003e0c840048277087e0dd461f802100531b342174021803a0f8a00fc00911360c8413b8c3f0625002600480450256007c3b5805f01e9007e34483210c060bac180817506d62fdc2ad8551081e10340648006801304ac022800905620bcc00f84530df6056c19380090562017c066813c803f))) (q (q (ReplayFast.packedGroup 6 0x2c0148c69000202040a4408381060002005c1590006074c00540298052000a04acbc30efd00a60a9803f07460e14120849f0011002e01f86ff0bd21f4c0d288590011000e3b6800b000600a422b815906c6021624083e881071e9c2d287be8017002c001c7610e3a000a03dc00109221a5c6128b850b92173c03d843b060605ba037c77d0f8a0eb4171888c801700a4228800b012a09aa005c00100de0d3c0018083139600a437d845106c6056400183b315860bdc335866707a2028c005801708e60dbc0cc892107522c743734083800201bc1a780290006020c23e8944810711441b1815907660bdc1e880a300160dbc1d48517070101be014845105120d8c0ac8003079a1464041808500dd02562698042810b0f741c0406f89ae01dc114847d00de2e3c0008697045211f40ac87cf070216945c28c2503061efc2e284bf1352048a037c22908fa2d6c037408388a20f3428c83630df6132c3458d2307022484289406f87021e9c0eb8222805711540ac81d309c900a63b68ad3000500864a18758803f007c3ac4003805220940108003005200ac37d812109b500ae0008029092a1eec2bc8003010a20f40aa85a50fca16dc60540218002000c014802b0af2055417f80210ec21d6432480a6805f25a43ad402b800200ac3b5845702aa0bfc24a80210f4e1ebc0538b29045608ec54981c705b21a7458c89a70f5217141588b15066a02bc46b888301ca08246128109198d00ae42283b50982127453c8e468053000c014802b0106136a015c1f100de00ac01780850ed601a4044819b02aa02543b0809b087611f4256849d12d231ac1c086dd0d6a075c0614095800202062d2875a8057025400e802b0f7500be2288ab9013e0bda015c25f033607c4044802b00d2020404280bf0ee61ebc3b5843b0d3a00bc04d847d0d721ad42e280c38402140c00380a580ee255a04dc6fb02aa06ac0e3850906d20d940ea402f9b2e0002014c029000600bc3e8408d8df60bcc2c3822b1526133c18281330dd500be3c4808101ad00a600180290eb202040784029800600bc44d802901021dcc5c087ae810b074c0bb408182b2114455c84d307fe2d041fb402f800600043d3815302aa05dc014802f0ed61efc1768d9e80ff000417982b10022020437c80c2805b0ac434980b3161e113c0168c070f2901ce18f822b02862a4a010c14d02b211540498481073a1d0c48a83d108ce084a001c00300e6008202bc9b500ae013a039c07300fd020e15480c518b101fe0f884da80e707c4034819b042a01dc13c824b196501be4b4877680d302243368193011a001a029c17503a609d404d402b83e20072010c021000500a60a9823503220abc0ef8d8703522c5411988d080431c843b6401d82a6039a001c0030ec1003e0c88153037e0332001c003117e041426d40039246003c000815906a2000c0c9818905be0cec1e784a1107a0ef40138020800700040ac8b3709ae000c41084f30306145c0eb8e6b067a049441e80270d1a1aac338400f801e00740ac829080431a343568294803b00040c981590436062416f8217079e12840ed82290f8e009c34685510529003e0ac82910002056406f84d700061f1c25984a105920e040c1833d0f9e009c34680d88013060c1c0400387fa19ac1e78e6b081e145c0df83808003000c00082530e32029419080010012000c3b0803f072e0f1400e800f0ea6188c03d83e5065612ea007c00f09ce00ac28e401d814a111c000400f82160322000c001000601a4052843f001e0074014806f104e0084004805280df00243b0807f064204ac0e54029887e00243b0810b007e1f043d3803309920dcc37980850d860b4c24d892507020b9416e401d887e00243b0810b0d220c8418483370622140c18d817903120cac45d800705961a3c1e2801d00fe00a403780fd104d01be3b087ed08420f92014c00901ea0e8a00ec0090f821e9c01980f7099238f42c581bc801f029421f800900021d840018069007e1a44190851d006610cc36286c90f8200743668c4708fa2a5c25186090b8614840f7876f0296003c3f483a509c612fc37782fb009e00ec08780fb00e604ea007c0090ec20c841848af1005100060018069014a00040378321087e25941d1847d0106003c219807f07ce0cac29b8198801f0e8c23e8965062610fc51280090ff6204c212824f05ae202c1328179001d020e1d1847d062610fc0778965144a0ac434880090f8a1f3c3e18433074a10943e380b3001e138c3db819d097e001c6998555197d00060018069014a020c0a6811b0746000425b8467087e000c15880090642003c0cc8459068a37045a3408386120ac4190843f06360c4428181d903122d7c01d802d010620ca034c00915661d743a9800900d20eb407080a500121d4c39b8a2d12c9038603480a5000601be19b869100120c8421f89650746140c07a88bb059501a605280030222046c512875300120e8c23e84a3096e000409c8259036100061d184b7094610fc077842f0d220024000825b07020d14165826100de01cc0348c231d42043c2a980e08273222409c8007033a0e04130832b165a09ca09cc7fb1026001c1c08359033a0cac13041118012029408d888900061d4c184811b0d220024190843f06260e8c18d83110a0611f4195818916be22ec16583c507aa) (ReplayFast.packedGroup 6 0x104c2b48eab00ca028a036c001003e259401e85f90c2a1d640aa806d0f761a5c68184bf00be04543d7405f82aa000c22283cd1572017c28c850504760f02036c00102aa2594001823500be01b43c488150d3601f424b8bb105ca2344016406d8002055434b8bb105ca234444d405f80020d3422283cd157214647558a67043a0e0426387991c9e1974218403d8002007c3b584c10eb205d411e806d02b600f43d881650322004415d863d00be0c9a01ec00102b603043b5823d098203dc001834d05fe113401e87bb014e1e5c44d403d800208f40ba8003069a0594211819100220aec31e80d1015a00f419381df0372001c1e685bd16e901b6000876b047a007c2608003069a01b434d88b50ef61dcc21b8165084606443be84df0f3213e43f8406d80021d643b5801f000601b43fe80730f6101d6000876b01ee000c40387bb00e715dc039406d8002019c00f876b01ee000c1a6806d0aee01cc3dd87730d2e0b8c4bf8aff134e29f468687af0f520d84222825d1c9d01ce260828301d20ada036c4c101ee000c403877b0f5a0b8c03c82b710ee099c1dd818b0fad019e3b5801f00161d5a031c001003e25943e8869700060d343ba8c2500f612fc3e284451c9e30fa02fc4f90371002e26082b70776059433980dd162a002a00fc01f004e00042b8843d13f50116000814d056201ca013c0030ebd007e00f80270625007e013801f008a017c0318ad31079018e00082f30562004437c80bc80bf053403f876a808b009c00f811305461dac000875b049a053437c823d112d007e0018bd5004e017c1ec845f003e0114031878b00d901161798075008a2bb441e404580021a341798003069a1be40ba823d064a05440a082330c0e140432086eb0cd2199c35683bf09aa12bc20b8aab016e09ec003401f80be0f640018067003e0112033c02700761daa02fc00300ce018c02f88071a961dea033c001004e00bc179800317aa01d404081bb00ce20f440985a917721a340018085052206d40db88bb000e39ac04580f307da0aca033c2f300cd020617980030ed61be40ba823d03920c94157815104661ebc3dd82910c0e06dc0e240758f9e019e37c8175047a0c9409882330c0e190450b86ea80bf32d402ccad30f1100ee0e482bf02ca002e005803a804f009c02c80030ebe0004219857113f50166000802700b200fc1ec8003087e10bc1d186ff01860d7c2d4809b096e128c1c0818304fd01663b68721004d00f6000800305761dac0b2824303220a0c0ba81df1296225201dc00300be1daa013c7610076248c013803c80a300045f3865503c9009e0008003069a353c028802710a21d8a013c001004e1ff2028c00100060d346a7805110a2016440f405180060164402403d8076000c5ea80a1087e07e401e83a308fa1ca409a8752807b000c033877a80771d84491803b00a21d64491876d000217e44878763000219f42fc8dbf097e185426e800317221c6c6cf82e5069a0f34349841b051602e45498325026208cc257875f0e5211f401e40519246014401dc00100060d346a7807500762e444038851104100ee0008003069a353c15880c1029a024c09084dd047a0c7c1728b1505e200ec26c811908fa0204403885109c1020657f89ef0c4101d600087c310a21f1a028c76b0eb2000c04089230eb201d40438050813b08741c0408788fa2ad43b64051800611745ea823d00a2299c10d821d0702245403b80c7175a1e2203ac001000605d41a683cd0d2601d401e84b30942032c00483f1081e021a03ac693079a05d411e809c807b000c028803d00e902760c982590312144410e84af04161abc119803b08f211c458a804f14ee04ba043c09d000d02160c98189034101d60008693079a0d3402885bf000e06dc45d809d016e34cc004847500e9017e121805e81032e44036c807196a1e2202fc1910ed6059402f402d96321f92005c0010486000c0ba82830322082c0da82030076212401a81e08007000c4b2800b1272000c1898085001602040368759014a00b45dd8086805b000c217843f005a02cc3498ea10cda140c45d40a580da053401680010ac619dc43780878002009c405408580160204001831300da000c0428087013710bc37f826d1025021e000800300b20534409802d0866031440f4085800600fc1af40818016000c1898081092a226c041408180062134217406d89020564001843f048e140c0038e6b010e31b200bc15908aa073c042400b800625940018313001601b43a9888900ce005a036c00b0006007621f827709ea13dc067401783e2000c55680170ed6222400e809b000610fc04483a300d211f425d85030656001c05283e6802f0564503400b80060c4c000801700da002c05f8027010102fe44487c710161224143401780da002c00088890006005c06480270f8e202c05f877e81930004444803f103e0d7c40980c5878e100c51c406d92461d4c00588890102019c30a8003087e0e8c25184b70012140c0368001087e00fc54b800704b212bc308852080db1a4c01f806c818713c43b540bf80fa10fc1d1847d094612dc5bd83e702f20cac0048198813700043d785a50fb102063b58017944a000a005c0030016005c199884b00ce1d4a014c47d0745005e0ac803f079a08a426b8693093e12c400483810ce2098400b88ba8017)) (q (ReplayFast.packedGroup 6 0x1240288762809300641688aff08fa061a021c001003200ac1a687c71a9e30fc028401b808610743b581750036000400c876b00560d340ba841d084e10f40f387fd0f5a021421180ad000d010e024804305c2123409b8d0f15a20c2c274869912fa0e0c1624043808600043b5805100ae0a5c02c4065800215dc0ba816504720a0c0c8832b03420d4c28783a111f2162202cc0190ed600ac3af4057803200043b5802b069a1da444d87c680a3000400c802b069a05d434583cd08920914056891507f6001c11b86010d561482024c01900061f043d5815f0032000c00083410fd215dc00180010322059414d8407070211843588173008f1a74161404380061ac4384876b008e1d5a00fc0c10031006e0da8911081d006602887530092015c00f80430032002c588801a80af015c00d801f003a016200dc003003e027c005819b023a11fc00d82508087066c0ac836308a2134c1ee8043122204a2031c6010d56147a030cc2b00010126024876b000219f42fc85710a9d0126001804903d5016e034817a8093000c024875300b6007c60d811c80b7016c03080f7003e2544649406180061d4c024801b003e254416340498006016c3a982890fd2007c0cd817500be094c23f8001000615dc021829d06560fd421680490fd9017e001806080b71d4c02bcef500150146559800a809301242b44047800218540b28175056e0a0c0c88239050206dc27c863d077e012c3094045807e17a4117402f800600043ea82850f81007e05a800b8eba000e00181f1005d000e00f800b0006248c37d80da8023000434285f7002200f4265868b089a0ee4208403d904203dc40f403b889a08c435d402d80021a142fb86eb0812132c26782c9005a2014008881e805b2f941dd83af009e15441c081830bad004614c80008007004400f80030059004600f800302361db2001c001002215c4001801f0016006401d834d0e3a01bc15280270ec500ee49180110c2a002c00f808d0001004600f800b007a0044001801906ee1d4a008c001001600ec001801f002206ec02288050b52000417986fb0b0e088454981c3099e05e4375829b0a8d011617986fb0c0900f6005801f007604341798003003200443ba87cf0002000c3e186fb069a0b2411e8587007a1f1c18187c506ae0e8432085f70c02181c028838113fe12fc52a403d854a0eb4063403b8006007c00580110df6226c00087c30eea1f3c3df8d110f0607043e3830f0442189c2a8401980020d3445a82a500f500463ac876b003e002c37d823d00221dcc00c82f301c5006600f800b0ed600443b98759025a00ea008c1750df6059415b842303220eec4908057099e1ba433281a08017007c0058011007a000400c85f9037619dc001834d05fe259440389e50d46008c368848b097e349200cc03512ca20f4000823d098225940ad8677008a1f944c986a3003101164b38000807b0044005801f000200f40228d9f05ca00040ad85790dc2226a022c03d0d2e000c3e1804505b60004011807e808b00040dd808300061f0c5d882e5004625dc022403d808e1dac00086970cee08f401e889a808f000434b86770f9e08f4151803d8032264a008c01f002225943b640358fa203dc3e7402d92ca041a008c001001615e40018011080222d4013c29300010046000800b0d2e007c0088c25004e020425f86150d6203c402f8621156a2ecc67b84630b9e237a013c001001606ec34b8011184a12fc00186150b52007c1a687c701061a4c031879902aa39c4256817d0306075c13f401180021a5c33b801f00060d344918011083a1a6c45a807b0f0e1a4c1e68e4f032e130411e80190a32131c05b85870702145c0518a348023248c3ac800b003e009c3b5800100061a5c33b834d098208f400c858705c62ebc6868095134e004457f83610ee21df436884bf1c9d0046171869700f23524221847d0262004200cc17509820b941788b150da60eec0814011800215e411286dc8017007c01e80350002056c4b2800b002200b400085f9000601f43d6842b0ae5004600087a700da1f42005c96501821dac00c800b0f760004001876b00161eb421588a90cee1a5c16c8ab507960b0a005c001047a05d42608165056e002c00882bb0322034426f83bb03be011c44a40198002000c1a6801900b500d63ab8001000600f420088b5006a007c4b285f900ca15cc4034065807a00d400f806500ce00040018401116a20ac5e1877a80cf00042fc8677147a0b9411a815502ce0c7a032c0010bf2000c20088b50ae61f0a01ac001003e000c01e8401116a1dac02d806700ea0b8c01a87ad15fe269c2d78485092607fa01ac23d02ea007c260800302ca0a0c15b8191165618f41dd803503661bf201ac001036a13e401a8ac10c25016e000876b00061f0c03987a6807b000400f8759007a019402d87b1163215ea02dc00112ca016c016c0bb0059016e02d808185c601fe0008697184a343467b8e7d11bd016e000896502b6016c3dd8bdb05ca302a02dc61500b6056c00182ff00fa1ebc053823b01622a4a03ec00100db295c5ed4065807a1d6400f8065012a000417f848b1b3e0b943d8815511a22c643ed406580da1d64032812680f71a6c311877c80cb01b400f8965007a1d6427d8001003e000c1a682e300021a5c1e684450bf2340c35c84bf08fa) (q (ReplayFast.packedGroup 6 0x2ac4205401380ee011400f832b0539003e3b58005001a003c314804300bd003601a8002800f00140178021114200c40034009800600d43b64003800a00e401d8957011201a400486150006112c25d801b03a2001a001c0050012185401d8003001a00cc3b6400d800a00e40138016801300140cd803904f219bc33180690112255c013876b02ea014c02d8199000200241958007041209a410581cd041a00dc11086370c7207d401f810f0f260dfc23e8a5b141200ac285841b083a004c01e801d199a1f6a002c00b000a00344fc401180220062001c01900060102022c7bd0031010e49d8018807f023c00c403b85f20062009ca41002500e60488018806f04fc00c40358e3a004a019cabb002500c63cf8018801300244a5402f8dee0062015c009097100a60048634804f395c00c40258912004a011c4330025008615c8018803f0f9c009401d80061fb2000c34d0001006e2d48000802b0ab400c400f80061fda006c013000219dc27780190eb2003444d40058012000c002803f00361daa002c009001e0014019876b004600b4014876d0032000400982d10ed600b4012400f873e0016001800f15ee1f043fb80150086005c00080130006006412d80ab000a1dac00f8659005a1fa44bf8271029e1dbc0318331003a142200fc0010032004c3b586770d2e269c57f8b8b1076053c1b080a7147a1b443a482e5097e017200ec3bb075e02a4027401b81ee17a400e400f8012000c3b58175003e1dac0078021002a006c0118027005600b600c865902ea08b420c40278002005401a87a70af2009a015c76d0032004c00082d1004b00e433b8024805300640008039006a009e00980010cee0b54012c83b008d008e0048a4a80370064001800100261dac00780150cee2bdc3e081dd0036001c0b988bb095e051c0118659169a045c1a687e904e200ec43d40238026000400c876b0cee2bfc34b89a70906123c053836103fe1d2451e86d10b6602bc17284bf025e03b45c6401b8032000c009801b0fd225fc0a7808e804300640b280d2801f0024001876b02ea003c00fc03f01ee0076019822f0f81003e0018001002619dc0078015003e007444e87bf0fca390c0d7824f0d3a2ad41ed8a9c803b000c3b5865902ea1eac3ea801d0f060ed40e9863a803f0024525802e803b000c000876b0cb21f043d587d50b6200b200dc17503a6015200bc00305990056004800300d5003e004876b02ea05940c882390506005c00a80070e4a0adc31f865900360074007809c803b0024000894b068a08141be815680370024000801906f60dfc1a286130062061200ac019000206440128015112a078200bc0030012047a009c7610013000400c80130036005c30a8099001211bc0cd80230b520a6c0b0401b905e006200bc0190002002400980990492114c00d81bb002e03dc5d484a717f237d402489750b52068200bc0010032007400d8013001211bc1a6801708d220f40c786590021005e00c8001000600240098453075630e400d85790cee03ac686896918d6005a00ec019003a004c61c82e909b6000400c8003002619dc0048453075603ac51e89a715fe34341b0401d8032000c0098c390599006e001801f0032004c04c83d900421eac44e8100802f0b0c0004013802601dc0058ac70eb1004e00080190012114c12480130376006c01f80f71752129c04b804904fa15a41ff83f918e625d400b86f30b52001c0db82370cc22fe40d0816b02d2170c308821f009601340b682a7078203541eb401b802606ec00589f900361db4004807080370064004876b0512004c0dd824908a622bc13e8be107fe31cc4ba8007046e005c00c85d90012114c25783df0a42051c315862d0a19005e00182bd0039004e00c80090492114c00984a700360ffa009c009002e185400987bb00e2008e00c80010012092422980268027006400080170ae219dc004824908a60d044b4875f0052129401583810fca00342158023130a1aac346801307f500ae00c8001001211f4005875905a20d043af834d10be1ae4152864f0e6215ea014c00100320d043af80090492114c457827d0ad20ffc1fc8c73000e15ec1958237078a06042158353080a068c1d084bf0ad9005e3ab801900121dac1248165002d009e024827d07f225d42d483df1cd5007600c800908a622bc2b480368037081c11b40178032002422984e5032213e411b4009801200740154009804e0114004801b0016014401486db002e1f0a014c13700521ca200bc0170031014636d87d0808b1dac3ac8045005500263ab8001003200241a08263003200041a0857101f100ae00d876c80131dac00480450eb10026000801900061dac015834d0036089c3e887bb100e05942118283032210f40d081b700120194410844913a1012600c845505ed009e00d83330ed9006e00d8019013203fa010c00100321dac37b81e30572230c66b401b8032006c03b80210125006e00d8027037627e40054027804e109c21e80490ebd009e00d8759000215c40138001003201241a687691135012600c84d709521ec2021c00302e5006e00c80030036024c24680770d62010c3e08d6f15e9010e24682e115ea1d6200dc01b083a1dac131839d03a6145200dc0010cee006c2bc800b00860b84568864f0a99010e000801b0af2009c3b5800b0086) (ReplayFast.packedGroup 2 0xa066c001800700020024217800b00c21bcc00a813705a6397475d87a88003000c002876b001e000431482d300510006007876b000e000c002819b001a1eec00982d3005219640168001031e00443f28015802a24a2009c00d001e1dac0ba8003000a066c01180250026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480239 : (runProg 6 (evenMask 217) (s2480239,get4 s2480239 0) p2480239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h3 h22 h28 h58 h60 h64 h93 h94 h122 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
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
  have u86 := (R (R u3 Z3901 3) u22 22)
  have u29 := (R (R u3 Z3907 3) u93 93)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480239 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u86 Z1123 86) u94 94),Z2170,Z2834⟩,⟨(R (R Z462 u2 2) u9 9),(R (R (R Z1363 u19 19) u28 28) u155 155),Z2332,(R u57 Z3012 57)⟩,⟨Z664,Z1609,Z2480,Z3306⟩,⟨(R u86 Z891 86),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2660,Z3953⟩⟩,⟨⟨⟨Z179,Z4145,Z179,Z179⟩,Z1182,(R u60 Z2226 60),(R (R Z2885 u64 64) u184 184)⟩,⟨Z486,Z1390,Z2362,(R u57 Z3117 57)⟩,⟨(R u71 Z740 71),(R Z1654 u94 94),(R u121 Z2532 121),Z3525⟩,⟨Z914,Z2011,Z2689,Z3976⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4167,(R u86 Z290 86),(R u86 Z290 86)⟩,Z1225,(R u60 Z2242 60),Z2909⟩,⟨Z546,(R Z1445 u124 124),Z2385,Z3198⟩,⟨Z787,Z1757,(R Z2591 u122 122),Z3752⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R Z2060 u103 103),(R u101 Z2745 101),Z4019⟩⟩,⟨⟨(R u71 Z370 71),Z1305,Z2276,(R u121 Z2937 121)⟩,⟨Z593,Z1516,Z2444,Z3253⟩,⟨Z807,Z1853,Z2644,(R u3 Z3921 3)⟩,⟨Z1019,(R (R Z2138 u58 58) u170 170),Z2790,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4113,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u86 Z1127 86) u94 94),(R (R (R Z2195 u11 11) u35 35) u171 171),Z2843⟩,⟨Z472,Z1368,Z2342,(R u121 Z3036 121)⟩,⟨Z683,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485,(R Z3313 u124 124)⟩,⟨(R u86 Z897 86),(R u37 Z1913 37),(R u60 Z2664 60),Z3958⟩⟩,⟨⟨⟨Z183,Z4149,Z183,Z183⟩,(R u86 Z1209 86),Z2230,Z2889⟩,⟨Z520,Z1421,Z2368,(R u121 Z3137 121)⟩,⟨(R u71 Z748 71),(R Z1658 u94 94),Z2548,Z3613⟩,⟨Z948,Z2048,(R Z2698 u124 124),Z3982⟩⟩,⟨⟨(R u71 Z320 71),Z1233,Z2253,(R u57 Z2920 57)⟩,⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),(R (R u29 Z1470 29) u157 157),Z2411,(R (R Z3209 u94 94) u122 122)⟩,⟨Z794,Z1799,(R (R Z2615 u35 35) u179 179),Z3820⟩,⟨Z1000,(R u57 Z2070 57),Z2755,Z4027⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),(R u121 Z2941 121)⟩,⟨Z597,(R u29 Z1557 29),(R (R Z2461 u64 64) u176 176),Z3260⟩,⟨(R u65 Z840 65),Z1861,Z2648,(R u3 Z3929 3)⟩,⟨Z1023,Z2147,(R u86 Z2794 86),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4135,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1163 71),Z2217,(R Z2857 u103 103)⟩,⟨Z478,Z1378,Z2348,(R u121 Z3040 121)⟩,⟨Z700,Z1639,(R u57 Z2490 57),Z3324⟩,⟨(R u86 Z903 86),(R u101 Z1935 101),Z2674,Z3963⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,Z1215,Z2234,Z2895⟩,⟨Z526,Z1426,Z2372,Z3158⟩,⟨Z758,Z1749,(R (R Z2563 u58 58) u178 178),Z3661⟩,⟨Z958,Z2052,(R u37 Z2706 37),Z3991⟩⟩,⟨⟨(R u71 Z361 71),(R u57 (R u29 Z1248 29) 57),Z2260,(R u57 Z2924 57)⟩,⟨Z576,(R u29 Z1501 29),Z2420,(R (R Z3232 u64 64) u191 191)⟩,⟨Z798,Z1818,Z2624,Z3868⟩,⟨Z1008,(R u121 Z2100 121),Z2770,Z4032⟩⟩,⟨⟨(R u65 Z430 65),Z1317,(R u101 Z2313 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z629,Z1585,Z2466,Z3292⟩,⟨(R u65 Z849 65),Z1867,(R u60 Z2652 60),Z3939⟩,⟨(R u86 Z1056 86),Z2156,(R u86 Z2798 86),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1171 71),Z2221,Z2875⟩,⟨Z482,Z1385,Z2356,(R u57 Z3110 57)⟩,⟨(R Z704 u94 94),Z1650,(R u121 Z2519 121),Z3472⟩,⟨(R u86 Z907 86),(R u101 Z1939 101),Z2680,Z3972⟩⟩,⟨⟨⟨Z284,Z4160,Z284,Z284⟩,(R u86 Z1221 86),Z2238,Z2904⟩,⟨Z538,Z1434,Z2376,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1753,Z2570,Z3668⟩,⟨(R Z969 u67 67),Z2056,(R u101 Z2734 101),Z3995⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1276 121),(R Z2270 u124 124),(R u57 Z2928 57)⟩,⟨Z584,(R u29 Z1507 29),(R Z2433 u103 103),(R (R Z3236 u64 64) u191 191)⟩,⟨Z802,(R (R Z1844 u4 4) u164 164),Z2639,(R u3 Z3903 3)⟩,⟨Z1012,Z2117,(R u86 Z2783 86),Z4041⟩⟩,⟨⟨Z452,(R (R Z1339 u94 94) u122 122),(R u101 Z2322 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z649 u69 69) u93 93),Z1597,Z2472,Z3299⟩,⟨Z864,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2656 60),Z3945⟩,⟨(R u86 Z1112 86),(R Z2166 u122 122),Z2811,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4109,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u86 Z1124 86) u94 94),(R (R Z2191 u35 35) u171 171),Z2837⟩,⟨Z467,(R (R (R Z1364 u11 11) u28 28) u155 155),Z2335,(R u57 Z3013 57)⟩,⟨Z668,Z1614,Z2482,Z3310⟩,⟨Z892,(R u37 Z1908 37),(R u60 Z2661 60),Z3954⟩⟩,⟨⟨⟨Z180,Z4146,Z180,Z180⟩,Z1200,Z2227,Z2886⟩,⟨Z487,Z1391,Z2365,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u71 Z742 71),(R Z1655 u94 94),(R Z2537 u97 97),Z3546⟩,⟨Z944,Z2025,Z2692,Z3978⟩⟩,⟨⟨Z291,Z1226,(R u60 Z2243 60),Z2910⟩,⟨(R (R (R (R Z567 u4 4) u11 11) u28 28) u140 140),(R u29 Z1448 29),Z2388,(R Z3205 u122 122)⟩,⟨Z788,Z1758,(R Z2592 u122 122),Z3756⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R Z2061 u103 103),Z2748,Z4022⟩⟩,⟨⟨Z386,(R (R Z1309 u28 28) u154 154),(R u37 Z2278 37),(R u121 Z2938 121)⟩,⟨Z594,Z1519,(R (R Z2456 u64 64) u176 176),Z3257⟩,⟨Z808,Z1854,Z2645,(R u3 Z3923 3)⟩,⟨Z1020,(R (R Z2140 u58 58) u170 170),Z2791,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u86 Z1128 86) u94 94),Z2201,Z2850⟩,⟨Z473,Z1370,Z2343,(R u121 Z3037 121)⟩,⟨Z687,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486,(R Z3315 u124 124)⟩,⟨Z899,(R u101 Z1932 101),(R u60 Z2665 60),Z3959⟩⟩,⟨⟨⟨Z184,Z4151,Z184,Z184⟩,(R u86 Z1210 86),(R u60 Z2231 60),Z2890⟩,⟨Z522,Z1422,Z2369,(R u121 Z3142 121)⟩,⟨(R u71 Z749 71),Z1712,Z2554,Z3632⟩,⟨Z950,Z2049,(R Z2699 u124 124),Z3984⟩⟩,⟨⟨(R u71 Z321 71),Z1235,Z2254,(R u57 Z2921 57)⟩,⟨(R (R (R Z572 u4 4) u28 28) u140 140),(R (R u29 Z1471 29) u157 157),Z2414,(R (R Z3210 u94 94) u122 122)⟩,⟨Z795,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2616 u19 19) u179 179),Z3823⟩,⟨Z1002,(R u57 Z2076 57),Z2758,Z4028⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1313 u58 58) u154 154),(R u101 Z2307 101),(R u121 Z2942 121)⟩,⟨Z598,Z1560,Z2463,Z3261⟩,⟨(R u65 Z843 65),Z1864,(R u60 Z2649 60),(R u3 Z3931 3)⟩,⟨(R (R (R (R Z1046 u5 5) u17 17) u22 22) u23 23),Z2148,(R u86 Z2795 86),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4136,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1165 71),Z2218,(R Z2858 u103 103)⟩,⟨Z479,Z1379,Z2349,(R u121 Z3041 121)⟩,⟨(R Z701 u94 94),Z1641,(R u57 Z2493 57),Z3415⟩,⟨Z904,(R u101 Z1936 101),Z2676,Z3965⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4156,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1217,(R u60 Z2235 60),Z2898⟩,⟨Z529,Z1428,Z2373,Z3178⟩,⟨Z770,Z1750,(R (R Z2565 u58 58) u178 178),Z3663⟩,⟨Z961,Z2053,(R u37 Z2710 37),Z3992⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1265 121),Z2262,(R u57 Z2925 57)⟩,⟨Z577,(R u29 Z1503 29),Z2427,(R (R Z3233 u64 64) u191 191)⟩,⟨Z799,(R (R Z1839 u35 35) u164 164),Z2627,(R u3 Z3895 3)⟩,⟨Z1009,(R u121 Z2102 121),(R Z2776 u22 22),Z4033⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z1336 u94 94) u122 122),(R u101 Z2316 101),Z2999⟩,⟨Z632,Z1586,Z2468,Z3293⟩,⟨(R u65 Z851 65),Z1868,Z2653,Z3940⟩,⟨Z1062,Z2158,(R u86 Z2799 86),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1172 71),Z2222,(R (R Z2880 u64 64) u184 184)⟩,⟨Z483,Z1386,Z2358,(R u57 Z3111 57)⟩,⟨(R u71 Z733 71),Z1651,(R u121 Z2523 121),Z3488⟩,⟨(R u86 Z908 86),(R u101 Z1940 101),Z2683,Z3973⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4161,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u86 Z1222 86),(R u60 Z2239 60),Z2906⟩,⟨(R Z540 u67 67),Z1437,Z2377,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z780 u8 8) u15 15),Z1754,Z2580,Z3670⟩,⟨Z970,Z2057,(R u101 Z2736 101),Z3997⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1277 121),(R Z2273 u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z588,(R u29 Z1510 29),(R Z2434 u103 103),Z3240⟩,⟨Z803,Z1846,Z2641,(R u3 Z3905 3)⟩,⟨Z1014,Z2124,Z2784,Z4042⟩⟩,⟨⟨Z453,(R (R Z1340 u94 94) u122 122),Z2325,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z651 u69 69) u93 93),Z1598,Z2475,Z3300⟩,⟨Z879,(R u101 Z1891 101),Z2657,Z3948⟩,⟨(R u86 Z1114 86),(R Z2167 u122 122),(R (R Z2829 u23 23) u39 39),Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u86 Z1125 86),(R (R Z2193 u11 11) u171 171),Z2839⟩,⟨Z469,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2339,(R u57 Z3014 57)⟩,⟨Z671,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,(R Z3311 u124 124)⟩,⟨Z894,(R u37 Z1910 37),(R u60 Z2662 60),Z3955⟩⟩,⟨⟨⟨Z181,Z4147,Z181,Z181⟩,(R (R (R Z1205 u8 8) u22 22) u23 23),Z2228,Z2887⟩,⟨Z488,Z1392,Z2366,(R u121 Z3132 121)⟩,⟨(R u71 Z745 71),(R Z1656 u94 94),Z2541,Z3548⟩,⟨Z945,Z2028,(R Z2694 u124 124),Z3979⟩⟩,⟨⟨(R u86 Z293 86),Z1227,Z2250,Z2911⟩,⟨(R (R (R Z569 u11 11) u28 28) u140 140),(R u29 Z1450 29),(R (R Z2404 u15 15) u39 39),(R (R Z3206 u94 94) u122 122)⟩,⟨Z790,(R Z1760 u97 97),(R Z2593 u122 122),Z3816⟩,⟨Z997,Z2064,Z2753,Z4025⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u121 Z2939 121)⟩,⟨Z595,Z1553,(R (R Z2458 u64 64) u176 176),Z3258⟩,⟨Z809,Z1855,Z2646,(R u3 Z3925 3)⟩,⟨Z1021,(R (R Z2141 u58 58) u170 170),(R u86 Z2792 86),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4133,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1158 71),Z2205,(R Z2855 u103 103)⟩,⟨Z476,Z1372,Z2345,(R u121 Z3038 121)⟩,⟨Z696,Z1637,Z2487,(R Z3316 u124 124)⟩,⟨(R u86 Z901 86),(R u101 Z1933 101),Z2666,Z3960⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R u86 Z1212 86),Z2232,Z2891⟩,⟨Z523,Z1423,Z2370,(R u121 Z3143 121)⟩,⟨(R u71 Z751 71),Z1726,Z2560,Z3633⟩,⟨Z952,Z2050,Z2700,Z3987⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1239 57),Z2256,(R u57 Z2922 57)⟩,⟨Z573,(R (R u29 Z1472 29) u157 157),Z2415,Z3211⟩,⟨Z796,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z2618 u19 19) u35 35) u179 179),Z3854⟩,⟨Z1003,(R u121 Z2093 121),Z2764,Z4029⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),(R u121 Z2943 121)⟩,⟨Z599,(R u29 Z1566 29),Z2464,Z3262⟩,⟨(R u65 Z845 65),Z1865,Z2650,(R u3 Z3935 3)⟩,⟨(R u86 Z1050 86),Z2150,Z2796,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1167 71),Z2219,Z2859⟩,⟨Z480,Z1381,Z2351,Z3105⟩,⟨(R Z702 u94 94),Z1642,(R u57 Z2499 57),Z3420⟩,⟨Z905,(R u101 Z1937 101),Z2677,Z3968⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4157,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u86 Z1219 86),Z2236,Z2902⟩,⟨Z531,Z1431,Z2374,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z771,Z1751,(R (R Z2567 u58 58) u178 178),Z3665⟩,⟨(R Z964 u67 67),Z2054,(R u101 Z2729 101),Z3993⟩⟩,⟨⟨(R u71 Z364 71),(R u121 Z1270 121),Z2264,(R u57 Z2926 57)⟩,⟨Z578,(R u29 Z1504 29),(R Z2430 u103 103),(R (R Z3234 u64 64) u191 191)⟩,⟨Z800,(R (R (R Z1842 u4 4) u35 35) u164 164),Z2630,(R u3 Z3897 3)⟩,⟨Z1010,(R u121 Z2106 121),Z2780,Z4035⟩⟩,⟨⟨Z436,(R (R Z1337 u94 94) u122 122),(R u101 Z2317 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z638,Z1588,Z2470,Z3294⟩,⟨(R u65 Z853 65),Z1869,Z2654,Z3942⟩,⟨(R (R Z1075 u69 69) u93 93),Z2161,Z2800,Z4075⟩⟩⟩,⟨⟨⟨⟨Z87,Z4142,Z87,Z87⟩,(R u71 Z1174 71),Z2223,(R (R Z2881 u64 64) u184 184)⟩,⟨Z484,Z1388,Z2359,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u71 Z736 71),Z1652,(R u121 Z2525 121),Z3495⟩,⟨(R u86 Z909 86),(R u101 Z1941 101),Z2685,Z3974⟩⟩,⟨⟨⟨Z288,Z4163,Z288,Z288⟩,(R u86 Z1223 86),(R u60 Z2240 60),Z2907⟩,⟨(R Z541 u67 67),(R Z1442 u124 124),Z2380,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z782 u8 8) u15 15),Z1755,(R Z2588 u122 122),Z3690⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R Z2058 u103 103),(R u101 Z2740 101),Z3998⟩⟩,⟨⟨(R u71 Z368 71),(R Z1282 u93 93),(R Z2274 u124 124),(R u121 Z2935 121)⟩,⟨Z589,Z1512,Z2435,Z3251⟩,⟨Z804,Z1848,Z2642,(R u3 Z3909 3)⟩,⟨Z1017,Z2126,(R u86 Z2786 86),Z4043⟩⟩,⟨⟨Z456,Z1341,Z2329,(R u57 Z3010 57)⟩,⟨Z652,(R Z1603 u93 93),Z2476,Z3304⟩,⟨(R (R (R Z885 u2 2) u17 17) u22 22),(R u101 Z1892 101),(R u60 Z2658 60),Z3951⟩,⟨(R u86 Z1115 86),(R Z2168 u122 122),(R (R Z2832 u23 23) u39 39),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4112,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R (R u86 Z1126 86) u94 94),(R (R (R Z2194 u11 11) u35 35) u171 171),Z2841⟩,⟨Z470,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2341,(R u57 Z3015 57)⟩,⟨Z679,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2484,(R Z3312 u124 124)⟩,⟨(R u86 Z895 86),(R u37 Z1911 37),Z2663,Z3956⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,(R (R (R Z1206 u8 8) u22 22) u23 23),(R u60 Z2229 60),Z2888⟩,⟨Z490,Z1393,Z2367,(R u121 Z3136 121)⟩,⟨(R u71 Z746 71),Z1657,Z2547,Z3551⟩,⟨Z947,(R (R Z2034 u8 8) u39 39),(R Z2697 u124 124),Z3981⟩⟩,⟨⟨(R Z295 u69 69),Z1228,Z2251,(R u57 Z2919 57)⟩,⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),(R (R u29 Z1469 29) u157 157),Z2409,(R (R Z3207 u94 94) u122 122)⟩,⟨Z791,(R Z1761 u97 97),Z2594,Z3818⟩,⟨Z999,(R u57 Z2067 57),Z2754,Z4026⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2299 u173 173),(R u121 Z2940 121)⟩,⟨Z596,(R u29 Z1554 29),(R (R Z2460 u64 64) u176 176),Z3259⟩,⟨Z810,Z1857,Z2647,(R u3 Z3927 3)⟩,⟨Z1022,(R (R Z2143 u58 58) u170 170),Z2793,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),Z2214,(R Z2856 u103 103)⟩,⟨Z477,Z1375,Z2346,(R u121 Z3039 121)⟩,⟨(R Z699 u94 94),Z1638,Z2488,Z3318⟩,⟨(R u86 Z902 86),(R u101 Z1934 101),(R u60 Z2667 60),Z3962⟩⟩,⟨⟨⟨Z186,Z4153,Z186,Z186⟩,Z1213,(R u60 Z2233 60),Z2894⟩,⟨Z525,Z1425,Z2371,(R Z3155 u93 93)⟩,⟨Z754,(R (R Z1734 u2 2) u33 33),(R (R Z2562 u58 58) u178 178),Z3635⟩,⟨Z954,Z2051,(R u37 Z2703 37),Z3990⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 (R u29 Z1242 29) 57),Z2258,(R u57 Z2923 57)⟩,⟨Z575,(R (R u29 Z1473 29) u157 157),Z2418,Z3231⟩,⟨Z797,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z2619 u19 19) u35 35) u179 179),Z3866⟩,⟨Z1004,(R u121 Z2096 121),Z2767,Z4030⟩⟩,⟨⟨(R u65 Z428 65),Z1316,(R u101 Z2311 101),(R u121 Z2944 121)⟩,⟨Z626,Z1584,Z2465,Z3263⟩,⟨(R u65 Z847 65),Z1866,Z2651,(R u3 Z3937 3)⟩,⟨(R u86 Z1053 86),Z2154,(R u86 Z2797 86),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1169 71),Z2220,Z2863⟩,⟨Z481,Z1384,Z2353,(R u57 Z3106 57)⟩,⟨(R Z703 u94 94),Z1649,(R u121 Z2516 121),Z3470⟩,⟨Z906,(R u101 Z1938 101),Z2679,Z3971⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4158,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u86 Z1220 86),(R u60 Z2237 60),Z2903⟩,⟨Z535,Z1432,Z2375,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z774,Z1752,Z2568,Z3666⟩,⟨(R Z966 u67 67),Z2055,(R u101 Z2732 101),Z3994⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1271 121),Z2267,(R u57 Z2927 57)⟩,⟨Z579,(R u29 Z1506 29),(R Z2432 u103 103),(R (R Z3235 u64 64) u191 191)⟩,⟨Z801,(R (R (R Z1843 u4 4) u35 35) u164 164),Z2632,(R u3 Z3899 3)⟩,⟨Z1011,(R u121 Z2109 121),Z2781,Z4038⟩⟩,⟨⟨Z440,(R Z1338 u122 122),(R u101 Z2320 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z646 u69 69) u93 93),Z1589,Z2471,Z3298⟩,⟨Z859,Z1870,(R u60 Z2655 60),Z3943⟩,⟨(R u86 Z1108 86),(R Z2164 u122 122),Z2806,Z4077⟩⟩⟩,⟨⟨⟨⟨Z178,Z4143,Z178,Z178⟩,(R u71 Z1175 71),Z2225,(R (R Z2884 u64 64) u184 184)⟩,⟨Z485,Z1389,Z2361,(R u57 Z3116 57)⟩,⟨(R u71 Z739 71),(R Z1653 u94 94),(R u121 Z2529 121),Z3524⟩,⟨Z910,Z1957,Z2686,Z3975⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4164,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u86 Z1224 86),Z2241,Z2908⟩,⟨(R Z545 u67 67),(R Z1444 u124 124),Z2382,Z3187⟩,⟨Z785,Z1756,(R Z2589 u122 122),Z3746⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R Z2059 u103 103),(R u101 Z2742 101),Z4017⟩⟩,⟨⟨(R u71 Z369 71),Z1288,(R Z2275 u124 124),(R u121 Z2936 121)⟩,⟨Z591,Z1513,Z2439,Z3252⟩,⟨Z805,Z1852,Z2643,(R u3 Z3915 3)⟩,⟨Z1018,Z2135,(R u86 Z2788 86),Z4044⟩⟩,⟨⟨Z459,(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),Z2330,(R u57 Z3011 57)⟩,⟨Z653,Z1606,Z2479,Z3305⟩,⟨(R (R (R Z889 u2 2) u17 17) u22 22),(R u101 Z1901 101),Z2659,Z3952⟩,⟨(R u86 Z1121 86),(R Z2169 u122 122),Z2833,Z4107⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480239 ok2480239)
