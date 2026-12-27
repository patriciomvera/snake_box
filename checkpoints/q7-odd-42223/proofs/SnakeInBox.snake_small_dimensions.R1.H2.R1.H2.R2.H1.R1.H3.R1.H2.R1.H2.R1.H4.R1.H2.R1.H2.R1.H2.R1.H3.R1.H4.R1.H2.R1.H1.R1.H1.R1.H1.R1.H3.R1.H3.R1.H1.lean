import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2481075 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (lf 15235080355) (lf 17114325167) (lf 141302345441441)) (node (node (lf 1140957193) (lf 139649252048936) (lf 1140957193) (lf 1140957193)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 128108608430249)) (node (lf 17044108140563) (lf 26941189365801) (lf 46734747664404) (lf 974931)) (node (lf 1302559) (lf 34638576115739) (lf 9224371956933029675162) (lf 141304358985951))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 1613893) (lf 15369789603)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055131685) (lf 7315497029) (lf 15906726115)) (node (lf 17593863946260) (lf 12953460909) (lf 52232641470487) (lf 2023635)) (node (lf 14966579351) (lf 9224227824150619963546) (lf 121510330736797) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (lf 125906229502117) (lf 125907571875973) (lf 9003074083391570215076)) (node (node (lf 29138736029715) (lf 1736788) (lf 29138736029715) (lf 29138736029715)) (lf 103915460059301) (lf 1513254010118275088) (lf 15906676909)) (node (lf 102815008792731) (lf 1466531) (lf 123709622509781) (lf 974935)) (node (lf 53330676293657) (lf 106115557187741) (lf 12913288357382577635358) (lf 3244303))) (node (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 15503581351) (lf 1646665) (lf 1908841)) (node (lf 86321931657363) (lf 3154468903) (lf 5839151123) (lf 140203773485231)) (node (lf 3394471143134332092428) (lf 1564823) (lf 6241869907) (lf 17114816747)) (node (lf 123708011454609) (lf 11732417495893935505438) (lf 53332690051105) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 35738356260897) (lf 9445746397716005126304)) (node (node (lf 3288473609) (lf 117659287601196) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 876635) (lf 15638012073)) (node (lf 1252047977422446610) (lf 26941055115281) (lf 119311307530437) (lf 1007667)) (node (lf 6375612447) (lf 4501284810151336230938) (lf 53332555767885) (lf 9445881521099734106334))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13221601413) (lf 13221601413)) (lf 88255274378863047984037892) (lf 46734143692805) (lf 1053968771944571042)) (node (node (lf 3422724115) (lf 116561118134336) (lf 3422724115) (lf 3422724115)) (lf 26941055082509) (lf 14832771277) (lf 16040943787)) (node (lf 10805780631) (lf 12953460881) (lf 531472590289027094) (lf 2056371)) (node (lf 35736342749213) (lf 35738222026805) (lf 1008927826794610844) (lf 3260675))) (node (node (node (lf 92918464454789) (lf 3244399) (lf 92918464454789) (lf 92918464454789)) (lf 8412526040113757855906) (lf 125908377182341) (lf 61029808136231)) (node (node (lf 46732801122323) (lf 1753174) (lf 46732801122323) (lf 46732801122323)) (lf 130303739076749) (lf 15101206733) (lf 1957999)) (node (lf 120409073885339) (lf 1482805) (lf 123709622509721) (lf 17114783975)) (node (lf 106113677910173) (lf 106115557138605) (lf 140202833862871) (lf 3178773))) (node (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663433) (lf 468418346611163204) (lf 7047274569)) (node (lf 117110136283283) (lf 7449468967) (lf 14295916691) (lf 17248936169)) (node (lf 121506572230805) (lf 1482905) (lf 6376087579) (lf 16846119099)) (node (lf 8265006124671490523280) (lf 106115691405471) (lf 53332622835744) (lf 3244331)))) (node (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (lf 55528357404707) (lf 35738289143856) (lf 6913040483)) (node (node (lf 5436219409) (lf 139649520484396) (lf 5436219409) (lf 5436219409)) (lf 129205167038635) (lf 1925339) (lf 7315742819)) (node (lf 14429642899) (lf 11215908654132681342992) (lf 119311307415701) (lf 549504032302579762)) (node (lf 6375596055) (lf 105015911276699) (lf 12839366271999406604316) (lf 9445881518900173848766))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 11953868503918762827780) (lf 486445941139456068)) (node (node (lf 5570224147) (lf 116561655005256) (lf 5570224147) (lf 5570224147)) (lf 59927477723173) (lf 13758931085) (lf 59930565189677)) (node (lf 14563877001) (lf 3557187603) (lf 122609976631447) (lf 9224480056518695862450)) (node (lf 18143888220177) (lf 33539064504349) (lf 53332690034719) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 1368103) (lf 1630279) (lf 131407277777063)) (node (node (lf 29138736029701) (lf 1867876) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488486540) (lf 14027399313) (lf 1648378493627318318)) (node (lf 981886983952621714) (lf 32988906012708) (lf 119311307448473) (lf 2023655)) (node (lf 88521223381137) (lf 1564735) (lf 122610245099679) (lf 3277079))) (node (node (node (lf 253969) (lf 98967321215016) (lf 253969) (lf 253969)) (lf 468396903785332744) (lf 119310502125765) (lf 7047258153)) (node (lf 117110136316053) (lf 11745452199) (lf 981902380739747986) (lf 1153052362330144976)) (node (lf 103914654638221) (lf 12953493657) (lf 14832853203) (lf 69827243663423)) (node (lf 6644080675) (lf 17114341567) (lf 123710025212065) (lf 3309873)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (lf 55528357437477) (lf 35738154827808) (lf 6913024035)) (node (node (lf 14026940557) (lf 1474612) (lf 14026940557) (lf 14026940557)) (lf 1053937981860438178) (lf 6241787981) (lf 7449960491)) (node (lf 18143619768341) (lf 12953460911) (lf 9002984002601856041108) (lf 2007251)) (node (lf 14966595743) (lf 138001260044443) (lf 121510733455517) (lf 141304358772929))) (node (node (node (lf 40134925950981) (lf 3342687) (lf 40134925950981) (lf 40134925950981)) (lf 125905692598437) (lf 125907840344261) (lf 9003074085041039229124)) (node (node (lf 14161240211) (lf 1638472) (lf 14161240211) (lf 14161240211)) (lf 3984766962290204688396) (lf 1712209) (lf 15906726117)) (node (lf 50031738724379) (lf 12550840499) (lf 9076798002144061571222) (lf 134705476960436)) (node (lf 53328528777233) (lf 33538661785629) (lf 69825364451415) (lf 3195149))) (node (node (node (lf 900812294652502148) (lf 116558433779736) (lf 900812294652502148) (lf 900812294652502148)) (lf 1324114368627269666) (lf 127008023060679) (lf 8781695141208057757862)) (node (lf 46731190509573) (lf 3288719403) (lf 5839167571) (lf 17114718439)) (node (lf 51131384569877) (lf 12148056213) (lf 977398781112287384) (lf 8523833435)) (node (lf 123705863938193) (lf 69823350956079) (lf 1144037465621479582) (lf 3277083))) (node (node (node (lf 1433745) (lf 117659019165736) (lf 1433745) (lf 1433745)) (lf 15637749927) (lf 119310502125705) (lf 128108608659657)) (node (lf 117110136283269) (lf 16040452263) (lf 46734814781461) (lf 1153052362061512880)) (node (lf 8117414157133615939732) (lf 34638710399027) (lf 16846151899) (lf 572024230805094462)) (node (lf 3615787041520735256611) (lf 12819325087) (lf 141302345474265) (lf 3326269))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (lf 15235113123) (lf 17114325151) (lf 9445746397716005191888)) (node (node (lf 2214731789) (lf 98967589650476) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318609451) (lf 8560262142083443769480) (lf 15638241481)) (node (lf 47830433718291) (lf 35737416622125) (lf 414377900465750036) (lf 974899)) (node (lf 2214846491) (lf 67624193450027) (lf 1810525) (lf 140204578824415))) (node (node (node (lf 11074084997) (lf 3227987) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 46734412161093) (lf 15772475619)) (node (node (lf 1204243) (lf 125356808634426) (lf 1204243) (lf 1204243)) (lf 33538393350187) (lf 7315628109) (lf 16846266603)) (node (lf 13745371906056) (lf 11879686289) (lf 52232641372183) (lf 2023603)) (node (lf 14966841503) (lf 9224218816401005428890) (lf 1008927827197329612) (lf 3195139))) (node (node (node (lf 9740061028098951421956) (lf 3342701) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692565637) (lf 125908377247941) (lf 9003074085041038983332)) (node (node (lf 46730922074131) (lf 139652204838996) (lf 46730922074131) (lf 46730922074131)) (lf 95119232770189) (lf 1513262256791060496) (lf 15906480301)) (node (lf 120407194837147) (lf 1466515) (lf 119311441764553) (lf 8523800679)) (node (lf 53330676293649) (lf 103916399665325) (lf 123710025195735) (lf 3260687))) (node (node (node (lf 95117487743109) (lf 102265050841116) (lf 95117487743109) (lf 95117487743109)) (lf 1035923583082487970) (lf 44535120453701) (lf 7047274597)) (node (lf 117108257235091) (lf 4228243499) (lf 12470404365078758055954) (lf 140203773452463)) (node (lf 88521223397525) (lf 1107989973884518550) (lf 8255152219) (lf 17114816731)) (node (lf 7084274890716363292816) (lf 11732696719070832476190) (lf 53332689952801) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 35738356162593) (lf 9445746397715736690848)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (lf 129204361732267) (lf 181426532859980) (lf 1049465172316979368)) (node (lf 10268893331) (lf 35737416605713) (lf 117112149942421) (lf 811091)) (node (lf 2080595991) (lf 4501284810151336165402) (lf 53332555767837) (lf 9445881521099734106302))) (node (node (node (lf 11074183301) (lf 3195229) (lf 11074183301) (lf 11074183301)) (lf 88255274414894044026257412) (lf 55530236715013) (lf 1876069)) (node (node (lf 5570207763) (lf 117660629778496) (lf 5570207763) (lf 5570207763)) (lf 59926672416805) (lf 15906513101) (lf 15772442795)) (node (lf 14563877013) (lf 1466419) (lf 531476438915268630) (lf 1859795)) (node (lf 35736342749209) (lf 35738222026797) (lf 1826911) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 8412490009117514285188) (lf 954875284611965060) (lf 4353927054535982596166)) (node (node (lf 15944596496389) (lf 125359358771296) (lf 15944596496389) (lf 15944596496389)) (lf 130304812884109) (lf 123709085556881) (lf 69826438324327)) (node (lf 120409073901723) (lf 33538661834789) (lf 119311441666201) (lf 17114783959)) (node (lf 123705863954589) (lf 106115557138589) (lf 123710025162911) (lf 3195157))) (node (node (node (lf 112710479093893) (lf 1277980) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 468414498119122952) (lf 7047274537)) (node (lf 86321931657349) (lf 7449600047) (lf 14698602707) (lf 16040927441)) (node (lf 121506572230797) (lf 1581225) (lf 6107586587) (lf 1144052309766652090)) (node (lf 1335331) (lf 140200686117051) (lf 53332488618016) (lf 3309867)))) (node (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (lf 55528894275619) (lf 35738289143840) (lf 7181475939)) (node (node (lf 2951695242168969035784) (lf 102266661453876) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 102816082649251) (lf 15705260236) (lf 7315742763)) (node (lf 14429708439) (lf 106114751783085) (lf 9003002018649834406084) (lf 2023669)) (node (lf 6375858207) (lf 105015911211163) (lf 12839352759550854397980) (lf 9408965512754617893054))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 11953940561512800755716) (lf 486445941139456036)) (node (node (lf 3025491222364862709779) (lf 123158724870216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 2213825486369090469900) (lf 15906611405) (lf 59930162339885)) (node (lf 7969714099905612644488) (lf 3959840803) (lf 122609976533143) (lf 16443547861)) (node (lf 35736342732825) (lf 35738221977645) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 56627600613411) (lf 56630687899719) (lf 131407143526567)) (node (node (lf 46730922074117) (lf 1884262) (lf 46730922074117) (lf 46730922074117)) (lf 8707709974640019669132) (lf 15101206673) (lf 1648386740300103726)) (node (lf 1286173) (lf 32988906012692) (lf 123709622395033) (lf 2023639)) (node (lf 106113677893785) (lf 35738356244527) (lf 140202699612319) (lf 3326231))) (node (node (node (lf 385055) (lf 102265856147496) (lf 385055) (lf 385055)) (lf 468400752277372936) (lf 128106595147973) (lf 57731139051561)) (node (lf 99516339626117) (lf 12819226795) (lf 1744981) (lf 1153052362330144944)) (node (lf 121506572181645) (lf 12953395353) (lf 16846135515) (lf 69827243532351)) (node (lf 2886000675) (lf 140200686117039) (lf 123710025179345) (lf 3195197)))) (node (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (lf 29139809902597) (lf 17248559295) (lf 7181459491)) (node (node (lf 11879587985) (lf 139650057355316) (lf 11879587985) (lf 11879587985)) (lf 1053944579064430763) (lf 7315529805) (lf 7181459499)) (node (lf 13745439023113) (lf 97318390276241) (lf 9003002017000365523092) (lf 2007219)) (node (lf 10671579287) (lf 7010609527555859234970) (lf 123709890928845) (lf 17248821441))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 112713432342661) (lf 9003074085041039229092)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3984766962290204639244) (lf 53331750395977) (lf 15906726061)) (node (lf 10404368998033204142098) (lf 12148170915) (lf 9076770979996205891734) (lf 2023543)) (node (lf 53330676293661) (lf 11658630518499585654812) (lf 52232909938719) (lf 3244301))) (node (node (node (lf 1155085) (lf 1245208) (lf 1155085) (lf 1155085)) (lf 15503532199) (lf 14362935495) (lf 9076843046387410583718)) (node (lf 46732801187861) (lf 3288719399) (lf 6107603027) (lf 16040911023)) (node (lf 2213753419977885646860) (lf 16443154597) (lf 1008925627905540248) (lf 8523833403)) (node (lf 123708011454621) (lf 69823350956063) (lf 1144036915530088606) (lf 3178785))) (node (node (node (lf 1433759) (lf 125355600674856) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 128106595147913) (lf 128108608659625)) (node (lf 7822122132367603810436) (lf 16040583343) (lf 51132995510293) (lf 1153051262549885104)) (node (lf 8117414157133615939724) (lf 34638710399019) (lf 14967070875) (lf 572024230804963390)) (node (lf 11208532131) (lf 17114325179) (lf 123709890896033) (lf 3244351))))) (node (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (lf 8338730055520019054755) (lf 1581121) (lf 8302034753247350751392)) (node (node (lf 5435957261) (lf 102266124582956) (lf 5435957261) (lf 5435957261)) (lf 10994736881380318601250) (lf 8560262142083443753096) (lf 15638241449)) (node (lf 47830836387863) (lf 35737416622121) (lf 50583239688212) (lf 1007715)) (node (lf 2214846487) (lf 2287666513556575436826) (lf 53332555817045) (lf 140204578693311))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 55530505183301) (lf 15504007331)) (node (node (lf 1543675923) (lf 1523770) (lf 1543675923) (lf 1543675923)) (lf 33538124898341) (lf 7315496973) (lf 15906726059)) (node (lf 17593863946248) (lf 12953460905) (lf 531476438915366982) (lf 2056419)) (node (lf 8191210140627843104918) (lf 9224227823600260169882) (lf 1008927827197329564) (lf 3227907))) (node (node (node (lf 9740205152083120300036) (lf 3162479) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125906229436549) (lf 117111747289221) (lf 1892455)) (node (node (lf 29139004465171) (lf 123159664394326) (lf 29139004465171) (lf 29139004465171)) (lf 130303739125925) (lf 14027432137) (lf 130307497500845)) (node (lf 102814874558611) (lf 12550824099) (lf 119311441764505) (lf 8523800663)) (node (lf 87046200935750735069642768) (lf 103916399665309) (lf 140202833862875) (lf 3293455))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 40136939708425) (lf 57731273498697)) (node (lf 99516339626131) (lf 7449468971) (lf 14430150867) (lf 1144045712696983726)) (node (lf 88521223397517) (lf 1581237) (lf 6376087635) (lf 17114816699)) (node (lf 8265006124671624773784) (lf 12953575611) (lf 53332622934096) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 55528088969251) (lf 35738221944865) (lf 9445746396616225063072)) (node (node (lf 3288604689) (lf 125355869110316) (lf 3288604689) (lf 3288604689)) (lf 102815948431523) (lf 1794253) (lf 1925227)) (node (lf 14429659287) (lf 35737416572945) (lf 134705007239381) (lf 811059)) (node (lf 4228112411) (lf 4501275802401721630746) (lf 53332555702301) (lf 9445881521099733975230))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 1812127763) (lf 125357211287616) (lf 1812127763) (lf 1812127763)) (lf 59927477755949) (lf 14832738501) (lf 9224444023324234498218)) (node (lf 10805780617) (lf 3959857203) (lf 122610110881991) (lf 1859763)) (node (lf 53328528793625) (lf 35738222026781) (lf 53332690034775) (lf 3326211))) (node (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (lf 8412526037914533249156) (lf 1026932878649892996) (lf 4353927054535982596134)) (node (node (lf 29139004497941) (lf 126458870415456) (lf 29139004497941) (lf 29139004497941)) (lf 6936768500368374268044) (lf 14027432081) (lf 69826438324271)) (node (lf 120409073868947) (lf 33538661834773) (lf 123709622493385) (lf 2089207)) (node (lf 123705863954585) (lf 106115557073053) (lf 140202833862815) (lf 3211543))) (node (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 216195324652584968) (lf 468418346611163144) (lf 57731273269289)) (node (lf 117108525703317) (lf 11879702695) (lf 14430134419) (lf 17248936145)) (node (lf 121508719730843) (lf 1581209) (lf 4501428942933745877018) (lf 2089087)) (node (lf 2617548835) (lf 12953575599) (lf 123710025212113) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 292768064666468384) (lf 6778806307)) (node (node (lf 10805715085) (lf 116560312827956) (lf 10805715085) (lf 10805715085)) (lf 129205167022243) (lf 1679437) (lf 7449960547)) (node (lf 963857191877664914) (lf 11879702701) (lf 8117540287063797563540) (lf 2056437)) (node (lf 10805829787) (lf 138001528610971) (lf 123709890978005) (lf 17249067233))) (node (node (node (lf 22541666164741) (lf 3277151) (lf 22541666164741) (lf 22541666164741)) (lf 99517413531813) (lf 11953940565911115702276) (lf 468429893160960036)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 3984766962290204688420) (lf 14832738445) (lf 1639370194860933196)) (node (lf 1269787) (lf 3959840787) (lf 9076798002144061571270) (lf 16443547829)) (node (lf 53328528777241) (lf 35738221977629) (lf 53332690001951) (lf 3227913))) (node (node (node (lf 756688309946753156) (lf 3219847) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628003282983) (lf 179226167279687) (lf 9076870068535266394310)) (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 1008921229187940496) (lf 16040943847)) (node (lf 33537319477269) (lf 29140413874196) (lf 1008925627905638600) (lf 2056315)) (node (lf 123705863938201) (lf 35738356244511) (lf 140202699579551) (lf 3195163))) (node (node (node (lf 148437157003280) (lf 109962437656616) (lf 148437157003280) (lf 148437157003280)) (lf 468400752277356552) (lf 110514274869385) (lf 7047028777)) (node (lf 117108525670533) (lf 16040452267) (lf 51132995625029) (lf 1071986469257216176)) (node (lf 6936696433977169445004) (lf 105565197238424) (lf 14832853147) (lf 69826438225983)) (node (lf 3422871587) (lf 140200686117023) (lf 123710025179297) (lf 3244349)))) (node (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 12953460897) (lf 15504023779)) (node (node (lf 14027071633) (lf 105565599039546) (lf 14027071633) (lf 14027071633)) (lf 1053944579064422562) (lf 5436448781) (lf 4501501009324950700074)) (node (lf 18143619768329) (lf 11879686313) (lf 9003002018649834291348) (lf 2056439)) (node (lf 12819095707) (lf 9224227824150620029098) (lf 123709890928797) (lf 141304291655872))) (node (node (node (lf 40133852274697) (lf 3195245) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130181) (lf 125908377215173) (lf 8707908163813707907236)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 97318390292645) (lf 53331750395921) (lf 130307900350637)) (node (lf 10404369013426501148690) (lf 12148170899) (lf 9076798002144061472918) (lf 1040503)) (node (lf 35736342700049) (lf 11658617006051033448476) (lf 69825364418591) (lf 3162383))) (node (node (node (lf 9887797112474236461060) (lf 92369446043676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745419427) (lf 15436677319) (lf 9076870068535266164902)) (node (lf 46732801122309) (lf 4228259887) (lf 5704933395) (lf 17114718383)) (node (lf 3394471143134332141588) (lf 16443154581) (lf 1794139) (lf 8255266875)) (node (lf 123705863905425) (lf 69823216705583) (lf 1843297) (lf 3178789))) (node (node (node (lf 11678236816) (lf 126455112319016) (lf 11678236816) (lf 11678236816)) (lf 32438613270563) (lf 8560262142083443769540) (lf 15638257865)) (node (lf 7822230218758660702340) (lf 8781505959783715651750) (lf 50583239802948) (lf 1007735)) (node (lf 8117414155484147122316) (lf 67624193466427) (lf 14698569883) (lf 572024230268092478)) (node (lf 11476967587) (lf 140200551866543) (lf 141302345474209) (lf 3277119))))) (node (node (node (node (node (lf 141839281831940) (lf 3211591) (lf 141839281831940) (lf 141839281831940)) (lf 1351717) (lf 35738356260913) (lf 9445746397716005191840)) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (lf 96218878664867) (lf 876621) (lf 128108474212521)) (node (lf 1252017190694215698) (lf 35737416605737) (lf 121510599237843) (lf 1007699)) (node (lf 4228128799) (lf 4501284810151336230954) (lf 51133398294557) (lf 140203773386943))) (node (node (node (lf 10000375941) (lf 3293523) (lf 10000375941) (lf 10000375941)) (lf 55528894275589) (lf 55531042054213) (lf 15772442787)) (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (lf 33538393350181) (lf 14027432133) (lf 16846282987)) (node (lf 17593863929864) (lf 11879653521) (lf 531476438915366934) (lf 2056403)) (node (lf 1318945) (lf 1548349) (lf 995415378645057692) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (lf 6641602578041397330052) (lf 125907840311429) (lf 61029808365639)) (node (node (lf 46731190509587) (lf 126458199326806) (lf 46731190509587) (lf 46731190509587)) (lf 130303739125901) (lf 114912724066449) (lf 1067481769849749676)) (node (lf 120407060603027) (lf 12550824083) (lf 123709622509769) (lf 7986798679)) (node (lf 88521357631641) (lf 103916399599773) (lf 123710025195679) (lf 3326223))) (node (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 22542605918217) (lf 44535120437257) (lf 57731273498665)) (node (lf 117108525670547) (lf 4228243495) (lf 14698586323) (lf 17248936173)) (node (lf 121506840682651) (lf 1482921) (lf 8255168603) (lf 16846250171)) (node (lf 8265006124671624741008) (lf 106115691405487) (lf 53332622934048) (lf 3195179)))) (node (node (node (node (lf 10872832132) (lf 3162443) (lf 10872832132) (lf 10872832132)) (lf 29140078338083) (lf 292768064666468384) (lf 1859683)) (node (node (lf 5436088337) (lf 1409068) (lf 5436088337) (lf 5436088337)) (lf 129204227498147) (lf 1925325) (lf 7449976939)) (node (lf 10671546515) (lf 11215841098488869093392) (lf 121510599237781) (lf 679987)) (node (lf 4228112407) (lf 4501284809600976371738) (lf 51132995575837) (lf 9445881521099197104318))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 99517413499043) (lf 55531042021381) (lf 57731139018789)) (node (node (lf 3422740499) (lf 1572928) (lf 3422740499) (lf 3422740499)) (lf 33538124849165) (lf 15906480325) (lf 1941613)) (node (lf 14563942553) (lf 3557187619) (lf 122610110881943) (lf 1728691)) (node (lf 53330676293663) (lf 33539064504365) (lf 69825498701915) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (lf 8412526040113757855876) (lf 1026937276964839556) (lf 4353900032388126785574)) (node (node (lf 46731190542357) (lf 1835104) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 15101206729) (lf 69826438291503)) (node (lf 981871590655615122) (lf 33538661720085) (lf 123709622493337) (lf 16577781975)) (node (lf 123708011454623) (lf 103915996946589) (lf 140202699612375) (lf 3227927))) (node (node (node (lf 918828891648401540) (lf 94569274638376) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277372964) (lf 468418346611146760) (lf 7047258185)) (node (lf 117108257235077) (lf 12819243183) (lf 14698569875) (lf 17248936113)) (node (lf 88521223348365) (lf 1384601) (lf 14967087323) (lf 69827243663455)) (node (lf 2885984291) (lf 12953575583) (lf 141302345490653) (lf 3244337)))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (lf 24741763391493) (lf 35738289045536) (lf 7181492323)) (node (node (lf 11879456909) (lf 117659824472116) (lf 11879456909) (lf 11879456909)) (lf 837765199746654370) (lf 5436448837) (lf 8255299691)) (node (lf 1253401) (lf 11879702697) (lf 9003002018649834406036) (lf 2007267)) (node (lf 12819112095) (lf 102816351084699) (lf 123709890977949) (lf 17249067201))) (node (node (node (lf 40133852209157) (lf 3318163) (lf 40133852209157) (lf 40133852209157)) (lf 95119098552453) (lf 117111747322053) (lf 486445941139210276)) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (lf 3984712917445207425036) (lf 8707854109071898083468) (lf 1639370194860736556)) (node (lf 32437539397651) (lf 1482931) (lf 8191327264458147414166) (lf 16443416757)) (node (lf 35736342732817) (lf 35738221912093) (lf 69825498701855) (lf 3178765))) (node (node (node (lf 900812294115631236) (lf 98966247473176) (lf 900812294115631236) (lf 900812294115631236)) (lf 1324083581899038754) (lf 179227241021511) (lf 9076870068535266394278)) (node (node (lf 29139004465157) (lf 2080894) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 1728595) (lf 17114718443)) (node (lf 51131384602653) (lf 32988905898004) (lf 1008925627905638552) (lf 8523833451)) (node (lf 106113677893777) (lf 69823350956091) (lf 1008928926708973726) (lf 3244315))) (node (node (node (lf 1302673) (lf 116559507521576) (lf 1302673) (lf 1302673)) (lf 11879653543) (lf 114912455614601) (lf 15638257893)) (node (lf 117110136348821) (lf 12819226791) (lf 51132995624981) (lf 1153052362329948336)) (node (lf 8117288054694580748428) (lf 1531963) (lf 14967070931) (lf 572024230805094494)) (node (lf 3422904355) (lf 12819325103) (lf 123709890961617) (lf 3277117)))) (node (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 9445602264933595480224) (lf 15772459235)) (node (node (lf 14027202705) (lf 109963645616186) (lf 14027202705) (lf 14027202705)) (lf 1417261) (lf 6241755205) (lf 16040960235)) (node (lf 18143619751945) (lf 106114751766673) (lf 1761367) (lf 2023651)) (node (lf 14966579355) (lf 9224227824150620029082) (lf 123709890863261) (lf 3162371))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499013) (lf 117111478853765) (lf 9003056068993060733092)) (node (node (lf 15944596496403) (lf 126458065109076) (lf 15944596496403) (lf 15944596496403)) (lf 97318390292621) (lf 53331750363153) (lf 15906676941)) (node (lf 87421711769747) (lf 1532083) (lf 9076798001593970114710) (lf 974951)) (node (lf 53328528744465) (lf 106115557187757) (lf 12913153249393756520478) (lf 3211535))) (node (node (node (lf 9887797121270329483268) (lf 94568469331996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15503515811) (lf 15436792007) (lf 9076870067985174806694)) (node (lf 83418980732527781374738436) (lf 7449485359) (lf 6107619411) (lf 140203773485287)) (node (lf 3394471143134332141580) (lf 9002857884217955877012) (lf 6376104027) (lf 8255135803)) (node (lf 123708011454617) (lf 69823216705567) (lf 53332690051153) (lf 3227941))) (node (node (node (lf 1187857) (lf 1376296) (lf 1187857) (lf 1187857)) (lf 58827831861283) (lf 7969930299079227113608) (lf 15638257833)) (node (lf 1237015) (lf 1450033) (lf 50583239802900) (lf 974947)) (node (lf 8117414157133615890572) (lf 67624059232299) (lf 16846119067) (lf 572022031244836926)) (node (lf 11476983971) (lf 140200551866527) (lf 123709622460577) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f246cc43d0a25 0xb4246dc1d90396 0x1fb246ec3c70726 0x1d418787bd10a6) (w 0x1c3d787ac861f 0x134c19386f88f5b 0x1e94428881291bf 0xd42470c0070916)) (q (w 0x1e9c3d248e3865a 0x1efa3d3c0070f4b 0x1c03a87a310aa 0x239e10c863291cb) (w 0x13bc39848e98c22 0x23b60dd841291d7 0x104a477c4d30c11 0x7f414e48f18382))) (q (q (w 0xd4a479c2d505a2 0x8741a848f5865a 0x1b04120863a91ef 0x23ee210850091f3) (w 0x23f60e781e100f9 0xd4247fc22306a1 0x1ebc3e34901842a 0x1f1e40687af80ea)) (q (w 0x1ec2481c06505a9 0x1d402287bd10a6 0x22de33588b6920b 0x241e07184e90a2d) (w 0x124a484c4e50a69 0x26437d490b8b2e 0x266360832305aa 0x1dda486c4e50a71)))) (q (q (q (w 0x6cc20c490f8b56 0x244e2d985e69223 0x245619e833b001d 0x245e2c581bb0bcd) (w 0x145a48cc4e50a75 0x142431f491b8b3a 0x108428c45098e56 0x1efc42a8810923b)) (q (w 0x53a48fc0750916 0xc9437c4921833e 0x249639b88c09247 0x2ea493c3250de5) (w 0x38c007492989d2 0x184433186349257 0x1f9e42a87e6925b 0x24a2497c58b0a09))) (q (q (w 0x21543ea493181d2 0x24ce3a585388fab 0x146249ac4d90a01 0x1ccc39586211256) (w 0x24e62738516926f 0x24ee177819700f9 0x1e2a1f4c3e900f9 0x18fa49ec3f10e9a)) (q (w 0xe7a49fc733087a 0x1d3c29d49418e3a 0x212c405494388b2 0xd7a4a2c7d11017) (w 0x187431c4947845e 0x252e179807c9293 0xb3a4a6c3b3111d 0xea4442494f851a))))) (q (q (q (q (w 0x1cac28b49518766 0xaec349828492a7 0x183c31a49558566 0xe8c0cb894a92af) (w 0x16cc3bd4197873e 0xfa61f383e89297 0xe8a4acc76511ad 0x1c9c29c495b851a)) (q (w 0x17243a5878c92bb 0xff41ff807c92bf 0x1a6e34d838e92c3 0xe7a4b1c3f70739) (w 0x204424549658786 0x25a6310863a92cf 0x18e24b5c1451251 0xa244b1496d887a))) (q (q (w 0x5041fc839e92c7 0x258c4b8c07d12df 0x1b7418b86f892e7 0x1c54032897292eb) (w 0x1c243bd49778e36 0x1bf43be49798e06 0x1c3c280477d8efe 0x149a4bdc3530eff)) (q (w 0x15ec2ec497d89b2 0x1a54318497f833e 0x21c20b49818d1e 0x1dc0f449838112) (w 0x15ec3c941e583ca 0x1a0422d41e9873e 0x21543d1498588be 0x26263088632930f)))) (q (q (q (w 0x262e19683a906a1 0x1e863d0880f0915 0x1f2407c4d100f9 0x144a4c6c3290632) (w 0x1c943c5498f886e 0x264e07785189323 0x1ae44cac61f0c71 0xc5e18b807c932f)) (q (w 0x19524ccc20706a1 0x18fa4cdc6d50c46 0x2676399823d0892 0x187421e86790c7d) (w 0x26862218512933f 0x37c3cf88530f91 0x212c3fe47c9800e 0x1d41f187fd8f86))) (q (q (w 0x2d42ba814e9347 0x924005824e934b 0xcfc1f2839e8493 0x269e06a8356849f) (w 0x196a4d4c19b029d 0x18743a784590cf2 0xebc19689009357 0x26be3828632935b)) (q (w 0x5424d8c0410245 0x7fc14e49b38336 0x150c289429d85e2 0x26d63938715086e) (w 0x20524dbc06d05a9 0x20bc3d5c48b0f56 0x26e61d58410902b 0x19024ddc21704e9)))))) (q (q (q (q (q (w 0x9c25b49bd8886 0x16ac304443b8876 0x270622e853e937f 0x5fa4e1c0d50a01) (w 0x1cfc46a49c580da 0x271e020812691ab 0x109c28249c9836a 0x18d438585009397)) (q (w 0x26ce05b89b2939b 0x9ba4e7c1c10241 0x43429d49d184a2 0x2756393871d13a7) (w 0x13f24ebc6110c61 0x6cc20949d989b2 0x204e409848a93b7 0x9d24edc3ad13b5))) (q (q (w 0x33c4e449dd8082 0x278633b863a93bf 0x13fa4f1c24106bd 0x6ec20c49e589b2) (w 0x206c42987bc93cf 0xb4a4f4c4c100ea 0x67c0a849eb80da 0x1834253851293db)) (q (w 0x10624f7c7270e2a 0x184432549f1860e 0x1efe3df807493e7 0xc4e18f831300f9) (w 0x193a4fac4530c9d 0x1c3c27f49f784a6 0x13fa4fdc35513f3 0x186447049fd8e0e)))) (q (q (q (w 0x109c28049ff8c2e 0x3fc0904a0189b2 0x145438c851c9407 0x147606a81268a2b) (w 0xd8a502c0cd024d 0x1d9c1274a0787a2 0x282e05e81269413 0x11e629c84790a7d)) (q (w 0xd8a506c7130e32 0x12fc2364a0f85e2 0x13942a185169423 0xcb41d483529427) (w 0x285e1288362942b 0x286619c83c306bd 0xd4a40cc8190915 0x286e06d89f993f2))) (q (q (w 0x14ec29e84eb0bb1 0x15c425a85a2943b 0x195250fc17902ea 0x1ed2510c7490db2) (w 0x214440247b590a2 0x288e3858524900b 0x2896429879f000d 0x25dc513c1d102fd)) (q (w 0x28a638a871b12e6 0x1492513c065144d 0xa62515c4df0b5a 0x1d4c3984a2d8d52) (w 0x187430f86e4945f 0x3fc2d585388dcb 0x28ce30e8a209463 0x169251ac70306a5))))) (q (q (q (q (w 0x18e22d2c5a9091a 0x12442d145a98d06 0x28e626c8528946f 0x18f632187170c79) (w 0x190e3c8871d0f1d 0x1e3e200840300f9 0x21d23c8c0db13c9 0x19a443e4875916e)) (q (w 0x21ea43ac8750cea 0x1f243dc223042a 0x243a1f6c3ef07da 0x12a423e487d8d92) (w 0x3fc29348b7895a 0x235639e88d4921f 0x28ee2b8856f0a69 0x124a51ec6c90ef1))) (q (q (w 0x1bec51fc4b30d3e 0x13e431a4a418df2 0x116429a4a438e16 0x151c4ae878c948b) (w 0x120a4aec74b0b92 0x1aec37b4a478066 0x54c2d34a498dae 0x19f436c86f88b4f)) (q (w 0x293636186f69497 0x168a527c06502e9 0x8744464a518966 0xe84394839a94a7) (w 0x1b644c88a208737 0x1f0e42587c28743 0x4ca3fec7fd00e9 0x1c8429e49918066)))) (q (q (q (w 0x8e431e45378a6e 0x214c3ed453d8d82 0x3fc4d847db8f7a 0x1f6e3ed807494ab) (w 0x247a52bca4309f9 0xe7252cc5bd0b72 0x1b0431e4a5b8e46 0x297e06a89fa94bb)) (q (w 0x29863b382910739 0xf1c5304a63867e 0x1ab2533c33f14cb 0x14da534c72b0e4e) (w 0x12d41684a6b821a 0x15bc3c644b58966 0x133c3024a6d8ae6 0x204442a884694df))) (q (q (w 0x1dea408c48b0da2 0x1e943eb4a718b56 0xe723d2c13b000e 0xa341ce47d78ece) (w 0x29d606488e494e7 0x29de191831500f9 0x1f7253cc70d06a9 0x1c114879f10a6)) (q (w 0x29ee38686328f3f 0x81253ec7250cad 0x3541a94a7f8c42 0x26e04d893a9503) (w 0xb3a49dc4270c6d 0x1e8c0034a83851e 0x2a1606a8a348f47 0x1e9a1f0c7fd07c1))))))) (q (q (q (q (q (q (w 0x1ff6198832f0436 0x2a1e3a687650f25 0x261e00389870f99 0x19523e1c7c300e9) (w 0x1932544c74f08b2 0x5a44d24a8b8c22 0x28b617a8a2c934b 0x2a1a4cfc733133d)) (q (w 0x1cd447c4a8787f6 0x258e19f896291f3 0x27ba4c4c6631311 0x199c47449ef8b36) (w 0x7a63b481e891d3 0x25ca4bbc3c712ed 0xf1c5144973867e 0x1e3d480069453))) (q (q (w 0x1d23d4c7c100e9 0x1f1403a47bd8f7a 0x122e40b848a80eb 0x138a3e0c82509c5) (w 0x209c27147c59046 0x205e429884489c7 0x1ee23dec8530f79 0x21543e547b990aa)) (q (w 0x1fce42a87f28f97 0x20aa401c8551005 0x215441e482390aa 0x1e8e42a87a2904b) (w 0x2022413c85512cd 0x21443e7480990a2 0x1f7e42887de8f9f 0x1f123f1c8510fc5)))) (q (q (q (w 0x212c00347c590a2 0x1d641b8074800f 0x138a245c8370915 0x1ffc3e944e3906e) (w 0x1fe63ff87f88fa7 0x124a3ffc3c712e5 0xd14007482b8d76 0x20f60a6800e906f)) (q (w 0x196632c871f0cb9 0x211638d872f0a35 0x1902425c3450745 0x185438848518e66) (w 0x1eac3e087ad10a7 0x21562d785b31032 0x1c424a0c7231281 0x1d941ce49678c26))) (q (q (w 0xe6a4b9c33f07f6 0x146a546c14107f2 0x1e9a547c4b3095e 0x2362548c32f0662) (w 0xd1c41b48d98e66 0x1ccc30f8730906f 0x14e43a7845c9527 0x170c2c04a958a6e)) (q (w 0x16020a6c769029a 0x1c541cf4a978ed2 0xd1c53084929533 0xa343eb849294c3) (w 0x254e38b89529537 0x2a7636f86230d59 0x183254fc3c71205 0x145a550c4d30f2a))))) (q (q (q (q (w 0x9d2551c7150e4e 0x19841374aa58432 0x2aa63578632954f 0x1702555c4290a09) (w 0x2ab62f585e90b0a 0x5424dcc3071371 0x2abe0bf817b01ca 0x2ac603a884d0da1)) (q (w 0x1de41c782e50d32 0x15a409d42e58eb6 0x2ace26e84fe8ad3 0xec55ac1bf024d) (w 0x16bc2db891e956f 0xa0409d838e9573 0x1d43e187eb0fb2 0x2af6067886a9577))) (q (q (w 0x2afe33984271399 0x193a560c25104e1 0x202422b4ac38c22 0x1d144a54ac58f52) (w 0x12fc25d8ab89297 0x82c10d8a74958f 0x162440c4ac98386 0x109c31a4acb8b0a)) (q (w 0x32406e88e0959b 0x2b462108634959f 0x13fa569c75b1295 0x11ba56ac0cf0b16) (w 0xf5c4a54ad7884e 0x1e8440d4ad98eb6 0x18ca56ec4c115b7 0x1ea256fc6110cce)))) (q (q (q (w 0x422570c3d907b6 0x8541ab4ae38b6e 0x1144364865495cb 0x294e10a8a5295cf) (w 0x2ba612880ff06c5 0x276a575c5ab0a4d 0x19e431c4aed87ae 0x10e42d44aef8872)) (q (w 0x2bc61ef877a8b53 0x1c6c20dc41b06c5 0x161427f4af38e26 0x12e42f44af589b6) (w 0x2be63f1825895ef 0x3a57dc00b01f9 0x13042f44afd8c42 0x2c061eb877a95ff))) (q (q (w 0x13fc28085890865 0x1efc40187a309ba 0x1c4431685009607 0x83410f87a309ba) (w 0x18545218710960b 0x16dc5784b07841a 0xccc5834b098eb6 0x162430b8826960f)) (q (w 0x9cc38884ff04b2 0x19d4020831109ba 0x2c0c3f687e50f46 0x2bd43de80750f7e) (w 0x61c0c4877a8fdb 0x140424f84329607 0x20043d184dd09fe 0x2bc2585c7bd0f7e)))))) (q (q (q (q (q (w 0x422578c75b0322 0x136426e8987930e 0x2c3e2d98108961b 0xb92588c0d51429) (w 0x2b458587110c22 0x424002833509ba 0xd418287c30fa2 0x273c4e38127082e)) (q (w 0xf5c3ad81c115b2 0x136c2af84fe9627 0x6ac0c88120962b 0xc340de8416962f) (w 0x2c0c57881209633 0x20c42df4b1b8eb6 0xc141e98410963b 0x2c861ea8412963f))) (q (q (w 0x136c3884b238356 0x163c30d8826964b 0x15b230dc4ff0e22 0x136c09c8587162a) (w 0xccc19a87a28273 0x10b430988268adb 0x137458585010e22 0x115a593c7bf000a)) (q (w 0x149438887770c8e 0x2c9c08484d90b66 0x20243e187d115ea 0x1d6c3df856d0f52) (w 0x2c6458d8b128adb 0x127c2c8464787ae 0x16fc26c893509fe 0x1ef43e18829106a)))) (q (q (q (w 0x20bc2c84b13962a 0x13fc24f8b278f56 0x1402594c4d9126a 0x9d2595c4ff093e) (w 0x24d2596c0350042 0xccc3d34b2f8866 0x184c2e087110206 0x209c26084330bd2)) (q (w 0x2cc657a85011656 0x2cce26c84dd0211 0x2cac598875d104d 0x206c41a87d11666) (w 0x1efc3e187a91002 0x2cc60e08af50f7a 0xc1459ac3d3082d 0xccc4298432966f))) (q (q (w 0x1e843d688011673 0x1a6c3884b3b9032 0x1d7413f838e8d37 0x1e9c4138b3d8666) (w 0x2cfe260881f103a 0x20d426085c10bd1 0x2cdc3de87c31036 0x2d060e089c7166f)) (q (w 0x1e8c0f781f304dd 0x4241c68123006a 0x1f0c3ea87d10276 0x6cc1e984090f7e) (w 0x126424b85049687 0x2d1e19b835e968b 0x179a5a4c4c10bd5 0x16142f34b4b8b62))))) (q (q (q (q (w 0x2d3e0208270969b 0x105a5a8c3d71371 0x9ca5a9c275023e 0x2c9a5aac26f002e) (w 0x2c5427f8b279656 0xc3418287be96af 0x1a542f08827082e 0x137438884ff1656)) (q (w 0x26dc2494b59866a 0xeb44764b5b845e 0x944103826e96bb 0xec0de812696bf) (w 0x2d8e3d38ae096c3 0x9bc5b2c3d1142d 0xcc410d8b6296cf 0x63c0904b63865e))) (q (q (w 0x3a5b5c1ad16d3 0x2dbe0728b6d81e6 0x10625b8c20d0c65 0xcb45404b738382) (w 0x2dde17f841e96eb 0x18225bccb511105 0x1d044be4b7b899e 0x1de4174826e96fb)) (q (w 0x2dfe3ad83dd0602 0x6c601d81b1024d 0x9d25c0c4c90c11 0xeb448843098612) (w 0x2e1619a87a69707 0x40606181010241 0xcec0bf8069001d 0x33c1af886b067a)))) (q (q (q (w 0x2ba41394b87817a 0x2e2e02089b11713 0x22ba5c6c06d096d 0x2cac46b8b410f2e) (w 0x2bd4380873d0e82 0x2e3e01a8b309683 0x105c4e3812707a6 0x2adc0e08647139e)) (q (w 0x8345c28b049723 0x2e4e1b288ae970b 0x2e4655b8b411722 0x16fc3878b051061) (w 0x1b34594826f16ae 0x1de458a8b1305d2 0x1cf43ad83d70ef6 0x22bc46b8b8316c2))) (q (q (w 0x2e44467879b0f2a 0x94405b8362960b 0x7ac10681f9001e 0xec12c8272972b) (w 0x1e9c3d187a90fc2 0xdec4478069172a 0x105c1d583d107a6 0xcdc45781c10832)) (q (w 0x1cf439f88d70f2e 0xdee39d87030dfe 0x1d743af842d1031 0x18541068b070c6a) (w 0x2e5e3d787a90f4e 0x2e4c59ac1c11669 0x2e6606980c3172e 0x22ba503ca071631)))))))) (q (q (q (q (q (q (q (w 0x1c6c3898a0715e6 0x94407f888f170e 0x9cc09282070432 0x2e6401d81bf04ea) (w 0x5fc06980c306f6 0x216c067886b02f2 0xba4139437b817a 0x1de45cb811f140f)) (q (w 0x1d6c1eb8b19082e 0x1e5445788d70e7a 0x34c1bd88cf0f36 0xdee42d8b050186) (w 0x1e9a579c1b50241 0x1374007883303d6 0x3cc07285bf16aa 0x2d1c59482e916ae))) (q (q (w 0x90458a8b130d9a 0x21ac447877b0ef2 0x1cf43ad8b5107ae 0x22bc46b8b8316c2) (w 0x2e44467879b0f2a 0x223a2dfc73510b6 0x2d1c20c82410756 0x2c1639a885b0382)) (q (w 0x2d4a594c0bd1726 0x2d1c46b820707ae 0x233c3cd8795115e 0x1cd42df80bd1652) (w 0xdee42d837b11a2 0x191c4e38b8f024d 0x2adc0e089cf060a 0x2adc5a08b930b7f)))) (q (q (q (w 0x2ca6589877a8c8f 0x1cf43ad8aed07ae 0x22bc46b8b61060a 0x2d56467879b0f2a) (w 0x2d525c3c307111d 0x10b435b46478c8e 0x2e4631a827f171f 0x1e3c1068b950c66)) (q (w 0x194034883b0f4e 0xc1444787bd0f52 0xcdc4578307061a 0x1bfc39e88d70f2e) (w 0x2e5a5cac73b0e06 0x2e4c5ccc30d060a 0x223a5cac86b172a 0xc1c5a38b9b8482))) (q (q (w 0x23445c98b9d8e6a 0x21ac0bc817f172a 0x2f406780c301a6 0xdee42d837b0c8e) (w 0x232409a81130349 0x1dec569838f0b56 0xb5c1ee83ed00fa 0xb543f6827b00ca)) (q (w 0x2adc39e875b059e 0x234446788d70d82 0x21ac190879b0f2e 0x81c10d820b043a) (w 0xd541d8888f115e 0xcb45ba89ad1622 0x216c1bd889901aa 0xf540d5841686f7))))) (q (q (q (q (w 0x1fb639e8b1a8c8f 0x17a401a8499167d 0x271c093818b0bce 0x2dac4e78b170202) (w 0x233c45781ad15ea 0x1fb446b87950f2e 0x98417e4b1b80e2 0x234c13d878f0dba)) (q (w 0x1cf439f838f11ae 0x18c217ec7030dfa 0x1a4c309869b09f2 0x2d2227cc38f0502) (w 0x1a6e216842709f6 0x49416780ff141d 0x18c4103826b0d5e 0x1d34200869b0c6a))) (q (q (w 0x207c27c832b0e1a 0x30c58387a70fd2 0x13e644782ff01a6 0x204c34d858909f9) (w 0xa2c54e47e9903e 0x51c24986af11a6 0x7e4007863304a6 0x1fa43d381eb041a)) (q (w 0x1c1c3ae875f06fe 0x13e438487550e0a 0x34c0618795119e 0x223c09a80cf10d6) (w 0x22e42a38a6e86ff 0x16ac2de80411192 0x1d6c578877b024a 0xbf41bf88d70f3a)))) (q (q (q (w 0x1b4032806900fa 0x104c17f88d1111e 0x6ac3238b9d1372 0x1c4039840507aa) (w 0x5fc06a88990302 0x33c4358179026a 0x216c1bd8b1b017a 0x235c39e8b0886ff)) (q (w 0x22bc3cd8797119e 0x2304452837b06fe 0x9d40f6827286f7 0x283e39a88d086ff) (w 0x29be467879511ad 0x106420881c107ae 0x2d545a085be953b 0x223c1e78abd16c2))) (q (q (w 0x2dd444c8a9d060e 0x8245bf45bf874e 0x49c01a856d161a 0x6c456a89df0242) (w 0x223c0da873d019e 0xf2446788d710d6 0x22bc3cd87970796 0xe9c5ba88990b7e)) (q (w 0x15b61b288988793 0x22ba2dfc3a716ea 0xe9c1e485bf1646 0x216c46088a506f6) (w 0x1e545b988ce86f7 0xf245a888d68793 0x22621e4c3ab060e 0xf2444788f9142a)))))) (q (q (q (q (q (w 0x19ac469861d0cc2 0x226406a867111a2 0x19841e4888f11f2 0x234433588d30c3a) (w 0x2a2446443c98ce2 0x1d6c3bc8ad30d92 0x2a761058b0a8b7f 0xcb455b83550436)) (q (w 0x16fc1ee856d01aa 0x234430e879b119e 0xf7c3cb88d71172 0x233c46b873d0b7e) (w 0xf24457879b0f2e 0x234445c88d30c3a 0x198433886750cd6 0x216c46088a506f6))) (q (q (w 0x1d7c595881886f7 0x9d21e4c7070eba 0x2cda1efc035043e 0x172446781c115ea) (w 0x116432a87250f12 0x23245b088b90cfa 0x190a2dfc8d70db2 0x2af62e488ef0f1e)) (q (w 0x16fc4e381c1119e 0x235c46488d30db2 0x1cf43a0873f1656 0x2cd22dfc73b0e02) (w 0x49c01a8b31060a 0x2d840e089cf138e 0x1844199871095a7 0x25f408184570f4e)))) (q (q (q (w 0x172446484d90a4a 0x22e426786090b56 0x20341e48b85157e 0x2c1e3d787a90f7e) (w 0x171403e8065155d 0x10456b4b1b8b9a 0x2b5e25c84cf1172 0xe9c4358b1b111d)) (q (w 0xf4c58f8b831372 0x10bc58382d7060a 0x18242e488c9126a 0x2d84588889915ae) (w 0x16fc56988cf11ae 0x8ac4ee4b07914a 0x39400781eb1616 0xa7c1208b4701e6))) (q (q (w 0x2264468873510b6 0x172115c7bd0fba 0xad4252c2b3094a 0x9f6104827d0fbb) (w 0xcdc13e8b8b1615 0x26e41e8827d8e9a 0x21ac115888f0756 0x1edc58888991706)) (q (w 0x8ae42d8b610f7a 0x2c2c32084610895 0x26dc00781eb0c42 0x9c39a88c101ca) (w 0x2776468824105aa 0xe043d38b330c35 0x4e40ad80a30242 0x3ec1d681b313b6))))) (q (q (q (q (w 0x16c01389dd10d6 0x223c360824105aa 0x8ac17f8307173a 0x1ea44688b111132) (w 0xf243e187d10f7e 0x230442d8b610f5e 0x2d0c2438aba8457 0x85c38784db0b22)) (q (w 0x9d428089350a0a 0xf243de8829165a 0x40018b610f5e 0xe01a81270366) (w 0x190410bc6830895 0x3c4db862111f2 0x223c07286c10482 0xc17f8307173a))) (q (q (w 0xd409381b310d6 0x234439a822b0022 0x230442d8b111132 0xf3c13e888e8457) (w 0x2e0c208886b07a2 0x1ef43db8b111132 0x186a13ec3a716c2 0x4845858b330666)) (q (w 0x21ac0d98139138e 0x9f4183888f079e 0x1f443df8b111132 0x2d843d783c90f86) (w 0x223c1e7886a8273 0x49c18381b304fb 0x8ac09c80350006 0x230442d8b111132)))) (q (q (q (w 0x4e631086408007 0x133c264800f0896 0x2d1c30480e501e6 0x223c36082411636) (w 0x2e0c4dc83a710d6 0xb5c18283d3163e 0x2c1c46887350006 0x226446b8ad3119e)) (q (w 0x22941bd85bf1622 0x422001c8c110b6 0x1f444e78ad916b2 0x2bb45b087c31626) (w 0xf5c3bd8b150ef2 0x133c45c422b8eb6 0x9cc46780410c12 0x8ac18282e9166a))) (q (q (w 0xf5c3bd87790b56 0x22942df80030eb6 0xe460837b10b6 0x292c26882fd00f9) (w 0x193a115c73f11a6 0x202430882d788aa 0x1304525881f11a6 0x18221c0c8b90972)) (q (w 0x233c56b85bf8b92 0x273421683810bd2 0x2bf21c0c8c9138e 0x1a0c47c80e501e6) (w 0x8ac1c088d1173a 0x62c1358269074e 0x223c43588b9020a 0x49c20982ff11ae))))))) (q (q (q (q (q (q (w 0x26e44ed89c70242 0xf540d586470fda 0x2d840018181162e 0x216c4528b111132) (w 0x124a001c8c106f6 0x223c2e7876100da 0xeac321878b02fe 0x105c20c83d1074e)) (q (w 0x83434d86348457 0x206c3d38b9d11a2 0x223c3de87a9079e 0x8ac183830d060a) (w 0x1b6455e88cf0382 0x1d0439f88c911a6 0x2c4444c873b0dfe 0x21ac06980c3017a))) (q (q (w 0x492115c85b019e 0x2e5c01d83819712 0x2c143a6833711a2 0x105c20c83d1074e) (w 0x30c05e81c1166a 0x2d9230dc85b01a6 0x9cc20b874d066e 0x25f407f811b0232)) (q (w 0x20a62d585c91192 0x10644eec1bd0f51 0x2d1c3d383a7163e 0x9d4139820703da) (w 0x22e446880410e6a 0x20a430484cf15ae 0x30c05e861b119e 0x2e7230dc85b01a6)))) (q (q (q (w 0x2e6444788d1079e 0x2264115861b060e 0x34c06180bd1622 0x8ae42d80cf10d6) (w 0x1cd43048ad711a1 0x81c0e08b47119e 0x2f442d8b53082e 0x2e645ce88d08c37)) (q (w 0x1dec1e785ab0c36 0x1d6c5a883d7111e 0x226411588d70e7a 0x34c06180bd1622) (w 0x8ae42d80cf10d6 0x18d42168adb0d35 0x1d7c3f487a7041a 0x13e438287070eba))) (q (q (w 0x124a27cc0d30186 0x2b5c3048a490b8a 0x4d417f84f9119e 0x2f40bf806d02f2) (w 0x13e644780cf10d6 0x233c2d58ad70c11 0x235c3ad8b090ef6 0x234403e82fd09f2)) (q (w 0x5fc5ce813500ca 0xbfc44783a702f2 0x6ac32389b90826 0x1cc038818107aa) (w 0x2f4067886b0456 0x229458888990006 0xe42d88c106f6 0x234a039c0351375))))) (q (q (q (q (w 0x240c1f6422b8db2 0x21ac468841f0d82 0xec4103821d0642 0x2dd41aa888f074e) (w 0x226406a832d135a 0x229400188af1726 0xe1bd885b1182 0x233c26789bf0a49)) (q (w 0x232426c874115a6 0x235c510845108b2 0x106408c852885fb 0x116446484d90e82) (w 0x235c17e8a2108a2 0xbf61d5830716a2 0x223c47c8b111131 0x48217ec61d05fa))) (q (q (w 0x1fb446b44f9820a 0x13e446484591442 0xeac4f844f98356 0x35444c88f9111e) (w 0x187417e81ab09f2 0x2641f6841e85fb 0x223c1d382070642 0xcb44d68b7506aa)) (q (w 0x226204cc3651132 0x26406a84f99726 0x22e446982fd115e 0x19c433a866b11a2) (w 0x22941bd80030cc2 0x1e32001c8c110b6 0x13ac39840998e9a 0xdee1f8895e85fb)))) (q (q (q (w 0x23ea30dc00310fd 0x18545b84647817a 0x1fa6020846c8d37 0x1fb618681bd0831) (w 0x2102366c6cd0ef1 0x1fc4188448b8916 0x20a614586ac8fe3 0x1e8a47dc1090249)) (q (w 0x26fe3df89bb8416 0x2aee217821f1399 0x1d44312825f0cad 0x2b4e3f387be957b) (w 0x2b5e18283d90821 0x1e9a56dc3330719 0x1e22582c8130c2a 0x193a583c6d70ec2))) (q (q (w 0x6144e34b1b8e16 0x184c3184b2d9362 0x60e0c183889663 0x2cce17482df04dd) (w 0xcd619a84dd0e21 0x104a429c33310a5 0x179a0c1c3d50306 0x239a0c2c1850322)) (q (w 0x187447c4b358c26 0x2cfe38c8638966f 0x2d065488ae10821 0x1c422dfc7990b7d) (w 0x3941af4b438d2a 0x9140074b49879e 0x2d660d989c696ab 0x188447c4b71819e)))))) (q (q (q (q (q (w 0x18c438584fc96ff 0x2e161208a5c9707 0x1d142928ae70eed 0x1d142d9877695cf) (w 0x1c5c39585189713 0x1ccc21e863f1717 0xc8c2668a4c972b 0x41408188e4949b)) (q (w 0x204c2dd87a8972f 0xd041a1800e9733 0x2e7e14a8204973b 0x2e8626f84e111c1) (w 0xd4a59ac6b11669 0x49a5d1c0cd0762 0x1132065c0350196 0x2e962898517005a))) (q (q (w 0x179a3e3c7c708a9 0x1f1a518c1211462 0x1f1e326864b04aa 0x1efa5d3c21d0c69) (w 0x5840c6805f0f72 0x29e45d34ba982ba 0x86c4df4a79843a 0x2e9e210847e937f)) (q (w 0xa6218bc327062d 0x5141cf432783fe 0xd145394bab868e 0x2eb65d5800f14e7) (w 0xc9a5d7c22706a9 0x131425b432785e2 0x1e8c40384549763 0x1c0426c84dd0c9e)))) (q (q (q (w 0x2ed60d784129767 0x196a5dbc72f0a2d 0x90c0074bb98c3a 0x35453c4bbb8462) (w 0x2ef60e0841694f3 0x192a5dfc5b30bc9 0x16245674bc188a6 0x87456f4acf8b0a)) (q (w 0x272606689c895bf 0x1dda5e1c70f0a4d 0x188c3984bc58eb2 0x2f26385864a978f) (w 0x2e9e31a8033174d 0x144a5e5c759123d 0x41a5e6c58309ca 0x13642924bcf815e))) (q (q (w 0x2f4e10e88a297a3 0x1725e5c7571795 0x17a25eac7bd0f6e 0x85413a4bd78b56) (w 0x2f6e1da841297b3 0xd043a8825f06c5 0x1cac38f89d297bb 0x16cc2da89a297bf)) (q (w 0x2f8e00f87c897c3 0x2b825f2c0a5020d 0x1ff41a94be79522 0xf6c48f47fd86ae) (w 0x109c53c4be987b2 0x2fb6548871097d7 0xd4a5f7ca7b06a1 0x1ea43d18a910182))))) (q (q (q (q (w 0x3341ab4bf18f7e 0x2fd60e1841897e7 0x34c3d14bf7861a 0x81c31f4bf98186) (w 0x2ff6229852a97f7 0xd425ffc1ad0249 0x33c4f24c0183da 0x50e0a185809807)) (q (w 0x17a2602cb1b0a49 0x1e2a603c08b010e 0x1b643a487890346 0x25b6399896c9813) (w 0x302e2e487950f11 0x203a519c6771465 0x26da407ca4b1812 0x11445e84c0d863a))) (q (q (w 0x1b543118656981f 0x1b543118a889823 0x2cde33b8b369827 0x18d260ac2130f4d) (w 0xd4a60bc3510e1a 0x1c3447b40c5818a 0xb7c16d864c9833 0x307654880c49837)) (q (w 0x1ea260fc7e30f51 0x17ac2f380910326 0x2244d14c2185ba 0xed42c58a1a9847) (w 0x28944008430984b 0x1d4c2a28918984f 0x184c5824c29821a 0x30ae3ab8710960b)))) (q (q (q (w 0x18c2616c3b911fd 0xd52280c5010e16 0x30be10e83310182 0xbf2618c6bb1505) (w 0x81217ec7630e96 0x124a17bc2f305ee 0x29c42c04c338ed2 0x1972538c4d70e0e)) (q (w 0x19763a7868108b2 0x16cc32587050eed 0x259261ac4530e8a 0x8b400749658672) (w 0xed44574c37847a 0x36c06688589873 0x24006824c9877 0x2fae3398bea849b))) (q (q (w 0x98a012c025089d 0x1b5432f4c3d8016 0x1d8c3c64c3f8c46 0x66c08a4c418b8a) (w 0x31160e089c69887 0xe1c0f782d911c9 0x1dea472c1c30816 0x1b3c3bc4c478b6e)) (q (w 0x14d2624c74307b2 0x21f622c8a8910fa 0x1e9a621c0b71885 0xebc4474c4b841e) (w 0x1940bd4c4d9132 0x2c6e58d8528989f 0x146428b84ad0899 0x16842cc849298a3))))))))) (q (q (q (q (q (q (q (q (w 0x3156278873098a7 0x315e3b283fb0f15 0x16cc4a587070a49 0x199430889f498b3) (w 0xf1c0a2817c93eb 0x317625f85e898b7 0x317e25f81c30bd5 0x318627681110a7d)) (q (w 0x2b0a631c48f0899 0x19ec5dc4ac38cca 0x3196073800e9773 0x1a1c4ca4c6781ea) (w 0x1d445dc4995887a 0x1c4c31d4bb984b6 0x2f24294471f8e3e 0x68c2bb85d89793))) (q (q (w 0x14cc297847e98d3 0x12dc0b3814e8a5f 0xaf4162839f0142 0x2401780230582) (w 0x1994319416780c6 0x89c31a42bd8c22 0x35c4dd42c18856 0x1462162c35306a2)) (q (w 0x543e449bb887a 0x31b614883a298d7 0x199630886651599 0x98a566c2890739) (w 0x70c3d44c6f83fe 0x31c6208841907a6 0x31ce17982fb0d59 0x5ac1c7827b05a1)))) (q (q (q (w 0x8c45414c75826a 0x30ce3b38c329507 0x3182609c67d1825 0x13b40a64c618ea6) (w 0x16a635f85a8829b 0x2d22577c61d15dd 0xd145cf4b49867a 0x278630e89e0973f)) (q (w 0x302a4e9c75313a5 0x1ccc4ca4c0b8e96 0x2a0e35e8a82932b 0xe825d1c32d1745) (w 0x1b0c60643a18e92 0x2a6e1a28a9a981b 0x2eb2415c6c31055 0x1d1c5e44bad878e))) (q (q (w 0x2d6e1e78b5a9793 0x29c23a2c74518b1 0x1c2c5d94a718e02 0x21f63a7887c9767) (w 0x18e25cfc627173d 0x2cfa62cc7331716 0x52454b4b3f8e56 0x1aec36a86ac952f)) (q (w 0x5240be4c778522 0x2a963398aa498f3 0x31ee117823f001d 0x124a0e2c7db0389) (w 0x31f635f87db8d72 0x1d2432a87251279 0x86c10587a698ff 0x320e02081249903))))) (q (q (q (q (w 0x32163e187d10211 0xe7a352c6a50fad 0x321e3b487d78292 0x212a644c6b90c75) (w 0x12b410b484b8ece 0x213210bc6410c76 0xec0924c8b80ea 0xbac3bb4c8d837e)) (q (w 0x1a416a4c8f8ef6 0x324e119835e9923 0x140264ac22306ad 0x20ac1684c97884e) (w 0x1be425586f29933 0x327622488449937 0x2ca64fc06d05a1 0x30c55940b38206))) (q (q (w 0x2aee0698aba8207 0xd52650c0d509fd 0x20dc4ad4ca394f6 0x256e1e381490ed2) (w 0x2b8406bc0d71521 0x104c1ab8351061a 0x28da652c3b50832 0xfc5084a37891e)) (q (w 0x329e36284929423 0x19424987670ffd 0x32a6005895b00da 0x329a655c1c110b5) (w 0x16842494ca78d7a 0x256c1e3817b1096 0x105a425c28d0016 0x1b144de4cab9956)))) (q (q (q (w 0x29dc64c49bd8462 0x32a4005895b195b 0xf1c1ce83a3033a 0x3262657c345051a) (w 0x256c1468ca90136 0x32ba658c3c70016 0x32a4658884b072a 0x1abc10386329097)) (q (w 0x3262657c2d1059a 0x212c54d806d051a 0x29dc1e3800b12b6 0xf1c425839b0282) (w 0x2be4570484b851a 0xb445468a769537 0x20ac1e3828d1952 0x4524adc00b12b6))) (q (q (w 0x4560068bdd0252 0x4a653b86c305a1 0xad618382150569 0x1b1a546c7170409) (w 0x1f2c06f46c7853e 0x1f2e11b8c9081bf 0x1eba57cc2c302e9 0xbfc20b4c918386)) (q (w 0x1cd41208a189953 0x32ce01c82749963 0x32d601c8a910f51 0x2fd6570830b17e9) (w 0x2812476c3b511d9 0x18540fc4a05836a 0x32e62d98916996f 0x96265dc4e9001d)))))) (q (q (q (q (q (w 0x35c1ab4c1f983e 0x32f610e8ca281af 0x179a65fc5b312f9 0x278a0aac15902aa) (w 0x114c29241598e6a 0x33063fc83ba93c7 0x104a661c02f0899 0x109c4e14cc58752)) (q (w 0xd542108bfa998f 0x1c0438180d51386 0x33161eb8cc497f7 0x2304629cc5310d5) (w 0x179c24c85e89993 0x332e21e85148933 0x234c447862318ed 0x1b044474ccd8ece))) (q (q (w 0x33462488cc8999f 0x1c0c669c0d506a9 0x13ac54b4cd5843a 0x234266cc59719af) (w 0x150c46c4cd599aa 0x337605e835499b7 0x31de311876718ed 0x337e3818cdd0a2d)) (q (w 0x145a2bcc5790e61 0x2b82016c513005a 0x3544e74ce180fe 0x339661c886a99c7) (w 0x111e12184470c79 0x339e07a84450a29 0x22ba223c6c5088d 0x25fc29c4ce9929a)))) (q (q (q (w 0x1874360896c99d7 0x336e2728cda99db 0x33be2f5855f0b81 0x21ba678c8390b81) (w 0x49243dc87b14a6 0x1d842494a538382 0x33d616e8bf099e7 0x48267bc58302ed)) (q (w 0x63c0924cf9817a 0x22f466388ca99f7 0x2fac46047018e02 0x21fc45c88bd91a2) (w 0x33f636e807c9197 0x1e3c3c6878b0baa 0x340639e88d699ff 0x2564681c33f0e61))) (q (q (w 0x340a682c3a9114a 0x19f45104d038eca 0x1c0c47b88d09443 0x45c1a483749a0f) (w 0x342e3a088c89a13 0x302a522c5471489 0x16846734d0d8db2 0x1b6433e8c7e99cf)) (q (w 0x1cc263fc79708b2 0x1b6449e4d0f8c42 0x1cfc68488d30f2e 0x110c249493d9a02) (w 0x26f44d6888e9a23 0x146c07a80e7001e 0x54c45284931992 0x1c9c38a87251a22))))) (q (q (q (q (w 0x24f43b087630eca 0x2b0432f49bd9a02 0x1b6402086430a5a 0x19c445c8cdf0f2e) (w 0x23441f889b5043a 0x1cec46484931992 0x1c5439287411a12 0x24f43b187610e4e)) (q (w 0x26d64de81531a02 0x22d633a86711169 0x26d639f89b511a5 0x28140208c7f1171) (w 0x342446788c910d6 0x34044da88d30e82 0x2fea4dac8c10e7e 0x1c5439f88d30cee))) (q (q (w 0x33544da893d0e4a 0xdec464493d936a 0x144a1bdc7990e82 0x124c68885410b36) (w 0x1d843b188c11192 0x1d041bd87150e4e 0x44c32883628a27 0x12ac253807d1292)) (q (w 0xec443546518996 0x19442df859f06a6 0x172432186e311fa 0x2324452849307e2) (w 0x1d943b0876311a6 0x3541bd87290e2a 0x1d0468087990a26 0xdee381873b0e7e)))) (q (q (q (w 0x232a289c54113dd 0x124c47e8513148a 0x190c39387610dc6 0xfc42e4895f1882) (w 0x1cfc3a088d31192 0x1cec1bd8d010f32 0xdee43f893d1a12 0xd8a289cd110c7d)) (q (w 0x2a1a2dfc3fb067e 0x196445285bf0a66 0x234c12d867f0db2 0x1cfc39d83a91a16) (w 0xf4429687928a67 0x33462984130a2e 0x233c0e08a35017a 0x195c32c87170e4a))) (q (q (w 0x14cc39d825b1822 0x342c272867f0db2 0x1cfc469837b1a02 0x26745ce87308a67) (w 0x22ba328c67b0c3a 0x11c428d45338a66 0xdac29944718a2e 0x1d04463453386f6)) (q (w 0x1cfc46948c78e7e 0x22741d888649197 0x22a41d488a090cb 0x229450185be913b) (w 0x22bc06a81c10752 0x14cc4608d010e76 0x23f61d488a49153 0x22a61bd825b1151))))))) (q (q (q (q (q (q (w 0x1c543938d05115d 0x22a4469493d8e4a 0x2a1446048a98e7e 0x1c02454c8a90a66) (w 0x197432b88b30c3a 0x231412d867f0db2 0xdec39d88a9119a 0x1d0439f85331a02)) (q (w 0x14cc1b5837a8a67 0xed41d488628a67 0x132c249465d90ca 0x12418d81490142) (w 0x2eb43ff839f00d2 0x22bc1d488a5067e 0x236c6748ce5074e 0x17243c986df0dc6))) (q (q (w 0x23f4457404999ca 0xc6c1fd80488637 0x1cec46b893d1a16 0x232c299837b0e7a) (w 0x237c4ba807c8093 0x302a265c4cf1812 0x1e54265470194fa 0x1a0439d86570e4a)) (q (w 0x1b6432c44cb8db2 0x132e265845b0cfe 0x2f4066891b10d5 0x1c0c1a984e50a82) (w 0x96c29984cb0a66 0x132e680804906f6 0x1b6432f89850cad 0x302a340c37b0e76)))) (q (q (q (w 0x1c5c34085330e2a 0xdec680825b0996 0x22ea265cd010db2 0x1a063a087031502) (w 0x14cc340867f0e01 0x96c36c873b06f6 0x12468084cb06f6 0x1a0654088be8997)) (q (w 0xc5c30185951481 0x44c3ca8689099e 0x1394484853908ba 0x17241bd873b0a82) (w 0x132c29988d5118e 0x124265873f0d02 0x1261bd836b0e06 0x1ffa1bdca270ffd))) (q (q (w 0x19cc31a44cb83a2 0x234445c821d084e 0x9b2299c6ff1182 0x21fa339c41116ca) (w 0x13c03e46818a66 0x21960d788e48e03 0xdea32dc25f0cb5 0x1bca1bdc765078e)) (q (w 0xc34638409f813e 0x1c0c58f81830f7e 0x74403e41838dfa 0x22ce21c863e9153) (w 0x214245fc5cf19ad 0x2eaa462c4490486 0x173c3c948c78eca 0x29b468848cd8ec6))))) (q (q (q (q (w 0x235639985190a2e 0x264a472c4d11495 0x12442d48fd8892 0x261635e88509237) (w 0x24aa47ec73311f9 0x1e043c288d517ba 0x14e45ce87310ec2 0x23f4399861d021a)) (q (w 0x246c39d8d0109ca 0x4ca3c0cd0b1182 0x3ac023878583a2 0xfec5d687ff11ab) (w 0x24f418d8ce519d2 0x340439e873b1257 0x264e48d8d0b021a 0x81c4dacccf13c1))) (q (q (w 0x26f638183511202 0x60c4528a9f0ffd 0x21ac3d387a314ee 0x81c1058ccf111e) (w 0x36c06483511202 0x14e42ea835301ba 0x1cec4de87150e32 0x233c680810d0e06)) (q (w 0x1e04685891b1326 0x160c2f34781915e 0x298c664837a9327 0xc6c67480ed07f6) (w 0xe9c1da88c119ca 0x1e0448d8d011a0e 0x11645ef8a2086f7 0x246c27985331a02)))) (q (q (q (w 0xdee1bd8d0b0f02 0x43410e892b06a1 0x1e041bd88ab115a 0x1d0439e87030e76) (w 0x34321bdc91b1a02 0x172408689330e4e 0x246c1bd8d011a16 0x12b40b3803086f7)) (q (w 0x3ac2498a270952 0x5040a4804700d2 0x298c1cf8bad0ffe 0x33941fd833f12e6) (w 0x24f448d831b19d2 0x340439e873b074e 0x14b454388a48a67 0x320436c8a330306))) (q (q (w 0x3241a8820b0f46 0x3404381835301ba 0x246c68585451182 0x60e467837b0a66) (w 0x246c2a2854b0d01 0x342c1bd82650306 0x152442d4183915e 0x1241bd8d0b0306)) (q (w 0x60e033817e8093 0x126024836d1235 0xdee44783cd10d5 0xd421e6c0a710c9) (w 0x324208841310ca 0x126024887e8a5b 0x232c024836f1235 0x3a407c800e8093)))))) (q (q (q (q (q (w 0x1896312865a8a67 0x13b40888ceb0175 0x25fc630465b8686 0x1a0627681110176) (w 0xd8a381c3b506ad 0x1cee3a8826107ee 0x324432478192e2 0x22b610a898a9157)) (q (w 0x232e19f810b12d5 0x51405d812f143d 0x3a48dc33f0216 0x1ffa075c0e101d6) (w 0xb5446e839902ce 0x168c5288c990952 0x5fc0ba81410292 0xcfc48d800f00d2))) (q (q (w 0x256c07582ff12b6 0x32406e88648733 0x323c408877690cb 0x21dc65c885c9257) (w 0x14b41a9485d90f2 0x3c3ad83d70022 0x29d2296c87110e6 0x2c24499c1c30416)) (q (w 0x33144c58a150022 0x2b5c44c800f114a 0xc6c44c452d8a5a 0x14b619f852d127b) (w 0x272a4b5c1af0bcd 0x2b3a4b8c42714ae 0x25c455f86130c2a 0xeac44149bd8c6a)))) (q (q (q (w 0x23424a8c9511126 0xc4103824312e2 0x160c2ba85a3095a 0x1e040348a2702ea) (w 0x33a445c800f0cea 0x25c644c833f09e6 0xe540188b5f06c5 0x1a40bf8175095a)) (q (w 0x3c61986750732 0x15540868ce91172 0x21fc279891b067e 0x43443f89711132) (w 0x1d44279891b0aaa 0xbfc5a08350872b 0x12a401880a1040e 0x5d42ba85a3095a))) (q (q (w 0x4403f806102fe 0x30cc03581748733 0xe6403e87810282 0x1cec1ca8899001e) (w 0x246c2aa810d067e 0x253444c439589e6 0x10445c3887e8733 0x256c5ee83d10732)) (q (w 0x13cc2aa810d072a 0x262c5648a14872b 0x229456b8b09198a 0xe5449e889910fe) (w 0x4ae095812f0262 0x4c6213821d1379 0xe5610d80dd06ad 0x2f9a095c12b11ad))))) (q (q (q (q (w 0x27c448084110386 0x2852256c885060e 0x33144c58b091266 0xe561ca8ad7095a) (w 0x262c1c382a10821 0x21bc196875b07ae 0x224a1cac39510e6 0xe561ca887116f2)) (q (w 0x1e0644889ad114d 0x19cc0d781c31969 0xc1c10a89f11202 0xe9c19f83c7111e) (w 0x104410d88aa90df 0x3314453c98b142a 0x2294196875b07ae 0x21fc45c8ad710de))) (q (q (w 0x235c455c3a71132 0x13cc2aa810d0256 0x86c1e6412b8ea2 0x262c50a83890822) (w 0xcb43ad83d7198a 0x2b6443c45559142 0x21e643b88730a8a 0x2212450cad9112d)) (q (w 0x32ca442c88915b2 0x85444f84ad0cea 0x151444289ad060e 0x2202256c7810aaa) (w 0x3322256c4ad10f2 0x4bc0bf4781999a 0x256c00780690f02 0xe641d980ed1196)))) (q (q (q (w 0x1e060a986451182 0x141c6198bc70925 0x141e28685a10b32 0x146c00784450925) (w 0x1ffc39387670ed2 0x232c4258a271452 0x2b4c4aa450d81da 0x6bc0e1817f00b6)) (q (w 0x240420c832f034e 0x14344478307042a 0x2b5c46080ed0a0e 0xcfc1bb87510f02) (w 0x16e095887f11ae 0xe6420489930a19 0x16e02d88988a0f 0x22922aac55510ed))) (q (q (w 0x15143c0c8c915b2 0x228243cc8d70aaa 0x226c44988950a8a 0x243a43cc93d10f2) (w 0x22e4464886f0b66 0x240438783a715ae 0xf1c1d38751111e 0x235c460854510fe)) (q (w 0x4ac43c805b1132 0x2b84182841680b7 0x6ec4f8412b8f52 0x35e06b835090df) (w 0x26d243ccc2510d5 0x81c10e88d10e66 0x6ec4608ca513e2 0x235c43c887f10d6)))))))) (q (q (q (q (q (q (q (w 0x16e02d889919ca 0x2bd459587571025 0x6bc2048be51296 0x16cc5e8488189b2) (w 0x41c0578352910b 0xf6c5da48a197ca 0x115c4a288a09267 0x25162d9888516fa)) (q (w 0x1f4c0bf88811325 0x20344048069025e 0x246c5be8457001e 0x232407585b3110a) (w 0xc6c460839912b6 0x191408b83a711ae 0x23044a288c89237 0x45c48d88d71266))) (q (q (w 0x15442a584610c8a 0x1a3c319491b80b6 0x2514434494d8c26 0x27a24a2c933184a) (w 0x12642f48971861a 0x219c2d981bb0832 0x217456b89451176 0x3094461485d9266)) (q (w 0x246c672885d10da 0x152c2308645022e 0x1c4242ec05b0aa2 0x252c34a83db179e) (w 0x209a433c7571712 0x21b62f384990b0a 0x70c4408ad71589 0x1f4c433886d035e)))) (q (q (q (w 0x115c403880d1012 0x16cc26c888516fa 0x226c4388897112a 0x11842a5855110ba) (w 0x16e322811700b6 0x35a062c3310189 0x6dc3d440d79902 0xc3457044578352)) (q (w 0x115c20c8413100f 0x22bc02d88ce88af 0x86c10587c880b7 0x1c3c270835306a2) (w 0x149c3e68be4901b 0x1c243838353058a 0x6e462e42c5818a 0xb1464787a88373))) (q (q (w 0xa02162c0c501ae 0xe3430983d315a6 0x16a140c7110712 0x32fc460405b86de) (w 0x8cc5aa438d9192 0x16e1b4805a90bb 0xe74433c2f104c5 0xc1c208487186c6)) (q (w 0x12b444a48818766 0x152c2a28951072a 0x104c32e8892872b 0xe72256c1bb16ba) (w 0x2b8244dc36303fe 0x2f940e188bb8f9e 0x16cc4f28b7d0bce 0x293c03e48c387b6))))) (q (q (q (q (w 0xc3456e491b828a 0x251620b84990bd2 0x104c36781c30f85 0x10624c9c9330efa) (w 0x2fd44c949b58616 0x24cc45087d10f9e 0x1f445f249938766 0x26f65e587c31656)) (q (w 0x20424e5c1af0386 0x12644a2830508a6 0xecc15a4945882e 0x21be1db886e856b) (w 0x1d6436789cb1289 0x16cc4a5877d0eae 0x6e4162494589b2 0xcbc1988c6a8373))) (q (q (w 0x201a162c35704ea 0x3144f3841301ae 0x21a4403c1bb076a 0x226c4384897912e) (w 0x21e04381c49397 0x27c456b83db04ea 0xecc1838881042a 0x28160e3817493df)) (q (w 0x41a514c58b0f21 0x8545b341078fa2 0xcfc44783071102 0xe560868753072a) (w 0x6bc25d86cf1795 0x179c2f2877b0efa 0x2f2c3884a3598be 0x1044137834d04aa)))) (q (q (q (w 0x27ac17f89ff040e 0x237421484230192 0x168c528816b0726 0x13ac50f84fd09fe) (w 0x16bc2db853f09ae 0x160c62f8a350b56 0x219c4f5442387a2 0x524249836314a2)) (q (w 0x5fc0ba8a370846 0x1a0400780690486 0xcfc4ad812f01d6 0x11742a2810d0ea6) (w 0x22e409888d111a6 0x219420841318a96 0xcb450a8cc51316 0x24f4452875b07ae))) (q (q (w 0x4343a988ab0262 0x16c2a58875072a 0x4c62a288c111ae 0x1ffc619812f1389) (w 0x256c2c180eb144e 0x251444788c3078e 0xe342d988851326 0x45c46988c90f02)) (q (w 0x1262097c8d709e6 0xf6c406891f0812 0x149450886cb0d9e 0x114c61a87451456) (w 0xe3646488b90b66 0xe321cacc0704e9 0x15444698153022e 0x21d402d812f1182)))))) (q (q (q (q (q (w 0x4c409788c10aa2 0x228202dc8d700b6 0x16c43f412f8f9e 0x6e445c405b9132) (w 0x225c49985b310d6 0x23042a88545022e 0x339446b887f10f2 0x71202dc05b1132)) (q (w 0x4c62088413061a 0x16e457805b119d 0x31ba0dcc0ff12f9 0x29dc16a442385e2) (w 0x16a340c6c10a97 0x1d6c580405b86d2 0x1c143b7864c90cb 0x31243658ab88edf))) (q (q (w 0xf5c45248678ef2 0x22a60e388a8912f 0xe2466283cd0821 0xea419683d70eb6) (w 0xd4c1a883cd803a 0x22e2455c32d0752 0x1b2c5c448dd88a6 0x16e1b7805a9327)) (q (w 0x1e8c4f5c7e104ad 0x28460f6864e93ff 0x28d627080a50a51 0x4cc1b18c3d00ad) (w 0x1ec03b81c718d2 0x274c50e85370e5e 0x15e086875308ba 0x234251bc3b313e1)))) (q (q (q (w 0x1d645924a418d06 0x20fc41d8a910f42 0x24b4365842d0d6e 0x1e8630889890c96) (w 0x441038249053e 0x27c443f4a458c56 0x21ec3d083b31497 0x18ac522803100d2)) (q (w 0x69c33080111482 0x1d4c50e847308a2 0xfdc18d841288e7 0x3c12e836307a2) (w 0x74403e8473173a 0xda409981a7038e 0x15c3a9865b021a 0x21ca239c05b0c8a))) (q (q (w 0x2852520c98b04e2 0x2f4c43943cd879a 0x1a0c5208a45879a 0x94463783a50cc2) (w 0x1ec4bf8c6906c6 0x275450e85370e5e 0x11cc019847b13a6 0x191402b8753021a)) (q (w 0x1bc67b447380b6 0x108421c8ca709fa 0x228a037c63f0c76 0x262c52088730cce) (w 0xe940378a4508f7 0x9441318c6f03f6 0x4cc1b18033009a 0x1dc0e3897f18d2))))) (q (q (q (q (w 0x1c6426b84eb00f6 0x275450e85370e5e 0x1d4c22889d317be 0x199e3228057021a) (w 0x275631c84ab0fb5 0x275412487ff1149 0x1cac38c872709d6 0x12e42f485ab0a72)) (q (w 0x27563a9802f090a 0x9741b183f71149 0x1d4c4ea8b9d001e 0x71c0e8807d198a) (w 0x4341b48133034e 0x191402b87530cb6 0x29064c588a493ab 0x3c12e836307ee))) (q (q (w 0x4343a98701173a 0x81c5204a45809a 0x3c0fd836307f2 0x27540268a45173a) (w 0x1d4c32d810d040e 0x7ee02d864500ae 0xe9c4a880690599 0x26c17983f70826)) (q (w 0x14b24a8c1a707a2 0x65a005c00b0656 0x5c40b2852d9866 0x18f424280310956) (w 0x1e8444640318882 0x21ec43f866b146e 0xf1c16641718022 0x69c018817100d2)))) (q (q (q (w 0xd8c17682f1114a 0x196c66289510016 0x2e3a9807d034e 0x12342278af70909) (w 0x188429c85ab0bb2 0x9741b182f70e56 0x1f4005800f173a 0x4cc0d381c703a2)) (q (w 0x196c086836909e6 0x16c32280570ea6 0xb2c37a400b83f6 0x17642b7817702f2) (w 0x188423c887b12fe 0xbbc17d82f70e56 0x2e74007825d06c6 0x28743808a4508ee))) (q (q (w 0x7ec3a9865b021a 0x15c005804d025a 0x9b2018c05b0c8a 0x223c43f8307042a) (w 0xd8c128826312b6 0x5c603d833f07f2 0x71e468821d1481 0x13ac03782cb90fe)) (q (w 0x14e4506872b09ae 0xbde3a981a3033a 0x11ec43f821d11a1 0x135c275897f00de) (w 0x4344e985370e32 0x2292037c64500ae 0x11de447887f115a 0x18fc65385d11419))))))) (q (q (q (q (q (q (w 0xf3445144798c7a 0x1844331864e879b 0x11dc23c847b079a 0x98c100806f08ea) (w 0x13c026836304a2 0x5c403d805b00ae 0x19143a9810d0066 0x4b40fd83f900df)) (q (w 0x2c0268b9d0062 0x5c602d864500ae 0x7ec08682f700dd 0x2e74018804f025a) (w 0x191402b800b009a 0x11cc333817100b6 0x2d32005c87900b6 0xda444c40318b5e))) (q (q (w 0x2e464800b009b 0xc34203812f15c1 0x2f94597404f87b6 0x2b2c40987d3100a) (w 0x86c32487770eae 0x16cc13a8273043a 0x16142c4866b08a6 0x26f44c9891e80df)) (q (w 0x16242c2806f180e 0xf6c1ec88c3009e 0x16cc5be84d9128a 0x226408b887f110a) (w 0x1e12005c00b06d2 0xfe41fb807d0e02 0xcb44538412809f 0x176429c406f8752)))) (q (q (q (w 0x98c393876900f6 0x4be19f89ca825b 0x22ba0b8c30d0f51 0xe64572400b8016) (w 0x2f4075895b111e 0x21ac1b4800b03f7 0xbde43f804d184a 0x226405e8a151149)) (q (w 0x22bc005836905ee 0xbde0d389908017 0xc1c10a8a370ce6 0x28dc17b8274879b) (w 0x19ac4478307042a 0xd8c096812e85ef 0xcfc3a98057009e 0xe3202bc3c712b6))) (q (q (w 0x54c3358117009e 0x2304664850c809f 0x4b653383c702a6 0x16c17b8057009e) (w 0x35a027c00b0c8a 0x3294570821b183a 0x6ec2098419061a 0x13c672886b00af)) (q (w 0xbde0968398809f 0xc1c10a82c51201 0xb14096888e858b 0xbdc0a9866b022e) (w 0x2034293412d86d2 0x339402b88690b66 0x3fc0868361025a 0x13e0058117009e))))) (q (q (q (q (w 0x256c44383b30589 0x45c0a980ed01d6 0x1e8c5fb87be825b 0xd5c19783310436) (w 0x339456b893306a6 0x19ac02780bd025a 0x1ccc4dd404f8016 0xb1604885e8825b)) (q (w 0x27c2027c04f10fd 0x13c44c42f7876e 0x22742aa404f86d2 0x17640cc813286c3) (w 0x145c28c856f08ea 0x2464272845d0a72 0x1ccc0e341338ea6 0x1e0408686450266))) (q (q (w 0x2c43f805b06c2 0x4ce1b48899009e 0x285432e805710c5 0x15e05e836101da) (w 0x2f402b8a1510e5 0xf5c256886080af 0x15c44a889301da 0x2c1b4804f0266)) (q (w 0x13e2508c268017 0x2b92005c00b115d 0x184446840578766 0x71e56b84568267) (w 0x71c062c0c501ad 0x2c46740d7876a 0x71e0a08a048017 0x3c03488d500fa)))) (q (q (q (w 0xe9c1cc895b071b 0xe3222bc33f0e76 0x1cec447895b078e 0x306431a438d867e) (w 0x115c1e6838c88e7 0x1d4c086865b11a6 0x2c464833f00b6 0xecc1e644759132)) (q (w 0x11d623a886a879b 0xf3448080ff1785 0xf362d98399111e 0x2ec39384cb143d) (w 0xf1c19f8457028a 0x1c9c03f87fe88af 0x5143e880bb0f86 0x45c4be838d1142))) (q (q (w 0x230414f85b3067e 0x115e22b893315ae 0xa7c22b88cb0719 0x252c28388c0871b) (w 0x2df42938707101a 0xf341e3838d01fe 0x234c3a885b3067e 0x2c02d8899022e)) (q (w 0x2262005c86b08ea 0x2e005805b900e 0x2a1c6c3c3111d 0xf5c037400b86d2) (w 0xd8444a406f8eb6 0x2184455886286c3 0x22940378898879b 0x226445588a480df)))))) (q (q (q (q (w 0x2e43f83690016 0x16c43581fb1131 0x115e076886a83f7 0x1bc1e680ed06c1) (w 0xda400581fb00b6 0x15f4278400b90fe 0x2e00588ae80b7 0x233a037c18f0a4d)) (q (w 0x135c292400b8016 0x2e1b7800a81db 0x235a0fdc1af1641 0x2c7c4df400b8016) (w 0xcbc1988be286c3 0x1f221e6c35106ae 0x146223ac32f0662 0xd7a23bcc51005e))) (q (q (w 0x1c9c05d447990ba 0x18d223dc1451756 0xeac45244ab885e 0xb12256c88f0757) (w 0x128c31b42c5811a 0x132e21689d90947 0x22e2275c49709f9 0xa422644f18cea)) (q (w 0x1436688851a8a0f 0x3242292c5451191 0x122c35b4537835e 0x1556008800e8917) (w 0x12aa2e8c23f06bd 0x8bc4a7421f843e 0x196e048830e8957 0xd1c0a28c6d0925)))) (q (q (w 0x124c1a388ea8cbb 0x53a333c00f1866 0x324559414f833a 0x1c0624d848a8ce7) (w 0x1eba3c0cb511149 0x1b44408884f097a 0xe740a783a2897b 0x339c1488492829f)) (w 0x139c274800f073a 0x212c1e3872f0e4e 0x19b42298c048f0b 0xcdb)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117522257818525302825),(3,220454363217924),(5,1144037463540572278),(18,1026937276964839561),(22,9003002018649834406021),(24,572010485097603104),(36,974901),(38,1253428),(39,32946327961800136819097604),(43,292763115857453076),(45,963886882651070610),(55,4353854987594686259231),(57,3837138964855463813125),(58,222654191878160),(67,29015916919841163728584713),(76,1153061709118423230),(77,12819243169),(79,9445804952208547651729),(89,26297162067840549613895699),(98,1787962040972025885),(101,184665178854596613),(107,571992890361061405),(111,118780060956255684734894084),(117,89070979195029),(118,950324398870159430),(128,382823562593116179),(129,50583239335955),(131,1801456345233416210),(138,8523359636838614835358),(148,7564011842070027419788),(149,119688341907599528437202960),(150,8449581680390569533588),(151,619044377066954498346044424342),(152,1947272272896231480638395224653848),(153,15301664867),(156,9003074083389556687011),(161,75566055071195379098968221),(166,8302025745498272915603),(167,619035913036677177452637946002),(170,436900844995321877),(172,8449455562006669402260),(179,22838394147670992534588661047346903572227323732101),(184,14610114067294866186270),(193,66498484090639526938181777),(194,53332488216599),(203,75564800543957035869487248),(216,184663529318678545),(220,680108421227929685),(226,29015916919841163728584720),(227,56826413320329801267052684),(242,1008911880453062808),(244,631423777755086811763161129138),(253,436884902009856031),(267,604186074244249558057103949956),(271,3837377684775725506565),(277,17114718310),(292,1026919682631073957),(294,1026919682362613907),(295,1126006022332702874),(318,103915995889692),(320,11145265866102550199589576959313884792795395473424),(334,128655344099495),(346,3984789483037120610345),(350,486445391383437348),(352,3837377684774920298501),(354,53332622581777),(357,1026922980896677941),(363,807172572763133262769930436646),(370,2576158204342929555764228865081360),(379,292758717542432797),(382,9408938480160462266546),(388,3837125451857222836232),(391,1807988108998335512592),(393,106114751766686),(395,11879653534),(397,105565599014965),(403,128654404575399),(410,4501537032622934810643),(432,1318505194875684202045080468602896),(445,106115556016156),(447,468400752277348360),(448,4989943233514275480609139594567688),(454,103916399665196),(458,31435650401695414199025681),(460,98967589756989),(461,855787295844155546),(464,9445881511203122495678),(469,102258943959085),(484,1837536273637007380),(486,25389988132834501703467032),(495,3837377657284981891077),(496,2361467000100271407120),(500,106115691405456),(502,12953575568),(525,9482734445509861490838),(529,126455314186407),(541,71334740861516989435388037),(547,1044961021390069893),(555,117108257234972),(568,73752592523266994701131924),(569,31435797858561011438919716),(570,25389397796478001650769924),(571,604183655912936430039031128212),(572,73752924452054386326274194),(573,470474041341850402655652970643),(581,490950639540076588),(588,53332622811168),(593,3837377682026409787428),(594,44531348790008793258830892919070785540),(597,71333560175307484032245923),(598,102266124640317),(602,8154384221869138354346),(606,274854729019146898384798203934),(613,3837377678728411848740),(625,14942268070955837972498),(629,414377900465856589),(632,13422633001),(636,524340),(640,3984965149813551693844),(643,1026932878649893005),(644,73753035317186206864400548),(646,604185469781312727495552417940),(649,604185469892033728732838142116),(650,990910679573102740),(654,382835107532316680),(658,119311307055190),(662,61662153618388800360366224),(663,67405547480326508163293320),(665,117110136389781),(667,1842025578270933025),(670,1044961020786090153),(677,8707709974639616966796),(682,10872832005),(692,10404391516031340994578),(694,1581108),(700,74357940935343790536409266),(722,123160135106716),(723,995415378645057565),(724,1099004218328064201),(735,1148553157460410518),(744,73751411787513495148462213),(781,8117522257819062239384),(786,1108013067185733795),(798,1062977070777794724),(801,1153061708313116862),(803,108311895253074),(808,619044377583648002536367603881),(812,1071984270166769830),(813,2988593241614409072670),(814,619035913626977496358974627987),(818,463926292661215268),(819,609140252437497739804618801284),(822,35667112131296943449382950),(825,50583239565331),(832,8449455557607683244172),(845,486445941138989091),(850,8744815141316982169778),(867,1067481769849749549),(870,4686022498755132506159),(882,1144045712361414830),(896,490950639540117548),(897,292763115253374996),(911,1112518865903722660),(925,1040434330206593174),(930,572010484829044798),(951,38387933203288546393972774),(958,69826371108926),(959,46733808001044),(960,837739354041720873),(962,65289853522529363233710237),(967,17114325136),(968,414379000178581533),(975,30224768984008544149979140),(977,216056316706820),(978,27202085455049552476389380),(979,218255339962372),(980,217706389553168),(981,220459195646028),(982,224852409729028),(983,224853215133712),(986,3252489),(988,3219725),(990,213858098855952),(991,215507366297616),(992,14757800630218742456338),(993,220455168622608),(994,14647120165776485146642),(995,19608344260406572436241149817239355408),(996,25388696716618210033680388),(997,71333560125763489614766213),(999,3252503),(1002,3219739),(1003,75565944255605904046964893),(1005,130307497607372),(1006,5435834341092132150764012633718788),(1007,3252517),(1009,3252519),(1011,3219755),(1012,3837283095438648746009),(1014,292766963879583761),(1016,14905257468874591666192),(1017,3219773),(1020,3350845),(1022,1787962040972025876),(1023,1126002722790940816),(1025,3219781),(1026,3252549),(1028,3252551),(1029,3285319),(1031,77380661420840772978475182),(1032,4095654622005155168302),(1033,217710416576588),(1034,191871893323852),(1035,3187055),(1036,224307486343244),(1041,3219805),(1042,3219821),(1043,216061149134924),(1044,75566645439072129009442989),(1045,15906586797),(1051,12550824068),(1054,986391133604241540),(1058,990909029164671124),(1064,8707894651364685938852),(1065,4501537034272000925731),(1066,1416263397510015110796392331549878651709440004),(1070,125906229436562),(1074,572022030170857531),(1075,21103969179242167676440714274107015184),(1078,14499618276828831719456),(1079,436884901003075613),(1080,41543364910550968323692925709892993174),(1082,126457260343401),(1086,38552297673995191534375228919312760950),(1088,292768064196681769),(1090,4686004472810408943686),(1099,102263104741439),(1101,619044375591205964699665719446),(1108,95668317429913),(1110,292766414929240105),(1113,73753035317191154129772708),(1114,125357748199465),(1115,8560284664479895593158),(1117,1256574119387324432),(1118,8412670100868289601561),(1119,9408830389920846012573),(1122,8707894651364685750405),(1123,9408695264887715373203),(1126,9408947493956786774206),(1132,8449599696438547857609),(1133,123706736386205),(1134,109958075703367),(1135,9445804950009054306449),(1136,3911115109376611991556),(1137,32989308690468),(1138,9445881510651353235601),(1139,3984965149814423920681),(1140,486445391383207977),(1142,436884902144024605),(1143,9445746397716004733073),(1144,436884902144081945),(1145,584378427639960483573290868876),(1146,32989308690452),(1147,454896551270432809),(1148,1044961022799421613),(1149,84023517447329088113098760),(1150,8449581680390569140357),(1151,454896551270432813),(1152,270245118056177705),(1153,71333560125763489279221905),(1154,21762362033678585266511876),(1155,9003002018649833939091),(1156,9076798002144061595846),(1157,1053966022695551133),(1158,9076798002144061595798),(1159,680108421227929682),(1160,292766964349378585),(1161,572010485164728352),(1162,12148170884),(1163,436900846606229533),(1165,3813556047655863219273580453986451),(1166,9002984002601855647813),(1167,3911115109377417396240),(1168,1004422574141300882),(1169,9445804950007913652393),(1170,16443154516),(1171,9445804952208547520681),(1172,7859114700806403817619),(1173,314473646569893875051563532364),(1174,56631627382820),(1175,436895897662758932),(1176,7859128224799693914259),(1177,572010483352567839),(1178,47834460618772),(1179,69219378967641615043338372),(1180,9003002020299303198868),(1181,3984965149813551734820),(1182,105565599989821),(1183,8560320698775009566884),(1184,1112493574183149722),(1185,8523368657784919367830),(1187,73751411787513495148585108),(1188,9003074085041173471428),(1189,572024229395619902),(1190,499958389490360356),(1193,1022438076189417620),(1194,6044306632224107511002792215199756),(1195,1022374296796299300),(1196,16845856894),(1197,102815948365981),(1198,77380661308241986201305238),(1199,9445881521098324631742),(1200,140200551866512),(1201,1126003273486426285),(1202,9224227823600461521050),(1203,4501537037571811065906),(1204,9003074085041038721187),(1205,436900847075991583),(1206,8707908163813708046537),(1207,9224218816401005338781),(1208,200569258611428190019054280734),(1209,140200350539946),(1210,9445881511201578803369),(1211,1103484724654088333),(1212,69825297104947),(1213,382843355748802580),(1214,531476438915391510),(1216,499958389490360388),(1217,35738288791561),(1218,71032841529075849917472932),(1219,3172993119559591542788),(1220,59380540940324),(1221,35738087759908),(1222,12953460894),(1223,73752592536779443454714057),(1226,8707921674611717644457),(1227,1099007517265797316),(1228,90713736257586),(1229,1108014716520554694),(1230,8560320698775009304709),(1231,1040457422299799716),(1232,73752924596188818204934349),(1233,4648863265240255807504),(1234,121506639339669),(1235,382838957232390169),(1236,981870491076845714),(1237,1040457422434017446),(1238,32439150157865),(1239,554002134774620196),(1240,328785314464317460),(1241,119859250946199),(1242,292766964148076561),(1243,71334187369106840803901597),(1244,292768064599334953),(1248,74357424408490929508909206),(1249,382851052867067929),(1250,66498484090646673965162644),(1251,328785314934104084),(1252,3578997142212260896793),(1254,3837377677627759034388),(1255,436884899660742676),(1256,752158315597078564),(1259,486445941273698372),(1260,50583374045252),(1261,292768064599203865),(1262,14610114065644726239257),(1263,3579051196402905620505),(1264,1099008066954502308),(1265,4353895523839958990921),(1266,50583374045204),(1267,436884902009765917),(1268,2988714853098133372944),(1269,1765436345381347362),(1270,1004422576154566802),(1271,2576123540208551489134684379775000),(1272,292766964148150304),(1273,4353927054535982620742),(1274,4353895527688249614374),(1275,35667149065323534627446819),(1276,414377898989232148),(1277,414377898519330836),(1278,67626139820052),(1279,1697280620209132158980),(1280,454911396825079828),(1281,83015275585556),(1283,4095645585116200509448),(1284,1058452027922145434),(1285,81915763957768),(1287,16443154532),(1288,35667149065323534627414051),(1289,9003002018100078518420),(1290,35738087759892),(1291,1107989973884387367),(1292,9002853380617992962196),(1293,414377898989232157),(1296,1148544913740734662),(1297,531479188164239430),(1298,213857293451268),(1299,66497856833785376866992273),(1300,436896998315434013),(1301,531478088451285062),(1302,131403183644834),(1303,9224471039423098273970),(1304,4990007617582793082266799927664660),(1305,140203236565190),(1306,531472589483319315),(1307,292763115857453088),(1308,531472590490353686),(1309,9076793500193768792262),(1310,1076430138118160446),(1311,131407546130650),(1313,3837377677628765667349),(1315,8560262142083443769353),(1316,9445881512850846253229),(1317,756640475553046560),(1318,1153052360249286801),(1321,436884899660742664),(1322,680083678659026964),(1324,38387305910397901178519568),(1325,9224484530428958957738),(1326,1044961020786090148),(1327,414377898519330841),(1328,65893984296366659362726035),(1329,1058450378654703789),(1330,8670825501388973645981),(1331,1058450378587480221),(1332,1071986469458567338),(1333,999917878962077849),(1335,17248010336),(1336,75565981279679744934830142),(1337,9224227824150619988131),(1339,11879686302),(1340,31435797935126603150729241),(1341,486445941139071012),(1343,8449410519962276364451),(1344,382838957232504857),(1345,8671001142324062691491),(1347,140203706269883),(1348,8781695141208057897161),(1349,4353927054535982620710),(1350,9039706330320982016163),(1351,9003078578194030895252),(1352,218256615301124),(1353,75566940582470409327886514),(1354,8191327264458147430550),(1355,8191345281055680061597),(1356,9039760383413524512922),(1357,314467599985247244518483574800),(1358,136127071276295327127743691988024084791300),(1359,71333523232275341860118673),(1360,9408852908468805566609),(1361,1130524467246309524),(1362,3726571092053426774024),(1363,1049365104208166948),(1364,1067410293070250020),(1365,414377899861377029),(1366,866596112242139759850610229278),(1367,4462669911486872444990746554245260),(1368,4095654622002202001424),(1370,436862909092601864),(1371,436871705521192977),(1372,38387305919409498479771664),(1373,3837377677625947004933),(1374,130857454854307),(1377,4353895527687310065702),(1378,3763460089245669244944),(1379,38387305919409498815537198),(1381,1837526928593756245),(1382,75564874335441879278411949),(1384,887266307975430180),(1386,436895898602283033),(1387,571992890830872617),(1389,4501275802401184702490),(1390,3911115112128210075664),(1391,486445391383273513),(1392,1783495275789672464),(1393,84025030373112846296997906),(1394,270245117720600596),(1395,4990047236500343923828957760905298),(1396,1107989973883478039),(1397,1004367593928802326),(1398,571992890763616281),(1399,9003074084491283243209),(1400,572022027821768727),(1401,436865108451442708),(1402,53332421550100),(1404,465517747122530971192527110292),(1405,7822230224806176006290),(1406,125909316288644),(1407,101553347939359301575114768),(1409,572024230804463647),(1410,3726688208735562776580),(1411,1153061708850094302),(1412,572022030372134943),(1413,2028451431934207563698445750501380),(1414,3136320309993406652420),(1415,84025030373112842538901522),(1416,382841706414252057),(1417,237713202667162534831567568912),(1418,52232909922324),(1419,427877700808679444),(1420,292768063391211537),(1421,35667149065317487313469462),(1422,14462679751585358856222),(1423,292766965087723561),(1425,292766965087592473),(1427,262472305979671137789994565652),(1428,172883715516334502816857256929651169853456),(1429,46734747738132),(1430,328785314866995220),(1432,486447590608248900),(1433,499956736397221924),(1434,481942341511651369),(1435,127008962420909),(1436,53836208575439373411277148594419032068),(1437,166077403320514069659184104464944715677700),(1438,481919248948813850),(1439,1062977070777917636),(1441,4501537039771236974642),(1442,46734680629268),(1443,1098981675319459988),(1444,9002826354621578190995),(1445,436899747496984607),(1447,3837251552646923583513),(1448,571992890763747369),(1449,257511175503540295367609491477),(1451,32040076422538524711157780),(1452,2693517391279308349460),(1453,584378428746742609997659922589),(1454,436884902144073757),(1456,292756517445337105),(1457,314456417347583799656418942992),(1460,283744370790965268),(1461,436883800551792660),(1462,815240603533222034),(1463,99516675235989),(1464,3136275291040301424665),(1465,436884902009765913),(1466,382838957635182617),(1467,9445602264933595349041),(1469,9445746397716005068960),(1470,51682885672982),(1471,1044961019779457187),(1472,9445746397716005101728),(1473,3984965149814021595204),(1474,1044961020786155693),(1475,94562362466345),(1476,572024230268117079),(1477,1022435876964696212),(1478,71334740861516989100040349),(1479,110016271452576415123808300),(1480,495469239077949664570969906485410153136163),(1481,1482816),(1482,70126147119328882098208916),(1483,26295833830209098598187012),(1484,119687567279481713177509904),(1485,125906229436460),(1486,1466500),(1487,1058448727910678691),(1488,3911101602428839280644),(1489,32439150026777),(1490,604183656060523895077528502472),(1491,4381515518200931344485162485579785),(1492,125236539970805682994354307221482377445380),(1493,9224227824150619857043),(1494,9224227823599924519044),(1495,454892702778163205),(1496,8707854107422362206348),(1497,257522661147534504764931063812),(1499,9003002018649834152084),(1500,127008962560169),(1501,125905692565650),(1502,436884902143983641),(1503,572010485164728400),(1504,35667370430758769427931209),(1506,572022031244836955),(1508,4058752127208035762198),(1509,4686026979260921790480),(1510,9002984003701568995421),(1512,531476438915391558),(1514,22971287808256118655918084),(1515,122602056712224),(1516,3837161484503136673800),(1517,292768064196575261),(1518,127006345027734),(1520,29319956398876568391630864),(1524,38387305887873854989656080),(1525,3726625148993387438105),(1526,119990389133784568323022852),(1527,3984965149811873849380),(1528,148568824678609120487421378564),(1529,270245117116522521),(1531,436884902009708561),(1532,1769961385082691605),(1534,4353895523839958917142),(1535,436866207963070472),(1536,270245118056128547),(1537,414379000178384921),(1539,53332622319625),(1541,1148555359906701527),(1542,7564011842069960360093),(1543,896281203341713493),(1544,1108014716520554662),(1545,129208120172745),(1546,14647169687227289714692),(1547,3837377668281373466660),(1548,454917992216961065),(1549,4353900032388126613551),(1551,3763342978062366261264),(1552,14610258206123582955552),(1553,38083487868849825916370953),(1554,436895897461628957),(1555,25390246441303525124358148),(1556,118211795796121),(1557,4686004478308705255474),(1558,454892702778368029),(1559,454892702174224403),(1560,8670816488142069334179),(1561,16845996219),(1562,38387453524891685003911241),(1563,125905424130194),(1564,105557210341405),(1565,954846687443263509),(1567,1108014716453175462),(1568,9445881518899301408958),(1569,117658147291287),(1570,3578997148809330630676),(1571,4686022498754461417503),(1572,572024229798092847),(1573,14646953510047129419780),(1574,98967589724219),(1575,66497856833787026402918545),(1576,604183655912936430039030988932),(1577,128657693253660),(1578,5071211541165059919798140304507026),(1579,1153061708850118843),(1580,71335183677956398759051412),(1581,66497819940297229112336524),(1583,436899746289295377),(1584,122060220711059),(1585,1058471270181019780),(1586,959355791609077892),(1587,117108861280405),(1590,75566534542408513138040986),(1593,9224435015574619676847),(1594,321263278110278280482591764741350387834930),(1595,129208119943341),(1596,66499000599488434212601996),(1597,99517413499026),(1598,15906676954),(1601,328785314934104086),(1602,3173047162755119988752),(1603,8080529691580627828893),(1604,9003069581441411858596),(1605,201763470950416),(1606,436871705521209361),(1607,572024230804963375),(1609,73752924452054386326397076),(1610,454896551270391828),(1611,3984965149813551734804),(1612,8043627189635944628364),(1613,1153052362061488304),(1614,8449599694786998206597),(1615,71334187369106840803950749),(1616,414377900465627161),(1617,3984965149811403948052),(1619,130307497607341),(1620,97311141642272),(1621,684600474036846640),(1622,8043627187986475761804),(1623,465518653890705165458709717090),(1624,1031427131153162388),(1627,3726467505962992566307),(1629,117112149655684),(1630,3984965149811403989012),(1632,15089724916209562255388),(1633,1026932878649893029),(1634,571992890763812896),(1635,3726625153942532038681),(1636,128657692196892),(1637,8449599696438547783828),(1638,129205166456876),(1639,15906676780),(1640,121510732398620),(1641,382835108740366361),(1644,8302034752697527656605),(1645,1031445275377049801),(1646,81917173448740),(1648,1783505175555088447),(1649,3579051192005664382998),(1650,105563585749045),(1652,105564659490869),(1654,8560329707623531749549),(1655,866596112242180292797012377630),(1656,15053110669932885622814),(1657,140204578652364),(1658,1277940373854844526293606509707268),(1660,81915763957782),(1661,283744370790965256),(1662,140203772854416),(1663,9445881521099733917840),(1665,9408947497255791378619),(1670,1148555359436939479),(1671,75566940623002805772632227),(1672,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481075,get4 s2481075 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481075 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd423d0c3b31201 0x104a3e9ca91041e 0x2eba403c1bb076e 0x2442f5480d81ba) (w 0x196a425c1c3082e 0x196e20b85eb05be 0x27ca434c5b712d5 0xa4416848738cc6)) (q (w 0xb7c58181c490f3 0x5c243dc413011a 0x1f2062c419018a 0x1d9c28641718516) (w 0x2c32286c7270ed2 0x32442c48878416 0x18cc00f8b05185e 0x19c410e8ca30c6e))) (q (q (w 0x127e24f84a2911b 0x128e3ac85af0ef5 0x224e3bc868f1025 0x1140388b0f180d) (w 0x10bc3d187b30f9a 0xcbc1988cc71386 0x1d5c41340718e1e 0x11431687b30e22)) (q (w 0x2c3244eccc71386 0x260c44e8707188e 0x20340e08ce30a3a 0x228606a83550426) (w 0x18b460387730e21 0xf6c58689c3113a 0x20341aa82131142 0x354671851d00e2)))) (q (q (q (w 0x2214571462d8382 0x10cc23384650bd2 0x1e8c51287cd1002 0xcbc19889c30032) (w 0x9ac03887738e1e 0x2a044d38ce30832 0x2fc2406c1c10a3a 0x1de2442c089002e)) (q (w 0x2b84449489d8cb6 0x223401d80351522 0x1624384877300e2 0x49c4e78a5f06aa) (w 0x1c606a8af50382 0x328443487071139 0x333c54f47738382 0x26da446c8d10ffe))) (q (q (w 0x23444468c330d8a 0x9ac3b985890c5a 0xecc1d38cab05fe 0x35457a81c1024e) (w 0x82c4824773840e 0x17ac58684670116 0x5c06a8ca10a0a 0xec0208a9c911b)) (q (w 0x224e00b80d5043a 0x7c408484d90e21 0x1f3c3ef8229000a 0xf641ed8ae11796) (w 0x30cc34388b283e3 0x1ffc45c87250e2a 0x23440f8807f007a 0x1624449887f0c5a))))) (q (q (q (q (w 0x1dcc1ed83d9111a 0x81c57a89cf0766 0x49c03880170696 0xc6c46781c101aa) (w 0x2c42d8ce519d2 0x20342c489f880e3 0x1c4467885b01aa 0x13fa038c8c10016)) (q (w 0x14120f8c869161a 0x160c4fd4229885a 0x1e9c41685908697 0x1dce01a81268c5b) (w 0x10ca3efc4cd0de9 0x4242d989350932 0x2a7a002cb0b000a 0x1c94406c7ff0646))) (q (q (w 0x2a443e28710911b 0x22762178a908f8b 0x19321ddc7f50775 0x1c445748a185ce) (w 0x228e19a88fa80e3 0x13f45fc870b13ed 0x11ba453c66b0a0a 0x10433a8c4509f6)) (q (w 0x4245fc81209157 0xcd409d82e50666 0xc455c88670d2a 0x1ea43e787bf0b66) (w 0x7042db87c30fb2 0xc1c55242e58ef2 0x1ef43ab86cc866b 0x130440e881b104e)))) (q (q (q (w 0xef43fc88188d9b 0x1fe63ad87570eb2 0x229a275c70709d6 0x121c24b84bd08aa) (w 0x228a25ec7bf0d9a 0x10456383bd0d2a 0x20243e787f3097a 0x196c16f812b0f7e)) (q (w 0x105c20984eb0ef2 0x17ac434884b0062 0x4ae0e085e70b66 0x2d1409384670d99) (w 0x17ac42580cf125e 0x704018812b10d2 0xc3c02084c08063 0x7e2095c7af1042))) (q (q (w 0xa0c27e870f0e16 0x4ac1348487092e 0x49420c8bf9061e 0x1fac08483bd139e) (w 0x1d43df87cf0fee 0xf6c1eb8ae10f86 0x16cc2f5810307b2 0x1f32141c1c10bce)) (q (w 0x106408483bd0fe6 0xa0c0458091024a 0x17ac08183db07ae 0xa0e0e085e70b66) (w 0x49c084808b1175 0x16cc14180cf0242 0x70408185e70bd6 0x7d4388408b87b6)))))) (q (q (q (q (q (w 0x9c448f8bf90d2a 0x130409587770cea 0x1efc2c285890bbe 0x4ae27b87af1042) (w 0x2f52141c0af0e21 0xd400240138026 0x13ae3558326897b 0x9d4174866b1561)) (q (w 0x2c9c4fe44f784da 0x1d6427b811f0cb7 0x1dec3be87070eae 0xc42c487f889ef) (w 0x1b3624d85ea8d2b 0xc41de858905c9 0x1dec2db87c30fee 0x2ef418683050d2a))) (q (q (w 0x162c01842e591e2 0x2ef2018c87f05ca 0x216c018887f060e 0x2f2a018c00b00e2) (w 0x285a172c7f917ee 0x1ffc13680ff0e3a 0x1f0c03f803b191a 0xf4420383bd0fee)) (q (w 0x4ac4e384c08d2b 0x223447c412b8b12 0x234466782410d06 0x2bc08447eb911e) (w 0x13ec27a89cf0e22 0x1fac33886130c6a 0x22ac2f488b90b66 0x1ebc3e788210256)))) (q (q (q (w 0x2fdc20c8ae1123e 0x161419b82e50d2a 0x21ac04588a50b12 0xf641ed83d7111e) (w 0x320c260412b8382 0x1ebc3e788210212 0xb961ec83db15c2 0x21fc095858b0115)) (q (w 0xadc13d839c8117 0x125424d849d1866 0x17ac2f385b305ca 0xc1c0e083d10206) (w 0x10433a82748257 0x3c088847a856f 0xcdc5a382450466 0x12f409342e58e6a))) (q (q (w 0x234417280bd139e 0x19c459a42e58382 0x17a42d988c905ca 0x4ac2c48acb0982) (w 0x1ebc40287cf1042 0xf641ed83d115c2 0xcdc1eb88a50382 0xb963a888d28257)) (q (w 0x944335849d86c6 0x3234136827501fe 0x21ac15b812b0076 0xcdc20c83a7076e) (w 0x21fc18381c107a2 0x2264018885b0116 0x22641b3800b00e2 0x44429c403180e2))))) (q (q (q (q (w 0x1b0437d408b89da 0x12f612186808257 0x1b92340c0d30ee5 0x23e437a82cf0512) (w 0x1cb447c46958d82 0x13cc01846e582b2 0x112a018c76d080a 0x2c42d40298052)) (q (w 0x162c0f84773880a 0x1410c820d077a 0x20143e787f30832 0x49c57087bf04d6) (w 0xf5c4e389cf156e 0x70434083db07b2 0x1e9c67087fe800b 0x234410c820d111e))) (q (q (w 0xf141af87150e6a 0x2f406780c310d6 0xce41038681000a 0x1dcc27980710382) (w 0x163b68031080a 0x140f8c36710fd 0x21aa002c3d7114a 0x1db43b947eb96da)) (q (w 0x1fd458483bc8ee7 0x8345fc87a70f7e 0x30c19b815911a2 0x223c09380bd019e) (w 0xc14153826b061a 0x104c1d38bbd0d02 0x101427980710382 0x1dcc00280310eda)))) (q (q (q (w 0x13cc038889903e2 0x25a2002c76d080a 0x6f43df40318466 0x1dce16f830e80e3) (w 0x2292002c005119d 0x137409e47f5871a 0x13644f1456b8ad6 0x43c09f80ba8fef)) (q (w 0x104c0c481309043 0x1d9c249413195ae 0x165c2cf81898cba 0x65c3b481888cbb) (w 0x269a425c06d00ca 0x219e3f68a8116c6 0x124a446c0211521 0x5e23ebcc330fae))) (q (q (w 0x5ea451c1450cba 0x28c3d348a791b6 0x21ac07287ea9157 0x22ce0d589dc8fd7) (w 0x286245dca891171 0x13bc54b48c3847e 0x11e02380a089df 0x1a4e31a8693171d)) (q (w 0x2592038c1ab00e1 0x21c619b88711886 0x2d1a465cae90249 0x4c43bd48d58e6a) (w 0x1f5c2cf89c491d7 0x256c53187eb11f3 0x241643583c50672 0x299c1e380eb11f1))))))) (q (q (q (q (q (q (w 0x27bc0ea888f12b6 0xf4443585dd10b6 0x224c1aa48f9867e 0x2b84340851d1522) (w 0x3544338b610812 0x35c1ec83db11f2 0x196e383865a90cf 0x247a48cc7570eb2)) (q (w 0x482497cb17162a 0x2f2a4a2c1b3019e 0x6cc5ed494f9656 0x1c1e383894e92a3) (w 0x1f24a7c1b70831 0xcc41a949698226 0x140a064c0c912d7 0x12c428345038e16))) (q (q (w 0x25fe2798cd08a0f 0x16fa312c7510c49 0x1d2c46645bf8e9a 0x1cee19f873a919b) (w 0xc249ec4051279 0x1d4c04540318e6a 0x260e33b8cec8117 0x14224c8c74d1a05)) (q (w 0xf1c0c445098e66 0x12ae1e184aa8313 0x25ba4c9c74713e9 0x1d1c3fb496f867e) (w 0x20861a188208fef 0x11ea32ec3c70cb9 0x1bf43b7447b868e 0x1dbe1e388a28dfb)))) (q (q (q (w 0x1942451c74d19fd 0xf1c48d46518ea2 0x226e1a0889a9237 0x2ffa009c0810025) (w 0x1d1c3364081820a 0x5b60b68c748cdb 0x3120b3c07702cd 0x1ccc32840c5876a)) (q (w 0x24ee337893a8ca3 0x2e5a0b3c48d02cd 0x25140d8826f041a 0x2e402d41b1819e) (w 0x10401d8ac480b7 0x18a205cca39024a 0x3212355c6ab0406 0xd8a0c5c18b015a))) (q (q (w 0x21aa3a8c75104b6 0x16640c449bb878a 0xf6454d49bd8b42 0xa141988c2a937f) (w 0x9643f087e70f46 0x96602482e103e6 0x3a003c007020d 0x18e43128107805e)) (q (w 0xb8630e867713c2 0x253a312c0ef0a29 0x1124312494f861a 0x271630f8c888c4b) (w 0x272e26486c31719 0x223a4e7c02d18c9 0x3d40bf49d398f6 0x1f5c41589b693ab))))) (q (q (q (q (w 0x273c28b49dd990e 0x185e30b864a939f 0x1cc24f7c7691a21 0x1afc31c49f38ed2) (w 0x2816129827093eb 0x28363de881b0985 0x229e144806d114d 0x18f250ec7671525)) (q (w 0xfe453b4a1f8d7e 0x291602083349483 0x217a527c0bd11a9 0x220a1e1c3c50786) (w 0xf0e1e18861078e 0x27da42fc4370925 0x1264260488388aa 0xda442d49f78bd2))) (q (q (w 0x11ce10e847294a3 0x24ae4138b1d1255 0x219a52bc36f10fd 0x11ca536c87f0ce2) (w 0xf3610e80d7079a 0x1014005800510b1 0x2262005c73d0eda 0x2c1b78a5114da)) (q (w 0x23441eb88a510b6 0x35c52b44739182 0x2262536c85b009a 0x21e42494a7594a2) (w 0x5042cf882b14ee 0x1a40ba817f0292 0x256c075876f001e 0x21ac44781d5078e)))) (q (q (q (w 0x2c53a8a571102 0x21e6536885b08e6 0x22943ad887b0ef1 0x21e4026831b0822) (w 0x11cc00585dd080a 0x11ce536885b0e7a 0x1c0a43cc6890df1 0x1acc318470381b6)) (q (w 0x21ee3828bcb085a 0x3a536c3b51131 0x10e450f4a7d8ede 0x8861108356943f) (w 0xdbc42d4a8581ba 0x19ac06e82589527 0xacc1ab870d0e1e 0x85448088f904da))) (q (q (w 0x21c0e288990106 0x104445283db14a2 0x177420c8b5115ae 0x2a4c43f83070016) (w 0x96606b8a74838b 0x716549887f038a 0x3ac330844714f9 0x256c19f88f90fae)) (q (w 0x229444c8a67078e 0x11cc1e883d714a2 0x2c42d886b03aa 0x22644cc880c84db) (w 0x1d543ad8369114a 0x9b409888eb12f2 0x216c00585dd10d6 0x333c549887f0e7a)))))) (q (q (q (q (q (w 0x35c0e2888f08e6 0x2a4c43f83691132 0x12c4014400b90b6 0xc7416a8a5d0053) (w 0xe6434286c10472 0x2c4a098c3a710fe 0x1dec4698b171892 0x142ee83d70eb6)) (q (w 0x69c4e341c58e7a 0x85c3418003113e 0x3cc5b7862116fe 0x2f45b081c510c6) (w 0x1b0459b824111aa 0x1cd41d384f3022e 0x256c3f541c5895a 0x85e43581c51962))) (q (q (w 0x293a136ca41025d 0x102415b89c7040e 0x223a258c3a7080e 0x16a46194863842e) (w 0x25c0ba489f8e4a 0x28b403e88db0dea 0x2eac1d1896f05e6 0x2354122800f028a)) (q (w 0x21ac19c80310fd6 0x1cd444f8683099e 0x5e4323863e8063 0xa6446d86210466) (w 0xe8c1e882f314e2 0x1ae42cb8149190e 0x1a0c44f803118fa 0xc643583390e6a)))) (q (q (q (w 0x1de43bd82e91625 0x6f446a80bd1232 0x9cc20b82070356 0x19d402084b1056e) (w 0x218c18380311172 0x142ee81c5042e 0x9b204bc73d074e 0x1a0c44f86950e3e)) (q (w 0x22e459b8241099e 0x2294667888f01fe 0xeb41db894516e2 0x143b68265012e) (w 0x25e39a873d074e 0xe9c5bf87eb0dc9 0x25c0f841c5895a 0x1ffc0ec8c4e812f))) (q (q (w 0x270c21089cb1866 0x3c2c1870f028a 0x81c12189fb06aa 0x85e06a895b074e) (w 0x62446485830299 0x10e449a8505001e 0x1a0c52e84210882 0x281c589414d92b6)) (q (w 0x6ac20687790ef6 0x19d402089c710ce 0x246410b814d1172 0x21ac44c80d516c2) (w 0x24f439e80050bba 0x203210bc0970732 0x10e400781890ed2 0x1b043418a5d0882))))) (q (q (q (q (w 0x3392136c86112b6 0x8e413680d5029a 0x29b410b813110fe 0x101404b893d0732) (w 0x25e39e800509e6 0x1dec27a868f16ad 0x24644fd8ca30ef2 0x35410e886714f2)) (q (w 0x177446888990ce2 0x24f404b873d000a 0x2cac217862c8263 0xd54387832f1386) (w 0x124a0a6c0d513f6 0xb3c606829109de 0x16ac58a814d040e 0x1f2c00780a301aa))) (q (q (w 0x29820a6c95b063a 0xf44643839b114e 0x51432e814d0ef6 0xc743e5800f068e) (w 0x177406a891912b6 0x184c5f6882c829b 0x2cac5ab842f0b22 0x1dec53889c31942)) (q (w 0x321a10bc55d01aa 0x1da410b83d1067e 0x53441585970292 0x35467288d11232) (w 0x10141cc887f1132 0xe9c39e80050bba 0x29b449e8131012e 0x1a411f854a8263)))) (q (q (q (w 0xec1868274829b 0x316c0368188842f 0x1036072847a84db 0x14b2258c2071259) (w 0x5f40bc806d00ca 0x5140a6800e89df 0xce43f584ef0282 0x212c3b744f592b6)) (q (w 0x14b619c80e518b6 0x13d609883a709e9 0xa241af88db15f1 0xce44b2839b0e2a) (w 0xa4403482d28a97 0x256c2498c7b001e 0x13d42cb859f0cba 0x1cf409883a7000a))) (q (q (w 0x24ac06180b289eb 0x1c2c3098611160a 0x52427740b38e1a 0xce43f584930b2e) (w 0x13d435d86c312b6 0x1cf409883a7000a 0x18b63b38c6c89eb 0x1dca059c0b30505)) (q (w 0x13d44354647962e 0x1a5613281f089eb 0x48430884dd0505 0x1cf45fc89bf0f4e) (w 0xf6c1ec87bf15c2 0x1c4426d891e8507 0x185434d81f50d66 0xf64204887b0506)))))))) (q (q (q (q (q (q (q (w 0x9bc59a8abb07b6 0x19c410c82750076 0x2c4a360c3070e7a 0x6ac27b87791666) (w 0x1b045a984171232 0xc1c10c82750076 0x1cf400285dd0ce2 0x25c468888f03e2)) (q (w 0x117a27ac4f50262 0x19f4300847f0116 0x11fe26786f50dee 0x5c2028c0510141) (w 0x124c00786ad1042 0x167c03480651056 0x5c630d81750b2e 0x1b441588290925))) (q (q (w 0x1bda27bc17d0b02 0x17f42fd86c19056 0x236c53b84f70b2e 0x1c5438c81710396) (w 0x2cea0b8cb470e2e 0x132c4ec85b9084e 0x2ec08888c909b2 0xb0c249868d14d2)) (q (w 0x160c2cb859f0592 0x1cf4279861b02ea 0x21fc33888a50eb6 0x3212161c0a3040e) (w 0x11ac092852315e2 0x11fa27bc4270082 0xb26164806d089e 0x5f42cb85fd0d81)))) (q (q (q (w 0x13dc45c84cf0592 0x105c02a8a77061a 0xb0c0d381d90396 0x8fc59980a3067a) (w 0x1fac0b8820718f6 0xe9c00284f3022e 0x1de436484ad0262 0x1d6c1eb877b0b56)) (q (w 0x19c455d84f5114a 0x1cf404b88d110fe 0x5cc38a8b4680ab 0xa3c31382d30d5a) (w 0x165c2cf882b0926 0x9745464171845e 0xa1c166816f168e 0xc0e588db14ee))) (q (q (w 0x154117833b02e2 0x14279811710fe 0x1b242568131074e 0x22943ad83d70ef2) (w 0x4c434a873d09ea 0x94408f827280ab 0x674387836316ae 0xbfc53b838f082e)) (q (w 0x1a3413d871b0e26 0x124c1698b4705aa 0x5ac0b4882b1366 0x142ee85970b3e) (w 0x1dec2568131074e 0x22943ad873d07ae 0x19c402a813509ea 0x5a604b88d110fe))))) (q (q (q (q (w 0x29ec07f826b0249 0xbc4179838f06c6 0x1c6c38986af04f6 0x29dc5a382d5059a) (w 0x5940b188db082e 0x5a400181a70396 0x13cc08b887f0ce2 0x1cf409883a7000a)) (q (w 0xf5c04b88d1095a 0x4d427a88a50eb6 0x1a54098416380aa 0x1ada0b1c16302d3) (w 0x18d43d6842d1086 0x1c341998a7b0d1a 0xa7c2cf816d0926 0x12da0b5c1470146))) (q (q (w 0x124c38684c915a2 0xb4413d828b071e 0x5ac001816511b6 0x20ac53b86711576) (w 0x8d40a3813f10fe 0x4d40b1820718f6 0x22941eb875b00aa 0x13cc08b84ad11a2)) (q (w 0x25c1d3873d000a 0x15643584f50262 0x19f4464854710f9 0xd8c12882630362) (w 0x1c943938289051a 0x25944a0839b0e0e 0xf441ed83d9080e 0x251407f83a7000a)))) (q (q (q (w 0x229419c83b7111e 0x6cc3408131075a 0x234433880cf16c2 0x21fc5b888b9012e) (w 0x24ba0b1c0550e7a 0x2d843bc877b129a 0x1cf433889cd085a 0x1d64245863282d7)) (q (w 0x10b40b587050eae 0x105c1358305139a 0x33c0d98127076e 0x25c02a88d10ce2) (w 0x23242a3894282d7 0xd8c09782510362 0x1438987150e32 0xce44a280ff074e))) (q (q (w 0x1a0409883ad114a 0x25c46886710366 0xf4439e8b711172 0x21fc0b5840707b2) (w 0x52c249416d80aa 0x9c16a843b14ee 0x1e9c58680b2804f 0x140434d855d085a)) (q (w 0x3212059c6af1056 0x9c2c1810313ca 0x286405a80fb0166 0x1c1c09a8a6302da) (w 0xf6c1ec8ae102c6 0x22e4267816b07a2 0x2dc43408b610ce2 0x1774279811710fe)))))) (q (q (q (q (q (w 0x54c09883a7000a 0x1cf406781b3128a 0x25c46883ad114a 0x9e02a83b7111e) (w 0x1cf43bc86470ef5 0xd8c12982e48167 0x9bc38382510506 0xf441ed83d9080e)) (q (w 0x2d84338816b040e 0x5a443f80270d02 0x25c45288d10672 0x33c0d983ad0262) (w 0x9e02a894501fe 0x2ca202ac215134d 0x26d204bc73d1232 0x4f205acae11166))) (q (q (w 0x17c2c3815b015a 0x1edc3e187d91752 0x15ac0ae405f8f7a 0x17a056c58f1656) (w 0x2b44a289f10d02 0x49c04487c30fb2 0x104c1ed83d90832 0x7c401381b3019e)) (q (w 0x2b663d89dc80bf 0x21ac447840d14ce 0x3ee1a483c30672 0xddc02f812101fe) (w 0x9c20c82ff07a2 0x152c05b80ac8207 0x21ac44780fb14ce 0x2b61a483c30672)))) (q (q (q (w 0x2b207dcb050c69 0x106417f8103017a 0x9c1bb805f07a2 0x223a056c73d000a) (w 0x2b40d38103920a 0xddc02f873d000a 0x9c52540ad87a2 0x82434c82848263)) (q (w 0x255209ac2bb0572 0x864159826f03e6 0x4d434786b50ce2 0x48c49a8c84826b) (w 0x17400980010036 0x220c3d14013826a 0x19ac64280731362 0x1b4438584dd09b2))) (q (q (w 0x1ddc00984871656 0x1ee439e89191626 0x1d442687e7104a 0x22e401888d08027) (w 0x8241bf82b70ce2 0x2024009811f17f2 0x21fc4598071078a 0x9c00285dd10d6)) (q (w 0xf6c1bb805f0e7a 0x102c0de829f07b2 0x4e1b380ad0262 0x147200dc88d134d) (w 0x2fc445984190112 0x25ec19780210036 0x226406a89a71502 0xf640098031804e))))) (q (q (q (q (w 0x2aa40a6401387b6 0xfe4338820d0c2a 0x1dbc08188d1001e 0x34c3d38cb112b6) (w 0x22cc44780bd0186 0x21fc56b8307012e 0x177443583c50d2a 0x69c208808d000a)) (q (w 0x4c20981ab0366 0x2ca02ec0270e7a 0x35418283031232 0x6ac02e88990062) (w 0x1044209808d0366 0x9c00285dd0026 0xc644b80138e7a 0x1f5419985690711))) (q (q (w 0x1c406180d30f4e 0x1dec16f80971166 0x1774452875b0ef2 0x10440468013000a) (w 0xc420981ab0366 0x257a002c0270e7a 0x22243b280138f2a 0x1062013c8911116)) (q (w 0x1aa4193403185ba 0x1842f7817e80bb 0x17e543878b01e6 0x1cd4079824506bd) (w 0x17402f800e812f 0x1d342df889b00fa 0x5045d5839d1116 0x248202fc339073e)))) (q (q (q (w 0x2b63a68a8703d2 0x16fc17888db00bd 0xe7c013851f1886 0x9e19c83a7073a) (w 0x174202fc6c30299 0x167c0c140b381e6 0xa5424988db00fa 0xc5c02841318526)) (q (w 0x1e2c2e68cfc80a3 0x270209ac7950f1a 0x172438e872712ba 0x236c2cf88ee827b) (w 0x58e1e78c9e82bb 0x190c30486dd11b5 0x4ec13f8ada82d3 0x1afc345413b97f2))) (q (q (w 0xbb41308c9b0dee 0x13242ac860d11b6 0x29dc0b1416b8b3e 0x167c0b441638d86) (w 0x1e542e481698992 0x63c0c98b7c82db 0x5c60c38b6882df 0xdd20b9c19300dd)) (q (w 0x22920c1c33f0ea2 0x257c464419d8eca 0x8a20d8c19d0f2a 0xc44d142098b12) (w 0x7c40e08b6116d6 0xc644c88cf000a 0x223c415814d1759 0xd9c43f8419060e))))))) (q (q (q (q (q (q (w 0x21ac1e28c8712de 0x226446781c1067e 0x6741e88031019e 0xc61e881b1114a) (w 0x23241e88013119d 0x223c41588f28363 0x19c20c82ff060e 0x1e42e786d70926)) (q (w 0x1d2c451878d0f16 0xb3c17e882a8453 0xd8c5ee84230402 0x3c05e8a030e96) (w 0x31ec19b80b306be 0xb3435d829c846b 0x1b9c466426185aa 0x30c40ff8493059e))) (q (q (w 0x984034806d001e 0x3c357814c84c3 0x4845fc81eb0d36 0x9841b180ff0226) (w 0x8d439a88d10ce2 0x21fc19b874b18f6 0x185434981f8829b 0x2fe4199869b041a)) (q (w 0x234412886710242 0x444642815906c6 0x21040a680a301ca 0xc1c03a87bf111e) (w 0xddc1e882ff061a 0x23243a583d507a6 0x186a0a6c87f066e 0x8a20f2c1e50b4a)))) (q (q (q (w 0x223c0f283cf029a 0xd9c43f8419060e 0xf442798405022e 0x6c40e085dd1192) (w 0x53644c803106ee 0x1b640678a030279 0x5b43ca864310d6 0x1d8c3b084930b92)) (q (w 0x4a414e8362827b 0x2d6c3f581111042 0x54c1e7823500da 0x223c415813d03ca) (w 0x45c20c82ff060e 0x1d2c1e884f3080a 0x124c3938715066e 0x4a643f87630ec2))) (q (q (w 0x21ac09ec59f119d 0x6cc0e0861b0363 0x45c1b38129034e 0x1d8c3b0849309e6) (w 0x2264464814d06ee 0x136c27f40318062 0x5360598bac8253 0x98c100800d18a9)) (q (w 0x2df407f836303cb 0x19c550855900a2 0x1b5c36c84930b3e 0x1e343c58c410b56) (w 0x1e403b81d909a6 0x147c27981350f2a 0xe0c65b40518e9a 0x56410388d110a6))))) (q (q (q (q (w 0x7ac19987eb06be 0x268c4478b97079e 0x9445fb83070d02 0x1407f836303e2) (w 0xcdc3a084d907a2 0x80616e81c102a6 0x8a624188dd11a5 0x1e4c37486ed0db2)) (q (w 0x16ac22880330f1a 0x8045be8a39024a 0x155c0e0816f0832 0x13cc08b8051119e) (w 0x1d343a0851f07a2 0xd9c0f24263866e 0x1b6429380ff06c6 0x1e343c58c410b56))) (q (q (w 0x147c09a879500f2 0x233a0f2c3370e9a 0x98c43581e515aa 0x1d0426c83d109e6) (w 0x864338826e83cb 0x16a444788d1060e 0x94414e816b02c6 0xcdc1b181f106ce)) (q (w 0x16ac3c185cd0372 0x147c279879502d2 0x1d94392874d0e82 0x58e3b087630926) (w 0x247c3df87d50275 0x4942d680c30112 0x10641008b7d0242 0x54c0b188cf0382)))) (q (q (q (w 0x1d543a683d1022e 0x12540ce83d507a6 0x7943b087630926 0x10cc4298b968277) (w 0x200c5b880cb126a 0x1d0426c8b610f7e 0xf4c0f880cf0366 0x21ac4a2849507aa)) (q (w 0x1d840ce84930276 0x4ee0f287550ec6 0x1b2436c8a8b11a5 0x2e5c3ae885282d3) (w 0x161416e891f1346 0x70424c85e70832 0x16ac3ca87ed119e 0x2aec0b487930f16))) (q (q (w 0xd8c0f882510ce2 0xf4400280ff031e 0xcdc3a6874109b2 0x4ec39a88d10e2a) (w 0x1e342d5897c82d7 0xcc11441b98e82 0x1ba437686d908a2 0x7043c98a39024a)) (q (w 0x2df446785570b56 0x1c540b581b90f2a 0xf4427981170276 0x22643a687410a3e) (w 0x160c00140318062 0x179c0cc896f0277 0x5320b5c5ab0bae 0x115430b414d8672)))))) (q (q (q (q (q (w 0x207c40e8809104e 0x19ac1c080410982 0x161419b836710fe 0x1fc24a85e70bd2) (w 0x234c03e84930e7e 0x233c36c86dd0dae 0x17542e785ab12be 0x1d2c3c586c90f1a)) (q (w 0x102420383d11192 0x13ec133892c8373 0x3fc0f88121024a 0x5a42f3825106c6) (w 0x1b64469873f0cc6 0x6e401841e587a2 0x14c439841b99132 0x8061ce889b0406))) (q (q (w 0x22e4137852f142d 0x81c46882b70ce2 0xd7c04b8023005e 0x12e410087eb001e) (w 0x1d2c3c985ab0bd2 0xcdc1b3887f02a6 0x33e41af4097918e 0x28b41b181fd01fe)) (q (w 0xe740a6809700ba 0x2a9a04bc3370e96 0xd8c10386f504a2 0x17a40888b490972) (w 0x17544158a77046a 0x1d2c3c988cd0b56 0x80619b836710fe 0x3427686290e61)))) (q (q (q (w 0x1bbc36b81c5046a 0x12b410086d90dd2 0x1d2c3ca88cf012e 0xe9c19b836702a6) (w 0x25e204840707a2 0x198c33788bb11a5 0x2cd41de42018cc2 0x130440e87f310da)) (q (w 0x21fc1c080410076 0x101c1e8837706ce 0x10242f484991132 0x8d601d89e88453) (w 0xf540f883810082 0x17a411488a507a6 0x16ac2e488cf0932 0x101c1e887930402))) (q (q (w 0x1c5c0a9874b0812 0x25c39a88d10e36 0x226401888c90372 0x167c1ae817e8403) (w 0x1aa43eb82f511b6 0xb9c0b442298e36 0x64c39f86631346 0x233c36c81e511a6)) (q (w 0x1f403f80670452 0x25bc35482f50fae 0xf440028377073a 0x5a639a88d10e36) (w 0xd6c1b1882104c1 0x1944b4807d06ba 0x1bbc36e86d711e6 0x8040b484ad0dce))))) (q (q (q (q (w 0x6e404b871b0e32 0xc420483a707a2 0x25e464874b1132 0x16ac2e48917119d) (w 0x796501812e8373 0x48407f8367025d 0x22940dc87930db2 0x25c43583ad019e)) (q (w 0xc420483a707a2 0x25e464874b1132 0x1d843b1816d0925 0x19c40e288d08373) (w 0x130455642018cc2 0x1ef43d7881b1072 0x8041c080410076 0x21ac0f881b9119e))) (q (q (w 0xeb41e983d5092a 0x1d8c3b0819d0926 0x1d2c04b87290eca 0x101c1e880051192) (w 0x25e44c80310812 0x16c1b184eb1321 0xe741cf814d1886 0x14202dc3370e9a)) (q (w 0x5361e88117066e 0x9bc46d82190205 0x7c412882f10ce2 0xe741cf8c4306c6) (w 0xec5cb410382a6 0x1a0433880b90702 0x1c44308836710fe 0xdf41bc83d310a6)))) (q (q (q (w 0x234408181b9914a 0x53438d87130e6a 0x101c1d383d1022e 0x5bc26c851f0812) (w 0xc8c472414d8e82 0x2dc445c8795026a 0xd8c0f883670846 0x3fc19c839d0e9a)) (q (w 0xedc4a288a5111e 0xf440a6886b075a 0x15dc0b5414d874e 0x71409988d282d7) (w 0x1e343c986d90dd2 0x7c4307873102d6 0x22941be83790e22 0x45c3a6833700b6))) (q (q (w 0x10241d383d109e6 0x233c56a886b0a3e 0x4ce3a084d9029a 0x25bc2eb81690f25) (w 0x1c4c38d83d1190e 0x1c4c39a88d10372 0x2b5443581330e36 0x1d040b7814d119e)) (q (w 0x102420383a707a2 0x136428f88990062 0x2e5c05c4133812e 0x16a446888530c22) (w 0xe04020803b1172 0xf4c20383d10402 0xde43a0871107aa 0xeb40f8868109b2))))))))) (q (q (q (q (q (q (q (q (w 0x1d840ce84930812 0x1c743aa87650ec6 0x4cc39287290e2a 0xc60188899012e) (w 0x25e2e08b2b15fd 0x2e646483d10025 0x5c4099cc230a39 0xd4c20c832d05ba)) (q (w 0x1405c88cf0382 0x303205cc03101aa 0x298c3eb8375046e 0xe9c18d8ce9175a) (w 0xd241e88405022e 0x1fdc3178432829b 0x3fc0c188d30c9a 0x7042c8855f16fa))) (q (q (w 0xbac17382dd0832 0x1fec416880107c6 0x2cac010801b144a 0xcc445289a712f6) (w 0x27e4386832d065e 0x14202811706a6 0x13640b9834907a2 0x2e401880d50092)) (q (w 0x6e0188153029a 0x244419682dd0265 0x5cc0d9800506a6 0x2e406a804909b2) (w 0x101400d8ce510d6 0x24f41a9401b8062 0xd2400d832b067e 0x23d200dc03101aa)))) (q (q (q (w 0x6c3b2819d127a 0x6e01880d50692 0x29dc2668167136d 0xa2403e8c871056) (w 0xc61cf8141073a 0xdd413c82770df5 0x88c5f740b986c6 0x48455b8c848267)) (q (w 0x1400d88d6829b 0x59e36b84928037 0x1b5c249859f1701 0x6c47841698f12) (w 0x5be3ca88ce82d7 0x104a0b9c8f1119d 0x5b467941838036 0x5b63a5895f1882))) (q (q (w 0x6e65bd85590c0d 0x5a20e2c68911bd 0x19c55741698ec2 0x3a114c48d0b3e) (w 0x5a424942379756 0x236c001815d0b2e 0x5b420083fb0f1e 0x5cc2e4874d0f2a)) (q (w 0x5a600d84f3022e 0x58e19b816300a1 0x134c2cb8a490925 0x1e3c114c2290006) (w 0x223c0b1840307f6 0x10440d382ff060e 0x7c427987950826 0x5a4464801b022e))))) (q (q (q (q (w 0x6c435817303e2 0x1afc34186f082c7 0x223c4dc81f082d3 0x21ac1e283cf114a) (w 0x14b20b1c01b02c6 0x302a130c1450cba 0x17243b28cd902ce 0x1440b688c882cf)) (q (w 0xcb40ce88a507f6 0x45c54087950656 0x58c43581731132 0x1d7c32d40518036) (w 0x6cc0c141638eba 0x4d2028c05102db 0x103a09ac74d0f1e 0x277c43f417385fe))) (q (q (w 0x57448586088307 0x3fc4a2886b03b2 0x198c32584510a7e 0x1b74269873f0c22) (w 0x4d458388d30d92 0x1e542e48d0d1816 0x9de0b588ce84c7 0x1c6438a871304c6)) (q (w 0x98e028873511a2 0x9e61fd8b111149 0x1c5438987950f1a 0x98c02888990b92) (w 0x9545cb426384ee 0x193213bc37f04e6 0x1c4c38d852715d2 0x1e343c585ab0d92)))) (q (q (q (w 0x226213dc7150e26 0x98c4644283941e 0xa0e1418050850b 0x21fc207811d04ed) (w 0x1e1c5cb81c51836 0x236c42981b915d6 0x1fc0b6886b02c6 0x45c45288b9026a)) (q (w 0x5ac38a801b09e6 0x9ec1fd840104c6 0x28043ca84d90c22 0x24d421789e50b06) (w 0xa0c3a080510cc6 0x7b44964163850a 0x209c369842d0c9a 0x214c427875d0ebe))) (q (q (w 0x4145cb87af0f7e 0x1844331874109b2 0x6e40ae890a82db 0x6e646d8795160e) (w 0x4640b68c1b081d 0x4d403f81b915d6 0x13cc08b88a510d6 0x1c54389801b000a)) (q (w 0x9ec1fd840104c6 0x1e5426c86630c22 0x34c06780510e82 0x58e141828502c6) (w 0x28042288a211171 0x16ac3a0871717a2 0x1c543ca86d90f12 0x2914447416d8e26)))))) (q (q (q (q (q (w 0x1bdc407882b1172 0x4641b3817310fe 0x1d0409a84d315d6 0x1e2c20087890b8a) (w 0x1e5438987150db2 0x58c469816d1132 0xa1426c80510036 0x58e0b588cf0506)) (q (w 0x31f42d5890f0171 0x101408b8c410f1a 0x136402487130e36 0x13cc39c8795050a) (w 0x4d426981630692 0x58c13c80510e2a 0x235a028c16b119e 0x14602880b9800a))) (q (q (w 0xff42e4815d02cd 0x984007415d92c2 0x5720b1c95b0166 0x3152009c0130f2a) (w 0xfec1ce8c870406 0x3cc072800f0026 0x14419c83a709e6 0x1e4c2e4805a8027)) (q (w 0x25bc6438131145a 0xce41d383fb12e6 0x14427981170026 0x1441d381630e9a) (w 0x2540bc40138672 0x2e1c0f8405b82fa 0x233c0e0801b082e 0x256c1fd823681e7)))) (q (q (q (w 0x1441d380f30166 0x4e44c80130672 0x1c4c059c7950f19 0x234418381028263) (w 0x9c09885c910fe 0xe9c002811707f6 0x1cd4389871b00a2 0x9e1b385dd0026)) (q (w 0x40e43886d90f15 0x256c08b85c90bde 0x2cc1fd8051074e 0x236c4bb835d02fe) (w 0xd9c013896307f6 0x4c3898051074e 0x2eb402f87d6804f 0xfec4b780f314ce))) (q (q (w 0x1c6c02883a7004e 0x124a009c8990026 0x299c6438bad0062 0x33a41d3833f07f6) (w 0x4e0288013080a 0x3212013cca70c81 0xd9c49e405f830a 0x8a2059c0510026)) (q (w 0x4d403b81d90646 0x45c059887f0f2a 0x24f425683a709e6 0x25a03bc01300a2) (w 0x1ef426e88351036 0x2bd44e3814d0f86 0x1e9c59e886c812f 0x17a4260881f103a))))) (q (q (q (q (w 0x4040c28b170b12 0x2c64002818b012e 0x6c20b83050d02 0x160e08121138e) (w 0x1ebc40083c91671 0x4145cb8b2b0f7a 0x1426c8741126a 0x1a0458c89c70242)) (q (w 0x70400d8417060a 0x1abc1038902800b 0x2c1431880fb03ce 0x161427d81810c36) (w 0x17c64285830b12 0x2e4465b405f89e6 0x1e8c199869b0c2a 0x25e3de87bf1076))) (q (q (w 0x16242c284fb01f5 0x9fc19981f88167 0x18cc40f87010f4e 0x16c424b8b050982) (w 0x2cc2f385eb09fa 0x9a40208a43012e 0x1ada04bc0c304d6 0x1a6c3ae883b0996)) (q (w 0x2e5c42987bd041a 0x17c26c87410102 0x5644688097024a 0xc1400280bd0186) (w 0x105c58c868105fe 0x7041b3887f0402 0x101408b8077119e 0xa7c0a983a70036)))) (q (q (q (w 0x14449e8337095a 0x40a002c013114a 0x29cc3a6879512be 0xd9c44c401387f6) (w 0x19f43ef807c80bf 0x22e40cf8a611056 0x60c54380ad03d2 0x1d3419c886b0db2)) (q (w 0x105c17f81e507f6 0x259402f8013119e 0x223c3a683fb12c6 0x21ac0d980cf076e) (w 0xe9c00d81171132 0x144202800519ca 0x22941d6886a8027 0x1602880050026))) (q (q (w 0x5f40ba859f03cd 0xbcc14e8363016e 0x31ec1ac807900f6 0x1b44db88f305a2) (w 0x1c7420286c31952 0x1d8c3b084930eca 0x4f400140138e52 0x7c400981a70382)) (q (w 0x229424983ad10d6 0x1d8c3b0893d095a 0x13cc08b80050eca 0xe02883a70036) (w 0x2e2002c5d30285 0x89c60a40038006 0x6e11182bc8027 0x27d2028c1ed0f3d))))))) (q (q (q (q (q (q (w 0x10f452e40779a22 0x31e203cc6890472 0xc460407b8b32 0x25e0de89b48103) (w 0x33ea056cc8b0da5 0x87413a40b3830e 0x114c334864e8173 0x21744cf40c38e82)) (q (w 0x3ee10c82b681e7 0x4aa080c0bf024d 0x3a450c41038d0a 0xa541ce412b8e6e) (w 0x6ec1db84188263 0x88c1d78350826b 0xf9c566413d865a 0x3a0a1c7150e36))) (q (q (w 0x145c28a84e9087e 0x5763b38730829b 0x27ba0b1c4d10df1 0xcec4a341678ece) (w 0x34e0698aaa82d7 0x2fc20b6c04f0c69 0x32520b9c01d069e 0x1a441b41818766)) (q (w 0x60e0a4817d09de 0x124196875b0e21 0x6e62bd89ec8317 0x14320e2c0c112d5) (w 0x24413a41e58e66 0x79e0df803b0bd6 0x7a615682b1056d 0xcbc1ab8885024d)))) (q (q (q (w 0xd4c20c83db07b2 0x7e60d980cd12a2 0x9d40c382e7010d 0x9a043c41104de) (w 0x4e2013c7330e56 0x1a44ea4187994e 0x6ec1da84188403 0x139c28580268407)) (q (w 0x89e0c98526804f 0x24c2011c0230141 0x1a0c4b64229867a 0x22400b8cf4846f) (w 0x49c2098419031e 0xcbc1ab81c10242 0x2fdc1b0423986a6 0x886068822084c3))) (q (q (w 0x107a131c0490f89 0xcfc1ce426987ca 0x9e61ba827787ca 0x2a0fcc3b503f1) (w 0x3445d7400b8006 0x2624010863084f7 0x90430f898484ff 0xa0e35c86f08483)) (q (w 0x1172142c67711a5 0x191422f428b8c8a 0xa7630e88d2852b 0x18a215cc62311a5) (w 0x194c46942bb8c8a 0xb2632a88d28587 0x234a169c65711a5 0x197c46942e78cb2))))) (q (q (q (q (w 0xbc633e88d285db 0x1a2a17ec67911a5 0x19ec46943238c8a 0xd3e33f88d28667) (w 0x234a1aec74f11a5 0x96c46943618e92 0xde636a88d284b7 0x234a1bec6df11a5)) (q (w 0x1b6c469437f8dc6 0xe0e22c88d28703 0x234a12fc25f11a5 0x26ac46943899286) (w 0xef64cf88d2871f 0x234a1e1c64510e9 0x2bbc46943c5957a 0xf3e57388d28793))) (q (q (w 0x234a1f1ca3311a5 0x304446943e793c2 0x103660988d2880f 0x234a1d0c3a111a5) (w 0x2cdc469442d9512 0x10ee61f88d28867 0x234a227cc7711a5 0x45446944559306)) (q (w 0x108e3228422822b 0x234a22cc65111a5 0x1cec469445d9292 0x4be322812e88bf) (w 0x234a23fcbb911a5 0x266c46942e185c2 0x3ce07988d2890f 0x2bca256c6450d55)))) (q (q (q (w 0x150c29a44cb819a 0x16dc58185e689a3 0xf4c181841089d7 0x83c1a98b2302e6) (w 0x25c19683af06a2 0xee45724097875e 0x13941ae873082e7 0xa344ad814e89db)) (q (w 0x854043414f801a 0x3252043c3b30832 0xfa41cf44f58772 0xf540d4841289ef) (w 0x13ee3a68c5687ab 0x140619683b106a1 0xb9a285c5430711 0x8ac3c442e7869e))) (q (q (w 0x13a442e85088a1b 0x2e54284851a8a5b 0x1b4a284c733087a 0x8b4083452f85d6) (w 0x28744e2863909d2 0x1ccc34286b90c3e 0x14fe341893e8a63 0x16e02d819702f1)) (q (w 0x152e39b80f91185 0x2343f788b30621 0x3443e98bf0811b 0xecc20c830b0472) (w 0x1dd42f343118382 0x1684222851a8aaf 0x111607a87271866 0xb7449983110169)))))) (q (q (q (q (q (w 0x2d60e0841911e2 0xf82188c171188d 0x16cc4a58c07191e 0xcbc00b8311130e) (w 0xd4c09383570e12 0x132c5d180cd036a 0x273a188c1c50092 0x1fa22acc95b0f0a)) (q (w 0x153446745698cea 0x76e0ed88ce8a9b 0x233a2b5c799119d 0x17e4467454f8a9e) (w 0x16463cd88ce8b0b 0x233a0ecc1d9119d 0x167446741d583aa 0x166e2cd88ce8b3b))) (q (q (w 0x233a264c4c9119d 0x1724467459f8bde 0x16b62e288ce8b4b 0x233a2dfc5c7119d) (w 0x172c46745c58b9a 0x17262f688ce8b8f 0x233a2e5c5f1119d 0x134c46744cf899e)) (q (w 0x17362ff88ce89a7 0x233a2e8c5f7119d 0x154c46745d38be6 0x151e2a388ce8aa7) (w 0x233a2a4c549119d 0x150446745d58c02 0x17b62fa88ce8a83 0x233a0efc1df119d)))) (q (q (q (w 0x165c46745958b2a 0x170e2e188ce8b2f 0x233a0e7c1cf119d 0x72c46741cd839a) (w 0x7860f088ce8397 0x233a0eec1dd119d 0x180c46745ef8c1a 0x17ce30388ce8be3)) (q (w 0x233a2fac609119d 0x182c46745f78c0a 0x175e2ee85d68bf3 0x13522ecc5dd0bb1) (w 0x17742ad44d58bba 0x168e2ee85a28ab7 0x14f22eec5dd0f39 0x13140b4453d8d0a))) (q (q (w 0x13163a389e282d3 0x1da1eac3ad07a9 0x77c2f74077891a 0xe0437c448d8aa6) (w 0x1bea2fdc07d131a 0x2742f845fd899e 0xe0c268409d8be6 0xbf414e896c8bff)) (q (w 0x13242cd85f085fb 0x103442f847c8c03 0x133c2a685c30706 0xe0c2a3847c881b) (w 0x18163428b7e8c07 0x15f62be857f0e61 0x91a2bbc5770af1 0x17ba2bcc009001a))))) (q (q (q (q (w 0x165424946078992 0xbda305c59b0c13 0x2014409460d8366 0xd7427285fe8c2f) (w 0x14361b0850c8bff 0x1cc2141c3790505 0x103230ec33705ca 0xd741c184d105e2)) (q (w 0x2474496440d89ca 0x139c2ca88d889a3 0x1ccc4e285128c47 0x7840e785fa8a27) (w 0x22dc01245fb8b22 0x17ec30185ef0906 0x133c17885470706 0x15e40fe81068c07))) (q (q (w 0x1ae43b386ad089e 0xa741bc89c5132e 0x1da40a4805a889f 0x18a642486d080b7) (w 0x17f2317c3170df1 0x133c24145fd8d12 0x191e40a85928c8b 0x7860e781e100f9)) (q (w 0x17c2328ca770ded 0x183c30e46538a8e 0x2f5a32ac6331312 0x10ac31a46578972) (w 0x2e9c13a4659844a 0x197634489748cb7 0x73e0e785c70bf1 0x143232fc9d10875)))) (q (q (q (w 0xfa41ce46778b5a 0x18e425386f08cf3 0x19ee0ec807c894f 0x1e9a33ec6691781) (w 0xb640f788b3003a 0x104c4c58a15038a 0xea419683870822 0x88c1d98c1683df)) (q (w 0x8400f8356870f 0xea610888e08043 0x136c26e80d91486 0x101a33fc4fd0a0a) (w 0x206212dc34f04b6 0x13f43d685870b1e 0x1c2c30a801d018e 0x18c464b86371662))) (q (q (w 0xea200ec66f084e 0x19f21d4c6b30d62 0x24fa2c3c6910d1e 0x154c2f7458f8d0e) (w 0xb52340c4cf03aa 0x87a345c31f00c6 0x36606c842f0a06 0x249a10fc4c90895)) (q (w 0x16cc162444b8b22 0x23e04785e48a07 0x20e04180850bd1 0x2162d985030729) (w 0x1792047c08f0bcd 0xdc442d439588c6 0x1144076847086e3 0x11c626786f081db)))))))) (q (q (q (q (q (q (w 0x17ba281ccc11031 0x246a349c54d099e 0x25841fe83ff03a2 0x1d941e380e11756) (w 0xc2c18187a881c3 0x1a563c7878c83a3 0x7360ee81cd00f9 0x268a0eec6870a11)) (q (w 0xfc446b450982e2 0x264c30c879e87e3 0x12cc24940c38186 0xe14384838a8d0f) (w 0x154c32242d985b2 0x2c460438580a6 0xe1634483848717 0x1602322c57d0b01))) (q (q (w 0x150c14a419b8336 0x16cc1e74581890a 0x12643fc43cf89b2 0x57615c815c8d57) (w 0x57235ac59b0925 0x18842c7415d85ca 0x312437e877c8b1f 0x1b06367825507b2)) (q (w 0xb62368c3fb025d 0x10440de8bf10f4a 0x25440f7875f0826 0xcb41a980c101a2) (w 0x14406142d99646 0xcc4010804e80a3 0xd4460b8bef065e 0x1b56667863c809f)))) (q (q (q (w 0x7144ff832f1801 0x2cfc2988d108db3 0x1b6e342872109ce 0x192c32782e904ad) (w 0xbac16f84108c9f 0x1fb45f846df8da6 0x1b9636b84fa8dc7 0x343a373c1e10be9)) (q (w 0x16442fe46ed8682 0x12c621084b08bfb 0x107a377c675169d 0x154c2fc46f5931a) (w 0x169422d46fd899e 0x8ac1a786430742 0x1c6c5db43a182de 0x2a3c661835e8e03))) (q (q (w 0x6b45a547078a36 0x1c661be87928e2f 0x542239c00308e5 0x64093471f8012) (w 0x2d0a39cc431003e 0x153431146978d2e 0x13942a085168c47 0x15ec0cf85d68e77)) (q (w 0x10fc07c85188baf 0xd14098443f8e6e 0x13942ad41318ece 0xebe1d788f48e93) (w 0x14523a7c7530dd9 0x163a3a8c51b0e92 0x27c26a4755845a 0x87e267821e813f))))) (q (q (q (q (w 0x19fa26ac1cb0cf5 0x1acc358866f084e 0x211c2d888268cf7 0xba455c86d3015a) (w 0x19fe3088ac30c96 0x18d415882ab0831 0xaae308866f0c62 0x215a158c2eb1141)) (q (w 0xbae43f836f06ce 0x86411182ab0382 0xaae308866f0c6a 0x10543afcc5f17d1) (w 0x20bc29b86d30b26 0x209c3d58819108e 0x14a40c889e2882b 0x27fc3f284e100ea))) (q (q (w 0x114c32582e90c9e 0xa9c4c444e18e7e 0x155c3a242a7855a 0x20bc29b86d30b26) (w 0x209c3d58819108e 0x155e17489ea8a53 0x208c2c98c5f09c1 0x2624108842b0aae)) (q (w 0x264c17485290d62 0x1094229864b1456 0x19bc30882ab084e 0x109c2948b350e7e) (w 0xba451582ab084a 0x264c30884530c96 0x247a294c73f0cde 0xc2c369859310d2)))) (q (q (q (w 0x1eac20a8847105e 0x64c2094415904e 0x193c23185e90aaf 0x24a3a2c73f035e) (w 0x70c049c4bf180e 0x17043df80830616 0x20e3f088310e8a 0x17943a2c4630c9d)) (q (w 0x1ea441c87e30b82 0x317c36587af0ecf 0x6bc2ab85e68ed3 0x20c41185930ed2) (w 0x1b2c29489890422 0xaac2138425082a 0x1ac439f866f0c22 0xaac2128427082a))) (q (q (w 0x64c3d78cf08107 0x1d9a20ac5e7082e 0x317c20a81af0a6e 0x105636588230b26) (w 0x155e0d781c30f7d 0x1d160c987450bd1 0x1d143df85c10125 0x1f844188557082e)) (q (w 0x262410882af082a 0xa9c30886b10d96 0x1cfc33784250106 0x24e15584270a52) (w 0x1b4c20b85930ebd 0x1eac4238557105e 0x20c1538093104e 0x20e1558425084e)))))) (q (q (q (q (q (w 0x12fc049c55f0bd1 0x2b8436942af98be 0x7d456144159092 0x158c2b084630e22) (w 0x16c43a285e70bd2 0x157e39f866f0c22 0x1c4456181f50c9d 0x179c2f4856108c6)) (q (w 0x157c05687750ee2 0x122430884150fc6 0xabe39f866f055e 0xabc20b82a70825) (w 0x15841ca44158556 0x7dc0f987111586 0x7ce30889550566 0xf5c0f9822305d5))) (q (q (w 0x1d643bd84090816 0x2b45ea87e70b5e 0x6bc0e181c10aae 0x10ac0418489082a) (w 0x20e39f82ab084a 0x1d643bd840912a9 0x247c5ea87e716a2 0x17a40d78557015a)) (q (w 0x94c01f84670cfe 0xc1c1378aa50c92 0x1cfc0418219166a 0xaac21584250cde) (w 0x20e2d78bc4807f 0x7ce2b385630bc9 0x17920fbc1f504ad 0x33c2159c5650ac2)))) (q (q (q (w 0x17ac2f281af0a6e 0x7cc41387570b26 0x2dcc17541f39046 0x6c4c482a50542) (w 0xacc41386b10d3a 0xcd432681f70e22 0x192c23181f308ca 0x109c2128529007e)) (q (w 0x1cfc33786110556 0xa8652982ea83ef 0x138c05580b10302 0x24c2f540b18566) (w 0xcc405782a08127 0x2c438881f50f46 0x109c0f981f70fca 0x1934294842b084a))) (q (q (w 0x192c232833508c6 0x19bc1558611007e 0x84412b40af8e7e 0x1eac058c6b11312) (w 0x17ac0498593105e 0xcd405787e10aae 0x192c326846308ca 0x1844337873f007e)) (q (w 0xfe1558425084e 0x105c0e08a9310fd 0xfc18186110562 0x9ba057c73f0cde) (w 0xc0c057821904aa 0x192a01fc66f007e 0x4d401f40af88c6 0x17a43ba85c0826b))))) (q (w 0x264c3268463082a 0x6ec17b82ab1586 0xc0c3d78839007e 0x19bc39f81350616) (w 0x2c448f41f38c22 0x6ec17b81f3084a 0xc2c3d487e3007e 0x2c615581350606))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(2,77078245363381793302241437),(3,1254513718196753809412),(5,954832945695694908),(9,1787984580960362514),(13,3984960646213118894125),(14,486444290798067741),(16,37937178124293),(17,62870636617056572025176197),(18,1026937276964839561),(19,8449568168489692463253),(20,116561655931021),(22,9003002018649834406021),(24,5071110013759937861637120516661381),(31,31133566534268890969907228),(35,62870636594534725597626501),(36,974901),(38,1253428),(39,31435797930625203016474660),(40,2089335803480809129154869171732484),(42,3136216737648344375321),(43,292763115857453076),(45,66499000599488435621961876),(46,131403183644839),(47,1384500),(55,4353854987594686259231),(56,1765446791144415257),(57,3837138964855463813125),(58,222654191878160),(59,73753109117679898526916813),(60,1031441426146500777),(61,66196547783655892404306060),(64,14227611673),(65,572022031244861531),(66,38387232132428803246161937),(67,2109608302914316656910355944144920),(69,122060287959187),(70,14610042008051426533401),(71,53332622934033),(73,53332421509152),(75,292766414929240089),(76,1153061709118423230),(77,12819243169),(78,9445732885817342435424),(79,633897239908289924001361887329),(86,4649079464410648657936),(87,292187098568775839153209811013),(88,2089338282383829568868632865644574),(89,34636696854536),(90,38386973733881740634988569),(92,3837377660034230853640),(97,2089303612807477411444746507927556),(98,19647000130797662296588317),(100,46733271146515),(101,184665178854596613),(105,414377899861417989),(107,571992890361061405),(108,31435797966661145585754117),(111,118780060956255684734894084),(112,9408681745840482754707),(117,89070979195029),(118,4949452701291009532658417348100183),(121,8449568162992671047782),(125,3726571092053426774041),(128,144131132672335880),(129,9445764404414980137129),(131,108312969625746),(138,7896062237097891971174),(148,50583642480660),(149,7859155248048000762003),(150,8449581680390569533588),(151,619044375591205964698994524263),(152,1058450378654703779),(153,3984965149811873849389),(154,31133566534268890969931821),(156,9003074083389556687011),(157,7822257244754672328745),(158,55529297059885),(161,9039773894212406599853),(166,73752592536779442850381972),(167,75565907353110007013286051),(170,436900844995321877),(172,8449455562006669402260),(174,9003069569343964987494),(177,9445804950007443751057),(179,1130529414847176891),(180,1153052361860161737),(181,9002857884217620324500),(182,18112841063261768259643119004723331076),(183,17249067104),(184,34636696854548),(185,238715522013962260),(192,454899300049461268),(193,66499000599488435286417556),(194,53332488216599),(195,73752924587170621149184163),(196,8043699253277296402579),(197,572011034249224245),(203,75564800543957035869487248),(205,75566055071195379098968215),(206,17114816570),(216,121509792972828),(220,122608030015634),(226,32988905807891),(227,56826413320329801267052684),(229,88521357631584),(230,95668317397088),(231,77379222417164391754752096),(232,1783461189855322142),(234,88521223381088),(236,88521223315552),(237,106113677893728),(238,69219120699707185345888404),(239,106113677860960),(240,106114550341728),(242,9261296970277437530260),(243,31435650392684366317953041),(244,4021719004379605180441),(247,4501298322049729994777),(248,1482792),(252,571992890360963097),(253,436884902009856031),(256,66498779238551853317988485),(257,436884901540003869),(260,454916894383251476),(267,3837215523849770311697),(271,954878033189175392),(272,270245117720469509),(275,4353823459647240265750),(276,959366236768223379),(277,17114718310),(282,200569258611342617227013857289),(283,1062975421309165769),(284,3578961117264337903636),(288,8671001156069300281517),(292,1026919682631073957),(294,1026919682362613907),(295,1126006022332702874),(300,571992889555656728),(301,135255702184038),(303,11208515686),(304,1967554681895383379292078330855442),(305,8052418699641302172941567645597700),(308,9445602263834016743584),(310,66498963701488990584733843),(315,1126006022332702890),(316,75564800543958135985209496),(317,454892702778204165),(318,103915995889692),(319,3984965150914137309189),(320,11145265866102550199589576959313884792795395473424),(321,9445791439210440949862),(322,15638241382),(325,13423403111),(330,14362927207),(334,15369789542),(339,463926291050405933),(341,31133566534268891171397677),(343,1237831571637092076845448974002560770978938912),(344,4353900032388126728239),(346,3984789483037120610345),(347,328789163828871193),(348,15772442726),(349,1053967672365301863),(350,486445391383437348),(352,3837377684774920298501),(353,131406874599526),(354,53332622581777),(356,9076870068534930620518),(357,1026922980896677941),(361,9076870068534930358374),(363,807172572763133262769930436646),(364,19647332235251280865673241),(368,9003074083389690757222),(370,2023526),(371,1071965574308085862),(374,9076870065234516426854),(376,15638012006),(379,292758717542432797),(382,1062975420436652134),(388,3837125451857222836232),(391,1807988108998335512592),(392,38386973729378141007487001),(393,106114751766686),(395,11879653534),(397,105565599014965),(401,1049464070926041191),(403,128654404575399),(409,128108473950310),(410,3726571101399275610120),(421,995342250450124820),(423,15637749862),(430,16577650790),(432,17114783846),(440,12953493528),(444,16040943718),(445,106115556016156),(446,140203773485158),(447,140203772993638),(448,16040452198),(449,118210990497894),(450,905332388095271008),(451,3837377668281709010989),(452,7969961829224621981798),(453,116556755902524),(454,103916399665196),(455,1031442525658071142),(460,98967589756989),(461,855787295844155546),(464,9408740301982292295776),(468,32946955232150242298314756),(469,102258943959085),(471,32439150157844),(477,14610109570293113913372),(478,1031441426146426982),(481,109962437927015),(482,130857454297190),(484,9003074083390160969830),(486,2576123541720409793979214482186264),(487,4990047234985534171455083749498965),(490,35738087579677),(495,3837377657284981891077),(496,2361467000100271407120),(497,140203102093414),(499,1099008066819752038),(500,106115691405456),(502,12953575568),(504,12953575550),(515,1108014716520022118),(518,968391031362732128),(525,9482734445509861490838),(529,94019519832167),(534,8781695138458540515430),(537,125906229502054),(541,1108014714238320742),(543,7969952822025367494789),(546,9261364520421812314245),(547,1044961021390069893),(549,8781713156154108223584),(551,604185772123488610947104571494),(554,1031441426146500710),(555,117108257234972),(556,9224403478281526255718),(558,9003074085041038983270),(559,102816082477158),(568,9445804952208547586144),(569,1026937271796539457),(570,25389397796478001650769924),(571,604183655912936430039031128212),(572,73752924452054386326274194),(573,57430913249726052638556307),(575,125907370319974),(579,1108014716520284262),(581,490950639540076588),(582,77379369959587935748825184),(588,53332622811168),(590,855781796876566630),(591,468429892825489444),(593,572022030372397118),(594,44531348790008793258830892919070785540),(595,633899053370824349284533289165),(597,8707705475438841536675),(598,125359560679527),(600,108312969142373),(602,8154384221869138354346),(606,8449455557607280443525),(610,463922444504809545),(612,14027432032),(613,436878302859436054),(615,14027399264),(616,604180029024783576818997043236),(617,14026940512),(618,95668317429856),(624,17282053276055626999719110604753076228),(629,4686022498754461663263),(630,75566866754954021261688934),(631,544750443698973227946163257492),(632,13422633001),(634,454892702442692628),(635,75564985015906321535549584),(636,524340),(637,140754603065531),(640,32439150084125),(641,262470491963635310554046103580),(643,125357748953229),(644,38083487868848175239561232),(645,7933059333877948137574),(646,1153061709118423142),(649,8560320698775345209508),(650,990910679573102740),(654,382835107532316680),(658,119311307055190),(662,8560320693827207323829),(663,1648386740300103743),(664,74357608907455762940706985),(665,117110136389781),(670,125907236135081),(671,1031448573777617060),(672,119311441764448),(675,119311441666144),(676,119311441272928),(677,959369537115234437),(678,119311307448416),(679,119311307055200),(681,119310501748832),(682,10872832005),(683,1765464384605634593),(684,604181238061297189784693088413),(685,977398780306587745),(692,360328107062009881),(693,141304358510688),(694,1581108),(699,9076897086833958805682),(700,810742502202318995),(702,9076897086833690034331),(704,574468561203061794159583101031),(706,141302077005920),(707,4353922552585622577225),(711,8449568162991865888931),(712,17248559200),(714,121510733455456),(715,121510732996704),(717,121510330736736),(718,121510330343520),(719,141302211256416),(721,995415378645057633),(722,140202699579488),(723,995415378645057565),(724,1099004218328064201),(726,140202699612256),(735,122610244640864),(737,122610245099616),(738,140202699120736),(739,122609976205408),(740,122610379268192),(741,122610378874976),(742,119311038685280),(744,121510599204960),(745,122610110832736),(746,141301808111712),(747,122609909063777),(748,1144036915529629793),(750,141304291393633),(758,122610110439520),(759,9445723876418527690848),(760,9445732885817342951520),(761,9445732885817342558304),(762,9445732885816805687392),(763,8191345279406278180960),(764,9445732883617782431840),(765,8560226105037402456160),(766,8707768532430694457440),(767,999917329072070758),(768,9445732883618118344800),(769,633894216818887559941291032672),(770,1031423832081375395),(771,9445723876418326364256),(772,1053963823135424608),(773,128657693253728),(774,292758717542408217),(779,178677753790540),(781,8117522257819062239384),(782,9224471039422762492006),(785,1031444725486919776),(786,8449599696438547390597),(788,1783486482448433198),(790,8670816494189718904986),(791,9445804950007913455774),(798,1062977070777794724),(801,1153061708313116862),(802,5071211541165059937815837818896562),(803,3911128627875431415836),(808,9445804952206936744094),(809,77379443800615123703898208),(810,619043771866134351700392976420),(811,122609573044256),(812,3837377684774920232965),(813,35893375125102029574022451082675167268),(814,9445881498006969508009),(815,609137531025688538342926655524),(818,463926292661215268),(819,609140252437497739804618801284),(822,3800452665382795550758),(825,50583239565331),(827,9445881521097921052768),(828,75564985015906321535680656),(829,32946955241179434201751581),(830,4353927053985891147849),(832,9445723868168767873120),(835,130307833176282),(837,71333744647247421903085701),(841,9445723874768790487136),(842,9445881521099733975184),(843,531485786106380338),(845,486445941138989091),(850,8744815141316982169778),(853,2576170582233345735677708505186332),(858,1053963823471042656),(864,4685941425712683933737),(867,1067481769849749549),(870,490945691871977504),(872,631424986975914718332630253671),(874,1044961020786016300),(876,18135842856278826542112772),(877,71335072925431611939766441),(879,13503584176538449879100),(881,1318505193062037218204455505436676),(882,140754603040955),(883,77379443800611274406346848),(886,9224480056518897189027),(887,328785315336847385),(890,9445602264933595349150),(894,9445732875368223940704),(896,990910679572963476),(897,382841706011459613),(899,332154973119145216105903243931748767514772),(907,436899747496976409),(908,77078245480484180512456806),(911,981886983952621701),(924,97926090784102505085403161),(925,9003002018100078084192),(932,8006846310722475065441),(935,9224471041072365715619),(936,604181237950558181843465830497),(938,1031441426146468003),(959,46733808001044),(960,837739354041720873),(968,414379000178581533),(975,30224768984008544149979140),(976,292763116193030185),(977,216056316706820),(979,218255339962372),(980,217706389553168),(983,224853215133712),(986,3252489),(990,213858098855952),(991,215507366297616),(992,14757800630218742456338),(993,220455168622608),(995,19608344260406572436241149817239355408),(996,25388696716618210033680388),(999,3252503),(1003,70729687574825176061591709),(1005,130307497607372),(1006,5435834341092132150764012633718788),(1009,3252519),(1014,292766963879583761),(1016,14905257468874591666192),(1018,103915996004396),(1022,1787962040972025876),(1026,3252549),(1027,436884902143959069),(1029,3285319),(1032,4095654622005155168302),(1033,217710416576588),(1035,3187055),(1042,3219821),(1043,216061149134924),(1045,15906586797),(1054,986391133604241540),(1058,990909029164671124),(1064,8707894651364685938852),(1066,1416263397510015110796392331549878651709440004),(1071,1053962173867958469),(1074,572022030170857531),(1079,436884901003075613),(1081,531485236082286662),(1084,9445804936813304217769),(1088,292768064196681769),(1091,210474893844811190029139501060),(1097,210465826642909663278395498505),(1102,14647169704821623529523),(1103,1130537662258159803),(1108,95668317429913),(1109,218262923395076),(1110,292766414929240105),(1113,1783461189653897241),(1114,125357748199465),(1115,8560284664479895593158),(1118,8412670100868289601561),(1119,9408830389920846012573),(1122,8707894651364685750405),(1123,9408695264887715373203),(1125,74355948470709880170422280),(1130,1031427680908902548),(1136,3911115109376611991556),(1137,32989308690468),(1139,3984965149814423920681),(1140,486445391383207977),(1142,436884902144024605),(1144,436884902144081945),(1145,584378427639960483573290868876),(1147,454896551270432809),(1149,84023517447329088113098760),(1150,8449581680390569140357),(1151,454896551270432813),(1152,270245118056177705),(1155,9003002018649833939091),(1156,9076798002144061595846),(1158,9076798002144061595798),(1160,292766964349378585),(1161,572010485164728352),(1162,12148170884),(1165,463042169349179571497212215443),(1167,3911115109377417396240),(1169,9445804950007913652393),(1170,16443154516),(1172,7859114700806403817619),(1174,56631627382820),(1177,572010483352567839),(1178,47834460618772),(1179,69219378967641615043338372),(1180,9003002020299303198868),(1181,486444290798067748),(1182,102266661511229),(1183,8560320698775009566884),(1184,1112493574183149722),(1189,572024229395619902),(1191,292766963879616529),(1192,292768064196550681),(1193,1022438076189417620),(1195,1022374296796299300),(1196,16845856894),(1197,102815948365981),(1201,1126003273486426285),(1202,9224227823600461521050),(1203,4501537037571811065906),(1204,118209178165392),(1207,1126003273486295197),(1208,200569258611428190019054280734),(1212,69825297104947),(1215,121510733455388),(1216,499958389490360388),(1219,3172993119559591542788),(1220,59380540940324),(1221,35738087759908),(1222,12953460894),(1223,73752592536779443454714057),(1225,463926292795432998),(1226,8707921674611717644457),(1227,1099007517265797316),(1230,8560320698775009304709),(1232,73752924596188818204934349),(1233,4648863265240255807504),(1234,121506639339669),(1235,382838957232390169),(1236,981870491076845714),(1238,32439150157865),(1239,554002134774620196),(1240,328785314464317460),(1245,103916399665180),(1246,8154420250116200046739),(1249,382851052867067929),(1250,1099007517265797284),(1251,328785314934104084),(1252,3578997142212260896793),(1254,3837377677627759034388),(1255,73752592536779443454361757),(1257,99516876472364),(1259,486445941273698372),(1260,50583374045252),(1261,292768064599203865),(1263,3579051196402905620505),(1266,50583374045204),(1267,436884902009765917),(1268,2988714853098133372944),(1272,292766964148150304),(1273,74357940935341590908985522),(1275,12396648918378552229904),(1276,414377898989232148),(1277,414377898519330836),(1278,67626139820052),(1279,1697280620209132158980),(1282,3837386660635610472456),(1284,1058452027922145434),(1285,81915763957768),(1286,3542139695506580029456),(1288,35667149065323534627414051),(1289,9003002018100078518420),(1290,35738087759892),(1292,9002853380617992962196),(1293,414377898989232157),(1294,74357608907455764484284594),(1295,1044961021390299300),(1297,531479188164239430),(1298,213857293451268),(1299,66497856833785376866992273),(1300,436896998315434013),(1301,531478088451285062),(1302,131403183644834),(1303,9224471039423098273970),(1304,4990007617582793082266799927664660),(1306,531472589483319315),(1307,292763115857453088),(1308,531472590490353686),(1309,9076793500193768792262),(1310,1076430138118160446),(1311,131407546130650),(1313,3837377677628765667349),(1315,8560262142083443769353),(1317,756640475553046560),(1318,1153052360249286801),(1322,680083678659026964),(1323,1253416),(1324,38387305910397901178519568),(1325,9224484530428958957738),(1327,414377898519330841),(1329,1058450378654703789),(1330,8670825501388973645981),(1331,1058450378587480221),(1333,999917878962077849),(1334,98960409075741),(1335,17248010336),(1337,9224227824150619988131),(1339,11879686302),(1340,31435797935126603150729241),(1341,486445941139071012),(1343,8449410519962276364451),(1345,8671001142324062691491),(1346,382838957232463877),(1352,218256615301124),(1353,1384472),(1354,8191327264458147430550),(1356,9039760383413524512922),(1361,1130524467246309524),(1368,4095654622002202001424),(1370,436862909092601864),(1371,436871705521192977),(1372,38387305919409498479771664),(1373,3837377677625947004933),(1377,4353895527687310065702),(1386,436895898602283033),(1387,571992890830872617),(1390,3911115112128210075664),(1391,486445391383273513),(1392,1783495275789672464),(1398,571992890763616281),(1402,53332421550100),(1405,7822230224806176006290),(1406,125909316288644),(1409,572024230804463647),(1410,3726688208735562776580),(1412,572022030372134943),(1420,292768063391211537),(1421,35667149065317487313469462),(1423,292766965087723561),(1425,292766965087592473),(1429,46734747738132),(1430,328785314866995220),(1433,499956736397221924),(1434,481942341511651369),(1443,1098981675319459988),(1448,571992890763747369),(1452,2693517391279308349460),(1454,436884902144073757),(1456,292756517445337105),(1466,382838957635182617),(1467,9445602264933595349041),(1473,3984965149814021595204),(1474,1044961020786155693),(1476,572024230268117079),(1477,1022435876964696212),(1481,1482816),(1483,26295833830209098598187012),(1484,119687567279481713177509904),(1485,125906229436460),(1486,1466500),(1487,1058448727910678691),(1488,3911101602428839280644),(1489,32439150026777),(1490,604183656060523895077528502472),(1496,8707854107422362206348),(1497,257522661147534504764931063812),(1501,125905692565650),(1502,436884902143983641),(1503,572010485164728400),(1508,4058752127208035762198),(1510,9002984003701568995421),(1516,3837161484503136673800),(1520,29319956398876568391630864),(1525,3726625148993387438105),(1528,148568824678609120487421378564),(1529,270245117116522521),(1531,436884902009708561),(1534,4353895523839958917142),(1537,414379000178384921),(1543,896281203341713493),(1547,3837377668281373466660),(1548,454917992216961065),(1551,3763342978062366261264),(1552,14610258206123582955552),(1554,436895897461628957),(1555,25390246441303525124358148),(1556,118211795796121),(1558,454892702778368029),(1559,454892702174224403),(1561,16845996219),(1562,38387453524891685003911241),(1563,125905424130194),(1564,105557210341405),(1565,954846687443263509),(1569,117658147291287),(1570,3578997148809330630676),(1573,14646953510047129419780),(1574,98967589724219),(1576,604183655912936430039030988932),(1577,128657693253660),(1580,71335183677956398759051412),(1584,122060220711059),(1585,1058471270181019780),(1587,117108861280405),(1593,9224435015574619676847),(1598,15906676954),(1602,3173047162755119988752),(1603,8080529691580627828893),(1606,436871705521209361),(1607,572024230804963375),(1609,73752924452054386326397076),(1612,8043627189635944628364),(1613,1153052362061488304),(1614,8449599694786998206597),(1616,414377900465627161),(1619,130307497607341),(1622,8043627187986475761804),(1623,465518653890705165458709717090),(1624,1031427131153162388),(1627,3726467505962992566307),(1629,117112149655684),(1630,3984965149811403989012),(1634,571992890763812896),(1636,128657692196892),(1637,8449599696438547783828),(1638,129205166456876),(1639,15906676780),(1641,382835108740366361),(1645,1031445275377049801),(1646,81917173448740),(1655,866596112242180292797012377630),(1672,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481075 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184404982af015d 0x209a057c73f0cde 0x1f8405480ab0d2e 0xaa412b89ff02b6) (w 0x211c29740a98422 0x2a44c486b1104e 0x17a42318ac30c96 0x2c44998193031a)) (q (w 0x10ac2128611015e 0x1cfc33782f70556 0xc0c01f83b70376 0xfe01f8807026a) (w 0x209a054c66f0cb1 0x2422055c6b10d66 0xf6c3bd40af8a82 0x2ac36985bb0eb2))) (q (q (w 0x192c4c48a0d0d62 0x114c308873f0cde 0x206c40b881d0606 0xfe01f84250986) (w 0x2ac5cc84df0989 0x1ac421287b30f6a 0x137c082891e8163 0x4d622984c50a56)) (q (w 0x2b442385bb0155 0x10c09a8a590dbe 0xa9c23686b10162 0x1cfc337864b1312) (w 0xc0c18384530c22 0x24b401f842b084a 0x19bc2708992807f 0xfc11282110c22)))) (q (q (q (w 0x185c21a403f860e 0x2b61df88a48087 0x2292058c0cd09e9 0xefc0a1415b9746) (w 0x6361fe839c8287 0x223a0f9c3bf111d 0x202c16b41f58642 0x261c3e8861904a6)) (q (w 0x23c3df41f78212 0x16f43bd408f991e 0x7342fc42a18e7a 0x1be2da806e854b) (w 0x1a1a0d8c1b10925 0xaae0968ccb09ce 0x2632118c231111d 0x17ec37d85f50b7e))) (q (q (w 0x133c24642af8b22 0xb5e2cb81b08567 0xc45742eb90d6 0xc841df841e872b) (w 0xefe33888d08643 0x21ca152c4cf0549 0x30dc2c744098e7e 0x13942748cbb08b6)) (q (w 0x906120888e882b 0x10ae0b785a50a19 0x129a231ca4d111d 0x129e142848d8d7e) (w 0x20f403e80630979 0x52e3b2839f0296 0x32ec261c3430e61 0xcee19d8c9289bf))))) (q (q (q (q (w 0x17a203ac0750fe1 0x61c44744e199de 0x138e3a588d6830f 0x143626786830df5) (w 0x14a6447859d0ab1 0x3a166c2cd111d 0xb62728907005a 0xb2144c289111d)) (q (w 0x12ac447402d8a8a 0xee01d83088957 0x223a184c3c7111d 0xc74447431f863e) (w 0x90e121888e863b 0x223a11fc23f111d 0x1b0c447422f845e 0x14be35d888e878f))) (q (q (w 0x223a16ac2d5111d 0xa7c12442cf859e 0x14de362888e8493 0x223a036c06d111d) (w 0x23cc44742d185a2 0xa6e14f829a8ab3 0xa6214bc29f052d 0xa7c1234299853e)) (q (w 0x92e14f824a848f 0x223a146c28d111d 0x1af4447406980d2 0xa3e147888e8abf) (w 0x223a148c291111d 0xafc4474315862a 0xa1e143888e857f 0x223a163c2c7111d)))) (q (q (q (w 0x194447406380c6 0x158e4b1888e80cb 0x223a2b2ca19111d 0x299c4474567944e) (w 0x16c6531888e8b1f 0x28b22daca77111d 0x12d444745bb853e 0xc4e189888e896b)) (q (w 0x223a2decb85111d 0xa7c19345c19776 0x17d64b2888e864f 0x223a2fdca73111d) (w 0x2a0c4474617995e 0x193e64c888e8c93 0x223a32ccca7111d 0x111c447467f9056))) (q (q (w 0x5660ac888e888f 0x223a34bccb1111d 0x62444746bb92b6 0x1af648d888e8313) (w 0x223a1ccc29f0731 0xa7c02e44bd897a 0x18b6316888e80bb 0x223a277c4ef111d)) (q (w 0x14f4447407980f2 0x1afe4de888e8a7b 0x223a018c031111d 0x4ac447416b82d6) (w 0x40e081888e8257 0x223a0c1c183111d 0x80444741438286 0x115622a888e8403)))))) (q (q (q (q (q (w 0x223a219c433111d 0x29944474027804e 0x15e614f85788d87 0x223a0a7c14f111d) (w 0x152c44746058c0a 0x9b6136888e8a97 0x223a345c68b111d 0x38444746c5918a)) (q (w 0x1946328888e81c3 0x223a14fc29f1899 0x32b444740ad815a 0xc86190888e8e8b) (w 0x18ea0a5c14b111d 0x16c136463b8cb2 0xbcc17782cc8cb3 0xbbe11f8cba859b))) (q (q (w 0x8fc1178cbb08ed 0x8fc007422f86b2 0xbbc1af42f3867a 0x53c65d42ef82d6) (w 0xd66393838d0a96 0x1d2e42282ef0a35 0x31e26e80c709fd 0xa3e313828f0d59)) (q (w 0x189e03e85c50d29 0x168a040c08110b5 0xac49b44cd899a 0x333c36a863918b2) (w 0x8541dc8bf28d2b 0xcf407481588ebf 0x1b14396815881d3 0x8c40c340f981f2)))) (q (q (q (w 0xcf61f28320830f 0x2a62396c2c500e9 0xb6c03a47678e36 0x1d625f86ef056e) (w 0xd42159c5910565 0x259a25fc20b065e 0x1394285475d8eba 0x1da62fd883c8a17)) (q (w 0x7be3ad83d703dd 0x1f223b7cccf07cd 0x9d400a8331023e 0x85402b87a1146e) (w 0x1dc61d98307097e 0x1b440a580b71351 0x1d342b185fb073e 0x1b8a0a5c33f0eca))) (q (q (w 0x86c1058b1f1646 0x139c1ac46d19316 0x19e418f82ce86b3 0x4e4146834502ce) (w 0xc820b3c1f30e66 0x1402167c59103c2 0x21aa190c8a5043a 0x1cd419d41db83b6)) (q (w 0x1a40e384bc8677 0x9741438a7e8a03 0xa1e2ce886a84bb 0xa7422c899d0829) (w 0xb32199c47f0666 0x80428a84d5005e 0x273c65d80f500d2 0x167435d83090a52))))) (q (q (q (q (w 0x21ac65d89ce805f 0x7560ea886a859b 0x105643583c104ed 0x18a222cc0db09e9) (w 0x19dc46b447f991e 0x7633d801c8a53 0x61e21e8623030d 0x4b627285430259)) (q (w 0x1962314c4531635 0x3dc43546598d7e 0x19de144874481ef 0x2f6443f46798612) (w 0x1644457467b9132 0xb5e0a982d68d7f 0x1a0416b86e50595 0x235c0b7870310d6))) (q (q (w 0x2292371c4f30016 0x1b5c1a8832d09f6 0x13ee0b7868105ae 0x85427d870310d5) (w 0x13cc00588d710fe 0x109c60b400b8766 0x33c1dc89f889f7 0x199610c86648d03)) (q (w 0x116a1d4c2250751 0x170c329435d86ba 0x1b9604088ae8ca7 0x2f406682870e75) (w 0x186630c8a108ee7 0x26823b9c77306a5 0x27ca3bec7330b36 0x27944644783867e)))) (q (q (q (w 0x1e1e4d688a48f0b 0x2ea3c7c5c30bed 0x2e74170810f0afa 0x1504288845b05ca) (w 0x134c03e85bf0be6 0x34442738595055e 0xa741c0837903c2 0x1644399845d0892)) (q (w 0x2ec288808a821f 0x444272857d0aee 0xabe2af86c48117 0x11763108233127d) (w 0x17e2240c5810901 0x180a288c5470b86 0x5fc435455f8b22 0x16fe643886a8b03))) (q (q (w 0x139c2a785950a2d 0x145c38082ee8b87 0x1cbc17746038e6e 0x1bc23cac73705df) (w 0x7cc1ba409f813e 0x235a0a5c3fb0296 0x296c3c645a58b4a 0x13542ea85ed0512)) (q (w 0x1d94463800f0402 0x167435d8309005e 0x1756044830e805f 0x17a409284b9148d) (w 0xe0c1c485ab01fe 0x150c27282f10bfe 0x1dc395877c8707 0x10f434189970926))))))) (q (q (q (q (q (q (w 0xe2639986230a9a 0x18d22f6c66908dd 0x126c31b4765984e 0x294642449b892e) (w 0x1e6602089c7024a 0x81c1358a0b06bd 0xadc11a82748f37 0x31145b089e8846b)) (q (w 0x8d4103835f017a 0xd5c23a8350846b 0x636144818c88eb 0xf8e1f1842b08b5) (w 0x21aa043c307010d 0x312c0e8442b8612 0x52426680468f3b 0x71c0ba807d0b6a))) (q (q (w 0x2192023c8a900d2 0x11c0bf41c78e7a 0x63400788a900d2 0xcfc46b895901c2) (w 0x11e35d80eb0612 0x262c0fd80c904c1 0x1402070c8a5127a 0x22a435e417f8612)) (q (w 0x42c23d83f707f2 0x11cc0bf800f0612 0x21ac35d804701d6 0x2304001885b184a) (w 0x11c0708a56808f 0x2304001885b1132 0xb8c25282b481c3 0x2a440d787bb0f52)))) (q (q (q (w 0x28dc183821517ee 0xdbc43f89011102 0x216c07083b3150a 0x230444c8c250006) (w 0x155c17187dc81c3 0x74420c84110386 0xcbc54887a30f76 0x204a0bfc3b306a2)) (q (w 0x2bd41aa89cd113a 0x187c1bc82d2835f 0x123c03b41c3850a 0x1b0c3eb40778e66) (w 0xd1c32c40318062 0xad638a844484c3 0x65403d867700f9 0x3c034817d0402))) (q (q (w 0x1aec0408c6704c2 0x1ee03d874485c7 0x804034817d032a 0x2046338261001e) (w 0x101418d86bb074e 0x6561da886b0766 0xad41cb83930061 0x1aec6338261001e)) (q (w 0x1a40be81950063 0x2046338261001e 0x101418d86bb074e 0x5f61d983b510d6) (w 0x984007806900f5 0x21ac1d386bb18ce 0xed40be8cc90522 0x101418d808109e6))))) (q (q (q (q (w 0x3c15a896f0766 0xe9c0408c6704c2 0xecc202831b0d76 0x1d1203dc3b510d6) (w 0x6240a0800f00d2 0x123c24882910c5a 0xcfc1d986bb074e 0x101418d83b510d6)) (q (w 0x1b433c807c82fb 0x159c27784930282 0xcfc35d80eb00b6 0x314c02382d680b7) (w 0x21ac1d983a700b6 0x1ec202831b076a 0x319c0c1404782fa 0x8742ea405b8d76))) (q (q (w 0xd5c27a812702e2 0x334023895105ba 0x6cc02384190366 0xc0c284407b91a2) (w 0x10644a880970616 0x3ae0d980cd008e 0x3c15a80310739 0x2f466484ef04c2)) (q (w 0xc2435d858f067e 0x230402388a50472 0xf44018c86b0006 0x7042098cc502e3) (w 0x13520bec8d7008e 0x3c10082b50ac6 0xc2435d8c6704c2 0x23040be859d114a)))) (q (q (q (w 0x7bc03d886b0006 0x30c1d0417d91ae 0x197431340c39172 0x30c2a684cf1546) (w 0x224092816f0212 0x2fc43a6841900fe 0xf441e9825700e2 0x1e8c16c87cd0fc2)) (q (w 0x1b444c582cb0426 0x2f406880c11646 0x21ac2ce804706a6 0xc460817d00f6) (w 0xba038c32d06ee 0x13541fe818d0e36 0x319c136800f0402 0x229418486bb00b6))) (q (q (w 0x23042ce8071033a 0x5f403d886b0006 0x11c0b88412805f 0x1d8438c405b8382) (w 0x125436f84930812 0x148c29085930eba 0x138404981250b56 0x1d340488089058a)) (q (w 0x20b441988491842 0x262c109801317e2 0xc02d81fb065a 0xb741e881c50eda) (w 0x3440e084190826 0x4e02480470472 0x1f42d586dd0f25 0x2fc43a6807f058a)))))) (q (q (q (q (q (w 0xf440fd898b0426 0x70420c841305ba 0x16e023823901a2 0x16c45283090305) (w 0x139c2cc8763000a 0xbc11c80bd0026 0x21ac00188c1008e 0x16468817d00f6)) (q (w 0x1d4c08985c70a71 0x19bc23383868027 0x64c3d880450bd2 0x1ec0bf8a250166) (w 0x1064183830b0446 0x3440e081c50826 0x234447f832f0302 0x89a017c047000a))) (q (q (w 0xc2c18181d1172e 0x16ac0b78098808b 0x2b8429388d712b2 0x11420c81bd0232) (w 0x4f4452804907a2 0x23fc548832f0e1e 0x604068802f008e 0x742022c00511a2)) (q (w 0x11420884130356 0x34402388ff1522 0x11600288d10302 0x24b4337840d1171) (w 0x150428a84210c6a 0x167411180451192 0x1ec43580031182 0x1c340c080bd005e)))) (q (q (q (w 0x11c00288d111fe 0xbe2d688d6800b 0x3a022c0470441 0xc24633820104c2) (w 0x7e4075405b8d76 0x9943cf407190d6 0x5c19783e30296 0x49c452819d0712)) (q (w 0x2e8c11c835706a6 0x7e446b8071038a 0xd2443580cd0366 0x143158117008e) (w 0xdd200bc0031182 0x101408b834904ca 0x16c0ec82e280e3 0x23042ce81170612))) (q (q (w 0x344028405b8006 0x81c464876f00e2 0xcb44c58a150ee6 0xe2445c805b114a) (w 0xc46087330c56 0x11c00281c5002e 0x22e421085ec80a3 0x1e429e80910112)) (q (w 0x81c43f830f0ede 0x1ccc4c581fb0da2 0x104c16e80031182 0x11c0e08419000a) (w 0x104c1e8803100a2 0x54c02380510382 0x12043a44031802e 0x156a028c51b0a2a))))) (q (q (q (q (w 0x10f46888939117e 0x17a466484b900a2 0x2cc0c985310066 0x268c199874d067e) (w 0x104c11c8685017a 0xc0c452819d10fe 0x25c46b83070616 0x11c0e080b50832)) (q (w 0x23040028733022e 0xc400b81530006 0x2f2417486d880a3 0x11433480470c52) (w 0x1441c488b90092 0xc400188c1000a 0x103c1588bf080b7 0xd4c3ce820f0e1a))) (q (q (w 0x47408d810506ae 0x11c0e2866900b6 0xf40188049008a 0x1402883891172) (w 0x273a01ec0031182 0x1ccc27285410e9e 0x10401e40458b3a 0x114464845308d6)) (q (w 0xe2445c80170cd2 0xc460800500a2 0xc19988c0807b 0x21fc2788770808b) (w 0x5c0a9803d008a 0x1402883890062 0x229201ec0031182 0x110c01e8c33012e)))) (q (q (q (w 0x230401880050842 0x1a1431f403d8006 0x15c310820710fe 0x11c05e8c6706ae) (w 0xc46080050e66 0x11601e8031002e 0x18e443f86610ee1 0x1cac2738c7d0db6)) (q (w 0x2294022851b108a 0x54c0028733012e 0x2304028859d0062 0x1601e80170006) (w 0x2e9200bc4971419 0x1c8438985c90ba6 0xf623988c08063 0xd62022c2e504b5))) (q (q (w 0x1a0c50f40518672 0x1c630f82ae80b7 0x40a03cc715113d 0xa14141407b863a) (w 0x22619f815c80ff 0x53a048c3250bf9 0x8c412e4093868a 0x2663998186812f)) (q (w 0x18ea05ac72f08f1 0x154c15240c18462 0x3ae14e84a68187 0x59a081c7370e95) (w 0x10342af41058462 0x466142844e8227 0x161a08ec7470cf9 0xc2c01f414b8e82)))))))) (q (q (q (q (q (q (q (w 0x53e1ad822e807f 0xc420aec7330d29 0x1cf43bb4167800a 0x22e1a1808a82df) (w 0x21a0b8c61104fd 0x1cdc3834087800a 0x23e275808e82fb 0x235a0bfc5431219)) (q (w 0x1d8446b41818e9a 0x61e3b188d68307 0x235a0c4c36111ad 0xfec46b418d8f2e) (w 0x67611588d6832b 0x235a0d5c6d711ad 0xfac46b41bd8dba 0x7461bf88d6838b))) (q (q (w 0x235a0f7c5cf11ad 0x100446b41f98806 0x8061f988d683f7 0x235a107c3f511ad) (w 0xff446b421387fe 0x89e37088d68443 0x235a115c37d11ad 0x171446b422f8ad6)) (q (w 0x96e32188d68473 0x235a12ec78b11ad 0x1e2446b42618f1a 0x9fe3c988d684db) (w 0x1762141c76d0bb5 0x1db43b542918eda 0xabe3b685dc854b 0x21aa0a2c14510d5)))) (q (q (q (w 0x5944354147828e 0x4fe09f886a82cb 0x21aa0a0c14110d5 0x168443541498292) (w 0x1ae035886a8563 0x21aa036c06d10d5 0x394435406780ce 0x39e073886a81cb)) (q (w 0x21aa15ac3cb10d5 0x74c43542c58782 0x75e0eb886a83a7 0x21aa07ac0f510d5) (w 0x1a4435406180c2 0x196032886a80d3 0x21aa0e4c1c910d5 0x76443542cb8b2e))) (q (q (w 0x72e0e5886a83b3 0x21aa0bcc17910d5 0x5ec435417782ee 0x5d60ba886a82f7) (w 0x6720a9c15303c5 0x6f403e41e38646 0x674308811c85af 0x78c37d42d98d92)) (q (w 0x78e2a685d30dee 0x1942171c1bd04b9 0xc5c43c43038a5e 0xbb42d2845a8613) (w 0xc3e15c822b04da 0xc4629d81a10521 0x247c01b801f1569 0x65413f401f8086))))) (q (q (q (q (w 0x5241d1403792b2 0x10e215828d0126 0x9fe22b82870a29 0x24e218bc19504b9) (w 0x165449c431b92fe 0xc96229846a863b 0xafe0bd82bf0735 0x11c2199c4f3009d)) (q (w 0x1dfc1aa434585e2 0xd6e032817a86b3 0x138c2d2817f1529 0x58a0bfc4e50a82) (w 0x2604408416385e2 0x9340a8436185d2 0x120a0a8c17505aa 0x2b72012c47d004a))) (q (q (w 0x9362f484990eae 0xb4a1bac0d5075d 0x66a193c3270b76 0x8644e6419b8342) (w 0x60c24941a1884e 0x23221bec18706ef 0xe1e42d837f9806 0xe5e26782f10909)) (q (w 0xe860c083f104c1 0xece39a829d0c39 0x96a1dac18104d9 0x29bc1da43c1837a) (w 0xdf42948492876b 0x68c31743cb94de 0x624136825d0b92 0x164449141a3869e)))) (q (q (q (w 0x1f21e9c689099e 0x22ba1f1c20f0402 0x165437243eb807a 0xfce34f84b30926) (w 0x216a1fac3b70715 0xedc6674395872a 0xfca1fbc03d0716 0x9721f9c36506d2)) (q (w 0x23a446843f98312 0xff619b8a2e87f7 0x23021ffc3fb10fd 0x160c2ca82cb1436) (w 0x172c1e081e08803 0x60418b43c18b22 0x169427180ae862f 0x21243f18256815f))) (q (q (w 0x26240f682e90da6 0x2bc4648993023a 0x21fc0d1828b0c22 0x1a7c53786af1172) (w 0x12cc363868d0d46 0x7b62ca867f11a2 0x95e2d284e304d9 0x239c31b84651445)) (q (w 0x9b412885ab04e2 0x1d044748189061e 0x1a7c10c82571192 0x124c33f88d10d46) (w 0x16540f688b51172 0x7b653784b30d5e 0x230433784271705 0x7b4174c8b911a2)))))) (q (q (q (q (q (w 0x10020f6c6af0b06 0x31f444c82cb0772 0x10060f68ccf07e6 0x100e2b785730769) (w 0x1ae425984930802 0x12cc3ed41ed83da 0x78410083c08803 0x6040fd825c8403)) (q (w 0xbc434483fe8783 0x14bc20081ed0d5e 0x153437243ff8d0e 0x8e412d809b0bf2) (w 0x133c537887f0612 0x26c1c2887e8137 0x133c53786f9052a 0x68c43f409b83da))) (q (q (w 0x9ba04dca6f0136 0xefc29788d10432 0x1a840c482d304a2 0x133c53786f905fe) (w 0x1abc04d83fb03da 0x96a04dc52f0d46 0xca44c683e30472 0x1a1c1ff86f90136)) (q (w 0x10040f684cf14de 0xdf412b409b8806 0x26e53784b30136 0x136465041a3947e) (w 0x160c464889910b6 0x22bc10085111182 0x30c2ca83f3099e 0x6f40f681a30ade)))) (q (q (q (w 0x30c0408a6f0136 0x6f40d1856f0b2a 0x26e53781ed0136 0x68e0f085110f09) (w 0x160c16580cf099e 0xe94391853883db 0x2e8c09088a501fe 0xdfc2a38511034e)) (q (w 0x22640f682fb05ea 0x15d42b9856f07e6 0xb2c06784cf0ae2 0x99c5d941ed8b06) (w 0x8340d3812709fe 0x1e144c485111576 0x1984178868311a2 0x80643f84cf08c2))) (q (q (w 0x80437c83190345 0x160c06781ed07a6 0x216c26782cb0d5e 0x68e2ca88c1072a) (w 0x333c0f6c3b91435 0xe541b282e91132 0x1abc2c181a31182 0x22620d1c2cb0b2a)) (q (w 0x333c2c1836503da 0xba466783f5115e 0x165404d86af0b06 0x77c37e41ed8596) (w 0x15bc46088af03da 0x26c2ca82cb07ee 0xb2c1fb86bf0346 0x307a0d1c09b0b2a))))) (q (q (q (q (w 0x27c44a7826f1606 0x22bc1db830715ae 0x1c14616889906ca 0x23a434d88e70e1a) (w 0x26c39e887f0432 0x234445c866f0cfe 0x68c63e82e9050e 0x101a0f6c5830d5e)) (q (w 0x8061a782e706ba 0x1cdc169c4e507f9 0x4743ba841085cf 0x184401f8ba1098a) (w 0x23241738898807f 0x844212803f0036 0x18444c481710c62 0x22e4337868d0402))) (q (q (w 0x264c16988c8807f 0x11400d88990e6e 0x22bc1db803f04a2 0xee4099401b9172) (w 0x7b400d83651132 0x22e4174866f050e 0x19fc04d86af0b06 0x1a7c3518c7d11a2)) (q (w 0x12cc0d184930d42 0x19c423083328037 0xee463e88d10432 0x19fc2d383651132) (w 0x1a7c00d83d310fe 0xfe25981a30926 0x29ec1b28cd31131 0x21fc10c86710d5e)))) (q (q (q (w 0x124c34f801b07a6 0x19fc63e88d10966 0xfc14388c10346 0x9460788c8823b) (w 0x133c47482f10226 0x17e42d588c111a2 0x76c08e885b0aa6 0xf4c43f803f050e)) (q (w 0x26c39e86af0b22 0x124c34f8c7d0cfe 0x6c26784b30346 0x9bc34d8c1e807f) (w 0x10640db81a915ae 0x19c410c83071312 0x198c4eb411d876e 0x14c2428421008a))) (q (q (w 0x153426784b30926 0xa1c08e887f0d12 0x234401f88af007a 0x26c0d1867f18fa) (w 0x1e9a00dc01b0d5e 0x1ea40af8161014e 0xf641ed830b0552 0x104c20c8211044a)) (q (w 0x6cc02283b71312 0x47443f801b10b6 0xfc457803d050e 0x31f4249867f11a2) (w 0x1abc259809b0346 0x114249401b8b06 0x96201fc59b0b2a 0x21fc18384190366))))))) (q (q (q (q (q (q (w 0x216a01fc287007e 0x22e415b804586da 0x15a402240538432 0x11204dc8b908a2) (w 0xb9421d82510dde 0xbfc37b84b90136 0xd1445c821900a6 0xde401f88af0b22)) (q (w 0x6c2cd85950926 0x21fc1a7844a80a7 0x6c01f88af00a6 0x166c2ca849306f2) (w 0xee41db84f8807f 0xa5a01fc287007e 0x1ab463981ff062e 0x60c1a2825d061e))) (q (q (w 0xae401f8a6f0312 0x166c2ca849306f2 0x740d8403f8036 0x232412b81870306) (w 0xd1445c842713b2 0x230400d858314de 0xea45214053807e 0x13f428284db09ba)) (q (w 0x22e4174866f084e 0xf44578591068a 0x18ac00d858300a6 0x2262029c03f1182) (w 0x27943c880cf06e2 0x7445c81131192 0xde401e88af05d6 0xfc4608053033a)))) (q (q (q (w 0x15b200ec62b0b06 0x13cc01e88af08b2 0x196a01fc2eb0c56 0x216c204855308a2) (w 0x4a442380cf0da6 0x94c12a88e10f46 0x36459a826f0d66 0xbfc43f821911d2)) (q (w 0x184437886f70d12 0x198c0638a6f099e 0x6c01f82eb003a 0x22dc012403f8b06) (w 0x154c2a38386804b 0x196c1838b9280a7 0x94344887f0432 0x1b24204845100a6))) (q (q (w 0xbac22c8899007e 0x1844331862b0b06 0xfe27984cf003a 0x22644d684151149) (w 0x6ac01e88af06ca 0x21fc31586a70d52 0x22941628a0880a7 0x22644c689ad033e)) (q (w 0x76c1b286f70bf2 0xc1c32d409b8b22 0x26a053c219099e 0x14e43f84f300a6) (w 0x184433180a7115e 0x26e344887f099e 0x75453785a50bf1 0x29e45786e5007a))))) (q (q (q (q (w 0x1a2404d829500a6 0x26e27984cf0c56 0xa54053809100a5 0x18ac00d809b004a) (w 0x12442d384cf003a 0x96279803f091e 0x232426c8ca10ad9 0x154c2a386e510b6)) (q (w 0x962c184f3004a 0x2304143875f0ad9 0x14e43f8025007f 0x21fc45c8665007d) (w 0x216c029885b003a 0x35c043403f86da 0x8b4118887f09e2 0x21e0a2817880a7))) (q (q (w 0x246468867103e1 0x160204dc9bb06bd 0x12541b040a78a0e 0x1134377892d0b72) (w 0x81c11f88c90842 0x2d1c177873b0a36 0x1de407b827d050e 0xf5c3ad89db038e)) (q (w 0xcd4230803d0e6e 0x23441b4885b0082 0xd9c39e809110fe 0x1c141508a0c818f) (w 0x113431a846f092a 0x22206cc4610842 0x6c24986fb0646 0x16542c285d10b36)))) (q (q (q (w 0xbfc18280d90a36 0x81c2a082b71192 0x118439b8b4718a2 0x1fd445280510a96) (w 0x23440208335018e 0xda442d8b19007a 0x366048836710fe 0x44e05e8b5901ed)) (q (w 0xaf4212814b0d6d 0x209407f849d064a 0x102c12887bf024a 0xadc37788c9061a) (w 0x15041e883d907b6 0x2d1c62880d9040e 0x1fd419c854b00a2 0x118439b80c7114a))) (q (q (w 0x44c4688041066a 0x21fc048836910b6 0x3212063c03d06ce 0x156c15b851f061a) (w 0x1442b28c51040e 0xf6c1eb88a50a96 0x234419a873707b2 0x3114052803d0226)) (q (w 0x10406381c1024a 0xda442d836710fe 0x55435540d988c2 0x147c3cc85b70ef6) (w 0xbbc5a384770ab6 0x2ef44788305074e 0x70462280d91632 0x10419a8113018e)))))) (q (q (q (q (q (w 0xd24230836910b6 0x21fc468803d0e6e 0xe0a063c73d06ce 0x252a06cc54309a2) (w 0x1cf425185b3049a 0x10845e68a30823b 0x1d4c06c892d017a 0xe0c21f89150f36)) (q (w 0x474464854309ca 0x2c645de88f1074e 0x3660e088b90e6e 0x1f1c40d877513ed) (w 0xf6c1ec873d0f7a 0x2941ef81f6823b 0x4745b08c8d061a 0x22e439e83830c22))) (q (q (w 0x29646483db0382 0x70420c83a70469 0x16cc2f4849912e2 0xf641ed8337014a) (w 0x29639b81c101b2 0x18dc31a86910d6d 0x1da42fa40d98e72 0x36424a8c330926)) (q (w 0x1efc3cd8805104a 0x1fd42a585b115c2 0x1cdc2798307061a 0x22941ed83d907a2) (w 0x196a08ec33707ae 0x1274094c611052a 0x14ca099c26f04a2 0x8645a3814b8bf6)))) (q (q (q (w 0xe7c6218133040e 0x263a099c3370e6e 0x15343938c330b36 0xe9c48889ba82ab) (w 0x472099c51f0266 0x22940aa81330816 0x153439b83d107ae 0x21fc42d80a5099e)) (q (w 0xa1c301411d9172 0x222099c0f704fa 0x1464210885f125a 0x1abc2558533063a) (w 0x1cdc19b879b0caa 0x153409981b305fe 0x1fd40aa830700a2 0xc1c09989db114a))) (q (q (w 0x153442d887f0e6e 0x5e40cf82828113 0x3dc143831b0bee 0x105c1d381a70366) (w 0x133c08e80890822 0x21fc052854d0e6e 0x22642d851f1172 0x1cdc07b82871425)) (q (w 0x2d1c2588518823b 0x1e3c049415f8e6e 0x2540af8533134a 0x1f42da86170746) (w 0xff42b18013095a 0x229448a87f502aa 0x4740d98aed05ee 0x1394206843f0c22))))) (q (q (q (q (w 0x153404484cf1192 0xf439b885b014a 0x2441b3887f11a2 0x2261b480c71172) (w 0x246078811310b5 0x2a4a049c0a704fd 0x2264338887f000a 0x31e38682c0814b)) (q (w 0x295c00280470799 0x2264002885b014a 0xf4279808911a2 0x2961b588ae8113) (w 0x13da078c145001d 0x17ec0078347028a 0xdec032806907d2 0x57e144839c823b))) (q (q (w 0x5860ce818d04b9 0x12e02584c70141 0x5c612185370d15 0x22f407a8c530b01) (w 0x124c02588b902e2 0x93c0a28149001e 0xcfc2d889590086 0xc7c1f8836d10b6)) (q (w 0x8c16a404380ca 0x8e03184b30952 0x12e164825708b5 0x10fa031c0051131) (w 0xcdc03141a38a86 0x1a0c21e85bc80c7 0x94c30c82708353 0x42608487a708a6)))) (q (q (q (w 0x68202fc00500bd 0xdf40b041a18cea 0x17020d8c18907c6 0x187c11886c509be) (w 0x77c2c885f8836f 0x10ac0a0839e838f 0x2564110815e83bf 0x256410981de82bf)) (q (w 0x7de0eb807c83db 0x7fe27b814100f9 0x806158806d0b01 0x96c12e84e30bad) (w 0x1534053421192b2 0x3dc09982870206 0x5040ed86f4814f 0x84e01783a08267))) (q (q (w 0x5ec1f482c70735 0x19ca112c14906b6 0x14743d381a70276 0x86c10588930f52) (w 0x3542798117156e 0x27f427588868277 0x1242c58ad513f6 0x24a116c4cb019a)) (q (w 0x24e143854f08ae 0x3a11ac141057d 0x168c25a8023051a 0x16040ba8149028a) (w 0x6542d8402380ca 0x9362d28a6a82eb 0x30a12cc10d02fd 0x30e18a85b50472))))))))) (q (q (q (q (q (q (q (q (w 0xbc40b18c9b0361 0x8841714163831a 0x256418b422192b2 0xa5e23184928507) (w 0xbc215871f02ed 0x24c283844d0472 0x29bc34986070be6 0x9fc22b828703aa)) (q (w 0x19c427d42a18a9e 0x1b8c45c42a9843a 0x87415088c10552 0x13446888af008e) (w 0x197c249404d90fe 0x181c2d2802f08b6 0xa860c48a6f0be6 0x9bc128895705d9))) (q (q (w 0x674150854908b6 0x1994213801d0312 0x7610c86711172 0x154c26780250bdd) (w 0x6e200eca6f003a 0x5dc03e80090442 0x134c11c8031089a 0x17bc2f986070a0e)) (q (w 0x115c2a7827f0d26 0xc1c00e88c1050e 0x7544688a6f115e 0x194200ec87f009a) (w 0x764179817d05ae 0x2d1c2a685cd0396 0x180c053879502d6 0xa1c13e80f70e6e)))) (q (q (q (w 0x1442d402594de 0xe5446080251132 0x10ea012c01d115e 0x1c842d5892d01da) (w 0x145c2f8842110be 0x1534267831d0a2a 0x3ec13788b904a2 0x3dc39d88c90e82)) (q (w 0xa1c5378899124a 0x216c00280031182 0x86433888af060e 0x21fc00e88d1004a) (w 0x9611383c0803b 0x6ac11c85c90605 0x1361e384928063 0x19fc0f140a78ca2))) (q (q (w 0x3b611c802f0b6a 0x61c0c181f9014d 0xa5a053c3b504b6 0x6ac12b417d8606) (w 0x2740a941cb8306 0x61c2ca819b0be6 0x150430081cb0926 0x2762d2817f09ca)) (q (w 0x124c42f83c7096d 0xbc04a817d0356 0x1a4c267819902a6 0x230410e8702812b) (w 0x22bc468801d1132 0xd1425786c682ff 0x6741788397080e 0x4a601981290312))))) (q (q (q (q (w 0xc42d836902fd 0x22920bfc8af1182 0x66e537828311c6 0x73445c860b0d25) (w 0x29bc0d581bd05b2 0x87412c88c90336 0x5fc00e889914da 0x66e1b488d1115e)) (q (w 0x1b4a0e5c6c90505 0x1ad404a41e38d32 0xbc0534095805e 0x7e403e84d302fa) (w 0x18242f840a783f6 0x153426780950c02 0x181c2318152812b 0xdf411c80ed0b36))) (q (q (w 0x5fc00e825d04b6 0x29e0c080a70336 0x6ac16c80951171 0x7404e88c9014e) (w 0x29bc468819b02fe 0x133c0948274812b 0x9bc45c82510a9a 0x19c442d809d01f6)) (q (w 0x29bc18388d10432 0x22bc0bf819b012a 0x1f200ec87f003a 0x25621581ed02be) (w 0x27642d836f0039 0x27400281f11131 0x76457801d04ca 0x97204ec1e1083d)))) (q (q (q (w 0x29e0c481830456 0x3b60ed837b083d 0x272094c0450039 0x56c05689590ac6) (w 0x8e418980ed1746 0xd9444c83f10252 0x80204ec01d045e 0xe9c1d881db19ba)) (q (w 0xcb466988c106a2 0x61c0c188a50926 0x87404e83a112b2 0x7411783651132) (w 0x276094887f11a2 0x19c35784211761 0x24b424988b90ebe 0xb6444c807d07f6))) (q (q (w 0xd9411081610356 0x86411789590506 0xfc40c0802f0472 0x21fc2d288c9007e) (w 0x74468809d0252 0x22944d6856c80cf 0x27443f801d00ce 0x6f426486e680cf)) (q (w 0x61c0c18493007e 0x19c1f883a104b6 0x7411788d1013a 0x76c162841e80cf) (w 0x741b58066813b 0x19e0e883f8803b 0xe72094c0e1115d 0x54e4ac83391376)))))) (q (q (q (q (q (w 0x7407083690dc9 0x624398415f915e 0x17d20bec60f0c22 0x5fe4ac8195028a) (w 0x160c03785250a29 0x23b41828c21018a 0x2f421081bb0406 0x305c23a870f1522)) (q (w 0x13c16088f706ae 0x11c10e86711832 0x7446888990092 0x216c1b4885b09e6) (w 0x1be43f88af02be 0x1bfc38581370501 0x10846648102826f 0x249432a86370306))) (q (q (w 0x57e07b827d0f2a 0x1940818c630ab1 0x7ec0c2807d0b06 0x8a41b18799027e) (w 0x9442ad80ff0a3e 0x53c09282ff060a 0x118402082b70dde 0x3dc0e08063022e)) (q (w 0x8fc103818104fa 0x36209fc01d02fe 0x207c40e8805104a 0xc2f5849b0982) (w 0x5f20a7c6710382 0x108421b863506fa 0x22e40a785830206 0x1abc4e98795027e)))) (q (q (q (w 0xd7c103801d02be 0x249407b806304fa 0xc00288990ce2 0x19c4103821711a2) (w 0x18c468827d06be 0x1b9407b8003124a 0x22bc0028899022e 0x92c27281a28207)) (q (w 0xe7c1b181fd1886 0x22e4128818102a6 0x2ef415b826f07a2 0xe9c1d5835f12b2) (w 0xc1c10c86710832 0x1b9446880f70206 0x740e08063022e 0x1444c8003124a))) (q (q (w 0x175a081c06f115e 0x1bbc01b88b90a16 0xd8c10382510586 0x3c15d80b70256) (w 0x5d4398839f0bf6 0x25642a58051032a 0x1e8a01bc181003a 0x29ec34d8633026e)) (q (w 0x2c7c1ea87bf135e 0x1bba028c671075a 0x1b3205bc0411196 0x14405b80d90b1a) (w 0x1e6c402884300a3 0x2c7c1e887a90f5e 0x2d741ea84190fda 0x18c01b88a5075a))))) (q (q (q (q (w 0x7040658003124a 0x226400e88d10ce2 0x14201bc181000a 0x70406580630006) (w 0x4043d140038ce2 0x210c001820d04d6 0x1ea43d787bf100a 0x1fb45918b1f07a2)) (q (w 0xe9c3fa84190826 0x23440658181006e 0x740e081170dca 0x1bc45780051132) (w 0x22bc081886f0206 0x27ea001c87f003a 0xa01bc0db0b16 0xc457805f1526))) (q (q (w 0x2bea028c36d0007 0x6640fb400d801a 0xb14110841f04c2 0x17e0c68959038a) (w 0x8440ff82930b75 0x1c8c4a081d7073a 0x2564162805f083e 0x93a02fc18d038a)) (q (w 0xb1402f898d0282 0x4f445289590162 0x74468889910b6 0xc1b280510006) (w 0x26340b188b880a3 0x6740c48161041e 0x3660e481f680df 0xf8c189806502a1)))) (q (q (q (w 0xc1bd81c5041e 0x7d40b140db80a2 0xdac43f4101833a 0xcb454883ba8207) (w 0x29e44d38cd3085e 0x40c338821d0257 0x2264202836d10b6 0x14400188d11182)) (q (w 0x1c34197816c826f 0x32f41aa80cb1392 0x87401b413d985e 0x4fe0818002806f) (w 0x4dc44c88c1006e 0x36a09bc01d11a2 0x1942c0897f0cfe 0xdec0fa841f07c6))) (q (q (w 0x4dc22b837303a6 0xc0c6800300a2 0x1e8c0f5800e81b7 0x1efc2498069028e) (w 0x6b4100858102f2 0x1a662981a7037e 0x2294211895904f1 0x2264195832d06c6)) (q (w 0x46c50241478302 0x51c13d8355184e 0x30bc10e826501fe 0x309a08dc89910b6) (w 0xd54091832f006a 0x32dc16f81e2828f 0x94c40b826f0c9a 0xd342188c271002))))))) (q (q (q (q (q (q (w 0x13c08d814701a2 0x12843088c2f0ce2 0x216c4c48049125a 0x314a08dc899043a) (w 0x1cbc05e851b004a 0x271c03e871b0e52 0x69c0e481d7016e 0x46c15b82ff083e)) (q (w 0xfc40c0837b09e6 0x216c10e892d0842 0x75c02140259132 0xcac19688a5012a) (w 0x634012404386f6 0x25608088b8804b 0x2dc03e872900cd 0x107c03481c903ae))) (q (q (w 0x1bbc15b82ff05b6 0x6041bd80a7012a 0x940c680bd07e2 0x30bc021827b06aa) (w 0x36c42d813f043a 0x22640288003003a 0x4f2012c8d1026e 0x87402281b5019a)) (q (w 0x2264012813f0ce2 0x74468813709e6 0xe00183650006 0x1f0200ec1650735) (w 0x5044c640258f86 0x272021c41f073e 0x20a028c3e505fe 0x2c1442a87a708fe)))) (q (q (q (w 0xc46886130c2a 0xc04488ae80cf 0x25606a81ae80d3 0x262435986b110b6) (w 0x1a2053c6630446 0xdb403440db8206 0xf7c1298c268203 0x88c02782a704de)) (q (w 0x30bc56f86b30ce2 0x2fc405989788237 0xc0412989011572 0x1bbc02081e90152) (w 0x216c01d811b056e 0x19c43088b35014e 0xc4968adf0d66 0x29e08088d10446))) (q (q (w 0x25606a82090129 0x1c3419783df0ec9 0x32f41aa86b3055a 0x88c338804f185e) (w 0x239c4d780668153 0xc46886710e7a 0x72408a83268237 0x93c0bc839b0e4a)) (q (w 0x101c1c18cc91886 0x2e4128811f093a 0xcfc17282c504de 0x23044d688a507ca) (w 0x2a405e88b905e2 0x88c3388b35012a 0x13ac3df40b990b6 0x26bc08d87a3093e))))) (q (q (q (q (w 0x2e418082ad0d36 0x13c05480d1069a 0x216c04a8c2f0076 0x2cd40808069014e) (w 0x88c33880030e7a 0x128c055404f91a2 0x307c1f087bf0d36 0x1bbc05b8301035a)) (q (w 0xcfc1f2804f056e 0x216c452803b05ca 0x26b433880890446 0x29c001873d11a2) (w 0x3a027c10100d2 0x183c1f4820500c2 0xe4c0a2839104a2 0x5e413786350266))) (q (q (w 0x2f41568581114a 0x68449d83a7053e 0x19c411184270552 0x1862c88265007e) (w 0x11340bb80090371 0x17cc30382c50a0e 0x153c22b809304fe 0xacc45c80611182)) (q (w 0x924468803f0b22 0x13c45781d504ca 0x186001808901b6 0x5e41cd800d0531) (w 0x27409983191412 0xcb41d388a507ca 0x76c2798cd3134e 0x9a2006c59110b6)))) (q (q (q (w 0x3ec45282ff058a 0x230434988b9135a 0x88c01f8591001a 0x18442d81db04ca) (w 0x22406d804f115e 0xfe44c800311a2 0x216a027c6cb0d39 0x2c4468406182ce)) (q (w 0x2264080803f10b6 0xfc1b28068807f 0x76c1438692807f 0xa241cd40938b22) (w 0xfac001409580fa 0x1d5c3ad8502813b 0x292053c03f0006 0x2a643f8003007a))) (q (q (w 0x2ae51d83110a69 0x2c607380f5001d 0x23205ccc330239 0x271c16082db1522) (w 0x1c3401f82b70dde 0xd544688671043a 0x3b2046c8d1043a 0x160403283ed0b22)) (q (w 0x334143837b03b6 0xadc17f808d017a 0x36c10e803f1172 0x158a046c85b11a2) (w 0xf94167814302aa 0x234406d832103e6 0x234049808d007e 0x236034836d0ada)))))) (q (q (q (q (q (w 0x272049c0f1032d 0x3461b6809d811a 0x22e206dc1030139 0x216c468889917d6) (w 0xd8a07dc0db01a2 0xb3c2b182f90e3a 0x164426783e50dee 0x55c09080ff03ea)) (q (w 0x269c35780ad0656 0x32f45d1815b19a6 0xfc07d8899043a 0x234433880cf013a) (w 0x3ee068885b01b6 0x3ec44c821d13f5 0x234442d80cf01b6 0xd9404e40cf81a2))) (q (q (w 0x23446040cf819e 0x2e2067c0cf01a3 0xfc09540b980da 0x15b4468821d0ce2) (w 0xc067803d01f7 0xdb406d885b011a 0xc4a046c0d1013a 0x23204ec37b046a)) (q (w 0x216a01bc8d1006e 0x2a401e836d01f6 0x15b2067c00309e6 0x13cc05480cf006e) (w 0xc279803d115e 0xa2400e82d0806f 0x75c18983e900fa 0x9ea00ec37b0392)))) (q (q (q (w 0xd447d403d818e 0x2cc39640018002 0x19c401f803507be 0xb4201ac8d1011a) (w 0x160404e80b1051a 0x2a61bd80b9003a 0xcb40c5827b00cd 0x30bc01b808d0006)) (q (w 0x19fc054406791a2 0x15841e88067114a 0x1cf42ae87590946 0x874338849f0b06) (w 0x23041b288990206 0x234022803f006e 0x98a033c8d10006 0x2e242db85e10002))) (q (q (w 0x1f3c319868f02de 0x191c41686130eae 0x127c61780370b26 0xc046821d0ce2) (w 0x2a4441f400191a2 0x2b7c35b80350e22 0x15840338c8f0c22 0x12243ac85af0946)) (q (w 0x1cf4202849f0002 0x19c4001808d008a 0xd9444c8103043a 0x22e2000c8d1007e) (w 0x1de42ff82dd056e 0x16ac2d98b331192 0x1cf4275808f123e 0xc0f380371182))))) (q (q (q (q (w 0x209c04688d10ce2 0x1c2405388f6806b 0xf74012406791a2 0xf4405488a50316) (w 0x1abc34787791712 0x1a343098cc90c66 0x101403384eb006a 0x40f38c2f0e7a)) (q (w 0xd9444c8003043a 0x11401f80371182 0x23446881030ce2 0x104212846e804b) (w 0x16ac46485ff1172 0xc24d85e5177e 0x19c401b88c1011a 0x323c558403591a2))) (q (q (w 0x1d642d780830e2e 0x1cf401a80250912 0xc10e800103ce 0x19c402283651132) (w 0x9604688d10206 0x1f1c3d4803d0f4d 0x19345c4825504a6 0x19c275848b0d96)) (q (w 0x30bc046803f0006 0xd64688adf0c22 0x16bc35b8825011d 0x128401a84890eb2) (w 0x79c0128adf125a 0x40c338821d0002 0x234439e83651132 0x1014046803f0006)))) (q (q (q (w 0x11ba000c069008a 0x182012cb0900ea 0x87409e40359872 0x3341b5887f0ce2) (w 0x401b885b036a 0xc01a808d11a2 0xdb427c8001011a 0x224001400180d2)) (q (w 0xe31580018002 0x333c0fa810f0de5 0x41c48591050a 0x3dc13e8b46806b) (w 0xde0008b9b0e66 0x3e464e85370c11 0x5ac0ac800f00e2 0xf600080e90e66))) (q (q (w 0xfe00082851389 0xbc2ca84e70c89 0xbe0008733030e 0x3ca022c4330001) (w 0x13b4398845b09d2 0x67403b837d0592 0x62414e8733050a 0x115400040678002)) (q (w 0x1d6273878280d3 0x1d42041c0010e66 0x84a044c0010e66 0x124a046c22f030e) (w 0x38c08589290afa 0x1b141708b9d090e 0x1dc22a8ccf08b6 0xb9414e8733050a)))))))) (q (q (q (q (q (q (w 0x67c148408f8002 0x15444cb82aa814f 0xa14399843d05fa 0x1ccc00040a98002) (w 0x33e21e8000818f 0x2068c4390001 0x8ec00040db8e6a 0x3ce667800081d3)) (q (w 0x207cc61f0001 0x18f400040fb8c42 0x45632080008203 0x208dc6390001) (w 0x110c000411d8892 0x4860018434823f 0x2095c4410001 0x8cc00041378d06))) (q (q (w 0x4fe1228000827b 0x20a0c23d0001 0x1ae400041438c7e 0x53e4288000828f) (w 0x20a8c6d50001 0x192400041538b52 0x55e63e800082ab 0x20adc9950001)) (q (w 0x1a5c000415f888e 0x59e66d800082cb 0x20b5cd110001 0x12f4000416d91fa) (w 0x5d646a800082df 0x20bbc6250001 0x2874000407980f2 0x5f629e800082f3)))) (q (q (q (w 0x209cc1390001 0x1ec000416982d2 0x5fe0f2800080f7 0x20c2c3c90001) (w 0xa14000418b87ce 0x6661c78000832f 0x20cdcccb0001 0x9c000419f877a)) (q (w 0x68614e8000804f 0x20d1c53f0001 0x265c00041af846e 0x6fe30280008373) (w 0x20e2c52d0001 0x77400041198232 0x1fe03f800083a3 0x20e9c5130001))) (q (q (w 0x123400041d58c46 0x78617e800083bb 0x20f1c7550001 0x1bb400040b5816a) (w 0x79e120800083cb 0x20f6c2310001 0x3ac00040c18182 0x7de362800081d7)) (q (w 0x20fcc50d0001 0x56400041fb9736 0x806121800082b3 0x204bc0970001) (w 0x4b400040998132 0x5760ae8000825b 0x2101c33b0001 0x41400042098ede))))) (q (q (q (q (w 0x83622e8000820b 0x20e1c1c30001 0x1d3c000410f821e 0x8461c48000841f) (w 0x2038c0710001 0x1dc00042138efa 0x16e02d800080ef 0x7a0dbc1b70001)) (q (w 0xecc00040038006 0x6a60d48000803f 0x20b8c1710001 0x14c000421795fa) (w 0x47409f81428003 0x1d414d4053818e 0x81401f81d30702 0x31c09e825f078a))) (q (q (w 0x65c19b82e50342 0xf1c0a7403f808a 0x1e0203ac16b0926 0x32ec43f801f1866) (w 0x1dc01f805306ce 0x22bc0d08197008a 0x226419b856d00ce 0x33340828666803f)) (q (w 0x31c0cb807701e6 0x14457403f8342 0x55c0c3806e808b 0x78442d8005115e) (w 0x7bc22d405388c2 0x27c13682c902ae 0x6740cb80eb06fa 0x19e0c481a1031a)))) (q (q (q (w 0x20c0ab405380a6 0x68443f89ad114a 0x78400280a505ca 0x5aa037c85b00d2) (w 0xde408380a58116 0x82404f811b03da 0x31c0d0819700ee 0x22c044409f85ca)) (q (w 0x31c007897f01ce 0x47407a80888117 0x2294210802481d7 0x82401f811b040e) (w 0x19d402080c7032e 0x2ea012c1a103ee 0x22c0888c61014e 0x9201fc34309ca))) (q (q (w 0x22e41b5887f05ca 0x14037804901e6 0x4642494025803e 0x65c03b80830093) (w 0x21fc037c9ad114a 0x31c0d0836b004a 0x22bc00f834905ca 0x9642d801f000a)) (q (w 0x140128035115d 0x15e40834025803e 0x116a045c11b078a 0x6840f0811b014a) (w 0x1ba052c2e5018e 0x21fc1a482e50342 0x31c00288af06d6 0x9642d801f004a)))))) (q (q (q (q (q (w 0x65c087808b0315 0x1be0f080c70342 0x22e06381e100cd 0x124c00781870985) (w 0x67c0f682011976 0xf1c17280c70342 0x9404580670a5e 0x144578035018e)) (q (w 0x940294035803e 0x1ba029c0c7003e 0x2340ab836b0692 0xd400f802500a6) (w 0x216c00f8005115e 0x27a012c36d000b 0x1404780f300d2 0x1bea01ac025055e))) (q (q (w 0x16d4016859f0b92 0x139400981ed0a72 0x23c0798209021a 0x153c17280c7032e) (w 0x12009c035000a 0x97c0e1402d86de 0x15dc0e98493048e 0x139429c816d173a)) (q (w 0xb9400280c7021a 0x65c0d08077005a 0x65c03b8048806b 0x229404180c70342) (w 0xb4457887f115a 0x94009801f0692 0x91a009c1a105ca 0x29400740258056)))) (q (q (q (w 0xb241be81f7036e 0x1dc0798209078a 0x31c0d0819d032e 0xd2024c0130312) (w 0x2a201ac0050a8a 0xd422d819f004a 0x6740cb83c50592 0xb40c480050342)) (q (w 0x4c024801f0692 0x21fc4ef88b8800b 0xb52009c8c110b6 0x18200fc1510052) (w 0x1841bd40258772 0xfa404a4029874e 0x52411281d70392 0xd60028128805b))) (q (q (w 0x6c2024c0051181 0x6340b181690652 0xb2c0164053833a 0x11c1c5402d858a) (w 0x1a644c88af00c3 0x6840ce8a6f0095 0x7741be404b8312 0x1c540d0819d14de)) (q (w 0x3cc37d404b8096 0x1be2c884cf03ea 0xf1c297802d0925 0xc7c1f4809c805b) (w 0x10a406e893480ef 0x7d4079801e8107 0x7e1038005032e 0x133c0b4807f0795))))) (q (q (q (w 0x6740cb8a6f0096 0x1fe07280868097 0xcfc1f282c50b7d 0x10b41ee8a3c810f) (w 0x2c2446483550276 0x354196875b079e 0x226442d887f114a 0xbc439e82e50342)) (q (w 0xdac043808b9182 0x86c116408d800a 0x226442d887f14be 0x256460808f8b16) (w 0xd41b58005011a 0x1d9c0f680f0811b 0x3440af81850202 0xbc433f85b10926))) (q (q (w 0x17403c8276813b 0xf3c464842d0332 0x27410a83550e12 0x226442d887f01aa) (w 0x6841f282c50092 0xd41b582f105ca 0x4ac100810080bb 0x23402e808a813b)) (q (w 0x254002803506d6 0x17601a800506d6 0xebc1aa83a7003d 0x229406a832d16ea) (w 0x22e024889910b6 0x23601a805d010e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60452379140432347580080181),(1,17614238560736286845820823039488802841),(2,1744998),(3,1254513718196753809412),(5,497702676322282763787742650413),(6,36557684834843048143286468110169964572),(9,7822320299547502059549),(11,3542139691658289332240),(13,15906611296),(14,8707732500334132953116),(15,7379566927572841627685),(16,37937178124293),(17,35228355444348530478410571729640718364),(18,5608382208890250829853),(19,959382730113720364),(20,58337644350282688748757036),(22,8744625988477189980188),(23,74357276821026439290667104),(24,77379923429475132065447980),(26,105565196697697),(27,117110135423004),(29,3837125451857222901777),(30,7859159751645949853740),(31,184099700333349246010684979247441129710617962369261596),(33,5192915886892151724601359430058012),(34,12885336089),(35,4362575925),(36,835668),(37,8456552544),(38,130307833151532),(39,38387896264766051968630826),(40,9445602263278152982556),(41,110513871634534),(42,3136216737648344375321),(43,292763115857453076),(45,13758963876),(46,7416401849135573811297),(47,58337570671392235211563036),(48,116556755902517),(49,12013019161),(50,79724055724060),(51,9002911934007063920737),(52,116561118920831),(53,112709405286428),(54,112709404557340),(55,1044945627421343788),(56,129206911541292),(57,3837138964855463813125),(58,8634094159872918847532),(59,66498041364287504330883100),(60,16845971643),(61,140751448383532),(63,66497856896848966259466268),(64,14228324417),(65,391859901724794885),(66,38387232132428803246161937),(67,120409476784156),(68,66498779292607692693209185),(69,7379566926478565376102),(70,66195330136384451948322844),(71,54407860673284048130056221),(72,7859128208851338797097),(73,5071067922891538746515989394915356),(75,97868280258604),(76,959377232488038444),(77,73751374894025347125379100),(78,1062977068898230316),(85,609133300449902632736692101217),(86,106115556130860),(87,968391031161602144),(88,117108861214748),(89,34636696854536),(90,9002961470857877291154),(91,609123929872208465691970633753),(92,869297541882413084),(96,9003056067343256150060),(97,77378668843675153561550892),(98,19647000130797662296588317),(99,2007253),(100,46733271146515),(101,184665178854596613),(103,14295834821),(105,414377899861417989),(107,571992890361061405),(108,106114550341660),(109,2007221),(111,118780060956255684734894084),(112,116560312934465),(115,117107988783132),(116,12148088997),(117,66498779292583502161911836),(118,77378373754329411734568988),(121,1941548),(122,117107988668444),(123,117110136283164),(124,1925347),(125,1859747),(128,129757942939812),(129,1581096),(130,8707822575626961051692),(131,108312969625746),(132,4427076335508567340630212750503846828711149572),(137,64381978286910167425818649),(138,1099008066618687652),(143,14295867589),(144,1459212463857246212),(148,116561118920801),(150,118211795820692),(151,619044375591205964698994524263),(152,1058450378654703779),(153,633883637795520634160346300444),(154,19608263128289557262021155495000350736),(155,1908937),(156,1099008064605159587),(157,3772768372338461291498327674961945),(158,12148056227),(159,12148056197),(160,11342749829),(162,102814740275228),(163,1941739),(165,619034401953194144009175605292),(166,73752592536779442850381972),(167,1062973771169169572),(169,134155586871497),(170,1058449278337572908),(171,1941722),(172,846776247694557228),(173,1062978718971535529),(174,8560262144831886925868),(176,9224480028478732746854),(178,102816485113900),(179,120960709206217),(181,128657491927237),(183,846763600760578092),(184,7564034368312823554092),(185,238715522013962260),(186,103366241058964),(187,990910679572750469),(188,9076856547289614213298),(189,8117414157133414498332),(190,13154721836),(191,1130524467044769940),(192,2023550),(193,16846250110),(198,17248559230),(202,12819325054),(205,990910679573143700),(208,1859686),(209,124259109773476),(212,117111478722604),(213,16040943742),(215,129757540425929),(220,134156191072452),(222,16040452222),(223,99517145047084),(226,1044954424857485493),(227,8191327260608715497568),(229,140750038745199),(230,95668317397088),(231,77379222417164391754752096),(232,8117526769665093959828),(234,120410819076192),(236,88520417607708),(237,106113677393948),(239,75564874330933330572574748),(241,117111478624419),(242,1126035163149123747),(243,1058463023575244844),(244,4021719004379605180441),(246,11074297900),(248,1482792),(249,106115557187628),(250,12953460780),(251,1062973771168653356),(252,1153051260469248096),(253,12148056108),(255,619028357250304586020564369436),(257,103366241050772),(262,1044952225028677795),(263,1126034061691338915),(264,14295834720),(265,972894631594926176),(267,15234908292),(271,954878033189175392),(291,6641584561993418833965),(294,7969961822624330793056),(295,1126006022332702874),(301,1153052361390276734),(315,1126006022332702890),(323,121510329843740),(325,13423403111),(327,9224444023324233981996),(330,14362927207),(338,1130532163961700479),(344,121510330736668),(345,990902431893364832),(346,106115557138460),(347,328789163828871193),(354,106115557187612),(358,73752592536779440232890396),(359,7121298999197102243884),(362,8707709976288884260908),(370,2023526),(373,128657692295196),(376,15638012006),(393,106114751643692),(395,1153058959533760638),(402,3837386685926861209608),(414,1153027620029595692),(421,995342250450124820),(428,382843355278901268),(442,382838407476650009),(443,138003340689534),(445,106115556016156),(453,116556755902524),(454,103916399665196),(460,98960409075757),(469,102258943959085),(471,32439150157844),(474,1126030763625529440),(481,109962437927015),(502,12953575568),(504,12953575550),(525,9482734445509861490838),(529,94019519832167),(555,117108257234972),(559,102816082477158),(570,25389656059906631154204676),(576,70125556787483128968052839),(607,32988905938979),(610,463922444504809545),(613,436878302859436054),(615,14027399264),(617,14026940512),(650,990910679573102740),(663,15906725932),(665,117110136389781),(675,119311441666144),(676,119311441272928),(678,119311307448416),(679,119311307055200),(681,119310501748832),(682,10872832005),(683,1765464384605634593),(685,977398780306587745),(689,1126003273486426156),(692,360328107062009881),(699,9076897086833958805682),(704,8117414157133011845148),(712,17248559200),(717,121510330736736),(723,995415378645057565),(728,1058450378654703660),(737,9002997513396912554080),(759,9445723876418527690848),(774,292758717542408217),(781,8117522257819062239384),(807,8043627189635743055916),(809,77379370009135229238321248),(811,122609573044256),(822,3800452665382795550758),(825,50583239565331),(829,6641584528450663063560),(831,15906586668),(832,3394583744670962262041),(850,8744815141316982169778),(864,4685941425712683933737),(882,14228652184),(887,328785315336847385),(896,990910679572963476),(925,9003002018100078084192),(943,238715522013962265),(947,1103486374928408730),(963,102258138521641),(976,292763116193030185),(980,217706389553168),(993,220455168622608),(996,25388696716618210033680388),(999,3252503),(1014,292766963879583761),(1018,103915996004396),(1022,1787962040972025876),(1026,3252549),(1079,436884901003075613),(1109,218262923395076),(1113,1783461189653897241),(1115,8560284664479895593158),(1136,3911115109376611991556),(1152,270245118056177705),(1155,9003002018649833939091),(1161,572010485164728352),(1167,3911115109377417396240),(1193,1022438076189417620),(1196,16845856894),(1204,118209178165392),(1215,121510733455388),(1219,3172993119559591542788),(1221,35738087759908),(1222,12953460894),(1235,382838957232390169),(1238,32439150157865),(1240,328785314464317460),(1245,103916399665180),(1249,382851052867067929),(1251,328785314934104084),(1252,3578997142212260896793),(1266,50583374045204),(1267,436884902009765917),(1272,292766964148150304),(1277,414377898519330836),(1300,436896998315434013),(1301,531478088451285062),(1304,4990007617582793082266799927664660),(1306,531472589483319315),(1308,531472590490353686),(1317,756640475553046560),(1322,680083678659026964),(1323,1253416),(1327,414377898519330841),(1334,98960409075741),(1335,17248010336),(1361,1130524467246309524),(1371,436871705521192977),(1398,571992890763616281),(1402,53332421550100),(1412,572022030372134943),(1423,292766965087723561),(1425,292766965087592473),(1429,46734747738132),(1430,328785314866995220),(1448,571992890763747369),(1467,9445602264933595349041),(1477,1022435876964696212),(1486,1466500),(1487,1058448727910678691),(1489,32439150026777),(1496,8707854107422362206348),(1497,257522661147534504764931063812),(1502,436884902143983641),(1503,572010485164728400),(1520,29319956398876568391630864),(1531,436884902009708561),(1534,4353895523839958917142),(1552,14610258206123582955552),(1556,118211795796121),(1561,16845996219),(1562,38387453524891685003911241),(1565,954846687443263509),(1569,117658147291287),(1570,3578997148809330630676),(1577,128657693253660),(1584,122060220711059),(1629,117112149655684),(1636,128657692196892),(1641,382835108740366361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481075 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xbfc33f80b905a9 0x1bbc1398207042a 0x26c407f836304a2 0x21fc06a86750082) (w 0x25644c885b1172 0xf941b582c50092 0xd402e82e5067e 0xd402e808b011a)) (q (w 0x22c1b580128117 0xd6002803500ba 0x10c3b381531865 0x76c0d085910266) (w 0x17616283e5067e 0x229417883af00dd 0x12444c885b01aa 0x3f2024c03500ba))) (q (q (w 0x5ec16a802b028a 0xbac03680770b02 0x76c01685b10926 0xae04382c507ca) (w 0x8542c88b77056d 0x22c442c88770056 0xb141f281db112a 0xdac1628087012a)) (q (w 0xb94002833f07ca 0x334c1bd801e8057 0xcb41b5887f135a 0x2264460885b114a) (w 0xd400280490056 0x7e0028081115e 0x21fc178875f00dd 0xd444c885b06d6)))) (q (q (q (w 0x117c167402b803e 0xf943af812301fe 0x30ec0208ba3114a 0x226442d88b910fe) (w 0xd4002802b06d6 0x1404088af003e 0x19c38a8160803f 0x12c1f882e500a6)) (q (w 0xdb400286e5003e 0x7c0028068803f 0x7c094804a8057 0x1b9200fc02b000a) (w 0xda400f800506ca 0x5c407e4005803e 0x7fc0a283130046 0xcfc2b1824f03be))) (q (q (w 0x32ea00fc1f307ca 0x31c0e8851b0282 0x56a011c1e3019e 0x8c629897f02ae) (w 0x132011c1e30162 0x139c65d81f700e2 0xae063851b0e56 0x4ba016c0f90925)) (q (w 0x14162824f1886 0x31c28d817f0e42 0x14bc0d7403587ca 0x2c40158c5301f2) (w 0x7b40d14049819e 0x6ba024c04901f6 0xd462980f90d4a 0xf9419f80cf025a))))) (q (q (q (q (w 0x54c2494035858a 0x2c407382170262 0xb14043803501ea 0x1244d688a507ca) (w 0x31c011889910fe 0x31c27480b48047 0x3e40ab81ae806b 0xd428d897f18a6)) (q (w 0x31c06780f7056a 0x7a011c8c10046 0x19fc249801d00f2 0x13cc1f280870b62) (w 0x238200ec2c50046 0x1a3409881450aaa 0xb146198493049e 0x91a024c08707ca))) (q (q (w 0x2ec413b806b03fa 0x1240ab807900b6 0x2cac57a85830842 0xcbc19889fb06b2) (w 0x35410a8cd30e1e 0xdac42d889910fe 0x741628023010e 0x22641ba88a4803b)) (q (w 0x6f406c404990b6 0xfc40c686f3083e 0x270c12a8bb28097 0x40458484210276) (w 0x3cc0fa81370096 0x19ac39f837b08c2 0x14105821b040e 0x21fc452832d19a6)))) (q (q (q (w 0x74011885b1132 0x124011404b86d6 0x10a00ec04b003a 0xd9400e4023883a) (w 0x4dc037401d86da 0x3541a5800c8087 0x84402188c1042a 0x22641b5887f10b6)) (q (w 0x3dc0cd400d803a 0x3200ec54d050e 0x28c2006c36d06ca 0x13940b385430b06) (w 0x216c44c80cd036a 0x132a024c753001a 0x2b44ac812f01fe 0xfc45d18681114a))) (q (q (w 0x23042c5836b011e 0x3444c87530092 0x1261b2800510b6 0x17a425c81370901) (w 0x12e00280cf0b66 0x140c08959025d 0x3fc01983e50096 0x132c09388a503e6)) (q (w 0x28a44608ba30ebe 0x6d4066836b10fe 0x3442d88c91132 0x71428d40338092) (w 0xce1b280328093 0x572025c1ed0271 0xdb4019404d826e 0x1544067804c8067)))))) (q (q (q (q (q (w 0x71c2b785a6809b 0xacc2678137116e 0x14e0198553001a 0x21fa02dc0330421) (w 0x10c1dc836b00aa 0x216c44c8033001a 0x55a006c05b1182 0x263437d801b0ca6)) (q (w 0x16442678547039e 0xd94006401b826e 0x14c00d8294801b 0x16c002800d0066) (w 0x216c4e4887e801b 0xce44c801b9172 0x3184016857b0175 0x47c5ce803f0222))) (q (q (w 0xa2c0758089001e 0x10e002875309ca 0xfb403e89690349 0x364032857f0aee) (w 0x55404b82d5054a 0x3a029c1ed041e 0x10e075804301ce 0x4140294055801a)) (q (w 0x7d406380fb0682 0x14e3a984e501e6 0x143c0fb803f001d 0xac44bf80ab005a) (w 0x13943a9805300aa 0xa400680f30516 0x31c1664029800a 0x23240208324805b)))) (q (q (q (w 0x216c002800d1172 0x3ec0f6814f0842 0x156c07980eb005a 0x12ec001402d801a) (w 0x1a3451586cf035a 0xc9461a8913177e 0x2324664804108a6 0x160c3a1800d1172)) (q (w 0xa4016885b000a 0x226400683c310fe 0x3400d800506d6 0x2952001c36b1132) (w 0x5fc1288363017a 0x854452827107ca 0x216c43f89ad0082 0x31c0218341041e))) (q (q (w 0xdac00683c31172 0x6e002875309ca 0x26b4452833f02f1 0xac44bf849310fe) (w 0xdac27287530036 0x1b2c25d81348037 0x30d404285690d9e 0x232410a84530b66)) (q (w 0x22e400d885b10fe 0xdac3a1800d0786 0x22640018025000a 0x6e00688b88007) (w 0xe460836d0005 0x108c00f871d0835 0x16c420f864f0926 0xf9419f80870172))))) (q (q (q (q (w 0x7e00281f506f6 0x34c4f2820b130d 0xcb42c18cd30ce6 0x3fc00f88a50c36) (w 0x2cb44e389b1034e 0x6c42d887f01aa 0x13cc006836b0026 0x247a009c8990006)) (q (w 0x1c243868589009e 0x297c18081e90546 0x2adc33d89a719a6 0x21fc0208215165a) (w 0x216c06a836b15ea 0x226400988b90cd2 0xdb40028003001a 0x1bdc32b825a8007))) (q (q (w 0x107c0d380d9037a 0xfc40c680f303ea 0xc1b5803306f6 0xcfc0114013801a) (w 0xfc44ac805f058a 0x26b443f401b831a 0x226400d836b114a 0x40a001c0030026)) (q (w 0xc44c885b0ebe 0xcf2001c36d0026 0x2e8c4e388a5034e 0x226442d8591019a) (w 0x2840b780588027 0xfbc1f684d300ca 0x4c0ed837b01da 0x22e4132859103ea)))) (q (q (q (w 0x14433d4013801a 0x22644d68591114a 0x22e402082650cd6 0xc009885b001a) (w 0x1d7c44c400d800a 0xc42d8013001a 0x146a001c36d0206 0x80c01a835f020e)) (q (w 0x36c14380f700fe 0xd94001400d8672 0xc02288988007 0xc457401390b6) (w 0x2443fa81748037 0x6a445c887f15da 0x6c1b381fb006e 0x22aa00fc85b0026))) (q (q (w 0xec00787a904a6 0x81c09f83db04de 0x80c3608bbd00e6 0x3dc20c83a702ea) (w 0x21fc335886f060e 0x7c002885b0382 0x7e009801b06ce 0x26a011c3670025)) (q (w 0x24a012c0db01ee 0x3409e813f03b2 0x18c012817f1376 0x2bb43fa400d81ee) (w 0xa642d8037007a 0x9d4103860d0049 0xa45a88307114a 0x22e443f80410122))))))) (q (q (q (q (q (q (w 0x6c03180230786 0x4c42d801f0422 0x7e00186e5000a 0x960d581830769) (w 0x79c2998b8b00e9 0x33c0ea854d0132 0xdc009402983f6 0x314c024814c805b)) (q (w 0x33c09b81b9041a 0x7c2019c0f701b6 0xd6009801b13e2 0x21fc0c08195016d) (w 0xeac1af820701d2 0x36c00f8035074e 0xd600d80630026 0x70401a80331171))) (q (q (w 0xb400980f70036 0x6a4009403390b6 0x1ea43e78108806f 0x32c0598125017e) (w 0x21fc0208c450fda 0x104c4f382dd0e7e 0x1400d86690376 0xcc01b88b906ce)) (q (w 0x6fc43f403b8026 0xe9c0ac85330226 0x4c01b88b90076 0x4a01bc01b00c6) (w 0xcc01b886f03e2 0x482019c85b0036 0x1cc192846d092e 0xd458f88b3100a)))) (q (q (q (w 0x6c18384530cd2 0xd9c43f80050082 0xeac45c88a51192 0xb400e800d0e76) (w 0x4c06d80f7050e 0x3600d803309e6 0x25641c6814b02c9 0x7c0ca8013003e)) (q (w 0xc9400b846c803b 0x106458f830d1646 0x1402084530cd2 0x21fc00e88a5075a) (w 0xa2c05788c90046 0x7c00980291172 0x6c019800d0366 0x8c5254013800a))) (q (q (w 0x3400983b70366 0x6a006c85b0036 0x45c006c00d0102 0x5e52b800c8027) (w 0x11b400c826b08e9 0x1f0a00cc01308d2 0x164c295882f031e 0x1f2200eca2b0bbe)) (q (w 0x1ff44c58a350436 0x742f38c2117c2 0x104c18280190976 0x19ac25f8bf70832) (w 0x4c229873f008e 0x12c0154019800a 0x99c23a401d818e 0x11ac2f180390cda))))) (q (q (q (q (w 0x14009845308d2 0x81c07c8114803f 0x8400e84751992 0x232400c801f0842) (w 0x226445c80471852 0x19ac06384f308ae 0x34009828b002e 0x2ff44644019800a)) (q (w 0x3140c9818f1852 0x140dd828b1172 0x10642098305001a 0x640dd8899008e) (w 0x5c39f804d01e6 0x6600680050036 0x95400a80df0aad 0x15c13782750662))) (q (q (w 0x11c10a84190f42 0xc1c33584f31132 0x4c00b801b0032 0x6c00c886f000a) (w 0x560068369002e 0x17ba00cc36f0019 0xa3c0e686e90dd6 0x153c06380970182)) (q (w 0x760068147002a 0x9440008b9f1149 0x24041378025065a 0x22e446484c50b56) (w 0x11c00e8215060e 0x3c0b584d71132 0x145428b870112a6 0x241c0bb8aa30e76)))) (q (q (q (w 0x31c2e1801b0a9e 0x5410880170cd6 0xc2000c00d000a 0x6ac01283170f0e) (w 0x35c2498a6f0306 0x4143859b1132 0x5406385c30036 0x792000c00d002e)) (q (w 0x31c0c0802f06ee 0x3400a854f0426 0xd5c1038027001e 0x35c10b83530656) (w 0x38c00b8a6d1132 0x405e845701de 0x22640b9800d0036 0x5c0008457017a))) (q (q (w 0x60068369001a 0x409440159182 0x18444c40038006 0x3cc09b809c802f) (w 0x5e0008016803b 0x7e00685490499 0x1a010c19506c5 0x28e406480078322)) (q (w 0x136422984bf098a 0x11c43f88b91192 0xa2c00b801f1132 0x1cfc0078011003a) (w 0x4c00d80190006 0x7e2007c005002a 0x3453780f30186 0x1e04180068023)))))) (q (q (q (w 0x114c2628a390192 0x7c45c88c909b2 0x226402380110516 0x6c00781eb002e) (w 0x54009873f0006 0x72c4524003800a 0x114c386832d0c96 0x22e400f88c91202)) (q (w 0x21fc335800b0516 0xe2c53780191132 0x1cfc00d80e10732 0x3400a80050006) (w 0x87c03d40038002 0x28e2005c00102fa 0x114c26284bf000e 0x21fc45c88c909b2))) (q (q (w 0xa2c44c801f008e 0x5c53780110016 0xc05180090e7e 0x54009801b01c2) (w 0x2292003c001000a 0x9bc19682510042 0x19ac18382151202 0xe2c0c0801910fe)) (q (w 0xd0c00383991132 0x34001801b0216 0x32000c001000a 0x106d2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h56 h58 h60 h62 h64 h92 h126 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u91 := (R (R (R Z4048 u27 27) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481075 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z853 65),(R u91 Z1597 91),Z2480⟩,⟨⟨(R u7 Z335 7),Z3998,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1046 u5 5),Z1867,Z2683⟩,⟨Z494,Z1183,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2921 57)⟩,⟨Z705,Z1459,Z2325,Z3240⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,Z1712,(R u121 Z2523 121)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,Z1077,(R u37 Z1911 37),(R u101 Z2732 101)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u120 Z1223 120),Z2183,(R u121 Z2937 121)⟩,⟨(R u71 Z749 71),Z1497,Z2373,Z3318⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,Z908,Z1754,Z2592⟩,⟨⟨Z443,(R (R Z4138 u62 62) u126 126),Z443,Z443⟩,Z1107,(R (R Z2034 u39 39) u56 56),(R u120 Z2792 120)⟩,⟨Z628,(R u121 (R u91 Z1276 91) 121),Z2250,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z777,Z1529,(R Z2408 u39 39),Z3385⟩⟩,⟨⟨⟨Z284,Z3962,Z284,Z284⟩,(R u91 Z961 91),Z1818,Z2647⟩,⟨Z467,(R u7 Z1141 7),(R u57 Z2080 57),Z2847⟩,⟨(R Z678 u142 142),(R u92 (R u91 Z1373 91) 92),(R u37 Z2281 37),(R u121 Z3142 121)⟩,⟨Z804,(R Z1574 u27 27),Z2439,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,Z1609,Z2485⟩,⟨⟨(R u7 Z340 7),Z4009,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,(R u37 Z1885 37),(R u120 Z2692 120)⟩,⟨(R (R Z519 u3 3) u27 27),Z1194,Z2145,(R u57 Z2925 57)⟩,⟨(R u7 Z714 7),(R Z1470 u157 157),Z2340,Z3258⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R u65 Z68 65),(R u65 Z68 65)⟩,Z887,Z1727,(R Z2537 u97 97)⟩,⟨⟨(R u1 Z395 1),Z4070,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1088,(R u101 Z1933 101),(R u101 Z2742 101)⟩,⟨(R u92 Z578 92),(R u120 Z1228 120),(R (R Z2194 u44 44) u171 171),(R u121 Z2941 121)⟩,⟨Z761,Z1501,(R Z2381 u126 126),Z3323⟩⟩,⟨⟨⟨Z179,Z3821,Z179,Z179⟩,Z912,Z1758,Z2613⟩,⟨⟨Z450,(R (R Z4145 u62 62) u126 126),Z450,Z450⟩,Z1121,(R u120 Z2051 120),Z2806⟩,⟨Z635,Z1288,Z2256,(R u121 Z3036 121)⟩,⟨Z787,Z1537,Z2414,Z3412⟩⟩,⟨⟨⟨Z290,Z3972,Z290,Z290⟩,Z976,(R (R Z1839 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨Z476,(R u7 Z1148 7),(R u121 Z2100 121),(R u120 Z2890 120)⟩,⟨Z685,(R u92 (R u91 Z1423 91) 92),(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨Z810,Z1582,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩⟩⟩,⟨⟨⟨⟨Z35,Z3663,Z35,Z35⟩,Z871,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z344 7),Z4016,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1058,(R u101 Z1901 101),(R u37 Z2706 37)⟩,⟨(R u91 Z535 91),(R Z1206 u56 56),Z2158,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z723 7),Z1485,(R Z2353 u62 62),Z3262⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,Z897,(R Z1734 u33 33),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z402 1),Z4105,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1094,(R u101 Z1938 101),Z2760⟩,⟨(R u92 Z592 92),(R u57 Z1245 57),Z2209,(R u121 Z2945 121)⟩,⟨Z769,Z1506,Z2386,Z3351⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,Z917,Z1765,Z2627⟩,⟨⟨Z454,(R (R Z4156 u62 62) u126 126),Z454,Z454⟩,Z1126,(R u120 Z2056 120),(R (R Z2829 u39 39) u56 56)⟩,⟨(R Z651 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2264,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z795,Z1553,Z2421,Z3427⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3981,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z994 u28 28) u148 148),Z1846,(R u60 Z2662 60)⟩,⟨Z482,(R u71 Z1167 71),(R Z2112 u97 97),(R u120 Z2906 120)⟩,⟨Z692,(R u92 Z1432 92),(R u101 Z2307 101),Z3226⟩,⟨(R u1 Z821 1),(R u91 Z1586 91),Z2465,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,Z877,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4032 u62 62) u126 126),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1072 u69 69),(R u37 Z1907 37),(R u37 Z2716 37)⟩,⟨Z547,(R u120 Z1217 120),Z2167,(R u121 Z2933 121)⟩,⟨(R u71 Z740 71),Z1493,Z2362,Z3300⟩⟩,⟨⟨⟨Z157,Z3757,Z157,Z157⟩,Z903,Z1750,Z2588⟩,⟨⟨(R u65 Z431 65),(R (R Z4112 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1100 u150 150),Z2011,(R u120 Z2780 120)⟩,⟨Z609,(R u121 Z1268 121),Z2219,(R (R Z2998 u124 124) u126 126)⟩,⟨Z773,Z1517,Z2394,Z3373⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3951,(R Z191 u67 67),(R Z191 u67 67)⟩,(R (R Z943 u3 3) u27 27),Z1799,Z2643⟩,⟨Z458,(R u7 Z1132 7),(R u57 Z2067 57),(R u120 Z2837 120)⟩,⟨Z671,(R u92 Z1328 92),(R Z2273 u124 124),(R u57 Z3117 57)⟩,⟨Z799,Z1562,(R Z2432 u103 103),Z3446⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3991,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1005 92),Z1853,Z2676⟩,⟨Z486,(R u71 Z1174 71),Z2126,(R u120 Z2910 120)⟩,⟨Z701,Z1448,(R u101 Z2316 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z833 u145 145),(R u91 Z1591 91),Z2473,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z856 65),(R u91 Z1598 91),Z2482⟩,⟨⟨(R u7 Z336 7),Z3999,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1047 u5 5),Z1869,(R u120 Z2685 120)⟩,⟨Z497,Z1184,(R (R Z2142 u58 58) u170 170),(R u57 Z2922 57)⟩,⟨(R u7 Z707 7),Z1462,Z2329,Z3251⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3701,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,Z1723,(R u121 Z2525 121)⟩,⟨⟨Z387,Z4059,Z387,Z387⟩,Z1078,(R u37 Z1913 37),(R u101 Z2734 101)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u120 Z1224 120),Z2188,(R u121 Z2938 121)⟩,⟨(R u71 Z751 71),Z1498,(R Z2376 u126 126),Z3319⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3817,(R Z162 u3 3),(R Z162 u3 3)⟩,Z909,Z1755,Z2593⟩,⟨⟨Z444,Z4139,Z444,Z444⟩,Z1108,(R (R Z2035 u39 39) u56 56),(R u120 Z2795 120)⟩,⟨Z629,(R u121 (R u91 Z1277 91) 121),Z2251,(R u57 Z3010 57)⟩,⟨Z778,Z1531,Z2409,Z3386⟩⟩,⟨⟨⟨Z285,Z3964,Z285,Z285⟩,(R Z966 u67 67),Z1819,(R u60 Z2649 60)⟩,⟨Z470,(R u7 Z1143 7),(R Z2086 u33 33),Z2850⟩,⟨Z679,(R u91 Z1393 91),(R u37 Z2284 37),(R u121 Z3143 121)⟩,⟨Z805,(R Z1579 u27 27),Z2444,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,Z1614,Z2486⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1053,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2697 u124 124)⟩,⟨(R u91 Z522 91),Z1196,Z2152,(R u57 Z2926 57)⟩,⟨(R u7 Z716 7),(R Z1471 u157 157),Z2342,Z3259⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3743,(R u65 Z69 65),(R u65 Z69 65)⟩,Z889,Z1728,Z2541⟩,⟨⟨(R u1 Z396 1),Z4071,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1089,(R u101 Z1934 101),(R u101 Z2745 101)⟩,⟨(R u92 Z588 92),Z1235,(R (R Z2195 u44 44) u171 171),(R u121 Z2942 121)⟩,⟨Z764,Z1502,Z2382,Z3324⟩⟩,⟨⟨⟨Z180,Z3823,Z180,Z180⟩,Z913,(R Z1760 u97 97),(R Z2615 u179 179)⟩,⟨⟨Z451,Z4147,Z451,Z451⟩,Z1122,Z2052,Z2817⟩,⟨Z641,Z1293,Z2258,(R u121 Z3037 121)⟩,⟨Z788,Z1538,Z2415,Z3413⟩⟩,⟨⟨⟨Z291,(R (R Z3978 u62 62) u126 126),Z291,Z291⟩,Z982,(R (R Z1842 u44 44) u164 164),(R u60 Z2656 60)⟩,⟨Z477,(R u7 Z1149 7),(R u121 Z2102 121),(R u120 Z2891 120)⟩,⟨Z687,(R u92 (R u91 Z1425 91) 92),(R u37 Z2294 37),(R Z3155 u126 126)⟩,⟨Z811,Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,Z873,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2493 57)⟩,⟨⟨(R Z360 u136 136),Z4018,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1060,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2710 37)⟩,⟨(R u91 Z538 91),Z1210,Z2164,(R u121 Z2930 121)⟩,⟨(R u7 Z725 7),Z1487,(R Z2354 u62 62),Z3263⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,Z899,(R Z1735 u33 33),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z410 u137 137),Z4107,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1097 u150 150),(R u101 Z1939 101),Z2772⟩,⟨Z594,(R u57 Z1253 57),Z2214,(R u121 Z2980 121)⟩,⟨Z770,Z1511,Z2388,Z3352⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z921,Z1773,Z2633⟩,⟨⟨Z455,(R (R Z4160 u62 62) u126 126),Z455,Z455⟩,Z1127,(R u120 Z2057 120),(R (R Z2830 u39 39) u56 56)⟩,⟨Z652,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2267,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z796,Z1555,Z2424,Z3430⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3983,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z995 u28 28) u148 148),Z1847,Z2663⟩,⟨Z483,(R u71 Z1169 71),Z2117,(R u120 Z2907 120)⟩,⟨Z696,(R u92 Z1437 92),(R u101 Z2310 101),Z3227⟩,⟨(R u1 Z823 1),Z1588,Z2466,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,Z878,(R u92 Z1639 92),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z368 71),Z4033,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1073 u69 69),(R u37 Z1908 37),(R u37 Z2719 37)⟩,⟨Z548,Z1220,Z2168,(R u121 Z2934 121)⟩,⟨(R u71 Z742 71),Z1494,Z2366,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,Z905,Z1751,Z2589⟩,⟨⟨Z436,Z4132,Z436,Z436⟩,(R Z1102 u150 150),Z2022,(R u120 Z2783 120)⟩,⟨(R Z621 u5 5),(R u121 Z1270 121),Z2220,Z2999⟩,⟨Z774,(R Z1524 u62 62),Z2395,Z3375⟩⟩,⟨⟨⟨Z247,(R (R Z3958 u62 62) u126 126),Z247,Z247⟩,(R u91 Z952 91),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2644⟩,⟨Z459,(R u7 Z1135 7),(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨(R Z673 u142 142),(R u92 Z1329 92),(R Z2274 u124 124),(R u57 Z3118 57)⟩,⟨Z800,Z1563,(R Z2434 u103 103),Z3469⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3993,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,Z1854,Z2677⟩,⟨Z488,(R u71 Z1175 71),Z2135,(R u120 Z2911 120)⟩,⟨Z702,Z1449,(R u101 Z2317 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z840 65),(R u91 Z1592 91),Z2476,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,Z859,Z1606,Z2483⟩,⟨⟨(R u7 Z338 7),Z4001,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1049 u5 5),Z1870,(R u120 Z2686 120)⟩,⟨Z500,Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R u7 Z710 7),(R Z1468 u157 157),Z2330,Z3253⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1724,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4063 u62 62) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1081,(R u37 Z1915 37),(R u101 Z2736 101)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u120 Z1226 120),(R (R Z2191 u44 44) u171 171),(R u121 Z2939 121)⟩,⟨Z754,Z1499,(R Z2378 u126 126),Z3321⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3818,(R Z164 u3 3),(R Z164 u3 3)⟩,Z910,Z1756,Z2594⟩,⟨⟨Z446,Z4140,Z446,Z446⟩,Z1109,(R u120 Z2049 120),Z2798⟩,⟨Z631,(R u121 Z1279 121),Z2253,(R u57 Z3011 57)⟩,⟨Z780,Z1532,Z2411,Z3388⟩⟩,⟨⟨⟨Z287,Z3965,Z287,Z287⟩,Z970,Z1822,Z2650⟩,⟨Z472,(R u7 Z1145 7),(R u121 Z2093 121),(R Z2858 u103 103)⟩,⟨Z680,(R u92 (R u91 Z1421 91) 92),(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨Z807,(R u91 Z1580 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,Z868,Z1620,Z2487⟩,⟨⟨(R u7 Z342 7),Z4011,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1054,(R u101 Z1891 101),Z2700⟩,⟨(R u91 Z529 91),Z1199,Z2155,(R u57 Z2927 57)⟩,⟨(R u7 Z719 7),(R Z1472 u157 157),Z2344,Z3260⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1729,Z2551⟩,⟨⟨(R u1 Z398 1),Z4073,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1091,(R u101 Z1936 101),Z2748⟩,⟨(R u92 Z589 92),(R u57 Z1242 57),Z2201,(R u121 Z2943 121)⟩,⟨Z765,Z1503,Z2383,Z3327⟩⟩,⟨⟨⟨Z182,Z3824,Z182,Z182⟩,Z914,(R Z1761 u97 97),(R Z2616 u179 179)⟩,⟨⟨Z452,Z4148,Z452,Z452⟩,Z1123,(R u120 Z2053 120),Z2821⟩,⟨Z644,Z1294,Z2260,(R u121 (R u91 Z3038 91) 121)⟩,⟨Z791,Z1540,Z2418,Z3424⟩⟩,⟨⟨⟨Z293,Z3979,Z293,Z293⟩,(R (R Z991 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2657⟩,⟨Z479,(R u71 Z1161 71),(R u121 Z2106 121),(R u120 Z2893 120)⟩,⟨Z688,(R u92 (R u91 Z1426 91) 92),(R Z2299 u173 173),Z3211⟩,⟨(R u1 Z814 1),(R u91 Z1584 91),Z2463,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,Z875,(R (R Z1630 u64 64) u160 160),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z362 71),Z4025,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1067,Z1905,(R u37 Z2712 37)⟩,⟨(R Z541 u67 67),(R u120 Z1212 120),Z2165,(R u121 Z2931 121)⟩,⟨(R u71 Z733 71),Z1489,Z2356,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z155,Z3754,Z155,Z155⟩,Z901,(R Z1737 u33 33),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z418 65),Z4108,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1098 u150 150),(R u101 Z1940 101),(R (R Z2774 u56 56) u62 62)⟩,⟨Z599,(R u57 Z1254 57),Z2217,(R u121 Z2981 121)⟩,⟨Z771,Z1512,Z2389,Z3353⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3868,(R Z188 u67 67),(R Z188 u67 67)⟩,Z924,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2641⟩,⟨⟨Z456,Z4161,Z456,Z456⟩,Z1128,(R Z2059 u103 103),(R u120 Z2833 120)⟩,⟨Z664,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2270 u124 124),Z3105⟩,⟨Z797,Z1556,Z2427,Z3443⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3987,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z996 u28 28) u148 148),Z1848,(R u60 Z2667 60)⟩,⟨Z484,(R u71 Z1171 71),Z2122,(R u120 Z2908 120)⟩,⟨Z699,(R (R u92 Z1446 92) u124 124),(R u101 Z2311 101),Z3231⟩,⟨(R u1 Z825 1),Z1589,Z2468,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,Z879,(R u92 Z1649 92),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z369 71),Z4050,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1075 u69 69),(R u37 Z1909 37),(R Z2722 u181 181)⟩,⟨Z551,(R u120 Z1221 120),Z2169,(R u121 Z2935 121)⟩,⟨(R u71 Z745 71),Z1495,Z2368,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z159,Z3811,Z159,Z159⟩,Z906,Z1752,Z2590⟩,⟨⟨Z440,Z4133,Z440,Z440⟩,Z1103,Z2026,Z2786⟩,⟨(R Z625 u5 5),(R u121 Z1271 121),Z2221,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z775,(R Z1525 u62 62),Z2401,Z3382⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3960,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 Z954 91),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2645⟩,⟨Z460,(R u7 Z1137 7),(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨(R Z675 u142 142),(R u92 Z1330 92),Z2276,(R u57 Z3123 57)⟩,⟨Z802,Z1568,Z2435,Z3488⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3994,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1028,Z1865,(R u120 Z2679 120)⟩,⟨Z490,Z1177,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2919 57)⟩,⟨Z703,Z1451,(R u101 Z2320 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z843 65),Z1594,Z2477,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3644,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z864,Z1608,Z2484⟩,⟨⟨(R u7 Z339 7),Z4008,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1050,(R u37 Z1876 37),Z2689⟩,⟨(R (R Z514 u3 3) u27 27),Z1193,Z2144,(R u57 Z2924 57)⟩,⟨(R u7 Z713 7),(R Z1469 u157 157),Z2336,Z3257⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,(R u65 Z66 65),(R u65 Z66 65)⟩,Z884,Z1726,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z392 1),Z4064,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1087,(R u101 Z1932 101),(R u101 Z2740 101)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u120 Z1227 120),(R (R Z2193 u44 44) u171 171),(R u121 Z2940 121)⟩,⟨Z758,Z1500,(R Z2380 u126 126),Z3322⟩⟩,⟨⟨⟨Z178,Z3820,Z178,Z178⟩,Z911,Z1757,Z2606⟩,⟨⟨Z447,Z4142,Z447,Z447⟩,Z1112,Z2050,(R Z2804 u126 126)⟩,⟨Z632,(R u121 Z1280 121),Z2254,(R u57 Z3013 57)⟩,⟨Z785,Z1534,Z2412,Z3390⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,Z973,Z1831,Z2651⟩,⟨Z473,(R u7 Z1146 7),(R u121 Z2096 121),(R u120 Z2887 120)⟩,⟨Z682,(R u92 (R u91 Z1422 91) 92),(R u37 Z2290 37),(R u121 Z3149 121)⟩,⟨Z809,Z1581,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3661,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z869,(R (R Z1627 u28 28) u160 160),Z2488⟩,⟨⟨(R u7 Z343 7),(R (R Z4015 u62 62) u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1056,(R u101 Z1892 101),(R u37 Z2703 37)⟩,⟨(R u91 Z531 91),(R Z1205 u56 56),Z2156,(R u57 Z2928 57)⟩,⟨(R u7 Z722 7),(R Z1473 u157 157),Z2347,Z3261⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,Z895,Z1732,Z2557⟩,⟨⟨(R u1 Z401 1),(R (R Z4077 u62 62) u126 126),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1093,(R u101 Z1937 101),Z2753⟩,⟨(R u92 Z591 92),(R u57 Z1244 57),Z2203,(R u121 Z2944 121)⟩,⟨Z768,Z1505,Z2385,Z3328⟩⟩,⟨⟨⟨Z185,Z3825,Z185,Z185⟩,Z916,(R Z1763 u97 97),(R Z2618 u179 179)⟩,⟨⟨Z453,(R (R Z4151 u62 62) u126 126),Z453,Z453⟩,Z1124,(R u120 Z2054 120),Z2824⟩,⟨(R Z647 u69 69),Z1305,Z2262,(R u121 Z3039 121)⟩,⟨Z794,Z1543,Z2420,Z3425⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3980,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z992 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨Z481,(R u71 Z1163 71),(R u121 Z2109 121),(R u120 Z2894 120)⟩,⟨Z689,(R u92 (R u91 Z1428 91) 92),(R u101 Z2304 101),Z3225⟩,⟨(R u1 Z817 1),(R u91 Z1585 91),Z2464,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,Z876,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z363 71),Z4026,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1070 u69 69),(R u37 Z1906 37),(R u37 Z2714 37)⟩,⟨Z546,(R u120 Z1215 120),Z2166,(R u121 Z2932 121)⟩,⟨(R u71 Z739 71),Z1490,Z2359,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z156,Z3756,Z156,Z156⟩,Z902,Z1749,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z424 65),Z4109,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1099 u150 150),Z1957,(R (R Z2777 u56 56) u62 62)⟩,⟨Z605,(R u121 (R u91 Z1265 91) 121),Z2218,(R u121 Z2982 121)⟩,⟨Z772,Z1514,Z2392,Z3372⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3942,(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R Z938 u3 3) u27 27),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2642⟩,⟨⟨Z457,(R (R Z4167 u62 62) u126 126),Z457,Z457⟩,Z1129,Z2064,(R u120 Z2834 120)⟩,⟨Z668,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2272 u124 124),(R u57 Z3116 57)⟩,⟨Z798,Z1557,(R Z2430 u103 103),Z3445⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3990,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1001 92),Z1851,(R u120 Z2674 120)⟩,⟨Z485,(R u71 Z1172 71),Z2124,(R u120 Z2909 120)⟩,⟨Z700,Z1447,(R u101 Z2313 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z828 1),(R u91 Z1590 91),Z2472,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,Z880,Z1656,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z370 71),Z4053,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1076,(R u37 Z1910 37),(R u101 Z2729 101)⟩,⟨Z557,Z1222,Z2170,(R u121 Z2936 121)⟩,⟨(R u71 Z746 71),Z1496,Z2370,Z3317⟩⟩,⟨⟨⟨Z160,Z3813,Z160,Z160⟩,Z907,Z1753,Z2591⟩,⟨⟨Z441,Z4135,Z441,Z441⟩,Z1105,Z2029,(R u120 Z2791 120)⟩,⟨Z626,(R u121 (R u91 Z1274 91) 121),Z2222,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z776,Z1528,(R Z2404 u39 39),Z3384⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3961,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z958 91),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2646⟩,⟨Z462,(R u7 Z1139 7),(R u57 Z2076 57),Z2843⟩,⟨(R Z676 u142 142),Z1339,(R u37 Z2278 37),(R u57 Z3124 57)⟩,⟨Z803,Z1569,Z2437,Z3491⟩⟩,⟨⟨⟨Z334,(R (R Z3997 u62 62) u126 126),Z334,Z334⟩,Z1041,Z1866,(R u120 Z2680 120)⟩,⟨Z493,Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2920 57)⟩,⟨Z704,Z1456,(R u101 Z2322 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z849 65),Z1595,Z2479,Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
