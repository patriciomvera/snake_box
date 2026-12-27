import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1105984) (lf 57349) (lf 57349)) (lf 1053937981860438178) (lf 8265082710607389065360) (lf 679987)) (node (node (lf 2214731785) (lf 11543248940) (lf 2214731785) (lf 2214731785)) (lf 103915996881045) (lf 68725987057741) (lf 3162371)) (node (node (lf 87971199090824) (lf 14362001472) (lf 87971199090824) (lf 87971199090824)) (lf 35738356244535) (lf 1153045214564843680) (lf 3178801)) (node (node (lf 123705863905425) (lf 16644833376) (lf 123705863905425) (lf 123705863905425)) (lf 99135754527527676485877828) (lf 62129722662957) (lf 3440993))) (node (node (node (lf 188423) (lf 16107044871) (lf 188423) (lf 188423)) (lf 3288719399) (lf 14765695172) (lf 8389615707)) (node (node (lf 1812127763) (lf 12080119860) (lf 1812127763) (lf 1812127763)) (lf 12752183462) (lf 139103322218709) (lf 3383707)) (node (node (lf 18143888236565) (lf 17046683715) (lf 18143888236565) (lf 18143888236565)) (lf 140200551866543) (lf 13134568226422339960868) (lf 3277119)) (node (node (lf 55528894275619) (lf 17047683198) (lf 55528894275619) (lf 55528894275619)) (lf 1794253) (lf 139104127590605) (lf 3539303))) (node (node (node (lf 13490069641) (lf 10201194520) (lf 13490069641) (lf 13490069641)) (lf 8781505959783715651750) (lf 14430027926) (lf 140754468831452)) (node (node (lf 117110136316053) (lf 12214362166) (lf 117110136316053) (lf 117110136316053)) (lf 35738222026805) (lf 53332690001951) (lf 3211543)) (node (node (lf 6375596055) (lf 15033172047) (lf 6375596055) (lf 6375596055)) (lf 565315) (lf 62129454243913) (lf 3490121)) (node (lf 56628540203047) (lf 14832738501) (lf 140203907735783) (lf 3539315))) (node (node (node (lf 647199) (lf 10469531676) (lf 647199) (lf 647199)) (lf 1080961229026328720) (lf 6376087579) (lf 140754602934462)) (node (node (lf 963857191877664902) (lf 12482895930) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570810909) (lf 12986944728738600517712) (lf 3522847)) (node (node (lf 53330676293663) (lf 125358553464916) (lf 53330676293663) (lf 53330676293663)) (lf 125358017413317) (lf 9150666052579048063176) (lf 3490133)) (node (lf 96768164659336) (lf 62127843418185) (lf 132507192107241) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 1105999) (lf 286739) (lf 286739)) (lf 59926403964965) (lf 6107603027) (lf 8523800631)) (node (node (lf 5436219409) (lf 13892943916) (lf 5436219409) (lf 5436219409)) (lf 12148048020) (lf 51132995575837) (lf 3227907)) (node (node (lf 32437539397651) (lf 16107044928) (lf 32437539397651) (lf 32437539397651)) (lf 69823350956087) (lf 1876131) (lf 3424565)) (node (node (lf 2617548835) (lf 131956697071716) (lf 2617548835) (lf 2617548835)) (lf 99135754527527676485861384) (lf 68726792429645) (lf 3539297))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 1761367) (lf 8523833403)) (node (node (lf 46731190509587) (lf 13893009460) (lf 46731190509587) (lf 46731190509587)) (lf 3691421721) (lf 139103322218653) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 117661166649416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 860289795624386718) (lf 1892455) (lf 3440961)) (node (lf 55528894275589) (lf 128657491869900) (lf 8855504637150434525356) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446959) (lf 48934106603545) (lf 2089087)) (node (node (lf 116560313385109) (lf 116560447045686) (lf 116560313385109) (lf 116560313385109)) (lf 33539064504365) (lf 105785658228184424664121374) (lf 3424537)) (node (node (lf 12819112095) (lf 15435874383) (lf 12819112095) (lf 12819112095)) (lf 46734412161093) (lf 16175145191) (lf 3260747)) (node (lf 15503515811) (lf 14832738445) (lf 140203773452463) (lf 3219847))) (node (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 14967070875) (lf 141304359002353)) (node (node (lf 2214797335) (lf 123157785346106) (lf 2214797335) (lf 2214797335)) (lf 139100906021045) (lf 12986944727638820388896) (lf 3326245)) (node (node (lf 53328528777233) (lf 138552693194836) (lf 53328528777233) (lf 53328528777233)) (lf 98530627489893313900199942) (lf 16040960235) (lf 3424599)) (node (lf 127555161342088) (lf 53331750363153) (lf 141303419117745) (lf 10201653272)))) (node (node (node (node (lf 872488965) (lf 14362001415) (lf 872488965) (lf 872488965)) (lf 90673421238059478307602444) (lf 1744981) (lf 17181909224)) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (lf 3691405351) (lf 105181121531399715726917660) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 13422362691) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 128658297356450) (lf 3359031)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 1044945627757707400) (lf 110016382146554406048989228) (lf 3457381))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 11879702695) (lf 103367511432038939215151174) (lf 1711436586065690716)) (node (node (lf 46730922074117) (lf 125356405981236) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 139103053652125) (lf 3211535)) (node (node (lf 121506572181645) (lf 131954818023496) (lf 121506572181645) (lf 121506572181645)) (lf 4362592317) (lf 13208400238713586106406) (lf 3547567)) (node (lf 12148056227) (lf 7315529805) (lf 69826572574823) (lf 3441009))) (node (node (node (lf 9887797121270329483268) (lf 16644243480) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446929) (lf 53332287332425) (lf 14093884496544902529086)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 68723570860061) (lf 140202833862871) (lf 3277083)) (node (node (lf 12819095703) (lf 2031695) (lf 12819095703) (lf 12819095703)) (lf 55530236715013) (lf 16175145189) (lf 3490125)) (node (lf 127005875298467) (lf 778319) (lf 62129856946257) (lf 3441021))) (node (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 68725987057755) (lf 141304358904033)) (node (node (lf 5972959257) (lf 16644522042) (lf 5972959257) (lf 5972959257)) (lf 103915996946589) (lf 123710025113761) (lf 3309863)) (node (node (lf 53330676293649) (lf 126458199326806) (lf 53330676293649) (lf 53330676293649)) (lf 1035941177416278150) (lf 62129722712165) (lf 3359067)) (node (lf 32438613270563) (lf 101553901283135817486237712) (lf 9445818464107209818288) (lf 11543830572)))) (node (node (node (node (lf 1409392645) (lf 15301640199) (lf 1409392645) (lf 1409392645)) (lf 8707655931444491223180) (lf 12544182333624451366932) (lf 17181909224)) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (lf 3691307031) (lf 139103053766869) (lf 3449251)) (node (node (lf 102265185861787) (lf 15435874371) (lf 102265185861787) (lf 102265185861787)) (lf 96114251522628260181950494) (lf 1603340847951945764) (lf 3309881)) (node (node (lf 1400995) (lf 16644964464) (lf 1400995) (lf 1400995)) (lf 745551) (lf 139104396091621) (lf 3408231))) (node (node (node (lf 9739988966106397196292) (lf 102264782405656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452267) (lf 103367511432038389123694614) (lf 1711436585126035516)) (node (node (lf 46732801122309) (lf 138550545711156) (lf 46732801122309) (lf 46732801122309)) (lf 104466222637210) (lf 53332690034775) (lf 3326223)) (node (node (lf 1302559) (lf 14227767375) (lf 1302559) (lf 1302559)) (lf 4362575921) (lf 1071984270166769830) (lf 3375433)) (node (lf 15369412773) (lf 100344827939109294114897932) (lf 69826438291503) (lf 3359091))) (node (node (node (lf 112161730035853) (lf 98966515908636) (lf 112161730035853) (lf 112161730035853)) (lf 16174686383) (lf 1794139) (lf 141304358887615)) (node (node (lf 118208171548823) (lf 139650191573046) (lf 118208171548823) (lf 118208171548823)) (lf 35738221912093) (lf 9371954918371161129118) (lf 3440925)) (node (node (lf 18144022470681) (lf 17046683727) (lf 18144022470681) (lf 18144022470681)) (lf 97926090784102505085681668) (lf 136905372803273) (lf 3375445)) (node (lf 15637733513) (lf 1827023) (lf 13577312605488510992432) (lf 3359103))) (node (node (node (lf 927837191354318982) (lf 139648446742556) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094074917) (lf 68725718605853) (lf 141303956250849)) (node (node (lf 720660063086346376) (lf 13422362688) (lf 720660063086346376) (lf 720660063086346376)) (lf 851282596235411612) (lf 1153045214564942032) (lf 3440941)) (node (node (lf 123705863954585) (lf 139652339056726) (lf 123705863954585) (lf 123705863954585)) (lf 48933166964805) (lf 59930565189677) (lf 3277151)) (node (lf 10994736874783114616866) (lf 123709085524113) (lf 974931) (lf 12214919222))))) (node (node (node (node (node (lf 155653) (lf 13422362631) (lf 155653) (lf 155653)) (lf 1417261) (lf 8855378520966094717072) (lf 1666398940255895602)) (node (node (lf 3288473609) (lf 11543273516) (lf 3288473609) (lf 3288473609)) (lf 103366241058964) (lf 53332555702301) (lf 3187075)) (node (node (lf 1269787) (lf 15033172032) (lf 1269787) (lf 1269787)) (lf 35738356244511) (lf 1153045214430625952) (lf 3309873)) (node (node (lf 1008894837821505680) (lf 138553498501216) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 99135754491495030974873608) (lf 68727060930637) (lf 3473761))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (lf 7449485359) (lf 120960574849172) (lf 8389615675)) (node (node (lf 5570256915) (lf 12080144436) (lf 5570256915) (lf 5570256915)) (lf 12752183446) (lf 123709890928797) (lf 3178761)) (node (node (lf 51129237069845) (lf 13422420040) (lf 51129237069845) (lf 51129237069845)) (lf 140200551866527) (lf 130307766132933) (lf 3350935)) (node (node (lf 29140078338053) (lf 139654889193596) (lf 29140078338053) (lf 29140078338053)) (lf 1925325) (lf 139104127590573) (lf 3457387))) (node (node (node (lf 13490135177) (lf 13892780056) (lf 13490135177) (lf 13490135177)) (lf 1450033) (lf 122060220711062) (lf 140754468831420)) (node (node (lf 117110136348821) (lf 109963377180726) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026797) (lf 69825498701855) (lf 3227927)) (node (node (lf 6375858207) (lf 15034081376) (lf 6375858207) (lf 6375858207)) (lf 581699) (lf 62129454227529) (lf 3162443)) (node (lf 10846928735012479320070) (lf 15906480325) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 647215) (lf 109961632350236) (lf 647215) (lf 647215)) (lf 3691421747) (lf 6107586587) (lf 1153061708313116862)) (node (node (lf 963870386419851398) (lf 13893058618) (lf 963870386419851398) (lf 963870386419851398)) (lf 68723570745373) (lf 12986944728738600517664) (lf 3211553)) (node (node (lf 35736342732825) (lf 126458065109076) (lf 35736342732825) (lf 35736342732825)) (lf 125358554316997) (lf 7315742763) (lf 3539285)) (node (lf 127555161342116) (lf 62128917192781) (lf 132507191877809) (lf 3506559)))) (node (node (node (node (lf 9518817198302440767492) (lf 1695879) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055082509) (lf 5704933395) (lf 7986798679)) (node (node (lf 82209907429036952849055752) (lf 116559775957036) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366241058964) (lf 68725718556701) (lf 3252619)) (node (node (lf 50031738724379) (lf 2031680) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956079) (lf 1925351) (lf 3473717)) (node (node (lf 2885984291) (lf 16644866148) (lf 2885984291) (lf 2885984291)) (lf 128106595147973) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 48934106587207) (lf 8255266875)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 4362526745) (lf 139103053717709) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 123158724870216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1144019321196298414) (lf 65428391780423) (lf 3473729)) (node (lf 10773132750418740527108) (lf 1679437) (lf 1957999) (lf 3309935))) (node (node (node (lf 24740957888517) (lf 125354526933016) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605713) (lf 53332287348809) (lf 69827243663455)) (node (node (lf 116560313417877) (lf 117659958689846) (lf 116560313417877) (lf 116560313417877)) (lf 68723570860085) (lf 105785658223678075989245982) (lf 3522841)) (node (node (lf 14966595743) (lf 15436734566) (lf 14966595743) (lf 14966595743)) (lf 55530505183301) (lf 136904835915977) (lf 3293515)) (node (lf 12282355879) (lf 15906480269) (lf 9372026984762365821102) (lf 3375485))) (node (node (node (lf 1433745) (lf 117658213859356) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 122060556427418) (lf 141304359002337)) (node (node (lf 2214797333) (lf 125356808634426) (lf 2214797333) (lf 2214797333)) (lf 103916399599773) (lf 123710025212113) (lf 3211559)) (node (node (lf 53330676293661) (lf 139652204838996) (lf 53330676293661) (lf 53330676293661)) (lf 98531217785703672605851654) (lf 16040943787) (lf 3473751)) (node (lf 127555161325704) (lf 62127843385361) (lf 9445818464107210014928) (lf 10469212167)))) (node (node (node (node (lf 1409359877) (lf 14362402902) (lf 1409359877) (lf 1409359877)) (lf 103915728511147) (lf 46734814781461) (lf 17181909224)) (node (node (lf 14026940553) (lf 126455380754476) (lf 14026940553) (lf 14026940553)) (lf 4228309031) (lf 123709890978005) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 1695811) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705567) (lf 1876069) (lf 3473719)) (node (node (lf 1351843) (lf 16644882534) (lf 1351843) (lf 1351843)) (lf 1044949476249747592) (lf 139104396091627) (lf 3506533))) (node (node (node (lf 40133315338245) (lf 94568200896536) (lf 40133315338245) (lf 40133315338245)) (lf 12819243183) (lf 103367511432038939215151126) (lf 1711436586065690684)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 94905178124558541550665770) (lf 8265136760400524181660) (lf 3244303)) (node (node (lf 121508719730837) (lf 16644636744) (lf 121508719730837) (lf 121508719730837)) (lf 4362592305) (lf 13208400242012120989734) (lf 3227973)) (node (lf 15369281699) (lf 5436448781) (lf 62129856897071) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 138548666662936) (lf 95118293082253) (lf 95118293082253)) (lf 11215908654132681342992) (lf 53332287332377) (lf 14093884496544902398014)) (node (node (lf 84023517438318590189256710) (lf 131953610063926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738221977645) (lf 140202833862815) (lf 3326235)) (node (node (lf 14966579351) (lf 2031823) (lf 14966579351) (lf 14966579351)) (lf 55531042086981) (lf 136904835899593) (lf 3178833)) (node (lf 8486322024707295297670) (lf 909391) (lf 62129856913489) (lf 3473789))) (node (node (node (lf 1433759) (lf 131951865233436) (lf 1433759) (lf 1433759)) (lf 3557187621) (lf 53332555816989) (lf 141304224751857)) (node (node (lf 84628054144109948558278664) (lf 138550948364346) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139100905971885) (lf 123709890896033) (lf 3326247)) (node (node (lf 87046200935750735069642768) (lf 131955757547606) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1035945575865442438) (lf 68727060930667) (lf 3277149)) (node (lf 58827831877675) (lf 132505178579145) (lf 9445818464106941382832) (lf 12080021511)))) (node (node (node (node (lf 2483200005) (lf 15301927012) (lf 2483200005) (lf 2483200005)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 17181909224)) (node (node (lf 7674638256168252833928) (lf 139649520484396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93696104730988573316399126) (lf 121510733455517) (lf 3482023)) (node (node (lf 119857371906203) (lf 16107044931) (lf 119857371906203) (lf 119857371906203)) (lf 105015911309487) (lf 13134568226422339960868) (lf 3359035)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 876623) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 10201071640) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226791) (lf 14899929286) (lf 141304224653533)) (node (node (lf 83417800140907063963435012) (lf 139650057355316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366643761306) (lf 69825498701915) (lf 3408145)) (node (node (lf 4228112411) (lf 14228774996) (lf 4228112411) (lf 4228112411)) (lf 4362575905) (lf 1908841) (lf 3408201)) (node (lf 1026919682631049378) (lf 14027432133) (lf 110620845065368920025317422) (lf 3391859))) (node (node (node (lf 253969) (lf 100066027552796) (lf 253969) (lf 253969)) (lf 11879686289) (lf 6376104027) (lf 141304358756543)) (node (node (lf 118209782161559) (lf 12482773050) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311917) (lf 1843297) (lf 3473693)) (node (node (lf 35736342749213) (lf 17047347326) (lf 35736342749213) (lf 35736342749213)) (lf 117111747322053) (lf 16712081641) (lf 3391829)) (node (lf 11879620745) (lf 1958095) (lf 13577312605488510795824) (lf 3383707))) (node (node (node (lf 1187857) (lf 98967589650476) (lf 1187857) (lf 1187857)) (lf 4094074901) (lf 53332555767885) (lf 1157564759124410592)) (node (node (lf 87971199107220) (lf 647232) (lf 87971199107220) (lf 87971199107220)) (lf 1135011022429847708) (lf 1013431976714698912) (lf 3457325)) (node (node (lf 88521223381137) (lf 125359358771296) (lf 88521223381137) (lf 88521223381137)) (lf 44535120453641) (lf 68726792478765) (lf 3318163)) (node (lf 102816082665643) (lf 132505178546321) (lf 974899) (lf 12482723847))))) (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 286725) (lf 286725)) (lf 26941055131685) (lf 8855446076609906966672) (lf 8523800679)) (node (node (lf 5435957257) (lf 109962706092076) (lf 5435957257) (lf 5435957257)) (lf 12617949348) (lf 68725987057693) (lf 3195139)) (node (node (lf 17044376608787) (lf 15301640256) (lf 17044376608787) (lf 17044376608787)) (lf 69823350956091) (lf 1892581) (lf 3375413)) (node (node (lf 1008894837821472912) (lf 139653010145376) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 99135754527523827993837576) (lf 68727060930605) (lf 3490145))) (node (node (node (lf 581639) (lf 2031623) (lf 581639) (lf 581639)) (lf 4228243499) (lf 14765695124) (lf 8523833451)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 12282282134) (lf 139103322218701) (lf 3227913)) (node (node (lf 85835946946058649289785356) (lf 13893173320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200551833775) (lf 128108474179749) (lf 3375425)) (node (lf 55528894341157) (lf 1794255) (lf 139104127393965) (lf 3309933))) (node (node (node (lf 900803498022609030) (lf 116558433779736) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416622125) (lf 53332287348821) (lf 140754468700348)) (node (node (lf 98966516727957) (lf 12214460470) (lf 98966516727957) (lf 98966516727957)) (lf 35738222026781) (lf 69825364451415) (lf 3277079)) (node (node (lf 86441664369572614550798358) (lf 15301640271) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 680003) (lf 136904835916005) (lf 3195211)) (node (lf 11745419427) (lf 13758931085) (lf 140203773485287) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 10469629980) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 104576584825608357357961242) (lf 140203706269886)) (node (node (lf 1253401) (lf 116560715481146) (lf 1253401) (lf 1253401)) (lf 103916399665325) (lf 12986944728738600452128) (lf 3178789)) (node (node (lf 53328528777241) (lf 131955623329876) (lf 53328528777241) (lf 53328528777241)) (lf 1630279) (lf 7449960491) (lf 3359063)) (node (lf 1044931881714614408) (lf 53331750395921) (lf 141303419347177) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 14227767303) (lf 1335431) (lf 1335431)) (lf 90673421238059478307651620) (lf 6107619411) (lf 7986798647)) (node (node (lf 9731940489) (lf 117659287601196) (lf 9731940489) (lf 9731940489)) (lf 1499191) (lf 68725718491165) (lf 3260675)) (node (node (lf 50031738707987) (lf 16912449600) (lf 50031738707987) (lf 50031738707987)) (lf 69823350956063) (lf 1892515) (lf 3506485)) (node (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 128106595131529) (lf 59930162339885) (lf 3391845))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 52232775721031) (lf 8255135803)) (node (node (lf 29139004497941) (lf 117659824472116) (lf 29139004497941) (lf 29139004497941)) (lf 4362510361) (lf 121510330736797) (lf 3326221)) (node (node (lf 86322065875085) (lf 125357748158536) (lf 86322065875085) (lf 86322065875085)) (lf 1144019321196298398) (lf 13208400242012188368966) (lf 3506497)) (node (lf 10773348923200854310916) (lf 5436448837) (lf 62129856929895) (lf 3375473))) (node (node (node (lf 42334217805837) (lf 126454038577176) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446957) (lf 53332287348761) (lf 69826438225983)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 33539064438813) (lf 123710025195735) (lf 3195163)) (node (node (lf 10671579287) (lf 16107044943) (lf 10671579287) (lf 10671579287)) (lf 55531042054213) (lf 16712016103) (lf 3342667)) (node (lf 15503581351) (lf 663631) (lf 9372022478413690945710) (lf 3391869))) (node (node (node (lf 1695889) (lf 123155772080156) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 1810525) (lf 141304358969585)) (node (node (lf 1677893641) (lf 126456320278586) (lf 1677893641) (lf 1677893641)) (lf 139100906021037) (lf 141302345490653) (lf 3227943)) (node (node (lf 35736342700049) (lf 123159664394326) (lf 35736342700049) (lf 35736342700049)) (lf 127008023060679) (lf 1925291) (lf 3490135)) (node (lf 1400875) (lf 62128917192721) (lf 9445818464107210014896) (lf 10470088732)))) (node (node (node (node (lf 2483101701) (lf 15033171975) (lf 2483101701) (lf 2483101701)) (lf 6936768500368374268044) (lf 12544200349672429731908) (lf 2097401)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (lf 4228309015) (lf 139103322218715) (lf 3350935)) (node (node (lf 102815008792731) (lf 14227767363) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672815) (lf 59930162274341) (lf 3211577)) (node (node (lf 11476983971) (lf 138553901154406) (lf 11476983971) (lf 11476983971)) (lf 1044949476249731208) (lf 139104127639781) (lf 3539301))) (node (node (node (lf 40133852209157) (lf 98966247473176) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 103367511405016791359471638) (lf 1711436586065559612)) (node (node (lf 46731190509573) (lf 131953475846196) (lf 46731190509573) (lf 46731190509573)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 3260687)) (node (node (lf 8117288054694580748428) (lf 138551887888456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592289) (lf 128108608413863) (lf 3227975)) (node (lf 99517413499043) (lf 6241755205) (lf 69826572574767) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (lf 11216124826914795126800) (lf 48933972287513) (lf 14093884496544365527102)) (node (node (lf 84023517546408279781031942) (lf 16644489270) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738221977629) (lf 140202699612375) (lf 3375389)) (node (node (lf 14966841503) (lf 16912449615) (lf 14966841503) (lf 14966841503)) (lf 46734412128261) (lf 16712016101) (lf 3211601)) (node (lf 11879637157) (lf 1712335) (lf 62129856716849) (lf 3506557))) (node (node (node (lf 1695903) (lf 16644276252) (lf 1695903) (lf 1695903)) (lf 3557187605) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 139100905971869) (lf 141302345474209) (lf 3309867)) (node (node (lf 88521357631641) (lf 16644751446) (lf 88521357631641) (lf 88521357631641)) (lf 1646665) (lf 62129722712109) (lf 3162463)) (node (lf 32438747488291) (lf 132506252353741) (lf 9445818463007429755056) (lf 12080701492)))) (node (node (node (node (lf 4630814725) (lf 15435874311) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 12544200349672429617172) (lf 8523849851)) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 139103053766813) (lf 3514795)) (node (node (lf 119859250970779) (lf 2031683) (lf 119859250970779) (lf 119859250970779)) (lf 105015911309471) (lf 1603338648727093284) (lf 3440955)) (node (node (lf 29140078338083) (lf 139654083887216) (lf 29140078338083) (lf 29140078338083)) (lf 12175328519692063703106) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 10268844169) (lf 10201096216) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 122060220711062) (lf 141304224522429)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 104466155389082) (lf 53332690034719) (lf 3490065)) (node (node (lf 6375596059) (lf 14362001487) (lf 6375596059) (lf 6375596059)) (lf 4362477601) (lf 62129454243941) (lf 3424585)) (node (lf 1368103) (lf 14832771277) (lf 110621361578709332567638062) (lf 3424627))) (node (node (node (lf 385041) (lf 102265050841116) (lf 385041) (lf 385041)) (lf 16174686381) (lf 6241869907) (lf 140754603065566)) (node (node (lf 118209782210711) (lf 12482797626) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311901) (lf 53332690018385) (lf 3490077)) (node (node (lf 35736342749209) (lf 117661971955796) (lf 35736342749209) (lf 35736342749209)) (lf 125907840344261) (lf 16175145161) (lf 3424597)) (node (lf 15637717129) (lf 1712209) (lf 13577312605488242360368) (lf 3408255))) (node (node (node (lf 3288473613) (lf 100067101294636) (lf 3288473613) (lf 3288473613)) (lf 3557072917) (lf 68725987057749) (lf 1157564759124345056)) (node (node (lf 84122707067016) (lf 1695808) (lf 84122707067016) (lf 84122707067016)) (lf 1135011022027194524) (lf 1153045214564941984) (lf 3522861)) (node (node (lf 123705863938201) (lf 126458870415456) (lf 123705863938201) (lf 123705863938201)) (lf 44535120437257) (lf 68727060930661) (lf 3375457)) (node (lf 102815948431523) (lf 132506252353681) (lf 1007699) (lf 12483354682))))) (node (node (node (node (node (lf 548869) (lf 1695751) (lf 548869) (lf 548869)) (lf 24741897609229) (lf 5839167571) (lf 8523800663)) (node (node (lf 5436088337) (lf 11543371820) (lf 5436088337) (lf 5436088337)) (lf 12617949332) (lf 68725718556749) (lf 3219847)) (node (node (lf 32437673631771) (lf 15435874368) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211743) (lf 1925349) (lf 3391797)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 99135754527527676485877768) (lf 62129722466349) (lf 3514795))) (node (node (node (lf 1122439) (lf 2031751) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 14295793812) (lf 8523833435)) (node (node (lf 46730922074131) (lf 12080242740) (lf 46730922074131) (lf 46730922074131)) (lf 4362526773) (lf 123709890863261) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 116561655005256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551833759) (lf 1062977070777794724) (lf 3408193)) (node (lf 55528357404677) (lf 1925327) (lf 9298240007368016167116) (lf 3211631))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 62125695688749) (lf 48934106603593) (lf 139104060407996)) (node (node (lf 116558702772373) (lf 13893025846) (lf 116558702772373) (lf 116558702772373)) (lf 68723839311931) (lf 69825364418591) (lf 3408153)) (node (node (lf 10805829783) (lf 15302516836) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 136905372803303) (lf 3244363)) (node (lf 12282290339) (lf 15906611405) (lf 140203773485231) (lf 3187075))) (node (node (node (lf 1187975) (lf 13892812828) (lf 1187975) (lf 1187975)) (lf 3557187619) (lf 14967087323) (lf 141304359002361)) (node (node (lf 1677910037) (lf 117660227125306) (lf 1677910037) (lf 1677910037)) (lf 103916399665309) (lf 12986944728738332016672) (lf 3309861)) (node (node (lf 35736342732817) (lf 16644735060) (lf 35736342732817) (lf 35736342732817)) (lf 56630687899719) (lf 13355992209000642732074) (lf 3408215)) (node (lf 127554490237064) (lf 62128917192777) (lf 132507057660081) (lf 10200743943)))) (node (node (node (node (lf 1327238) (lf 14228185172) (lf 1327238) (lf 1327238)) (lf 90673421184014633310388236) (lf 5839151123) (lf 7986667575)) (node (node (lf 10805715081) (lf 123156845821996) (lf 10805715081) (lf 10805715081)) (lf 4228309043) (lf 105180088500219139439820828) (lf 3285391)) (node (node (lf 10404224882845128286226) (lf 17046683712) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216705591) (lf 1925283) (lf 3522869)) (node (node (lf 11208532131) (lf 139653278580836) (lf 11208532131) (lf 11208532131)) (lf 936859236700815496) (lf 68726792233005) (lf 3424613))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 91277957943850287122169894) (lf 48934106488855) (lf 2072701)) (node (node (lf 46731190542357) (lf 123157382692916) (lf 46731190542357) (lf 46731190542357)) (lf 171527438237720) (lf 139103053717661) (lf 3162383)) (node (node (lf 121508719763613) (lf 126457259802696) (lf 121508719763613) (lf 121508719763613)) (lf 1144019321196232862) (lf 13208400242012188368934) (lf 3522881)) (node (lf 11611185315) (lf 6241787981) (lf 69826572574827) (lf 3408241))) (node (node (node (lf 9887797112474236461060) (lf 131951596797976) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695672337) (lf 48934106505241) (lf 14093884496544902529118)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860077) (lf 140202833862875) (lf 3244315)) (node (node (lf 14966579355) (lf 16107823216) (lf 14966579355) (lf 14966579355)) (lf 46734143692805) (lf 15638257865) (lf 3457357)) (node (lf 15503646887) (lf 647239) (lf 1974385) (lf 3416479))) (node (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 53332555817045) (lf 141304358969569)) (node (node (lf 2214797321) (lf 131953878499386) (lf 2214797321) (lf 2214797321)) (lf 139100906021021) (lf 123710025212065) (lf 3260711)) (node (node (lf 53330676293657) (lf 125358687682646) (lf 53330676293657) (lf 53330676293657)) (lf 963883583378350214) (lf 1941613) (lf 3539287)) (node (lf 32438747504683) (lf 101553310987325458780586000) (lf 8892402629997261095088) (lf 11543085063)))) (node (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488486564) (lf 12544200349672429731860) (lf 2040040)) (node (node (lf 14027071633) (lf 16644407340) (lf 14027071633) (lf 14027071633)) (lf 7986470967) (lf 123709890977949) (lf 3416479)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 69823216672799) (lf 1603340847951945796) (lf 3277113)) (node (node (lf 1368227) (lf 139653412798566) (lf 1368227) (lf 1368227)) (lf 647245) (lf 139104127639725) (lf 3359079))) (node (node (node (lf 40133852274697) (lf 100065759117336) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 103367511432038939215052822) (lf 14020088513050138345532)) (node (node (lf 46732801187861) (lf 16644472884) (lf 46732801187861) (lf 46732801187861)) (lf 104466222637226) (lf 1826911) (lf 3293455)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356162593) (lf 131407143297191) (lf 3342663)) (node (lf 12148121765) (lf 5167947789) (lf 69826438324327) (lf 3506545))) (node (node (node (lf 112160656195725) (lf 94568469331996) (lf 112160656195725) (lf 112160656195725)) (lf 11879702701) (lf 53332287234073) (lf 14093884494345342271550)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311925) (lf 140202699612319) (lf 3391773)) (node (node (lf 1318945) (lf 16913129596) (lf 1318945) (lf 1318945)) (lf 55531042021381) (lf 15638241481) (lf 3342673)) (node (lf 15637815463) (lf 1695943) (lf 13577312605488510992464) (lf 3539325))) (node (node (node (lf 1695919) (lf 138548935098396) (lf 1695919) (lf 1695919)) (lf 29140480991253) (lf 51133398294557) (lf 141304224686305)) (node (node (lf 84122774184073) (lf 548928) (lf 84122774184073) (lf 84122774184073)) (lf 139100905906333) (lf 141302345375905) (lf 3326251)) (node (node (lf 123705863954589) (lf 138552827412566) (lf 123705863954589) (lf 123705863954589)) (lf 44535120453701) (lf 68726792478821) (lf 3211615)) (node (lf 58827831861283) (lf 132506252353737) (lf 1007735) (lf 12214255623)))) (node (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (lf 3288719403) (lf 121510330671253) (lf 8389615723)) (node (node (lf 1812111379) (lf 102266661453876) (lf 1812111379) (lf 1812111379)) (lf 104465886920854) (lf 123709890928845) (lf 3547567)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 1603340847750348836) (lf 3522875)) (node (node (lf 55528357404707) (lf 16913465468) (lf 55528357404707) (lf 55528357404707)) (lf 1695949) (lf 132507057627309) (lf 3506535))) (node (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 14899929238) (lf 139104127525053)) (node (node (lf 117108525703317) (lf 12214337590) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 69825498701911) (lf 3277077)) (node (node (lf 4228112407) (lf 14362992726) (lf 4228112407) (lf 4228112407)) (lf 11806208975238779502624) (lf 57731273498697) (lf 3457353)) (node (lf 56628540137507) (lf 15906513101) (lf 140203907735787) (lf 3506547))) (node (node (node (lf 647185) (lf 10469507100) (lf 647185) (lf 647185)) (lf 16174686353) (lf 6241869851) (lf 140754603065534)) (node (node (lf 819742003801809030) (lf 109963645616186) (lf 819742003801809030) (lf 819742003801809030)) (lf 68723570810925) (lf 53332690018337) (lf 3522845)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 125908377215173) (lf 16712016073) (lf 3473749)) (node (lf 15637815433) (lf 53331750395977) (lf 13577312604388730732592) (lf 3441023))) (node (node (node (lf 5435957261) (lf 102266124582956) (lf 5435957261) (lf 5435957261)) (lf 11363464594523139899412) (lf 53332555767837) (lf 1157564758855909600)) (node (node (lf 87971199107208) (lf 14227767360) (lf 87971199107208) (lf 87971199107208)) (lf 1564735) (lf 9445746397716005126304) (lf 3522863)) (node (node (lf 123705863938193) (lf 131956428636256) (lf 123705863938193) (lf 123705863938193)) (lf 48933703852041) (lf 62129722662989) (lf 3408225)) (node (lf 129205167022243) (lf 8855446076609906966728) (lf 1007667) (lf 524295))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc2af88508e1709742ce85f48dbb06dc36dc25d03d51a86320850713790f061e183c10c81146e0db8a5a89ef00c4003861710a1001e01984f712661a8429d84f7153e001c16a8081006600c402d80150026005c00880030002155428d892c8d4300cc27b861712651a6e2cc864089ef2a7c00382d5010200c402d80150026005c0088003000213dc29d85570abe262c28dc51d0f1e1e4434c869b0db21c2c095827f08be098c132811314da034227bc11f019a01ec017851b005a01bc413839301fe060c27b861a8a3700bc0038a9f023e033403d80ff001e1a840c181491522146a350c02f019a003c0038a9f01fe2734541827100f605e403c8a9d038a29e4119829f0a37185c221c2a711a90d76541839107260d74202442f93620a22107c36d0881075e30e858b0c6501764e9853080af0bfc15e400780ba040c0428083010200cc03d80150026005c008802f000e015c402855f104d015e29d80cd00ae22944998a4f0aaa282c49682bf0a361474442878f05e60b9434c893511be1f4424581bb8c4618d202bc53b019a15742a785570abe264c4c58953116e295c107851d112e1e2c3c6878f0d421a5c34c87970efe1b6407f805703ae095c03c814b029205e414f898111aa11fc30684e90a6210bc1b2844312e9015e0db81e112a6047c07f800f038a065403c805702f20afc4c0847f0255001e02e80cd010200cc00a8013002e004401781bb000e1b6c4528a4f036e273c14281eb057e0bcc12e89351262122c2be86dd02551b6e30b88b7036e079c0f5825d133227344c58a3f14e60d9400781c7039223544c9860d0a7a14c44e9851c83ab17f431a41bb805600b43fa8805147628fc5394007805e0044009807b006602040668aa7010600540038885114a24cc52789cf0db624d44d881e70462294c1304007805e2a9c00381d50a2626c40dd41d583aa185c52a4007805e004400b80130102033454f80830062017c02d8015000e000c00081e71552144c30b889712a622dc52b82d90db628fc4cf828505d2003c47881c9021629142c68579073a1d1434386c101a610a41b98a729553185c4e6898a954f07a40f5802b14552a960f48a2b03d52a8e3da87d29543031c1444a9f80662a6e54d88f8953b06bc12b81c503c92a6e51c890a953306540074a97838e003a02bc215042e0f2c02b40cb819603f254ac7910f6a1d7a549c02b001d146e2aa855b0a9a24b4498851b125d2a460e3829e8dbb18e436e8a8f8f0e1f52546c2331517052403c41bb832606ea544c80113992a1e0078a85838e0a92541c3d507ae0e4a36fc69f0dbd2a0615f8a0a94ff1ebc53ec7cf0f1929ee3fa89cc94f307ac0f4818f0375083e4cc89930b02146c10782bf059a07b415d88f094ef1e3434b87af0bbd1b6e171858b09161b6c1084a758d2e1dfc2744a398abe185a02ec03100ba016c14c8a3894e70e4c1c883bb06c529c6170848502551bee20384188db704ac37d87b50db529be28288b294db1b04535c7c90d9929a6411800e94cf20044d846f9904e003a107c51d0df2083a50ac4e90eb728543ad4a6588da10924eec9dd0f19298e0db828894c31fd40074a5f88da1082383c7070e4d1fc63f8800e94bb06bc0074a5b85e60a1252cc5a30c8d295e45b8a3f12cd295645b8a3b1315294e339861a94a30fdc1c94a4f914a28fc4934a4d8cea186a525c80f127601e2524c3f70a05291e400800e8a37160429e82110df2146a522c2110a3e1be637c8a438f8a1e3a520c7fd001d28fe06080fc947b257c4b5866f12cd28ee2ab81b903cd28e60028003000203440e186c50ddf1ea43774a378fb20cfa51ac64f146728343be4a31829e046a517c3c106c128b60c982849457063c0074a298fb61eb2513c5b30b5a2896032839d0d62288e3e4874494430a84152815101c1287e1a38426943b128c2124a1b8942109250cc72d0f0b1e1c3c245258a4a109a50bc4e30f9a28563e7877e942727643d74a11941a1eb24ffc2bf05091f664ff87d88f371f143cd4a0f88fe05ac2714a0d8fb61f62505c9b1050928263cd87c50fbd281e15188c2940b1e5c29745cb839e0a8429c850b047e172a501c43314031f7c3b4c7c50ed127fe3ed872493fb2734496470f8d3e1c3a4fdc6030c6a1ee44fcc7db0f9527de34e870c93eb122c31a49f3830201e202cc3c900b127c63dc860293df019401d86af0f8e1a8a4f6c1fd001d0876029821c93d71cdc35cc0650d2a1ae24f4c48509c5279e0ca81d293cb097c01e81e893c7101c30149e18e121f4234ec69d0ec1277e249849f075127763e7872693b71c9c4ecc7cf0f99275e1fe84fe93ab06d400749d38f1627463ed87968e231f6c38849cf925a20144e6c509001d272e0c98510939304ac093804b0212041c00580650d0a1f2435849c78ab6184a345c00b0d131a2c34449c58a32270e38589c18f6a1e42397c69f0e5d0be618f82f8937f1f3c3ad49bd892a12941d449bb80d201ac19449b980160e7434487c30e8d26de25086408e131a6438449b58c4618ca349c00b0d2a1a4a383c7cf0e0d26ce03282550e031abc3e3870082ff06dc142417782fe05dc03c49b18362003a4d7c549039e07a24d6c8df11d623941a684148323064400741c1838216cc29749ab87c6120c27449a986be10824d3c2a7116d269615382ab1069) (q (ReplayFast.packedGroup 6 0x1c7a37bc7db0e351b3e04a8a8c8d131f6c4f840b981720cb6088800b0d121b3a195c32d00e60caa27dc3f909f516ee1ce85bb0e8a1f243d3403383f20e7401986f69713193c5c3c4b708752e1606e82a29707119c3304b8189a21992586cb0d0c692d8e4008b628f2f1f6c3cb852c96ff036c21e4b7d80f22dee014802b053d2de6021810093ef0bac4fb4b77881226e25bac4c7098a28925b9c5ab0cc92dc60de81e886ef13841bb843096df16c42974b6d8c3a18d235ac7a90d6928163ed8a0496d707cc1594b69880e105a5b3c3db07ae14e25a7c81f001d016602c8b4e96cb119c21d4b63952e0a825b0c325064e01e25a7c03d01352a3e1938b4e8ec31d84547863896bf18d45aec5fd08292d6e203843496b3162c2c2898896af00a40074b5587ce177a5a9c03d15492d4615081cb00f22d3e06b82a2969b036c5a5c1cf054909d6300827508312d262b58200842b06bc0fe8214968f097c02081e8968b0a740f44b4384ca0b2c13f4b41881a12e42184b3f8fa218c259ec61d0ca52cee029817b026d1a063e3868100151cce3e187329673010c0f446a58f861a9259bc55f00860e5259ac54106ce0e0421887210e7129d64cb860d11b11f3653a87cc966727443e54b318ab6185a597c623165b121431a474d8e9a0e72595c2ab11b12ca630b86150ab219f2593c53b0c2d2c9630b89a088d712642354a8b854a0a8c11d8a8a96472c54590ca9d0c692c7e16581ba963b0b1c4da438d871a011258dc02f0336078258cc407088e0d3420c8a950a2d2c5e2af804307212c5623e8416962717f420b4b11869a145a587c2f105092c3654e8416961718cc584ca130bbd2c1e0e38a208e030d9c298425384a61c040324b058c662c0e3c88516954718c43c8caa30f212c0622b8a148d9715f431946c98f8a1b2234fc69f0d952bfe156890e8d631ac40324afd86ce14b257dc0c1050d270e4e1827e95f3030c1434af780ca1d4c3e386ae95eb1cbc19f4af3839e0a82578c673138d2bbe33a8984942b0f9c27447478e8e0e724f1ca1515c51ee6203860b0832278c3ac87db0f712bb606d844095d70d342a1852095d302dc573c47f15c711445714ae5869a1bea571c34d08392b8617f82a095bf036c1514add8aba17d256dc1c705411d263b9868f873a1a3c3a44ad9837a14c208ec14d023927ce0bc89f28ecb036c15247438a76145a027c3e307da0e7402787430f8e1aa2390c7db0ec90c6603283190d6a1ea439044cd899a10ea4fcc9f90e352b5e3f689cc95ab096403c4ad38a1a003a568c5930b360ea2567c0db087d1a0e341874307392b362d884bf0ca92b2e3e4868495930944563c3ed0bbd2b161b9854f06dd2b0e30e8632958306240e14abf829e11a426c4abd880e10ca32bc385010a0e0232ac6570bee195255dc629056517ee2fd85ff0ca508f611e823503d12abe31183010c6a2ab64ed833e953b1f443aec7c50eb91a5e05e8696953707f415b49f793ee01e4548c115063a0ae24fbc1fb13ed2a0611d81e8806316c42eb40018062000454e4a3f8e8a0e72503c26b06020ad24fbc31b056d27b633386448f1f0afc14346d7858623ca34cc1b905111a5e17a82868d2b0c8419180788d0f134433045e9835e07821aec1150575032e0fe82ba810302fc51f40338d2a1d3200bc4bf0ca5004e4f682b68023095c03c40018002033404180810066004c008802f002e2abc0654125817a0a1a065ca9b155a032c4028a0b057e049436b86970e4e033419f82ff052a281a065caad1472209c1ae80cb001d0d764138a808197033409286d70d2e1c9c19f82ff052a2a4200bc0cd006601ec01780171536032c4528805124a0a9c1ae88c2819700cc54d802f00f6033400b80cb116e00bc066807b054e2354413895306bb03fc0ba8079001e071415240cb8abe03f430d8687017e032c015802d03d229cc1c985e906b9032e07f81750abe2a0c03c800f038a064c0f340178002020401980150026005c00880cb0d311b660e5831b053d186e2af861a8d332294431893311f20b5430b81250a76155436c892d0d321e3c28e40cb80662a6c066802f157621d42af89f701952aee00080cd0106020400980111576049436b86970e4e0cfc17f82951472209c0078a919522235255dc2d5147222da55cc2db0b1618e255bc4a90c892ac617a8644800300c40008a9d80662a7441f442f8fd2282a003c0c3085d00060008007019a00cc0178ab0956b0f041b14ab385fe0a8a558caad155f02f407e4aad90c628e443a4aab88c2117c27240018066000454d4aa9941a1f2a54fc1e9031e07aa514c47d09d1043e51487968003001c0668033006200bc087883f114a218c0008a57124d043e018810f153b28e44284a6d8cce18424e7c2d710a5043e00380cd005e043c2af8875139e295e05f80fc94ab07f410b4a4f863e0a8a522c2d305ae2262087c007019a00bc4fb810e947f12bc21249f781fa02fc30b88748d9b143c1d4468782fa03fa087c617139d0006003803100b6005400980170006000415380d10d821a1c3668111021e118c22f82650582106c4fb827e939f001c018805b002a004c00b8003000222dc4d380d10d821a1c3668111021e118c22f8265058209fc386878712ce1d8420d49bd8366079a3c6c1b514b513de3e786d6800f00cc0188007107e) (ReplayFast.packedGroup 6 0x1154305836716321bec3ac875f13a21bfc29685d1070105fe2af89350aaa26341a6854d132a11542ad899b17a602bc29d866f121a268c0b185b1055a22e40bf88990b0209345d8851682ff255448f882902fe30f4479830517b218a43f287dd0e5e1c6c4df8a7d067e106420e851704920944300845d091215c415a8107144930f60db82e5050905fe15f82d502fe22e25e9cbd30ab6266a5e9cbd30aaa26325e9c98308fe059422980af17a6157c49a49eb93d60da261dc3f7072930e605f84248e271cfc3894c3786c2108261ac40d081e26e2619cac31863284c2ec4c2f85fe2f32601c2bf05ae0b6c44f887f18060a12616c9c10fa618ca615c607097e193a614c6331426175a613c451083a2f241a48a24981f02bc2458c0f180930962048475181a18d251aca3509c11bee22486fa9847114c23e8c0f0c61308637f875e983f0bc460b4c1d88922da20acc10702b2049a60dc5df0bb20fb41f18a26983311f41f3863107121cf43e84c17850a06d45234c15850a06d45344b058afa0d345824c1388a62c52608c9d90c6911960858464981f1f443ae841c981b1f443ae841498171414604c509169d301e2058418980315f46004c058c460b444fa48618b6e14b23f5c7eb10c22892601c1b514813006475850914811e9616382cb114116462c8839d0f492ffe535811097fb2a244824bfb905a24845124bf99042246c5124bf790e60bc444a4bf590da0bc44474bf38a121e725f8c50914d11d2628487c0891f1d242474bef879a0f442704887868a0d0420a4883879a0f4c2eb47ef910e1fbc4418a2497db251448b881914492bde2d6852c94df15fc2b885150e9a1a4c20580a708310fbe2ec85df04562bdc1f744ff8a0a258a248c93b0751116e53788b087eb0fd427f4315862e0c54358426f84de102c35d43b588b6105c1da849097d711bc2714be985ea217a5f3c3cd07a617725f2c3af075a10723b9c2f305ea215a1dac417076a1062248c68f0ee612425f1c3450682106222dc40908b6105a232c40908de12ec2324be187a60f443274bdf868a1a22189c62909860c4a188c629062216d43284bdd8fc21cfc2964bdb8d7a1f7a5ecc30517412f5e0d4851c97ab263428487be97a70f9c4f14bd1850a22640da87be979f160444c4bcd837a0a825e5c5b10c0a193a5e4c40908de105a189c3130ca52f1e0c986f8978b181c4ba4bc38b622e84508ca110bb12f0628686f8977f142437c4bbd91fa0ea25d7cbaf08812eee185830d0d212ea65d48384977329f439d4bb78c520c1400b40e185420a940a880e0976b05bc0b1886c976726fc20e4bb194fe17625d7c0dd09b210ea5d6c7850f6d2eae22980af08fe105a5d4c73b174f29f428e4ba58c52005a5d1c0a50f1d2e863148b8e973f0d1c28e4b9d8c9e28042184b9b88de11ec3a64b998fb22e3a5cbc3e907be2d225cac28505122e4e17a80c6802f181c00b4b918a96185a5c7c6050b6219425c6c34d0a392e2e39e87de969312ec2618a24968f14344c94ac58816105a51fc667121d184633c861093cf160457548178a1a1efa409c7bf036a0a1237ac3e3144907e600586f503f1203e33985470c25201650686508fdb1e3452047db8f1a1be23e7c67512051f2612685de8f8f12140b581268f8b09242b98a24843b0bac10e47c3835e071c15282a101ae0c6c03c803d04b60782372c31f056d07ee0fd81fd0e4601e2340c6810d161b943a3858903591f0640b800e8f7f20ac00747bd8fd2003a3ddc7f9001d1ed6407800e8f67204c00747a98fda003a3d1c81b001d1e76417800e8f0f2014007477b87ae2b123bac809001d1dc6016800e8edb00ac4f3437387ae0dca1b7c3d706dd0dc61eb83708e47202c007436b879e0daa1b4c3cf06d10dae1a1836a86d30d0c1b446f38e461bca374c7230dd11b4e39186d28d5b1c8c35646a78e461a9a1cec77b073901963bd806480171dec005468d8f521a32376c7c30dd91b0e3e186c28e6b1f0c39a47518f9228fa342c7c90d091abe3e386ae8e631f1c3ba422f8e6208ba0a2c73102891bf639886fc8d7b1f1435e473d8f8a1cf235dc7cf0d751ade3c386b68d671e1c359474f8f0e1db23a0c7870e81159e3da856687731ed41dc474b8f6a1eca39fc7b50f391bfe3da873e88cb1f6c23246038f7e180a370c7c10c051af63de86028d771eec30145678f46159a232c77108c90ee63a783b88d6f1d441dc439d8e960e72117c6ff045d0516370814481171aec04546b38d7a022a032c6b700c91abe35780648d231acc032400b8d22002a346c68d0015272616689c886ef112c1bb4b358c162cd2027c3cd009d2abe1638aae8b770f4c2dd49ef803e27ba0e0c60d03812b2e2ae8b469583007c5604a3b808628ea0e1c0230385034601080d08b7b0f4c2de43f1879a0fc2265c3d1099513261e884c886b30d041ac403b803e00ea01cc01f00710dae012836a86d300941b443ef879a0fba06ac02101a9034e01080d2957f0c7c332438d804e0e32022c0270089100e1ea840288030f54200440587aa10121ffc3d507fd038601480e081c700a407140df8052037a4f3c23713cd074e01581d289b30f6426c45cd87b6173211cc23916912a361ec8abe94472c4c31a46b58d6a01924f8c00b15961b023a2c39d14461dda342c68500151c7e15a871b8e62))) (q (ReplayFast.packedGroup 6 0x239c225836717720d3447288db054e325c626889e8ffb1fb44798b8907ce1fb4479853f06ea1ff42948371087632b425b863916121f543c284e5067a236a5dcc51717720e02662c34d08fa330e5818638998319b44e34b0f836e2c3a652c7ed11e6156c2aa8ca511dd32fe28481d2997b15342ad88ed0b6223ba65dc4711973188431a4cb78f3232d64df8414995b11f465688e49967029401781009963130425c8a2499571cfc3af4ca98a3a0294653c19b0511326e1f3848516110e2e1c58614993315543094b09961218e2646c46d082d2b6656c82a498e3103426286070b620d9c5ce47c584921f14512861f0c652c8e2da85af14492886203847d1645285e50b86348deb0f9c2a080308717323437a838b08521ff451049dd93ba0cfa633c54d0a710e2e1c58b3111dd308e052828881db0df4076841c8717239c1c588da984330841c44c198afa0d342a18c2301da306262acc670efd2cce2be854316150e2e30b87ed11e6300c37a883907162ccc47a866f11d205bc2a6853b0fda23cc3fe855f0aaa237c1b888eb0afa3004472843b096e31dc3bf8a7d13b2145c31c8c53868e297a600c57d07ce2c4451487850f252cce3f688f31806187460082ff0a9a155447688eb171e15f45994c01991a0a82599caa915851bd630b855f19521bd446d8679195623ba520cb33158526b62a083670b6631c2470c09d01a123762a08367070d1bd63fe86170dea036c2a688dd11de156464d48dd8dea1fb42e78ca70cf91fee3f68b8911e51bd630b8c5511ce1fb44798b31171223bc30b88e90fda23cc37a85fd0c3a187c3108a410c2e14ec1c5837507ce0d9c3fd88e5135a0e041a68c528ff70d9c1f388f50c16185c29d838b0fda23cc47187fd0ff623744708c01193211b424084850e9a217405f8423068e2cd464184b7098216ac2d986650d7201ec5b04c99993218e2600c7ed180223ca37ac8ef0c16185c29d88e907161fb4479855f11be0f9c1b388db1962239465686350fa21f5439e8785070213a41a3816b0dea109a658c47d080e18d464cc7cb0fa21f54390873d0f0a10d41c384e9019a00bc64c4cad88da121421286f5817e2172361c6c301a10e2e3fe838b11de19e44748cad0c2e156446f837108961bd44734caf887e0a9411d8155065d32b62a38616963314f43028b1896df14f45b74ca991ce036c22087fd19590e2e30b855f071620e43fe8ca911ce036c5768cad86e214d41524ca991b632a44748cab8c2e157c46f87ed11e619bc47a8cab0afa314a655c7ed11e6300c56187cb13a214ec62a8afd8c0e16c457e4ca98b9e1fb41c5883909b619f430b8ca711ce112c5204ca781b610fc32d82a2994b15f447544678742119c61b438b8fda23cc1c58b899806236a1c5cb8911de1fb4479838b0afa23ac651c5550c2d0e2e30b838b11d2115c520c55f11bd0e2e3f688f3071618e43e58a0d171223bc3378a4111e90e2e5c488ef0fda23cc1c5866f11ea2b0c30b87cb141a29023a1c3470e852e2633c88e908ae237c2ac861694831fb4479861d0ffa157c2a688df06e223b422786050b622e24473438b88da1fb4474867d089a114c22b88e711ca237c21086170716290421d81970cb60a82650c0a50849327e3c88638993b0bc41434c9b86e2110264cc15701fd325e15582a71072227c64ac0c10511324e1c78c91868e145a647c5b1186526b63f688f311ca11f4203873b137e15544d64c4f989e10da63bc3e709cd037e220843b02a6037a58cc5b10a59296e2ea85eb0c4a19423f6c6150cce23d433988ef11b6314447487fd191623b430b853b1472237c1b883e71632296c45e8309054e227c3f685b1049a17743d68a0d170e195252dcc5111b61854333867311de322c47686170a7628e446f8b1911d20f9c3fe837111ea16c437a844101b620e40b782ad113e313452d887f049a17743db8785087612dc2734b1991ce23d430288e918ee112c19a854111d20f9c47a85b11632239a646c1c71481280e15082a505fe033450186549917153430b4c89839e2882643c75b082931ee3128c7a990b101c2184c83870214b44e887389903033407f4c7f8b622e3c32a8625169131f61f3857f069600c453f851698f7189c5124c798fba1f8c3f08a7d0e821d2c28e83890bba066c017824303c131de47a85b111d2239c566836717b92f3624c84248deb115c57688388b9b27442e645eb87da1bd22e6cbcd0a5d08d62fa85eb046a173263ac16b09c931ce2a6861298e3043c2ee4c6f87ce31a2636c5810bb131ae1e3864498d311442744c67937e105a087c10f0a591fb63f6887e98cb16ac32e4c638a5a1e7c3cd874f0fbe10c4630c5fd1855317e5218b1093c702bc0b2847f13c5317620384170862316e4df876698b3145c62bca95082931562a688ec98a715544754c518cea18525d6c47f07ce11440b58bac989f1d3c3cf4c4d836229025d6c4e9175a177a625c2870c7a1852624c6670c291e0e37f8782945f28bc21243c187820d82623c9d10a61311645e862311ad310e35e87d098830b5c163889e98070b1c6014c3f82ae040260fc33f0bbe2f4e3a5872a93b709342c2833f13b618ca11bc8db05a21e94167885f183e2202100c66f0c29065611b819504012b5612f8ad4963318141b384bf0a5a139c3c2879e82ff05fc30a46fb869a) (q (ReplayFast.packedGroup 6 0x20043fc82ab0fd1363647e88430556231a6c5c4bf002e17f42184d89808a079a6b4c2a502a20a826a3cd690fd133a6674884299bf337c6a34d87920a0aac4674d8590362c1c3d14d83863e197a6c0ca2d169d35fe48382ab11a1180e21a874f0c0535f646682ab120530861a683e718422b8a6bdc2bf1142217c13f81a505ee22026bcca97054935de3a78792983f05bc1f38c1e9aeb28b43df49c38b0206944e18cfa9ae302bc37d4d6388ae0f9c6b14c5f85be069413f4c458a86317a4d2c9a50c29043e08785d6934b199c336866f188a214c41d884f109226946b08a39107e150c6b987e90c2e15341b88d709ae7300c16d8c3d106535c62be83e71452211466180c3106212140b587cd0c72112c3ea88470f0a10ec25b84e48f9b12140b587cc94530f9c2288a289adf15f46b0cca310952d7e4df89d916bd28a623e8b090c720cf43ea87851451269630b8a39188a20ec4d288370fd215341b88d610f7935b60cd844c9987109c212834708da330a517ca2f084d311662286170a9a28e46b4837119be35846734cef99de22e26b4c00d19cd311630b8a39188a35a46b5c02900560a926b4c54d06e2003c6b0cadb160e196c21d4c458c2e15342aa866f0cda199c3248c451a120aac4694c459abe28e46ae8d611ad20aac4ff88cd119e115c6224d6994723574481890507ce115c2be8285057e358c42f82e70716188c60c88ff01860a226b3c2d110bd35962848904988b15f41f382ab1ac6216c69382ab05ce0bc46228cdd1665358e0b284850f9935860db81b90362066c51c8d5d148e0aac66e88cd119e23441f3857d0a8629dc67e4d5f91ae0aac4864d5d91f20aac4614d5b83c60244130432583960c941504ca98a7e0d343ae8a4319522b8a6acc8f9055a2292226c57d185a33f2073c44d01cd339667282a49aaf0c140b7833e9aab0a8454bc02b152d354e2c28ac299ff33fc4554d519166353e15689069a9b22bc1568902982718142d8857d0a7a304c2ec82ff0f5a0a844e88d4b837a33826a4c8b1055a2412509ca130c61351e15488369a8b06340e14d438c0a0c2c2dc8650855326941544a9d88fa09e413e8639153a2c5262ac16b08fe3152609c61d0afa304a6a0c1b10f79039e30380e694cf299c14240e7897e039a619c57d186533c667882a09a7f06c43d94d3d980630f469dc2851a7306c43f8476185ce0a1a20bc0af09161d8420b4d37815e34d62458b0c9a6725f45cccb99067d34c668f82849a5f0a14696c1b10f3934ae15f82e907162edc1828a369a53216c17a8d27850a06c43dd4c5b8fa203a6521851e81cf101c07380eb01d2316c58a4d25850a348e0d88a68905720ac58387be99db33b41504d21930619cc4bf4d1f83621f0268ec335142d346e16d81d681cf113423e84e30efa1dfc39089bf157a039c60e4d1987860d8a68bc9690ce6259268ac901049a2232501c40714053436685824d1a19342e44c86671135280e30584bf1a1616c40de8a029a2723fc126888a9a23241c12688929a1f24141268890943b15f450e8cfc9a1b28fc4864d0b8b62181c67084330f3603343ef82a305fe2b32684c90f0cda2422683c67912113416384827e98b7316c55e4cdd85563372681cb2b121d34060d882ab0f7533fe15688fe99fb15f467d43158c120c5435884c30ca533ee29e851885270a4c5c74c5598aa138a67cca9f03a531862be861d18c133de3028b6e99eb242415688b499e72bfc45d4cf1838e1eca677c2ad121933b60e387be98c318c43028c6099d70bc41414ce991520ab447e4cdf99be0aa445f4cdf855a337a673ca61055a291a672c1c714c131862d887cb13a23382219c4bf0b6233843cf879b0e9e1f7c630843299c709ac187829a9483243448382a90afa16c41428ce1057e2902670c53d0a5d0aa645082a91075337e4d2889c99bb21f412688d299b7157c66cc04303d5106e1a283410835335e02081ea8c571ad43688a25022218ac15a48f185d223c4182890a8c9f1f4c3a587cb141a14f42d8803109ba193a402c61d0c0a16c45618c330f960ccc40247098e1a1c2434e87d1144533562458c1c8123078c04881e6815b02dc056884499a7121450b4cd185c20b544864b2d8c3a2cb2667c34d0a8617745d387ae999b219c1d44c87990e13821f0c61d0c0e15f42a188e50b5e16d43198b330f960f841f58a0d16ea194a631c79b0fbe1e7c3a78607086217f43274ad186ce181c22584bf18c514e64a98ad086db153c1b68538859b0b3415a4ccb87b60f6432e4a6f8c3e15dc31945158a2a29bc2048418999311cc25d84e299730f9c2704c919922108223cc4791971331e06b80fe828f04040a380fc997b0e2c4784cad84460884297470b8cee1c2a652c5930c851fb604180850bbd0e2e1c588bd0fda0aac46d47cd8f9a18e264bc53b0c2531360de81e68ef31a3c3bc84ca982714f43fd4b898afa2b0a50ec791158507564ec89bf08fa07546094a1180d60112477c45308fa138a476c6531466138a472ca110ca1237e3ee8a7d0a2d02c605380b10d091ff60618a1c8ff72e3c2d88a108fdb1fb451c88de8fdb20e43f688f30ffa23a430b853b0a9a156c65288ed11de080447a861d197a1fec3198c3311b61f2c1998a0d171d1ff63fe8c8b11d91ff665188eb0c2e14fc1c588bd0ab6329447783e70ffa) (ReplayFast.packedGroup 6 0x27445068b1917960d945c3435d93e22382008c35d002136e616b88be9b6f16c46194011801a085412d80109b6b262c4cc857d133d032e30e801680ab032c02a4db39206242447c890f0f9e241a02ac0550d9936c64b9857d12dd36be45a8b8f116514862be85209b5b199c635cc6b0c85309e416866f10293086487866f12052f9e4d089810ce22662065c2eb022e032a053c0a7158917b62f983bf0bd91eae03287aa93c30b7c2c581a50c462d0c4f0863681ab1ad436280d494b7122c20384471619280e6b58ad28ec302f43b041e5811e07924edc4990c811f0e1e68a5a87df008c1f74753888a280a1dacbe30769193e302864e8e6b1144610437785b6276a1b5c00d0f8504fe23e861d0c6a1f2c5068c2b088a1c842038607097e10c43e8875d082a1f543c28377002e08b455e813f07a6008427184e1010e1a4439a836b075a1abc3a985b107e11f1612887c48837106c61343ef97ce0fba60dcbe718350ed61e883b48867182c2194d7b97d235ea600c5411801367e3058d9e9b1f0d046c74c218a8630825cbc3d1172d362e3038d8a998b14fc6624b2387a62c8a2f5c3cd0bd532c61e88cb0935b182c4d64b7587a22dd25cec60717392d261e88b489ae3182c3cb4a218a7a35c23e6c2dd0f990dfe2228a2081db0dfc0764c718c4e31c261ac34518691bee2a086fa97f725645fd4bf9929a2fe23f5c8650fd52a2e6b58a8a960f00345834b2f85a22cba57ec53d15f930561788c14984b188461244658c5a11923e3c2dd0f8d2c4629f8b1099c71824671429381ca0a4a11bcc03046d36ae68389029b53030c3da4da7817a1ef26d2c8e307511dee4a983a88e6f00b43bd4373805a0dca1b8c02d06e10da6204840b0d261cdc3a6836915ed368e2038367088e0d342988cab995610626cfc44706ce101c29f834d0a3a1e2c3c987210e821a7421a83850832033401780a501f9367613e851c996b32d439d4d99947e19126bfc5970c8535f61f38541070135760da879c8c23156c3084d4780d200f407180fe97af0d445eb4d0192b60ea2673c8a50f9e22b2667c92d0f9e25ba644c53f0a31306622b844b10a22bb44ba49ab95b61be201ac035175626aa5d7cbbf13152eae156890a96372f044c94a4195e6264a502c34d083127ae15b81fd0df114562d8853d19ba207c3c58a4307da27443d88b190a2a27aa4f1c1c70df126ae01a88b68a2b160412385d8806b00d44d54279805200b422040378b0a263201acca3140a008c68087cf0a8216c43028a41006e0ab41f3845706ea306426d864901ca351c47b88fb1a92240413c881f121a22045d788ff01660d344f18d9905ee14541218035006215bc5d5875f0dfe27041c48b1b0a392eae571846d0c8d00d63d787b1137e29f439e80351889145605985dd199e1ebc3d881a9034226fc28a8c44940b30646808037140a2eac2848ce697570ab44008baa98fb0bfc56d87a2975724141ba87cf0a8216c430282ad07ce115c26d864919c224043cc879f175e29f43a088ff006a2c42502cd010a8216c43028a050eb100d62a180b3069a2f8c64183890a3a00941e7803503421452520ca97183126ae6458d50903f160466e8a7f006109e62d8861d0afa00c461487af04f229f467e40ef81ca03ba22dc1cf01c10dbe016836e81df207c5838b4e806f340401b85410a86116a01bcca31162355c30285b1006e14bc0de80e51832340464488a90fea1fcc45188a707ce115c1ba84db0c922ebc45589ab069a31f445c8a41114205bc5ec838b1ab20a846b482ff00f22e3c32a807b0bfa18945a482490bba1ebc5d58a7d0ade2c4201bcd570b62328c45880e51832340464487f50fe6228c45383e708ae0dd426d86490f3e27443a087850f5a00c42ee85710afe2ebc455834d071200dc0778c77114209245a44d5983960c6c1504d57991622ca644c7f5115a1f3c64488b297571ebc3db89bf0f0a2eac2748d9908da0bbc3234d4b940a1eb2680ca391ab133760d2858119f531e64e88a0d19c230bc5664baf8c2e15542a6837108cf10ec2338bae9833039466f4a418fc231e439f8d4a9357115c30e8c1885270a4c30a47cf8a8216c456842939662367466f89a51a0628e466e88bf0f9e357c5448d870afa0a4c1c5830f148e187451682bf0c661f2c5068ba11a010a4e5448d87134a340c6af861d117e18245988d9d19be30f44408a47145a06c415f81d70f96283430b854d1afe0a4c52047cf947226945988cdf19ba36746818d5d0f9e146c4408d57048e093c5238a2d05d22fa41c58d7d117e0c3c314816508ae182447d87ff11ee16046cf89ab18ee2d242d781f30ca2159c3f04d9f8efa28346cf4d57947235745988d9d134a337c66e8d03117e355c5234d9f917e0c3c5d08c8b1afd355e51682e9071618a41878d571afb14246c34d578a8616043fd8d018a1a35fa66ecd9d1a0635741558d011b3e19f46be8d291aae361c2a1851b19ba21f42c082d9183e0c143dd838b1b430ba45164d579b3a0a1415f82f305d2141466e838b1afe2f643ec8d569b3f357433a8d5f13fe367c6518d869b3f0aac2a1857d100a322c4684d9d91a60aac4844d9b8a7e14c26ccc85f055a21626cbc2ff1aa936561a4841c9b1302446c443e987d205c42744d9387d2139a380c53f0e01364614c85309b1f0d2c1a889b88fd3)))) (q (q (ReplayFast.packedGroup 6 0xf0624c84ab0ef50efe1e08420875f0b5c48343ab8a860e9e2be8c28874b322c3028d4e873f024c04c81e8862f14343dd421b947224ba107cca3130d083643a8cbd00da004437c41fb8c0a2c6a0f2c2bf05a6296444b41939326142c3bd4115932625d408a8932825b138c1d784e6822b14345ab820e8167264c2ad899080db254c036895707aa0f6408a89430cea02cc541893a816701b44ab8115128619d4639894b03ca04544a180b300da29344ab40b3825a210c03689570cea0f2c2aa855f128e249451086fb10ce02cc2548ab1115104b603689570cea04b41e583d507b2064c5268c7309f224942aa894b08da12841b3894712762c641a68447080e32da08ac3d707b604540fd894a822b079409681150795064e2af819283ff2c4453f85d683cb24fc1eb83d9087506161768646826f094412485710afe2d22096c06d041a255a08bc6ed177503261b38d7c80ef010c517406d80da23f203ac57d198901b60ff83cb026e251c29e895300ea0efc036861d0192256c3378943022e06141e58137128e15f41ea839f1b1a03041b1893b166e28a2036c3cb025a222412680770b9e01b4130895300ea0efc09b89470afa18cc3e88a4303ca252c29e8cfd1b6e2c2c0cd895b019219bc4a18d8d07ce336c49241fb8756319a096c953074a01d41df88c7022e30f447183010c4609ac09b8947079615f431987cb0dee0acc15a87d11486080c1388913100e14f467e860d0a2e1a2400e818b0146002e00586e7035501d609b83cb0b9e0e9c1cf862f0b4e0afc16382d705b60b7447188a91112219c0db880b00ea01b414581fb062e04b410d4185822e2a8c0c288e30c4601d41df807706520f2c1ec83db0afa18cc3e58a0d12a619944ad8bd9074b322c4a54185822e0f2c1d283a7073e1c8c30e895b1996061455f89470afa254c61e866f11120a1c4a1824d05ce3334242816b155a18e255fc699022d1c8e08b872315471a644a34723822e0f2c14481e50e450efe1df853b0c2e254a1dfc1ff0796045c1d383a5073e0efc6d28c3d1112161412683db07b22afc647895a877f2a8c1df89528e4735b44a543bf87960efc2be86330fa2290c3e58a0d022e0f545b3894b0a7a11345ec85170336256c1a38289134a1c8c1008b371276250c514ca2912491c8e1eb83d9087603045838722822f045c4a58ce91b8e231a674c2a711512bae1b38430822f36b4454811711c6099431183cb0c5e0e941cf82a719d2254c4638aeb127e182c09b89470afa14f431987cb0fa21a2452184070a2e24ec1a386150cde330c21080bf096936b608b88e30796256c6e28bd8822f22a41e58dad12b6045c18488c71b8e252c1998dc112a5045e4548dad12b618741e58dc5171e252c08b8dc796ce254a6e2c95b0c3a0f2c3ee89d90c6615f45514dc19826328c4a34b67839e15345b34dad87b60f6455f811698ff0bc40924aeb87ae0f645bf4a37946e2e82292c0c10c2e14941444ab7819a10da551c137128d076e0ed8288951b0ba4143418587b20f6c0c24a83894213e24a7ca7d162101761b3805d162116a623e8aa31621145616b8ac28797253c5988952877f0e941d383d9073e0f6c311861d1b4a2afc4ad43ab83921c8a18bc2e5057507fe4a581e58a1a1c8a0c9c0431505061617f8664826f14243914117854e231a064cccb12b500c62868dc7006223f406485a9121d03266e2800d114223dc47d87ff0022220448382ef0192240c2e785b1022e071c6ac8dbf15b6370c03d82ff120a14f466e8bb1103e1e2c1238184822f241c2d882ef0192240c6e288a111ee23ec3ff8011110222fc09b84290a1e045c1d584b10c8e1684482853d19ba2ec440f878b049e091c1f38a0d0a2a0c5c63f4185941a370209bc64905de03242e78901147236ca018cdc70a1a07fc018894b05de03244a183d707b210ec49f81158f9e28e449240c98cea2ada018c0310a1e045a018c0110c920bbc6e28c6b096219d4323856f0b420f2c1e183bf032e064c0cc82b705760454546842101920dc4018843b0dc90326006855f166e032409b81850d9e0792018caeb0a7a16c46d6824d1a2622145888a430f62223c1f380309b5b14f42ec87af14fa36b45d8888b162222126d6c8ab16222292575c893116634444b1897d125e06945758a778a860f9c53b4ccf8b62333c457888f1a2b09345d84ccf8b62339c68a8bb1199e223268ac24d1a2a333e3e788848dcb261c667897a822f0bbc1d4811703320aea0ffcdc7041a00440ff85a90d9b14244c745a9841a0bbc3338dad0c8a1274366420d87b60f644ad86670cb907fe2898dc705de371428685cf041a22cc4cb86671b5a190c2d481ff0dca340615388d0841b144c6e382ef1b8a173c1068dc91a02372e15388ba841b071c1064dc98a260bbc2e788d91a03199c6d686430a1e16a2106c53d05de37146ac82a1063e22ec44d82d3049a33742c081a50f2a290c37e87b1041a07b415d81170b9e064c2878d5b1a02157c63589370cea177c1f389849b8f37142868957132a004444c88b9121a14244c68dc7032e0a9c15088d6976316045d84dc78b02093415388d7063e268c2d88bb09b8b0b9c5164bb199ba14f45d84dc3836615546ad4dc187c631fa6dfcd691ab201e26dec0bd050536ee16b813e80ab181c456401185d607f402a801093e3) (q (ReplayFast.packedGroup 6 0x2b462d88d4b0bb908ce014829d03d208cc454807904b614cc6e187b29567249c3e78964952711fc6748ae88ed7339c45a46eb94c21ecc3da8aef0f511b664588bdb12c11b0e5db83670fc61d3c64245ef8f9e29a22dcc6e5131114ce4b78ccf12e5138e1b587c0861b1a1437581c2828b28340a2429f83621ed2110cd3f0511068e4c585570b221be20ceca3b0b222a4a0a2c72113a210c42fe8653053e14c2082c367097e10dc3b487df020904e616a816b097e0d9c3148305176e099447687e50fc61f8424184730e5e1c6c3a787850e7e0cfc15a84371b26041c05081a2825b0b540b584bf06ce20944a8828d01ca1b640ce87e50fc61f84397874f0f0a1cfc21b8b410862364c273812d081e0f7409c833f061a1b0a09cc7cf13320d9c4138825123a254414680e50486068c09c8079007a08842d5814484430d9c56885330a762dc20d1c0d10d821b143a886b50b6e0884299419d95660b540b587cf133212fc1b386551b1616ac3b7876b0e421cbc39f877d067e139c12183dd028b2b6429d853f0bde16644c5410582d612fc3e78367086e1dbc390877d1992364c271812d020a0c3461541058e1e1cbc16a86530bf6195419f86250b720e7451287470e0605140828255024609fc0ce81a30d1530ae1858a2518f616dc6154ddb807a05ec07c49bd8086157445489bc9bb319446a185b7169135e606d8d7898af0d3462b851c978b0b1c16e88e90ec221b25ddc2d717891b0e3618bba9baf141c5de4dd5898210da6e9c6cd0f3936fe0b58dbe96d311fc05b8b6895c31e1450a4017839e2b8400b4d9382d2364a642c4bf190937466e7888a84d309a40684dcf80221ed26e6c0bf0f69291652288b905b621ea6e4c16109c5371e62087a51171371654182889b8312fc0b5861d1b7f121416e8a169b73101c23f834d07ce321a5d2c4bf174a280455e4d4f897e2edc3ee87e313b21d3c55e89691116346c4b04ce98eba1e0450a4bc582d62f12669c92915de218a5edc96f10de2bbe25f8aee8fb31f645db4bc58c3a334a590c8b712ce2bbe20389de955732f4314826517b62eda541c1b10df1296630b86150a8e19f2514ca2d0df128865e289a080ab07ec02a88ba93ef036c5428b4e84f309e44e649df816e31524deca9f0df124ee2f6877a924b268c30289948e6315f4616431789aa19720fdc31703f60f6e46a82a712150c5e0fd831719160f6c30a89251946277c2fb866d0cde199c49d8a5914420b5c2be8aef0fa21f54521878514720dc44de873107ce150c4fb8b330a2e10ec1a384b7084211b419e84e4937b2a0c461495b8cda19bc4bf494385da190a28cc0bf145d07ee0fd851910a2250c4abc0db12a7278c15245e984b617a437c4947893e1dea4a1cbc10b41146618b85191b5a2692489c07911122e1228cc2010a321852398c5f705ae11f45908ce88d5335ac44488668b23071c4de451999161644333891305ae19b44a9894703f6353c32485f71946250c577857d0fae1f443e987d50dbe290c3a587850c2e14ec2af85170a322b244ab8347003a0d2c0d283e7069a2ccc5148427014a02fc4ad833d0f8e121453887cd09ca04f455580510896132c39886a89b6f010c5394d4f908e182c4264c31986211142288928986325742258926807f00fc0bd81008c0f30c431943178c0e0c5a674c5f9069a114420a4317862e29d653a86050c1223421ecc90f0c1222fa18bc3d90c120c5a303c1fb19d2268442886050c0e264c5a6897499d333a46a78dad81b636962208d8d8c2e35b62a6855f06e1353e0fd8c8b1755020e0418b4899d3322c5564ccd88da121421280bf10e9332e483850d148d32de62287d0991f243c3038900939f273c41d4b3b8b022ee229ac0db0c2e110429a87648e470afc417890f05aa0b4c1608879113623d405f84af16761c8a556caad0c0a181c4b84bab90aa18144264b6780221ef22d2c5a50962191a0fdc1fb17551e961388b670f4a0b5c46d4b6796ce24325becadb169d2d9e16088f296c323fc16b89688b4325d43058992895712ac2d0864096af191463584990ef52d466b589cc966f0dc421d4aef8bee1b2a56ac55f126d2afe4bd8b1112f912463228597093a1242558c0e513492ab6556899683f703944d281fb15fd0a7e0de82ff053d2ab6305897895472a8c57789a29547199c3378982951725ac3338968950718344974a5992fa18344664a2992c6182c4ae4a21932a183446b49f7919218344b149f3821628924efc9870c1a233a49fc4ab17792496492893e8b23240430589068ac7158c2c8495b90d6182c4384957925e182c49449539322252e3058972928f25f4305896c928725bc3058986924b1834492493f91a2183c4b8493b91a618344c84913922625da492c60b1195244e305899491fb0bdc257864711c710842d2836080db01b46df48c780da277a008c06d002122a60368ad486d701b41b543a980da0ea2367c06d0d9d22260368b608d2b01b434a486780da2d42421c06d16f9202e0368a8a8d4301b4350480780da27ca391c06d13ed172e03685ca80f301b403c417780da05da37dc06d0022003a373c06d0022291a2d3c3af132912a66dc88d687b722fc306890687b314343ce43d791360b7c4d143d5948a243416f88808797334443b82d710bd0e96036887900221e720fdc3a503f5) (ReplayFast.packedGroup 6 0x28ba110c0cb00860dc457680171302010c01e8027186208844c986c304671be40e3806c84431ecc54280f70441032e00b821d1406032a10ec0c101fa0a2401489b0833b067453940cb819635ac6bc83731b8608744c089751326262c4b38753133108766e1855d14e507de0c180fe819726041b88aed1ad6005c61880cb03ee16e44ba84bf043a258c4978991080e0d341f38c8708fe11f443886971329087610e89270ea624c210ec7cf133107de28482328197032c0a0c14103b32a0c0f541419152097c06b880b198d032e4c985510a76262c4ba84bf1266050405281d9019a035c62788a9019507661528a85037a368c3da4141828e03f445480cd189e032e0de81e10336367c14f4017802e032c64586171472156c6be409d86ce14fc0728407088e0d346cf8385034206a439c873b0e4226fc5ad84310832050404e835c8197005c64580cb1b5a25b4651897b12fa185c51c855b125625fc5598ccf0f361f7c5ec84e311d104162ad86da8197005c0658617147235e42ad876a8197005c65181050086032c30b81d9054a03dc51740cb802e0414021837115da00f40658d6b194630c436c82ed019a035c375807915b635640fb82ff0716185c10e89df174a258a176c04318622a143754105802e35ac65181050c2e28e46bc855b0b720bb406b8433089624bc4988ccf07221e1a219cca31472185c2ad8472820b032c00b8d6b1946185c51c8d790ab616e417680cd01ae11cc25f8105043602cc4388b4f07ce05ac16a81c715b6139c57782ff0f12344457a4105820a1f3c2198ccf0f0e06f4577410590e624c4410891b129a0412239c9710a661ecc1c8c1c715dd0bb654282338f661e1c2f78b4e843b21ac4ae892912e604b60b58a928197005c6bc80cb005e00f4021821d186204b210ec04319461462096cd79002e35ac651812d019a035c03c8d5907160c140fb86170b7214ec10e897112ba24a44b9834d07ce2f645c5838883ef35641c583050c52072c6518af10ab609640f181f7174a353c0d787b483ef25c44b7895d12521ecc4bb81af0b52162c446412d950a04b440580fa825b1ecc5298b4e819735e400b80cb025a28e461840cb802e032c096c6150c2e156c040867c8197005c51c80171ad635e454380d7019a328c0fb807902f60404065812d169e258c0e38adb1b7604e41978031132104b625f80a514a604b40e38adb15de1dbc3b4813905fe33a438787df0b720b4c0d2839083ef072c6ac838b060a04e40fb821d897e2edc5d287e312c61d3c09641f792e214cc57787b28273156c0fb412d957a04e2065c0d712e21ecc0e38adb15de08cc2ad8532802f2604485812d116e267c30e82d7019635e44ba8dbb002e32ac4b340cb933e0b5c30e89931af20dcc4ba84bf019621d40b58b2d090a2eec3e587d5089628343c2893317961394021899907ba15741c940cb933e36ec4b3861d104e11cc06b80cb089624cc021821d05da068c6da89990c9e1452065c99f08e603346dd8967017e12fc4138597020200f4021893310ce0d9c17f84371402032a2cbc99f1b76259c25f82d70c3a055c6668a1688e736ec4b3842b817e03ec6ed880a825b04b448543918bf609fa096ca0302590bb602189bc843f16c468a421d86be155c1c841f7915207a209cc43706ce249a096c8b7027204b4021821d1af216741b98d6b132625d443a816b05aa254c06680d703ee087c65e8629060a09945db87e50fba1f8439786bb0e7e0cfc2158243163226642ae8aa4843f35ac6ac8079152219fc4cc8c790f16337444b82ed1286165c5ab41f785aa05ac25f8825123a25445558cbd0c520c141328bb711da1f943ee87e3090611cc397870f0e361aec3c2833f056a2aec20784e7020e048c10f8089144a09fc35881f703521a12555cd5900f22a444cc843318f206f43c585e919ba225a548c55d1a9526f62ae88a9154916764ba84bf12ce1114590421d825a04e46b58d79010222dc4c9897512ce101c55582ef0ea62a444de8998825b0a34072837115da22dc10e812d12e9087609c837115da35ac04088b71862264c499897512ce1b0c3e78d9f1ab20bbc4cc819b034a2a44454889700f2167410e41399ad62d4c6ee837115da25d445b8371051a0394096c12d12a224744128993126632f443a8c19027104b61b88951123a20944c9893310ea306408280cd02592d4e6b58b531bbb262c6e1c0430aae16440074b5393160dc45768dc306e22bb45a98081132625d461886c39266259c3618cbc96a70bbc5a9476b8ed622ca6e1c975132626643e7893299d333a44494b538aa235646b58a9100f222a45a94d93818228ba625c0c1189610926c5c445141d34fe43488711a7e21ca55bc7cb028b1c8455b81449afb0dc46d98aed1201313e380844b06ce313a63cc5b118f1352e1fd83929a7f1d4c4374ce9911a22143e78894927f126449f4ce7913e2edc4564cd385ca2262657c0db195e0a8a664c2e90509023e06d80fd01f6023c4054cab8fba27646668b6c96432c8443a4c2b8a121eca5f5c50707512f6e25d8bea8f2f16c43cb4b718aaa156c4c7899d069a35f2577c1af03c2095c12d807895b3101c1a68cab15f92ace2aa855b12f62bf44bf4a53897e02943da87870f9e0d9c5348c5d0ab6294c23e87be93bf156c55984bf080e334c4ef87cf10e5))) (q (q (ReplayFast.packedGroup 6 0x20e110800115e2242464589070b621ffc47b80311472185c65188f90a7624141f381ff103e15c42bf88810116217c23f80b715d21cd43ac875f0eba27443a5878103821774041868c81172bc464589071946241430b853b147223e448482630ffe23dc47d808b11b6291c314830f030e2e3c3ee8a7d04de1d4a110c00100620c24195822108a22bc464582a709c60ba4179838b0c5228e430b8ca3126224bc442853b125a16c41b6c24d0b022392110c32b057e00c41848001044205ac1538af119160db41f2843305d20bcc25f838b111a25cc4b8824d146d0f9645688b507ca22ca1b6caf1061205ac153847f14720db41b88b8708650bbe12682418b021fea110c32b00620c240008af1191608841b982a7048221ac42c887310e20ba43b9824d0f9e0e2c6958863174a055c0218c8084832bc417a82ef0b3a22b41c580430abe2c5c5d28393019a0eec202817b01fd0886000803106562bc46458a390c2e328c29d82a70482218c42c887310e221bc110877284830bd412088b28b3b216445688a50b3a0bbc67387e30fc21d3c3a58c8506ce22cc282880f116222d42dcc5430b020f9c3e4432b806200041958451054e138c51685af94721e1a271ca391149137651c8862865700c41848001065628b43b881250f5210cc25b84bf08761eca195c03106120004195816b08fe0a9c5788c8b06d90f965668a3309c50db645a8a39194622944588a15069a1df43bf8a0d137e2d746d7432b80620c240008af1191616bc4598859116a09041b988ad0ed612fc56680430abe2c5c3f183930e9e0eec2028abd02f63202120caf1116a16c445388a30fe628e430b8ca3114a14ec45883e703fe0d342c085710afe21ec045838b14c218a41358bd9030e1f743f18a7d04de1aec3a0851d08120e243a680150d25022e30b8d6d088200a437d400192ce242c0188017061222f441386f3145221d415f82e905e605ac1958cbd112e022c22284511266010c54180d3067e1c94388800081a7090c12681eb0aba2662000c04312ea09ac314816b104a24744a8830901ca1bdc50682cd15760c4c3298651021207bc0f884dd0b562a0c0f681bd19c6034c36086c50d0a1ad4025800104961acc396833e83db0db40f389930aba2e3c4cc408b88fe05ac51482bf06122a0c0f68711011507b65418a29057e209448e89510daa1c9419f824b048a1be41448187014a2722045c47f0c520c240b588ed097e130c25d826b104a24744a880e50dee28341668abb0ca204240f681ef03e207cc2d58241037a338c06986c10d8a1d4434286b5009a0d5405a800104960f945d9808a848312fc4ba84c3097612dc412891d04820cfc396878509d22e5c2f589331332010c2ae81e68483090c12681e103c609044cc803d008601e42a485b8917b269c018487f898637223fbc4e9044609523e1ca2d0f691eee1268a1514320cfa379c2f5017a0a0e54182828dd702ac60345af854e00c2232c3d307a21952040c2a711fd00c600b88bf11921c0c018889d0dd634a41c5808115e2234c232824d0de51196162847f02d60cfc3928a0d08ca0c4c2d747899472230a3b7c1a50ed316041268a7713cd00c63818017119222fc57888d31946233c018885b02d611fc51c88c315d21d6c6374031802e1c0c65188cf15e2234c46488bf0c5e1eec0c38031071602041328629118a23043fb8a390c2e230c29d854d07ce23442d88ba103fe1f7413785710afe29f43a9c6bb17ae2dda391c1af0f751c0e00b88d48de7146c43e46eb85d2349a36cc59307511b0e44c82c710fd1afe1ea86e70f491a362288cb8886711fc0b588ed0bfa10ca327c543069a32d41c045fb964631ec32845ef81562b122d7c62911821fdc19f87250e5a28343c28ba10ca20c4446885af172217ac63488c28b730dc406c843c8b5314a459b459d85ea0bdc43d4597817a03ea008c01114c114ce00887a28677187419d83311a390cee30e8b3d11da1f7419d8c1084ab022403287c30e06095228cc1b514a9138e25f8d8a88e718a465e44338c5231541c580a5151902ee34686bf017510c60da86f881970d345d3408186120c1445e4017802e20bc4c2890f013a087445d80cb0c2a185c6518c8b0ab6263c4cb899d0cfa18bc391808110f205ac218879d038e2b6c5428d6905fe03dc577889b1a1a277466e4431813a032c651835d947228ba04ec017130a25ac0658ca31916263c4cb809d117628e430b893706e2185429d855b08a20d34576867d133a25e428d83e706ce2cec44d409d802e25ac0658c8b132e328c4c78921105a0a341ae802f008624dc1b8809d15da25e21aec01701960d741c8cad50c2d0d7600b896b0196322c6d68979080e261422289971946263c4ac8921105a0a3404e853f06ce367c1a6819b034a226c0828617133a2dc41f387390e762ee464189d1137e15c42d98701082a2e6c3798ac08197268400bc017043a032c51c8ca31916185c1b886150ab62bb46be867d0b7218bc28d869706ba25f44af892b12da223c6908ab30b021e6453e8abe86bb156c29d8c3119d20d7425f8d3f0722258c4978db901650e461c889270f9e345a1c8c4bf08fe362c3a98781195224c21aec97112ba24a44b982218b620f9c2c081fe843b0d7410e40cb9216005c065802706ba2b4c110435d80860304176c2890372) (ReplayFast.packedGroup 6 0x6845e489b8815b11444188c8b015a05ac23f884d18de1df43bf8a0d137e2c4c5c745a38c5217aa18ac5a3062917ae5c7859d99162132258c001106610cc5988a39109e12c441981a51ac1137e426854115a112c641f87691ac112a62ff827e893b33fc4224443855a2122219c001055a21421ddc6b104922c8c2ec401796ce000600089a1002e034a195cd5d05090c3e05e8cea85df0b743c780bd10f1005e00b800111b2243c4c282ef11760c3c1958c4b12d50e4631e8424865734bc57882bf05ea0bcc174899d10f2226c47a824d02d611fc180833f0e5a1e146378390861f00044d042ef802e000446c808b854e243a000c00105de000404589830c3a240c00b88cd0612257c4c0830f115e0cac3e58a0d14b225f45c783a1966225fa195cd31178a2db4245886d17ea02f468d869912f50bbe187821d115d09be2cd86d8811700044818017119a0c240458af11b1a25fc645897d04de24ac2a0830f115e006c698874911d20bcc4bd862905de223a18ac647093a12c45f5431386ce14fc35d86030f323642187c01700022334131c2a71205022e000898080370ba4698400180360004069890a8003006c0008017061e24041318c8b15e236340458db2861f000412a82639216006e000821d0036185400d82630175006e00b801b061d098e000801704c60c4c6458af11b1a0954045821d0ed50c4e189821d00010c4e00b8263061f269c44e42638002005c00d8c8b15e2363412a808b054e234446988cb0f9e230a045c0430abe2c5c1c9835b011509566c68a3908761104651815309b208861d08499186d006e15387028003006c00080d312cd05a615388c8827f12dc2024105854e235a00dc0010036034e30a80bb8c2e156c33e401b8036000400b867b12160afc22180bb08a223544cf88b712660c2423e804316da2a0c3e587d7141a1cbc59e84df067e090c0f5853b0a9e155c2ae8993133236d440240bb933e02ec46a82bf08fa2db43e58a0d06122cf425d861d0ca2010c3ea878510fe1f443ae888717c21f5c39780d302d60cfc27489a70446209419540d38612010c15f847d16da1f5c3978105134e2a0c44b887501a602f461f833e8177267c23e82bf16da1f543c2887f0fa21d74443861d0f9628345f087d70e5e23541848b3d0ca212ec05d8203020a05ac19f84e90446209412a4105934e0bc443a40bb857e11f45b687cb141a187418486510b562cf43e8875d110e1f543c287d70e5e269c05d816b067e13a44128933112e090c044824d07ba0f7c4cc8dd90be615244c940bb857e11f45b687cb141a0c2459e84bb0faa1e1443f861d17c21f443ae86f7104a24cc44b887507d20b9c65e826b15760ad40f781f30d2502064d388d48037006c110801b02d20eec00081690036005c45f8263121a11f46518905010202dc6688709165a341462f87d1033622043ae8ae911f2186c02181050cf9020600d816906aa006c42f800102d2005c45f8ca3120a098c486847d0c3a23dc47d834d01021b9c46d87a5061e2c7c5af8c250f961f443ee86f70eba290c328831315760ad42f78ae30aca044413e86d10a3e16243474081921a22041ea81a50b16316c0eb401b82d2000409f83090036114415383e508fa02040b582dd165a1f5c397833f048602ec021855f154d02ee4528a2d0f0d020605d831501021fd4452861b008610cc33e431581760f9430e83090bd616745b687cb141a2cf426f83770d0a138a00dc00102d204fc18484a907ca187423e801b02d60b746df8b2d07a212ec26187cb0fae1f443ea8a0d0e5e1d743c28ca30ca20cfc44384e90486022411185d50d0a1fcc45a855b062a080c12a4315862a010c53c4685945a185c2ad8a68862b11f43ae88870c3a1fcc43d88a511620c54573834d0b1602a405a80e9033e1a1200dc169095202ec000801b01021a3430d80430abe19f412e8a9f14c11a36254800102d2328c05d801b010222c445383e508fa187409f83090d1a22941c58c03069a09ac5b68b5f184a1f2c3e8833b0efe1f7437b875d0986194455d82b5044e15943f988a507d21a4e20d8315013e2ffa346cc3d0021006e05d8a39003502ee42c8a2d0f51006e2f58ca307ca11f4072859d16da1f44092847d0eba221c3f988a511620d34571858b082a03a4205801b033e02ea2f5cd3b10f516766018761148912a60008169054e04fa219ca5d020904fe00b88d708fa349c44e84a916da1f443ae813f10b6328c4678ae90f1104fe00b813f08a21e2209fc017027e235c23e8405096e0cea202cd8d08750f966ba88b8827f235c4658dbb027e22743b08c0282d3005c0b4432b84aa2a0c069416982d2242a110ca67114105a601888d4810721d445b8081836e36f2018ca29134d0006018808311fe0c240008169057e2bc44b28c8b12c6020445582f505d20bcc434838b1a2605ac51b41698062020c47f87c3054e22aa041c0010062088447d88f70ffe0cac15f8af10106242464588a1120e0ba41798be90b62236c4408629061e09ac5c787e50fba1f8c38d89bf0f0a2aec15a81ef03e207cc0838109021617ac0b483bb88a20d5651c88f882d311fc51a84e902d204845a48691083a0d54345432b8442299c45080838442000400b8af11916020c48083731b6609be021855f162e0e4c1dd808b880a01ac04c8cf9073d)) (q (ReplayFast.packedGroup 6 0xa1405dc1b71a7100862188896802f005c3248001082200544578021057e2124324898114722cc4495897f0176093406a89830c8e0ba417a838b176a322c3148d3281ab25fc324862f0b0a19f45618c7319321f445218abe817711544478bf505e60b944c1867d07163264607834d12f500863248411002a005c69888ae802f192420880150002005c00dc4b1116d005e00b801b0c920004010819b08222e544cf4021802e006c0cd86490002008414280bb08222e5205dc6491662266c33e8a390c26326463989350a7605fc4c6899507ce21dc2d882f1179e07fa010c021071602ec00b86490002214c221843314722cc4418883f109e0b140b5847f08a21eec28d88328043005c00d819b0c92000401040bb802e006c324800101760c140cd899f199232f205dc3050c920e2c0cd8021850a0ba4173885310ee05fc05d8612802f19242088015002e22dc3248411002a1a4c00bc6490c5e005c33d801b004211f4229833b0556235426180e712ea2544412891d02de18740cd82890c9a02945b681d50fa21c9c363877f0fba1d74274841d07ba2f9400e80d50ca20cfc2ea8243011226642178dd90a9202ca06ac2ff06160a841518b850396033442180f300f603b44f74021802e19242f5401788fa1874317801b0336005c0b784530556039c19d83d1098617d4144864d014a2db40ea8b0d0fa21c9c363877f0fba102c3ae833f09d2194411180890baa008435d80ed01e5005e23e862f0036066c32480010fce20f46b98b6d0faa2ca43c2883f08a20fa419d84bb01aa0e2c611847d16da1f2c506861d060a194425d84510faa1e141f487d10eba1bdc58a841d0c020d2455d80171bb2089c2b285ba81ab11f46b98b6d0faa1e1443f87d10eba1f5c36f872f10821f9c0cd82b105120a1405282e505ce2c544198831081605ac3e3811302561b4410586b506160cfa056c2e71ae9006e32480010822006c24e80150d2602b406a46bf85e2204a34fc2f113aa0a1206ac85314722cc449a899b0cfa184c64c817f131a21dc3b48b0f113102b63248411093a005400d86930002187423e80ad1ae618d43ea8b290f0a20fc2288b31109e19f450a83e719320cf4599884a815b11f430e86490822127400a801b0d260aac0b7845301ce0cec1e884c30bea193431a87cb0fae1f443ea8a0d0e5e1a7c3ae87850ca20cfc44380a709d2088c04485d50d7603b401080f3014a0a2459881b9104202b44c4402180420352326c2bf05b634f22fac29308a605bc23e861d0c920bfc1998305066219341518cbd0c6a033461e87d70fa21f4c3ea869f0eba1d2c3c284e90bea1afc2e785850bb219f464b46bf8d7603b407980a5015e0a1c1738b3110e51aee51c86b3966224c22fac5f518de2cc444a45f596522212299c86f0a662242217c61d0be617d42d5856f085e1942349c001096312c441a468f85ba00460088858893b006c00a88b7093a1a3617f83090a5f26ac46a449d8cf614bc2f5845302de254448e8825133e187423e82db11da0ddc5b684c313321f2c3eb87d5141a1cbc3c28651067e13a42d58243048a092c1ee80ad093a17ca297c5eb08a605bc4a8891d104a267c30e847d11da12ec261868d0a5e32f2346cc3d112d17ae00088508a5f0b1c5b687cb0fae1f54506872f0f0a19443fb833e893b15444c5442f955218c2056c6b90eae11f430e8bdb09d202b451283f10aee0eb61a68c5b0c6102b62c483ad167d006e217849d015a14bc2f581630c8e2bc428d8c8b12fe223c4be824d05b20cfc3928a0d1742006c1c5464785fe0c2418288cd06230e2c17483108bd702b424e886d05ea34c2188c5eb056d02b624e842f0002114c0b7831105ea0bcc174852f071618a41828647015e11fc47683d109761a340568b311a462a82346cb311472322c44a8885112628545198b8e8c8f0ba41c583050c520bd415f816f0ee62bc4645887310e209345cc452f893a0c4417a800109bf031c6e243419ad222a40f04311885e127432384de815b0b14314845302de11fc297824d0f760cfc39287270e521cb450684f7137e1b243c2831102561074056804b00920d0400b89ef004203ca323c2931ad6282a2f5c2851ad606422d1ca2d0a361fc2297c4c310fe23b43bf89bf1625137e514849c875b0eb41d880e8893b0054457842f093a12c659880351169127600a88b68887110c4248b31093a28e4143884f106220fc15f82f302d611fc22887bb106510be0008015106a12c45c9842e89633504144449d85ea10cc143444385fe0c24182883707160a841748285031e1ef2219c2f5145a369a18ac6bf0795005600080150196240a114c2290a5d032e41d8271006a33d4598890a802f194400b8652802b09c4000849d0866005415680011662213a00ac433002a032c17f8309055a173c33e80011092214c41b847d193231cc42582a1109a06f463040cb800210cc00a82ad1092214c4e7861d08fa2db43e58a0d0bd500561388001093a000422182ad002902b623d83e309d1005e2618b22802b10cc000801505fe0c2441b8b3114720ccc150884f107e06f40e783e709bd0056219800109622cc451c884f107e02b417b80011662213c51c883f07ce11443f3883d1082005c41c85a30fba1f8c3ef89bf0e820c54425834d0a8631141c4857f01961bac2b8801504fa) (ReplayFast.packedGroup 6 0x3442019cca30066005c30881bf18a2266a0dfc989069a111c203861d061603b423b8bf70249051630e8144835b0dd41b8801718a2328c30b853b035a265405989870afa0d345818702835b005c6518c510c2200cc342899b131218740768bf70daa1f2c5068b870ca503b668d858b0fa2290c5884033802e185c29d8ca318a209c42d880330c3a18a44c683e5071603b40418581129e1eba019c5b1002e185c29d8ca318a209c45c787e50fba1f843ef871b14fa1cfc3a586c9028a26344aa83e511ae020c5888ce1057e070407685710afe0a440df88f30d7a2aec2048032828b2e3c3ee89d90dd61b5436c86e6810f18444b88c511946021a068c433002e21344288b31109e314465188530dd6212a041c24d18d9002650180830cf610cc00b8411001203444998043002e264c41388b7028a036c06b837303460e744cc86f9038e2bbc10f889682e7010c4c980db06e6068c1ce86eb1331051641382a501fe072c40340d18c22328c6288dad06e603444968931126a1bac49740d19946157c6db408792ee25bc37589728013020c33d8433002e0dd41b88173116e264c043899f0b322bb44ba8407088e0d9c06885ff0c4a189c3148145197a1c1439287390eb21e2c3d68275131606b41b38447080e209c00b8d590012201c1c240d1888e020c45b843301a2262c2fa8016835b09ec64681e481a303443ac878b04e903461b38407051a2744506868904d2366c6a182670d8a1bbc0e1400993160d9c203899f12a2209448e828d002e136c1a783490b2e1d443a689990d821ba42d8852d0f421e7c631874f098e2d6c47080cd01a209fc1da82a5001206b40b381bd049a1ac41dd8209045d05164e88489028916664c9853f0a8216644c545f586ce165c4cc85b10a4f2f745c74275869a3674572408782e6247441289511326020c45b82d7002e19ec1ba837115da25d4223808713321874323898b0aa20d9c20385f50eb21f2c36a851510ea15bc0be85830a4e0d1c13a8419014a03ec06686028beb0d9c22385f4870b0e1465984188c8f111c1a687088beb1c845ad80cd12a5160e0d986f8810f0d9c203861d0866005c26d808684d3101c1468721028a1a245ad84c704d105ce041867b002e18446518c511b5a05cc45c898d132a266c2fa897682e7020c00b861102e622cc10789910afa32dc28a41738c3a020c00b867b1946184421984db0e2222c440c8917128a25bc4c482d7080e111c1b380878b62150419c8c710c8e1e5c5ce85830dc61c943d687cb098e1b543e2833f0bba021c0b947118c3a1bac1a688b512e6111c384cd9f04fa09cc3dc40838cf6020c38487108e07187436a86d910e21c0c44947119406086c4c94709802e302c58d8d790c2e322c628853b0166261c4b889950c3a19340a08ca7055d1a8655486d48283029405e814110e111de4c48873069a0c2e2458c0d0da90abe1a6857d185a14820a0c2dd14b5020e33d84330616020c1578140833b06e46644141882205020b3c2d902ce11da0a0c529133e24cc3ed88970282255c0218a29049a0dcc0ce82e9034614ec65e86978b022f0a325c6770c5232f417485eb8c8a190c24a85388913192c296447784960cfa157c083061609c433d828d133e0abc34b87150e2e28a443a86ef05d232f4314895712ea2efc4c5834d0a7e254448e8407088e0d9c2f582890336147462b878b091211dc4e888610ea117ae22380a50df22b942f581870eb2070c5068d428b3326642cbc5990cee1a82041c30b0cf610cc2cb808302810e762ae8a508283209c4998999008615740a0408386162efc30e830b04e219ec146843313160abc38c839d0daa346c43a889705e2020a1cec951123a14a41ba83710c3a1f2c3e88a0d14862cf43288b11096e16dc2c48b7f073a13144ba470381760c3a2cbc61d171e1f744ec86d50db2165a375c53d0afa0ce2373c86f18fe224236cc2db1aa51b5616e89f48b2f225c63f88748673187440283390ff50c2e138867b051a10cc00b86150c2e314433c8dad1472328c6b682af0e2a0c2c4cd898d12ee24d46cf84470336308c56c430b802e185c29d86150cf214a4326830b080e1b544a6891b131224c42cb834d088e1d643e58c25082a29bc24387508dab1a4c48b89450c8e24b22cbc61d0c2a19e43908a0d167a12dc5bf8973088e0d9c2cb8b5b030203344054597888e0d9c5ad80cd0b2e03ec43980a514b51b261a1852c8d77101c2238aea8d27304c2be8339100919ee42880170cf620d434982d70b3b167451c883f1662213c2a08d6f100919ee1468433002e09c45988a39055e213c41f87151916213433d869398a2214a33dc841107a35cc323c61d0a822e3c40287dd0b0615cc4ec87510b7711d431a4433802e0c2421985bb11ae314446a45f5888e367c13e8ad88b7710cc17f82a105fe16ec4f145eb8a7e368a2ddc01718a233b2219c33106660c2400b843311aa184446986170aaa233c2a688d1098716c429e8c328977264c49988971316075c2c58791191110ce21984b185fe26aa105c1e103ce22a429d8993112e082c4cc449d997a110e1b586f8861736c41854433802e0bfc15083330c222b6c65181cf14d21e8c6098b4e881702f4144433b8546036c678430b92e620144b8422788c6102c089420b8b0a2012076c2e919a5039e05d828881ab))))) (q (q (q (ReplayFast.packedGroup 6 0x18442e689648913027424488aa89e7027441a81fb002e211427988530c9228e430b8c8b18a220fc2ad884d109209542f5884e89e7358441a82d70c2e322c2ad884d0b9a213a232c465106510be0528b9f08450c265e686770a7226da04ec4890c9202742ce856312ce2354060860900020c2450d899e86131674244856312ce027446a86090612030434c864900020304212846d0f1e18744c58077020218d40ab84f509e61f2c3eb8a0d0e5e194419f85ab0486180c4cc842f0be214ec2b78cc28c0718741bb85fb94c6225a2b1c59d013a19242fd86030ac60002301cca30182109403b810109ea18522fdc4890b3a027432488c90612182400087c30c22328c64582bf12ca25844b1853d0b9a25a417482f3197a222c6898696813b12242ce809d0beb08744b3409d8b3a12242fa821d0c9225a46458c5112c6181404e45f589121674326821d0c92322c4b186050002184465189650b9a25822cec4890c9221144288a39107e16744298af118a2213c645884904aa21342f5c7cf108d16766b9859c8b9b181405640258b62181430e85850bb223943d682ff0b99008e01280230a6116962c48516804300841424587803622ba2bac2ad116d03b60768575091200d41568d4d18a222da2b6c56d03321442076c0ed0b0e235415584888b0f19242b1801681db12242c380ed0ae9168e17a8a288b0f15d424480170c0a0c44628858705ea322c6c0458799162ed44be88710a3628e4229847f112624bc16c87ba86230bfc18283108aeb005c0fd86050b0e15d22ccc57d04d1165e14988d48b0f005c3028b1b1916005c30285f70c92249451c892f0066083a28fc47f02d60cfc50c8c6e8913005c30486050c92147c24445759aae22da28fc51f1442264c5a688d48a3f147c2b1cc8b14e9147e6458dad1559146616c8bd08913005c3248bab1916214223bc61712e911ce51488b688cb2d9c4184369880e0da202ec60b00b910f62228b6886d317e41b4443388ca17ea1a0cd6b068107fe2a081fe87cb1dcc2d1406d9ad601b202ec53f00b90f162288c00877719dc2f543b5801a2bba1d1c2f70b490e2e30586ba870b182c380436d85ca14621b1c0bd14c10d3e1e28360869300f40f043398052037403c431384ae01e2185c443112d0abe46f8b8e85232dec433427b8cea326213ac55503723622134c34d04cf150c28b4117822e02b629e85b10afa18745618a1d098630a43e5825104920f344e88a0d16de19440118189061202b211ac6ed038508c65fb8d24845f2e3c5048afc831f063c3d1401180222912104c61d0566158c5614117948a0b5c34740ad822e070a00bc009002e0ab445b80ad01db3714072841101d907b618282c5146d03b65c98a28815b005c5df8017001202b44cc82ab11aa0ab445b882701da15240e78d69115205fe54181e281db03b40bf41c58aba22a40e281cb03c507162ae88a919ae01e20d6ca83033b1be40e381e282ff002400b80ad133224cc2ae82ab11aa0ab445b88270df2071c0d88d691152078a07acb070df103b600b8993133e002400b82ad116e262c22a834d01da225c0db8285187a0bc465e8c0f10e902b600b8bbf002e173c4cf898b1b6a2c6c29e86eb06622012019c5430c9a2c1200bc009002e00cc0568c5119dd02b66458009006635441568b3119ea0a4c0568ca3116100ce00b8c5100120a4c6b58b311472322c019892f126224d44fe80ad8a7a1a4a019c03300122d44149403380122cc46458033015903462a182ae815b11544c8899b131203b41a68895187a30541c58c0f10e500ce0048293191635ac30b853b006626544c6817f0b6221dc05686bf07162264314830506d900ce30e864d160a261c4028585112230f41c5869f060a2e84350886e801300245e08c8b0013002421980d10066264c0408bbf01e905161b9839c81eb05144cc80170c92104407a819d1266267c021855d07ee19dc61d8d1906c60e8c11a419d81ea24cc0218017028a209c30e898b133215741ce86dd18760dcc44b83471a36162c3e587d1141a290c328851f0b56066c0f681eb046222a440380d901fd03d60a28827002e0dd41b8819d133e23544c589990b3228a43258677057e0ba41798cbd112e09ac0d689750412194c25b843d01b21be454188a9051203d407b850103c20ff40e2807884130d343f287dd0e3629f455d8b11041214720d6c407088e0c4a0cec61d13160d340768897036e0c3c43a86d50f96283432984b7033a10ec4ba419d880e111c1854145833a24cc0218145147606e42ab81eb046232fa0a2c145133e262c514853d035906762d88541045e06e4133899f033a235448e882512a21bcc5148cbd10ea0afc1798629174209ac44b87e50fc20934397871b0e96176419f816715760ad42ba858702b607bc4f942678a82187419c8b8f0b0a1f744ec86d510ea0c3c44b422f8a8205144cf898b145206b61798897049a16043fd82e908e500ce06880090866005c308803303ca06b468088b283cb22d40dfc2a711a506b6219800901a200cc651801702821bac082cc510209050645882a7119d041608288b88067005c3088033194628e449789310066005c0a28c51010f28e449a4033802e18440d68087194600cc4c88987028231444ca4141869a24644a4881d088e101c30e830b028221c43c783e1193a) (q (ReplayFast.packedGroup 6 0x192404e8055116e21440fd8001001203f408b8999024204744c58105034a0fdc44b855d0e15048602a8827139a048402a809d116e045c4cc80fd033621444c581a5112e010c2ae86da824301545df8055013a02040918cbd060a01544c58933133e214404e88b70c9200244a88825123a0a341c18121163625d443a853f061905ce24989468247015404e8851116e07ec3248001001203f40cd898b034a225c08b899904ba048c0fe814102e6143c4634173884200220a0c34f06c20f0c10c412380aa1be208bc055013a209c08b89cd131606340404117824603f402a8851013a22dc0fd8649000200244c581a5112e045c25088e3030a32f41828081197a18a4499838302e625d208bc055013a22dc07e898b034a225c49985430b9e21444a88825123a267c6da85150f961f44506873d1486269c46a8383088625d465e8305022d03f604e805501020154428809d116e07ec3248001104e03f402186f9028206cc4cc818d1316155c2c841b38aba22a454f418d80aa2144021809d116e07ec32480010df2071c0a083b5112e209c10f814595a6264a0a0c179198d03f602a8bbf01fa002402a8851013a19240a281411331051645b81fb020a00020a0c0fd028201544c58851070625d44998145197a18a40b9c22f1635051602a898b013a22dc42886f906d6225c10f8b46828301544c588510012027445b81fb0c92000417f8305197a041457989991326087c185411d89420472091c055177d047633b869a820b128433b83be81fb027402a808100aa214408e8043133e187404e88b705ae07ec32480010012209c082814106be155c1ca83f9046632f413280fd0c6a11b44d4410580aa214408e8043013a22dc4cf82d703f61924000898b024604140a28cbd04ca03f428a81d71b6a225c1ce825d135e32bc1b94145824601544288043013a22dc0fd86490002209c18d880701fe280c0b9410580aa267c08e8105131503f602a8851023a010c4cf809d116e0b5c0fd86490002209c3eb870f04fe029407e8ad302e5041602a8851013a22dc16b81fb0c920414000412380aa214404e88b705ae07ec324800105fe04160828af3133217344c9411d813a0154004864910a2047443a8121916e07ec00084a31871047602a809d0102015408e88510012027445b83830a0a264c4ba85130282267c30e82d712a2209448e8145024218d4236818d197a09940918705194209fa0c6c05510a2027445b899f05ae07ec3248001104e0c7418d880700f200f407f829d0bd21be40d9820a82430154428861d013a22dc16b81fb0c92000441387cb0fae1bdc506872f0e1e2e3c4cc8551031a32f413282b51686048419f824313c6160c0f1418d863a0c6c454880700f200f45a280fe828b01544d54123963e123416b847904ca18740fd86f7141a0ad41598b3d0ca22e3c6a181230aca08245ba8b430e0e059a08ec055013a020402a88510012027445b838312ea0a344c581411266267c16b8951104a247408e818d03ae225c58d853f0289063602a8851013a22dc1c18975051a262c0a08933133e187416b8825123a0f8465e818d16350f8602a8851013a22dc0fd86490002267c16b8827063a0c6c4038079007a03fc14e85e90df2143425d438395da036c5a58370823b0a3402a898b028224cc4cf809d116e0b5c428800912a2209448e811d03ae225c58d8bc10a7e0dc45768975028b0c3424e411d80aa2144146898b028224cc4cf861d013a22dc16b81fb104a24743e58a0d167a12dc0a2811d197a29040c6c53f0319047604e805510a222dc4cf82d705622bcc08e4145959e25d20a0c0550d19047624e84ba820b010c56f8af30289002602a8967013a22dc0fd800880ab328c04e84f300aa04140fd864900020474628898c820b047404e84f300aa07ec3248001020a07ec32480010c22322c51c8dad18a224d44bb899513362bf410f879b11321f7c5ec8cbd06d61efa08ec09d09e6015408e81411916261c0fd8649000218444c485b10c3a28e46d68617125a25bc29d836718fa149a0f2c2350e8d047604e84f309120154645811d1a0213cc64581fb0c92000430889910afa14543e88a430e7a1f2c50689191292207451c8dad0c2e24bc4b8853b022e0bfc5be411d83f61924000861105ae02b40f281fb0c92000430882d7015a208448d894d0c3a136c208828d147236b430b893112e614ec1c183e1197a063428a8b6d14de1624236830d10e6123c0be80bf08561164211811d069e04d2186c2d70c3a06345b6846d0a2a162453781d704ca07ec23c87470dda0c343c58bd7085a06843408c3502121c7c370442d8f161c142178b42861b1bdc4e88a0d05660e146a18d44831b09940fd87cb0fa21bdc4e88a0d0d12290c15983851a86103c5eb818d06190f860fd82d7015a0e0c1f081d7112a0dac53443e186ce18743e587d113a2283452183850a5a350c59e81bd0b6e131c262806d00f62fe41a585a487070bfc56d8a68822f187416b81fb167a19441f084c7098a16d42ea825108661a441a586a50a4206a401c8383085a0e2202ac8b10c920154000811718a222e202ac6490c0a182402a88b30a6a227208bc62f0c22355c45a8605015a045c620448989e612240fd80170ac6328c4b0459d9116373c4344563991607ec00b8649000231445b0896912c6) (ReplayFast.packedGroup 6 0x6c0088875015a28a4004807d05ea005a056c01b001215d400d80ed015a00460048105002e037400d80111452209c6e282810df207140e38d6881bb01f4076801b0c9219fc06e889705e619146bf83c081bb006c16c8a29003626044cc807d01ba00240b1801106ea0ba408b8cbd03da045208bc07d003623c4174833f0fb232f2082c009003601f40768011094204144cc83090cee0fdc1dd8a4909f2052c2ba801b104e004414081c4820b006c004857500fa00240b1801b104e037451482e9197a07b40a240dd849a027628d889680fb006c5df8009003602744c5801700360024091801b133e041444b807d058e0b74106407d820a037400d8897001202744c0816f133e18744a888251452045c1788cbd036e21d45978289090a1f2c3eb80a5141a1cbc36f812b0df20cfc0ac807d0a1a05fc4c940dd8036041406e8896820b006c4cf8009013a26040b7861d00220b6c0eb87d70e5e041400d84b0813b03b400d8011013a141c0b989a8813b006c0048575003602744c5411785ca10c414240dd85fe0c1408b8cbc815b1ff443a409d8036267c0088009055628a446a82bf013a225c0db86f90a1a264c2e689990aba037204ec01b01da1ff4514820305f6006c4cf800901da28a415f81d70fae1cbc04e82ab11aa004430e80ad10ea058c082c377067e2664121855d035903b600d89671782047206ec25d03390276346801b9472004200ac53d055d004600480150aea00545148015177e0044174801b002a00240728649055623544d58dc505021be454281c70a1a03746c4832f0ac201ac02283408037005400480e501ea048a00ac0150012082c00bc0e5055a006c6a64015802a00443248c5104aa0024072801704ea00ac04e8292802f0044578800901ca005c0828292802f004462881850012005c65e80ed125224ac5db816f0fca1cbc28d88850586093419f40ed98a20a4c1b786490a3603b42a685ca81db18a4372818d0a860b0c2c0824d0482307c4be401781ca0ba40f28292802b004400a8011001203b413d8c99037219cc6648cbd002e257c4b284ff043e21a40b781ed0a36344a076c185002200241058af1041203b465e8629002e2584406891512be25940b78457026e322c4b1421f85ea1f0a09bc54307ce16c45c787e30fc21e143a58c770dea04dc2ee40ed987a3684546801712c2257c4b2888b1b52150c689858110d20b6460f401781da005c3028c8b1321082e62880108413249c076893083cb0a146b58a2b01c1061600881850011005632481e503f6314400a41e5915603b457888b4831b33a4447418581ca0ab4149831100363144457417f971e350c4d941218b1e15ec3a6411785ca27aa06fc47508122c32008c011177e004400481230022037c0bf8967002200240728649055a22dc51489ab1b8a030c37c818d05f503f606182ec81bf00440908981133e262c49980df01fa002422b816f0c3a209c412891d055a26ac6ac88b7063a28a403c82bf05ce0b9403d8875112e2cb46df858b06ee1f2c3e68999141a0f7c08b89930c0a376207ec0df0022262c00480fd0ae90486008800901ca04840c289670556235415688b70c9228a43fe82fb13561be40c6c1c71ad20cbc50883b4830b00440048123002205fe0768999001219241568017116e18145108993039e152408b825902fd048600880090242048e15588d4824300444c58009002215d4008899f0012039406f80fd0242259c61e88970df22a0c2c58d1b038e143c6c487d102e614ec5218c90824335640768999022e04764c98605002d045e5a581cf0a920ce4541809081fb0a34008899f0c3a24cc4a8891d001203943248975144230f444b858b1a361f2c3e889d1141a290c59e8651098a03f422d899281fb14fc6a18385191216dc28b819f0696079206fc0110961034e6b5809c802300241498b51002101560fd8014802300241568010804b09441f58b32802300240728055004a004445c80d301be205c1b840d3931a192407e86170c2a18443fe853b133621dc0b180d3191635b44ca843b0f7e16c425b84ed03622b6c21082ff069e0d8432a83c30fca1f84397874b067e020c121889903320862069c2bf0a31009600880091abe004400480e51055004602a800901ca192400888b11036045c06986170c2a322c308853b1ada261c4c484410876037c06e84ed0842003c0128adb038e0ed461e832f00d60e3208bc00901ca36146c3409d960e003a012c8911a1e0092008c09d058e32f416e864d002103be2738783070d027604e8293001102b61738af8813b015400480ad013a03bc645892e81df173435940ad8c9202b407e8c8b06e2184430b843b0c2a264429d84ed0afa10845618347160502b632485290c0a17341b88467022e03bc30881630159045e30888b481df0dc421d84b70c92119c30a861109da348c2108a6915b60bfc59e87e50fba1cbc4ec833f03ae090c44a819902810276004809d191603ba04ec00901ca173408b811d0b0e02742e68b310a7e18144bf897304620d9c25f8ab71a3504762e68009013a2cc44bf8dc112e5045e3088105960e29a2056c0ad116903f62338a5906e102b63fe8872813b115c227896c80ab0024156809d1662015204ec6050c2e322c4b180ed0165015600b88ab12c2005c4b489651916193405689628013))) (q (q (ReplayFast.packedGroup 6 0x23e406e807501e6314448640f3920a23e406e80750402243c053861d0c2a341c65380d080eb23e4481808f0c9203cc48680751916241a03ac0a70c2a01d468440f39892023e0008c8f011e0f6206ec905014a02f442f8a4701e6240c573875d0fa2037448681050c9200043028c8f07b2241c0e88764820b312448740dd814e0374596857d121e330448440f3817a217c482834d0402243c628890d014e122c30a86171a0e14ec5b6857d160503760538ac301ba03c648782011205037607880a7857e037405388db05a2049442f40f18c6618e4311848501e2236a06ec8810c5e0b8c06e80f18ec2217a053c2e5182d02862c282e30c7101fe30f85770c61000e0b28453091602bc47d88f703321d9c363877f09d227a407887630eba1b7c3e8803b0256301459681050c7218d409e807f076617dc2fe861f0e9a1d4435686d30eaa1ddc08984cb0006028402880f3086a161405340f1815e114c245841d033203c4485816508a61dfc4f484b7091613a436380af033a0334079837d06a9067621f8900833326fc4ec8a22832b162c1d64191801225ac0098854830b19143218c6b093216545de417f889a2714254417793a2283467b8c2f171d05ce0e383b482df002444040079ad6001a06ec0dd121a220416788da82db0024486415d87a61eac2de415985ee0e8c2488642826f15f4661413395b61ed2091c57d12c1047626a846a8123024418981e2822f15f46b140f5994a2d5a053c37b07e102160d28c88806f093404180370bb100ce173828515f20a7a009c00900260afc0198d2f19e500ce00982bf001203940c680f500660b1416e8cbd022e0c7c0424033806632f416382c307ca045a019c31f0359004e0098009014e33cc4d08b311472267449b80330c5e146c08d889b10f2322c12689970a8204744c78581175a04865518614823b046c43c893704f6147c4c240338012029c4d18dd3014e00244d080e5166228e449b8455133a33cc019857d0bfa188c20b88f5033a34ba07ac2ad003d029e07289a5014d03c60578cd481d7062c15940a7814e047c20880e5055a137c45b40df87f62b72053c0e5134a0ab4009800901ca22dc43a882512a224740ac8a29022e0b9c1788cbd0246188c06f8137130205bc23e80a681bf0394156818d02b2045c45b887514520b9c65e862300120bc409181210026136c5f3811d06ee16140ae816d01e203ac06f893301ea209c19281771452134448984fb0266371206fccbd0c4618cc3e8875d01be05cc2438d9482e732f431186330fa2290c48e8951104a09a44c5850513261504513860682430ab40728121022e26940acc8b70b4621d2090c0e5134a0484009800901ca15d409b8875104a254448e8981145205bc23e82e705e232f40918623014f285c31a87d70fa21f54397875d0f0a0cfc05384e9049609140ac80a51b89056631186350fa21d743e586f701be2c345f28601056a04f4315412181ca26940c682ad0012039445b887514520b9c1788325197a048c31181211332161412680f5104e05dc2688c650c661f4c3a585db07ba1402090c875064a03d441384d10242244a0a6c149065105160de813b863e0a82090c671104e05dc4eb8497024104de2298980824319742df83a9094e0fd208ec897049a2f9a08dc2f51a5d004e6cb8009165603940098117031a0bfc62489aa810b02145144117934a267a08ac3ed09d10216333865f0c8a2e0c63586430ad20ea201dc47f024d004e004801319e60ab4009801f81ca269445b4013802632f418082ff0a5e3554149401385fe007c1e88951007625040b7801310ca0b74057811c8027254401d894110120e6c1cc839700c6018402f82e7056e021400987ee810b05bc40483d105b604740528191051500ee004895907a20f3c08a866f127a101c224803b10ca0b74057848b1a6a17dc62e403b85ce00ec1738a9b0ee901262348a30803f0cc419a801e8077197c15b81990471007e15882ff0012039409b82ab031a06b4057848b0092114c0ea811d0d8e1dfc0a184e905460334079801f010a0c641168225007624744d289208077122c22980af03aa1dfc27486c701e602143b3811d022e101c60e837f0972105c3b185f702421b7c5ad86a702560dec025803a822f114c0578009022e163c2bd811b020a1de208dc7d70fa21b7c3ae87c7162a2f245f182270da6048208bc48b015e18e420b87d10fa617f41a284090eba159c2658be50e890126072800905fe04dc155818d035a0ccc24580af05fe01242038449183a34dc20b87590ec617dc30f86210b1e1c8436f812702760a8c06681851579012624580af023e080c15882ff022e046c2c286390fae1f4c36f874b024e04ac081813b00920af418c822d0bb214ec0bf8adb0471046e0a28a4f054205640b982bd029a046c234866112b62f9a0b9c56b032905660ac8172835b2dec0ce82b715320a820cec2e710f2269443a418d8556165a0c2c4c916b61ddc1a1875082ff2c9430b817393022e044ba415992b6197a0a2c985133a18444d041378012039461e81239136269444b411d83aa1dfc4774117904a20b440a8c270d0e204208ac66f0d0d041631085ba81bb1b0c16d86d6815b143c1d440118aba004200dc1b10f45005e2ae85f28023010c36e40098036004446a82ab001100460568009002e) (ReplayFast.packedGroup 6 0x140c0904181830204820bcc17902410e8e24a8120874313d4090439d892604821c6c3fd02410e0e278812086fb0fe4090437b87ee04821b9c4ef02410dc6275812086c3134c090435f899e04821adc4d102410d3e27681208693127c0904345894a04821a1c4a3024105f60be8120867b19e4090433989420482198c67702410c763358120861b19d409042b98cde0482000ca6d0c2619d400041b385ae0f4c1e783cd03f62544186894511f600244ac81b312aa185433682b88367254462881b30c290c366518950857325342be853d021d098e1e983cf079a14ec2ad8555129a2514106c57d021d07162af8a4d041906ce33380008197344c4b24001819600240fd800115fe2152065c90b03f600040658120818b047c06240498092196c15c4121824206cc1318981061a22bc0fd81c484af096c12b802a838b000435480690389098e4c088cd061a098c45741b3909206cc4c042358a822bdc6cd852d0e8e08ac11a431b952a075a18cc03d0d5108062ae8cd882430484457830d1301051601e81ea824326041d08121194625ea090c121111e16141008263119a0b7c0d28a3912560c644c2812105ae35e4226896d0c4606740a288e88633223c0d2812105be0c4a100c121111e0b7c4c082010e9225ec0d2897b12fe04844d289850627287416b42019302173c1004311859626d2185c30b05ad0c3669887c105160c341d042018402271a186c1b310921f0468f82890182257c09080bd10da122c15f850912be04844bd8a390afa24ac185cc9f162108066d5895b040106ce55881b3130908060048984838b00f40b987c0824304844c041b781ae00aa090c1210367002448141998182109209cc3670c162d6c6bb8b1081232fc44c4400d801a0242091c00d036503f600681c48167003437d408f801a04e201ac00d006901e600688a880e30034367406f801a2222033c00d0d2900b600689cc8057003403c402982462592007c00d001d009e23e8543069a15f40db85fd011d003600680b3104e0034015855f0f0e15543d18311061608043e0807100de019c013802901fe055c016879d189206643df83c5149500b600688270056157c3c38311061608043e0802d00521f3c186402b81fa00aa188c0fd104e09e401540b381661ef2186c4410f650c2e07e8822861314a42b6403595a600d2182c5290b410b8e579803485af322c01a42bd98ce00d215bcc73006907360e68034855f14dc01a41c9839200d2151c5c300690a7e2e48034853b171401a428b8a1a00d20e7c1cf006909ee2a4803484f3153401a42758a9e00d2134c54b0069099e294876c83a714a40e942598b8200d212ac5291395090629485108473142c01a42338a520dca117c5290ac108962948370841f151c01a41f787860f1c21040b381ca02cc14687e8836f0d34228847d18b106660378067004e00a452b81f68057003452380b300e2019c015802703d2079c13081b703310806400800d104e0024100879c81fb003407e8a47001220ba0ccc2a70fe903f66608826816735ac3fc40359326185401a897d0cde03f201ac0b3006a264a059c0b3116608bc4c982251322136c05988b303f608cc4ca820f0afa2c9c30b855f125e27dc4b8844b044a26441f380b3116626540cc846d120e169c31c8b090faa0cf457042338472185210dc41f020106664c980350332086c2128962844f11f40dd421b816622cc112899103f6136c00089931892083c4ca85a70afa11f431c87d1188a086a106c1fb14da00020ccc9930c2a08344b18035147202cc45981fb09b608e44ca8227125e114405988b303f6136c11c899508fa02941128991033217fc2fe8d05153a15f4107419988fa24bc228822513220f9c0cc877f09c212dc1b8837f087625c2106c20d132608cc225821a8473199c0004233920e264c4b880b3116600d4153861711a235b4576420d9326086c4c9822513220f9c6048987041a26542be8035017e21c43e68906806b21341128991016600d44d28996845f23441538906844f02cc1d788b2844b241c4c980091982265a106c20d1325087e3348640832b11f40ca4213820e0ad2059c9931b0202cc4be820101f902ce059821312c502ce10682bf0166265207ec9970012241a059c21d109a28e44978617041e02cc08b80fd10e1084e4838009132e0afc10689951946261c23e8a39198224bc4c8834d0afa18e43e88a4303ad083648380091892265a105c1c706921aa2104c2b513f218ca0f6c67513da00020f2c043028d075e2be826683ab07ec21d84cd09aa00020e8c485014106b605f8426833b0e144e98c888103020448540ad88420d6c05640cb8196269448741858bb2177c2d883e7184105960ce8165094219d432081ad030905960ce81650cce12ac0c281ad13b6375a0d6c5230c7e10820b2c19d0a8a154c0b2419d94da0674526850502c90676283893f13510596481890f11f2037448387cf04f2240209ec0db149d015633a866700a9049615c82130579044e03a82931075015602a890e81e70b9c42f40dd96622422053cc430c6d023e581863080eb023c03a8611121101d6651890501ba2434053807511fe03042be86170a76330a047c07511fe030406e890d014e023c30a86170a7614944828649026e342206ec07511fe03046248c51011d01d65448a39120a)) (q (ReplayFast.packedGroup 6 0x23c00488b7059222ea13fc58119f629fc041420f801222ea0d6c043041d023e45b808f00d20b5c65186171472002459888b10a76229445d88b508960d9c1f38c49117215f406bcbb90f9a0d1c0d68858811f22dc00488bb14c21aa401e808f0aaa1642047cce514c2071c06b88b71156002445d86a9007a023c45a807b00d203343f988a3085222c413f88a50abe29cc119828a84ff0f9c0348445080e0d3416b8139166a15c42bf8191196102d634580b500c501a66bc806881b70cec03480db0eca072c0e7827f101600ac0c48155044a2dfa13fc03d030203fa034c7b300d20a4448081c7027609fc47382c3111901a61488c2b00d2003c0e38319027635a4473803512ea0d1c4b7808f12e60bdc624897685ef14f42be86230e62145a13fc291063235a413f4069852201a435442e18b7229fc66e406988ee25d42ad89730e6e2c5c4948279185625bc148890100d222342c082e114861ec42dc82c885c3021458888ad043a2572034c03d00d209fa164c2b90c290a46480800912f109fe0b987b284a31424117412d84ca04b202cc0590759085e1b38b5b1aee14fc5c641ed86ce182c6234189808603fa0a5c96512c221a44b4857d090a18e2096c2c9138503ce1a18c3880df06040bc802a80cf1974330806f00ce08fc0a640ef83020df4090406d86fa0eb2032c24b048a01f202dc0f311b50016516800e8003268c55183750a2628fc339899d01a222ec000812d113623f443c82d70296236400289791af20ab442a400582d60f9c2a1844b06ce001438687410f0a0e0462984e8800b0f9c0c883670896236406888bb05aa05ac0fd8543124233cc42a805b000a01ec12880650e4227445a08385037a01b447a826501de0e045dc873b0afe29f402f81890a3903be0fd83470696109c02f80a5031209fa032c72505220cfa002c44b01a222ec1f38543105a06cc35180050e721e2c46e8bd70071001641680650de206cc35183670896034445d81fb0a861c844e88b41070a2bdc0e18bfb000a06241a580391751016e1b3844b03f60f9c2a1805b098203bc63b877d0efe1e0439089d114fa1cf45a08af717ae0e0401c834b07361a8a0c8c2491359052e0688dca8237075408d412d81a222ec2dc85810f5e29f404282d68003034445d81fb0ce626741f38a3f12d60644228876f11360b5c096887905ee07b4236800103be25e2096c4510259000651f819101a2363445d80010ce626744b5876f113618f431d814a83bf101c1b3864e82970b5c2898b650296077c0ee8309042d052e21d83b502a6052c07f42cb8c5e0b2c17083d7074a23d2195c32b113503466e983d302c6268c28d889b01a221544878d2f057e003c4d08af114722b6c4ce89370c2a0bfc2a1824d0b02307c55141639a5a003c36683d3121e034442a801312d60a2400781c7018621e40b1862f1a5e0afc4d082d714722c1c56d8225126e362430a82ff0876156c4ce83d9069e10841a381d70f2a290c39787d1067e1b2c1268623113630f447a43d381a2340c42a430b87ba174464940d181a22682148c2ff052103461e9896b17e6263c51c89371a5e0afc068889b18fe0bcc43c89a309160c2c598899c861715f418540d1921e2fcc51c80d10c290f4e6968c94877f0ce41df414580f2051401542cf859e26d21e8c00912d62ac44b343918b722f4c19f413382662322085c10902160f3a177c61512cd083e1bd8392829f0e34090412584ae0c8c332814f0249056647f800912d62d8433388ff16c20b4c16a888b02b221a208dc0d907690346598898f126e03441ec811b10f2083c4b58afb01820e42068c937131e267455180d11b2625aa068c2ef041e0f4443c819b0ec2034431188f48237046c1ec43d1841e102c43c420f85b2083c4ce824d0a8616045d68aa309160c2a107c33d0ce6268c2c58cc5041e185a076c0ed12ce28f430a42358f0a139202fc05f04690f3e02f89b886d3017c1b4425380be094a1e6c05f1b1d0ebe02f8c348757017c20d43a780be28921cdc05f0d050e6602f8750872f017c3a6426980be1ae2131c05f0d69083602f86b080cb017c03241b380be1aba03ec05f0d21018e02f89c880c30d6c21d405f92a20f944aa861704c6017c03e861480bf17e42fb8061124606cc45383e512aa017c49c847d08a22fbc3bf89bf13b218d45d18b1480c3185c02f893907ca255430a807d08fa14ec2ac855304d225344a2820d0afa17dc509888280bf254402f83e512aa098c30b405f87c2248c4a881b3114e0ebc02f82bf15f6210422b83ab05ad017e1f0892312a206cc45383af07360e641cb806300c2017c1d38bed0a4a210422b8c0b075717dc4a881b3114e0ebc1f2895507360e641cb806300c2017c1e8860d118a001c1e787ea874f0f844918951075625341d38605198225621d3c951074e0faa1d5c5f707ca25541e983cd07550fae30b8950874f17dc1f2895507a60f3429d820f074e25321f0ca3912a10f3e6df88fa875f0f8403ec3e512a20ae447d807d12b108361f2895507a60f3c1e6820c812f0ecc04b83ae87cb23ec4a88009189225621f0c61512a108263118208830b15040c2426384c609e21ecc4db0cf9060e26d8182878f136c25a43c589b612ca1e1c4db08010eee26d83fe876b136c26c41218a0204821d9c4fd02410ebe27c8120875b) (ReplayFast.packedGroup 6 0x32f40fc800906550266186816305620c344878075121a080c45f82370c3a0cf40d1800f0a120a2c0cb819d01320382101c28d0225058e0048163134504961638d668093049402440cb8406032a12bc257009105ce0b98048801b00340244011802201220a0c1410091094e391804884a30c3c024423184062912117c20307a908ae28d80488453080c687422386d6012210ac2150091014e029804883fb07f402442198406098210bc2190091083e10182fa83f30b9402441af835e01220dac1b50091071e12d8048837f0974024413b85d60122090c2f10091008e01189988173100c090409186da0122011c0b91212068c558884f1472008c4b286150c2e0ae42aa89891b2622d40488a69017e21cc24281bf014a071c5428d69027603dc65e817313c20122048ca390046259430b8555145d008e01182d680ff078c65e40238346185415c89091562213c51c893108a202e423e822500462bb465188d313120d3415388b51a4627fc6628b5f16b21dfc1188b87141d008e48d80b90c2a068c15c8973129624c40488367088a101c23e834d0a7e10543ac875f0eba1c844e886ff13821f441c5865707022c4403f83b1004502e60d18c49133502ae05580b883c730f402441d7834206a40fc41d383c2078c021822e83870bcc024409783862142033c3b3012e019a0e1c83b0012269442a41b38f1a01220d6c3e70afa1f32047c37b011d06ae02088b6816702cc02441a3933a002406e419d931e062e004890482df0e8c1a2877a823b047402441378026212a049c5f30bda0f0c1cf806b012604b654f81d2823b047464a89a4823b06d4007411995c21f5208ac0751075023e03781208083047400fc01f106a29ec020808f1141035e2238407069a0c6c20a40418c2a010415c811c808322c42718615023204b445a857d0a8618bc06b889d11460f9c4508137096e0b5c3068115113e371c31182f704d60c046148b330c6611341a8834b008216b412687cb072e1bdc37482b3031606aa08ac8b109c622d401388ab07ce04543bf815d10b202fc1ae415d890a31d208ac027115615f453e89d903ae0d1c0ae863908da121408a842282bb18bc15f82dd148a2a6c42c8363084d04de30a813709c622c408c812d116a0f9c2be854301ae227430b82d71ada183421d88ad06ce2dcc087413789c622c430a8119025a18bc1ec412d8cda047610788a081af035c45c811d189222ea08ec0091141046645c86671142002400040d781ae228208ac0bf10b1035e45880091176035c66088b481af002445d84e30a8615f430a86170572196c01383e711560b5c6b6843b115a112c1b380d681fb0d341a9836881eb08b411440238046366c296822b169216f40ae87a7097a0e62067c24f158d02de00388d4815b05c408a40a781822de201cc3e70bae088c1c387ed00721a8c0d980cf1ba902262ec80890bad026636589f10f950226044825280b314b4298822b0385012644080590091023630f85ad0c0d02160b58c6e809320cc44b8085011a14ec6b6855b0abe155444a8885112205bc44d86150572342c333888107ce15f4013888b0132029c3118cbd015a030402440ad804e04dc4454049910202fc42b82fd0f9a112c44680490875029e013888b07ce1134599819b0486325443d87f104160a9c43e4099857e2bec522408d8c2e225a042c2d7112d016644b80091562226a020c041056a117c23180a680831c7437b86bd0f96117431b400780b22c6c01f88511216002400982ad1342259c45b800714520c9454b813b1ad20104015808503c6038437c811901320bec28481e1011a078c11783090a1e08642cf85e50bc20c5c3bd4099823a1424287822f078214e410f4085921600fc42882ad150622da020c03f10a2242c15688b70012268419280591ad200ac020807b9506078202cc03f10a20164499890b0012004c15689a112ce22dc4f18007145235a409d825705f604ec6b4800701c2003c08c811d0a1e0f04056405993c635a402c8079133101666b48257005a242c00489a1007e214415688b71636173c1928375045e2a0c6ad403f807e266402c81cf04f6026202cc291121600fc4cc800913422efc02c8933008601ec547855d00f229e203dc03f13320164499890b001226845478a8301f901664f1890b00122684034842904660a4401f80591832266405b8bbf13160c1444b8cbd0586209435482a5054201ec01e80cd05fe0d040cd8a83042e023c4b380850ade162c4cf821f095e0be433480f4810b099429f8367033a02143c586f70e4235c421a8437045617f42608b6b02b901664cc890b001226845f380588133242c00489a113ca1aa204ac55d03590166354825f00b100fe5e3829116361be401f8509131500fe03484290466225c48580b7197a0b0c04a8407082200244d086a9007a144c2c0853d063200fc45b86f90416026414480a5071e0d1c17b8517133e1e4c55a869d063a111420c40b7921600244d089e3027500fe09680a5016e00fc43a4095921600244d086a9007a225c4b389e303c204ec04a86f9197a0a2c1288b7903460874052812d011d0946485800913421aa401e81e70516173c12843199266173c4c5822f0b02313402e42918df2242c00489a10632071c2f486a8826332c46c54059871a060401e809b0202016409883ac811f)))) (q (q (ReplayFast.packedGroup 6 0x1fc020815916622594004800107a221144b08a8b057200a4024812102d20dd418f80690d520c9c65e844b007a05cc1328209035a040c00f8dcd02f6014c04d8135077a0eea090c13312ce01fc1538040804b259c03f804102b22cc44b08009000202744b4802905de0ae409081291472249c07580090002259c598896500fe01040ac809d12d20bfc51c892707ce199425b813f013a25a42408471045a259c598896500fe010417f8159122a203409b8cbd0c460c0c1808025074e23242d682e2827f18e458487d5066e08d209bc4850b3901261f382431666188c0248cbc8253259c59889650a86041a090c9670012000417782b9013a01fc02081590b5603ac083ca39124d03ae4b08967166225942a1896900520f9c2eb8c290f5e188c4ec8cbd1ba2052a04ec96700120246624800080c307ec311826517bd00fe621863280430d6c000401d9472262a008c2cf062206ac005c271123a20940088999013a267c58d8021057e048400f890b03f232f401f88d5060209ac5d786230afa0bdc22686cb041200743e581090dee03ac005401192161be40d9899f036a094400f85fb0182259c24580a5177e262c01f88d5104a247400482dd000200440df828b126608940488cbd04d6188c0838061069a111c3dc409183f207f40488215057615bc0238103162204a436f8794820f14fc3068623069a122c16e816b044e11446628c25155e1f2c3ea85770b121bdc4e88785072e281c65683e9020e09a2030c06112e9046e24d801e81e70e7409b40bb81762432033c06700022cc407940678236019c1a2821e8237166c033c11b06620ea41af83a300cd046e19885bf0cba164c2df833106c2046c03c85f08237164c1b8821e820300240008271134a001c66f40f38012242a068cb310045030e061801e817f11f431c4089814a02f4573801e80eb00045988009121202242088001001201d430a8055017d01d60008009121a000406880750082002418a80f30002040408d81af001d046e66d824309860b5a080c001001203cc5c487d1148602242cc88f881a303cc00080d100ea010416f81a5062503d60be801e80eb002403a40f380020024651890481a305b400040898002002447f8b3100460224000800901a224340b282d7038a363447c80f30f9e24046d2811b080903ce18683be81a3002405fc0e5022a0102044c001001202fc06888ff01e6000400480751142187431783cb020224142be8b890f961f443e989d1141a290c3a5800900ea22840fd87ff05ae16c429e8bcb171e337407a81430111040600080091511036e3d280b3079503460048dab0c2902fe30a862f16620f6201cc3e708960d9c5dc834706a202fc31c8b090f961f443e987210e7a1d2c01c40bf88da1214211808b817e007a000c00101a2022c45d400d8a7a00d2000c001001a23640038b3107b21852000c00114722682000c62f11b224dc5f9898f000e000430a400d801a26841868614801b268406888bb13460b2c46c8b31004604fc42a80db1946243c4c782d70282029408080731ab2072c47a8623089a0694598802301a222ec16581fb105a066c0d481a104ee00340bf8ad4820301bc08080fb007a06da0bfc3670a7a15f458e862305ee1f2c1a589d10d122bdc1d7414191b2328c4c782d71662008c29e80db085208cc2be890f01a222ec16581fb105a058c0d281a104e6050447a8b1d0c460bdc3e5834713a21a2458b840d081e24dc1e6836715ed05060a088d882c714f42be817e8283088c3ce413f81a233ca096c0f3003d032622580c8824b02cc00f411d85a206ea00fc01f10e9046611f806e803f0b5c42f800910f22ac441881250232087400f4119823a2cc4439885f0012049451c886315ae21bc43c8ab11062312443b857d0a7a0f2c170813f025a0bdc28b885d14861f443d8863916aa090c52f8119028104fe0d787a8825b218c1a383e710ee15f429e812d001e082c153885a825b090c52f8b08824b2b5c437885f023a002443c886909ba2cc44398027189221da08ec85f00120b2443c411983fa1ea2063c4070582099406340e780d2232a063c1fb0c4611f44fd40bb90a6004c4b44099907e004c4934085825a07a203fc615018e01fc073811d0132039405e80bb03c608ac06a8cbd057e045400480d1147219b401180851192235c42d88c308fa046411340858d52071c105800e80ff01fc0ce811502c626940ce811502c6199c08e866d01ce026405e80850f6a28e443482c510d225a4242816b004604943bf89d90a12052a092c92707ce2854272813f1861021607380bd033a04540b186670cda008c04c81a308fa049411387d50f0a080c3d480850b5d080e073819d022a058c333866d0046068c05e81250132089c3ea878508fa061c101850910de021411bca391259080e1808099044e188c13587cb0dee0ad407380bd04e2009c51c89111006218c16b8109089a0bdc1ab800a8347039c05e80a5013221dc23f816b17aa28e449a8c6f0eb62b9a0cec0e5018f039c08e80c70242035208cc16b0231038607089608233114408c40fd86ae03f208ec11d06aa04740ce8a470242217c08a80dd0386243415f8099022e35920ceca67023b002408e80d082c70024068413786920ea204cc2c90131038609b89048133185404c8cbd01c207e453340e18132) (q (ReplayFast.packedGroup 6 0x1bc015816f00d9013620384470b160132030c233071d00be0398060804b026c0108049076604640dd401d847e05ec015401b8316262c00e801b11622414156884b01a20094058816b01a62634242892d054e233c034842901660dbc3be877f005e27642a080db023a23aa030c1b3011d00960c5898b1472009400d898b01a208a4069898d16622d640308d49109601a421480b111620b7c496836f07ce00bc2a08b5516161eb431180db11d50376311803e81b7050415081bd03d90186467801b11620a9c4824025803622c448282ad1096262c012808b06b90096482801b131622c406880090162034c4c68819004a14cc4758061046d034e48280090122262a058c01b11622414156884b00ea262a00dc01b120902be05e82868037034c05780b11316002400d80751662262412686150c2e04f429d898d16b207443e9874b16aa08da069c98b0012006c05880d312de036c30a81270eca04f408f818f0509036e4c58b311312002416c884b0c2a04f40d7898d16b2358c11b40d393162cc44c48009003602c406d872713b2034c03a81d101222632069c42901a5036e21480d3131602c45988989049a006c16c807502d631f419f40c5836e056412040af831a212a00dc0af00360a22058c07f131502be05e80c301c101ae0a581be802b0f7c00a405b879e042c31682cc80ab008c4c585431265014e0a581b6809b0d3462c4049804206fa022c11110a100e615182af159600aa00ac58d090601341a583b88007242c6658bfd14721854523805300aa228402288bf044a23e406e8015121a15f429e851303f6000c09087ff00b601ac319844d0fa21f4c0cd81a514861d2c5178517030a03141a3824300ea00e4210890103aa110409a80f703ee0f2402481e080d70114029805b117e089447c80dd002a24342be853d0a26015445081fb000604843ff861d18420f9c24281170c722c2441d87d1048600e4521890119fa11040cd8a2f01ee065c0f0405b80aa144c0018121145e022c66f405380aa228400a80da808b0154450801501b6000c09080dd002a24342be853d1986089402a88a1002a243406e80a502c6069430a8055148e00f65428adb02a2095c0b980f7018a2c1c022843b00d6014c0b481c7007a085202ac015121a000c09080dd00fe04542c282d7022628e465188f914ce0bb448282bf0186045c078861d158605dc3e5402f96620adc0e782e30396050c15e4015800604840b281050c2a0c3416b80030242037451c88f90f9e24042028da502a608840e24003947223e401689050006228420880dd002a015403a4015802a000c1544015917e000c4508a3911f200b4482841101ba016c5b182ff005e0d34486857d0c3a0054665405b947223e401689050006228420880dd01e20156013890d005f015430a4003999628e405780e501ba23e42a0811508aa01fc47b87ff0aaa32640dc80f1147e0a141f3890d057e161423e8003017e2c2402d87d10faa090c123824f0c461cf43ae878503d630a4580802f0b5a057c1c48387041a0eac209852b016209b435e40af81ca045447c845500fe03744828581069a2c443ca87930e1e1a7405780f1140a107457380270c0211b44868d7b1b3102be08a80af014a03740788027121a2fa414340e5822a044447c80dd0b6201fc30a8ca3120a160458881ff0f160f9c186890d0c3a05da00bc079002d00e60728038823f047c1074183823e060a0f1c11f078904d608f83c6803f04d400f417582ea007a029c053003d04be097801e83bf0bd400f40bd817a007a0ebc4ad003d072e32483d8838f192419741c58c920ed2000c665000106fe32e80008377198400041b78cbe00020dac663000106ce1b08000835f0ae400041a3853a00020cec4d7000105fe2e3800082fb0c84000417b864600020b6c29f000105a632d800082b316fc000414b84b200020a1c6590001050618f8000827f19a4000413d8cce000209dc5d3061504e60d281d6826f14f413f408d8ae6023206dc22f01b504ce22381de8007004c00140ed858a03b2095c4470271037e12f80de80eb0b2403a4129989201d2093c13d00e904460c68110801701fc0054121804a23fa088c293121502ae13a8b3880c3013c11387d50f0a1f443ae87cb00c21bdc23e862304ca0f9c2288c6f09c202b42f78161066a0ad4159846102221b4453582630eee07d426580ab06fd041e359893281db0c0c10940eb904a2cc441040cb86be0002059c44b1429027648e8b311235013e160804f1979026e18e8000809f0b5400f82d30165012e093812b0096042a024c267042d00f609d801e80670b9c00f4025805a00240008961004a259c5988965019600f445582ef1516199c15c82db0092249c2dc83e70f5e2ccc4ec8623029600cc65e40499472259a01ec96112ce2cc44b280490a7a00942c080cb122a05640d28cdd0f2a290c37e87d10f6208440768bb10bbe16b401e81631976074400cc019009d012616b8966804b259c0128106807b00245458614804b009404e896880530b240004025804a16ac4b3807f0082056400480010c5e03ac164402592ce00240008025189225a2012c96716622594012807f008205640fd800900020f444228961101a00a46c182b700d232f417b862304ca0d4422681a102fd00a64b3807f02d20102012c02512ce) (ReplayFast.packedGroup 6 0x1f2c37b82b303e207cc0f787d114861f5c37e872f0412040c3ea80bd067e055c0b8816100fa004c0d382070d1604341d3848107be0d2c35b401399120844023801f03ae046c0c940118006034404e80eb133e02dc4d380bd0046048423e8011006632f400981070086157461f8aaf04860762009c2db08fa2ae43e586f704d6188c18082b303e2162c10487d10eba11441a68ae3032a309404f81a7040a0cb40b08aae8023034401880b6801b000c00b801b001a004405b80130032030c51c82ec8033048401380ba8027003400880b70006005c005801b017a28e400c878f02420a1c01980391979004600680030016006c00b828d0026004402280c314720a1c0198cbd006e0aac4294037851a160458e87d3031a1d2c2dc883e8023003400980c30016006c2c08003002e2bec0198cbd060200644cf80110c461f4c1bb874b02ae16e45bc89328033030c1ae40138006006c00b8121002600644298851004f009c01b40198036048400680030016093400b80bd003200cc65e803d133e11f40138aaf1266055c5bc403d8f1e006c51c8039994e1da449a8623089a0b5a00cc0af001b000c0058017003608c40d5800d016e0694126858105ae28e4170853d19ba04dc49a89110f2a290c2d6844d02c61bf43d88621042200642ef400d854e000a005c00d0016009604880b68017000c006800b03860092005c0030016040406a81aa8017000c0058024801b000c00682ad035601fc00ec2ab016d00360068853123e20a400180170036267c00e80d1008207ec15388d700d2013416b8a390c2a24d401c806908520b5c119803d0f7d00e602787810e7a00e2027c3e70322112c02885710afe2994027405187ce06441b3844b0a7a2ee40878347069616b4211846d009f13840568cb0809b04840068853003a267c0208003054e235c03480d1123e005c00d82d7010e07ec1a683e706ce367c09980c9034211bc23d873913a2017a01cca1f01910036001800d0071012624282dd0c7100e6068801d005f269c05b400d80360034001801d0356013c00d857d002e00bc15380b7147200e441f83e7009232f42328485035a18e422587d5108e1e1420284b702b901261f387e7107a013c0fd857d04ca188c58e8c2916661f2c12483330dee0824159856505ae113401f80a3027100e615380b70822013c0fd857d05ae00e4242816b0c721f2c3eb87d10fa6274436f8a430e9633f428b8ac90352068413e8a71076e014435587330dda0d6402c8379035900e6027857d0116330a017c01d0356013c2be8121004e02fc3e8875d005e10f415380b7006e02dc0348788805f0484013801d0356049465e82a7016e00dc311804f005e031c034402f804e230c021802f04ae05d40f280ff014a03641bf80e6805f094c017403794720262017c0b719b6230a010c13d027e266200ec07f0016214200bc0210006005c1558096802f005c00e8339033200a60018025854e06aa00ec01d004300a405b401d803a0a340148044803b005c03a800701020f6c0d580c114521094213812d00ee03cc10d811f00de0e8401c4017802e000c0908013012e01d404d800711aa008415381ab08e60ba400e4021802e000c0908013012e01d400388d5013625d430782a7035611cc1748cbd04d60c040128ab5004200bc01b80030242004c00b8097013603bc024807500ce008c00d806f005608645bc8189050203340a881d3036a06f42d5829b0e26338201bc09b037e08fc0dd4021808601d400381b301c20e0c030806f008601d413a8021039a01c40f4402f80ea026c01081bf00da05e40594025802e000c0908013012e01d400388d500ce008c02489750036160401789328043026c0dd81b7036601b200ec0d30049005e00181210026025c0908049002e0084214806900ea000c46a899f07b606ac0268933006a010c30680b1006e008c0478095003900de245801b05b6162c126853d01422c243e587d70fa21f4c4e8872f14861d2c28b803706a616ac09d800106ca0bfc298833f02ce056c1f7404d80420dd42d48034802f017400b8075133d005e00d80730046034404783db035602e4245804d002e041a026c975009a01ac29d853f0366032c0a5823900f224ea05cc9750036162c07a80bd16f202e4499406b809a14fc03540d7829609ec2f940b981f603340958b1a80e7000c16d801b0b16093405c81ab00ea25d446a840701ba122c55c80d70f961f5c3e889330e4227443978a430086038c039815700de0cfc17f80e50a7608f400040e580362ae43e9874b006e16ac0004073808601d44ba88d50c1e173c2c580e10df2351c5418073043207840f581bd039214ec39b8ce102762c22071c0430c1e12dc0d980e102ae0e0c19f829508720d941c98743071d0386071818881bb183c203807505b6006c2c580bd01c232f413580dc81c300cc14140b9834a0f6c0d7861b0c3209e415388cb1b3e230a024c049000502560c0814e8103002c04040498242004c04b804900bb01d40034049801606ac03a83da80730dcc0be817f036900be02e8034804b019c04d8021004a01240dd8345047e05344dd80b8802f0dec04a8233005e00e400b401d81a60084024801d03750176095829900b9034e0108049037608fc0a68329016705440c440b181ea02f45bc408f835e2f9a036c16d0346))) (q (q (ReplayFast.packedGroup 5 0x24cc64d899e80030344003804501a2267c05b810701d6027401180190b1601243ea87850fa2290c3eb86df0f961bdc242816b08a20d34588802113d203a413d814b197a12dc0cd800102f605f40a2400f801e28e400a400f80260044006800b002e006c0078581003e04840608a39084e267c1a382890092066c62d401f8016003c126801700361604009800d05b205ac51c80b7123a20944cf80490f961f5c3e887d313a21cbc521874b067e0a3c14b8307006a00762c0853d19fa145c60d819f01fa188401f400f80860044011801d024203040a38123001d0076008800b001a005c0688013133e006c2c580490fae1b7c02180230aba1cbc00e801f028e01e200fc0d1003e008a010c2d90c462abc13583010566281c0768245049607c408480b500c900764cf8485000e02dc16c816b014a1be401d81b1153e040c0f382430392099c557833f00ae32f2009c0130122005600e885080270044006800b05b2005c0b5801b0026093400a8021024203040948a8d016e24cc65e83010721008600a800b0026093400d8581001a005c04885cf00aa2eb449940158016004c00b8011001a005400cc21d0241005600d8a39016e24744128a2905d232f401a824d02d60b64180833f0e561d2c3938a7d09ee1c944e886f704d611fc2c08cfb0a7a070428b819f034e020c06783530b5a018c054805a8027004406885f50032041c00b801100460084068800714520ba40098cbd01d60274006800b05b205ac00d8015004a0a240d880c4804b00840688023004e01e40ed8024802b11fc05286f90112061c3b1875f0dbe270400a8b110af2012a013c017000e28a41748013004e0a240ee809302b20952013c007004a0ca411d807a804b05440a480f8803300840118011001a005c0218019024203040538bcd028e09bc06f81828033008c2ae8043002e004401080d1000e28a41748013001a104400c801f00f22ad41ca83f30bc6179c0da8641033a078a00fca83040100662ae8043000e006403c807102a203fa00cca810109004e13d814b00a606fc4dd815500f200ac06b85ed039a02ac1e14011835604040d5800d0016005c00d80110026160415380b705ae28e466e82e1126a290c3e88048802703440174011802606aa006c00d0022077c002401382520a9c05b4011801a00a4012400d801a034400380450036005c0058003001a03444cf80b7134e02f40088afb0026029c09784248027002c00182db01a202dc00d8017013a03ac4d38afb006632f4180826b0c46162c58e87cb0dee0acc3e88a43020e004c1028c890069004e05b89a715f600cc65e82db060209ac311858b163a) (ReplayFast.packedGroup 2 0x214c49a84570a8616e41f38c1f0f5a1edc17f878509ce063425b800505c6101408f80db12ed005600c82d708fe09342c082d902d614f45d6893510062444024808d16121f2c3eb87d10fa61f541f683e313a21cbc521874b0f0a0cfc04185b3002a230c0988068802b0934306828f060e0072003c5cf00aa)) (q (ReplayFast.packedGroup 1 0xc008800d00160b6400b816b0036004c00780010b0209340038015000a01243eb87d30e5e1d2c19f85b905fe20fc6aa818c800b09342c082d902d6) (ReplayFast.packedGroup 0 0x5a000400480028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h58 h60 h64 h66 h73 h84 h96 h108 h113
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3910 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1072 u69 69),Z2059,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z339 7),(R Z4002 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1331,Z2343,Z3317⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4071 u96 96),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1554,(R Z2486 u108 108),Z3545⟩,⟨⟨Z802,(R Z4150 u60 60),Z802,Z802⟩,Z1839,Z2766,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z398 1),(R Z4019 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2367,Z3341⟩,⟨⟨Z653,Z4101,Z653,Z653⟩,Z1594,(R Z2567 u58 58),Z3610⟩,⟨⟨Z873,(R Z4166 u60 60),Z873,Z873⟩,(R u101 Z1891 101),Z2796,Z3792⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3949,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1177,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z482,Z4036,Z482,Z482⟩,Z1501,Z2389,Z3424⟩,⟨⟨(R u7 Z723 7),Z4118,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2653,Z3658⟩,⟨Z935,(R u101 Z1936 101),Z2837,Z3841⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3966,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1232 u96 96),(R u37 Z2291 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z541 u73 73),Z4054,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1519,(R Z2456 u64 64),Z3467⟩,⟨⟨Z768,Z4134,Z768,Z768⟩,(R (R Z1761 u66 66) u97 97),Z2694,Z3713⟩,⟨(R (R u84 Z1017 84) u92 92),Z2023,Z2886,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1083,(R u57 Z2070 57),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z344 7),Z4007,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2347,Z3321⟩,⟨⟨Z605,(R Z4075 u96 96),Z605,Z605⟩,Z1560,(R u121 (R u113 Z2523 113) 121),Z3566⟩,⟨⟨(R u1 Z814 1),Z4154,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1844,Z2770,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),Z2170,(R u57 Z3118 57)⟩,⟨⟨Z447,Z4024,Z447,Z447⟩,(R u28 Z1397 28),Z2371,Z3372⟩,⟨⟨Z677,Z4106,Z677,Z677⟩,(R Z1600 u96 96),Z2594,Z3616⟩,⟨Z884,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2802,Z3823⟩⟩,⟨⟨⟨Z261,Z3953,Z261,Z261⟩,Z1191,Z2227,Z3211⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4041,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1505,Z2406,Z3434⟩,⟨⟨(R u71 Z739 71),Z4122,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1723,(R u84 Z2680 84),Z3666⟩,⟨(R u84 Z947 84),(R u101 Z1940 101),Z2850,Z3868⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3971,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3292⟩,⟨⟨(R u28 Z552 28),Z4058,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1533,(R Z2461 u64 64),Z3496⟩,⟨⟨Z773,Z4138,Z773,Z773⟩,Z1787,(R u101 Z2729 101),Z3719⟩,⟨(R (R u84 Z1021 84) u92 92),Z2029,Z2905,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3923,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1102,Z2117,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4011,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1343 28),Z2353,Z3325⟩,⟨⟨(R Z621 u5 5),Z4079,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,(R u113 (R Z2537 u97 97) 113),Z3572⟩,⟨⟨(R u65 Z843 65),Z4158,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1868 u108 108),Z2776,Z3780⟩⟩,⟨⟨⟨Z152,Z3939,Z152,Z152⟩,(R u71 Z1161 71),Z2191,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,Z1447,Z2375,Z3384⟩,⟨⟨Z696,Z4110,Z696,Z696⟩,(R u28 Z1607 28),(R Z2618 u49 49),Z3620⟩,⟨(R u84 Z892 84),(R u37 Z1908 37),Z2811,Z3828⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3957 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1202,Z2234,(R Z3233 u64 64)⟩,⟨⟨Z514,Z4045,Z514,Z514⟩,Z1510,Z2414,Z3446⟩,⟨⟨(R u71 Z748 71),(R Z4126 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1728,(R u84 Z2686 84),Z3677⟩,⟨Z958,(R u37 (R u7 Z1973 7) 37),Z2862,Z3876⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3975,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1288,Z2332,Z3298⟩,⟨⟨(R u28 Z565 28),(R Z4062 u60 60),(R u28 Z565 28),(R u28 Z565 28)⟩,Z1543,Z2470,Z3505⟩,⟨⟨Z778,Z4142,Z778,Z778⟩,(R Z1814 u97 97),Z2754,Z3733⟩,⟨Z1028,Z2034,Z2909,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3927,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1125,(R Z2141 u58 58),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u71 Z370 71),Z4015,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1349 28),Z2361,Z3333⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4093,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1579,(R (R Z2563 u49 49) u58 58),Z3586⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4162 u60 60),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u37 Z1879 37),Z2790,Z3786⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3944,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1171 71),Z2196,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,(R (R Z1496 u89 89) u125 125),Z2383,Z3390⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,(R u28 Z1617 28),(R Z2645 u123 123),Z3652⟩,⟨(R u84 Z905 84),Z1931,Z2824,Z3833⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3962,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u84 Z1215 84),Z2276,Z3246⟩,⟨⟨Z526,Z4049,Z526,Z526⟩,Z1514,Z2432,Z3454⟩,⟨⟨Z759,Z4130,Z759,Z759⟩,Z1734,Z2690,Z3707⟩,⟨(R u84 Z1006 84),(R u101 (R u71 Z1999 71) 101),(R Z2881 u64 64),Z3880⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3979,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1299 28),Z2339,Z3307⟩,⟨⟨(R Z593 u92 92),(R Z4067 u96 96),(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1547 u96 96),(R Z2482 u108 108),Z3530⟩,⟨⟨Z791,Z4146,Z791,Z791⟩,Z1820,Z2760,Z3754⟩,⟨(R Z1046 u5 5),Z2055,(R u57 Z2921 57),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,Z2060,(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R u7 Z340 7),Z4003,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1335 u89 89) u92 92),Z2344,Z3318⟩,⟨⟨Z599,(R Z4072 u96 96),Z599,Z599⟩,Z1556,(R Z2487 u108 108),Z3550⟩,⟨⟨(R Z808 u96 96),Z4151,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1841,Z2767,Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3932,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1139 7),(R (R Z2165 u105 105) u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z405 1),Z4020,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2368,Z3351⟩,⟨⟨Z659,Z4103,Z659,Z659⟩,Z1595,Z2579,Z3613⟩,⟨⟨Z881,Z4167,Z881,Z881⟩,(R u101 Z1892 101),Z2797,Z3806⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3950,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1182,(R (R Z2222 u105 105) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z485,Z4038,Z485,Z485⟩,Z1502,Z2392,Z3425⟩,⟨⟨(R u7 Z725 7),Z4119,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2659,Z3661⟩,⟨(R Z938 u20 20),(R u101 Z1937 101),Z2839,Z3854⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3968,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1239 57),(R u37 Z2294 37),(R Z3262 u123 123)⟩,⟨⟨(R Z545 u73 73),Z4055,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1520,(R Z2458 u64 64),Z3470⟩,⟨⟨Z770,Z4135,Z770,Z770⟩,(R (R Z1763 u66 66) u97 97),(R u37 Z2710 37),Z3715⟩,⟨(R (R u84 Z1018 84) u92 92),Z2025,Z2895,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1088,(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨Z360,Z4008,Z360,Z360⟩,(R (R Z1339 u89 89) u122 122),Z2348,Z3322⟩,⟨⟨Z609,(R (R Z4076 u60 60) u96 96),Z609,Z609⟩,Z1562,(R u121 (R u113 Z2525 113) 121),Z3568⟩,⟨⟨(R u1 Z817 1),(R Z4155 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1847,Z2771,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),Z2172,(R u57 Z3123 57)⟩,⟨⟨Z450,Z4025,Z450,Z450⟩,(R u28 Z1400 28),Z2372,Z3375⟩,⟨⟨Z678,Z4107,Z678,Z678⟩,(R Z1601 u96 96),Z2611,Z3617⟩,⟨(R Z885 u20 20),Z1905,Z2806,Z3824⟩⟩,⟨⟨⟨Z264,Z3954,Z264,Z264⟩,Z1196,Z2228,Z3225⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4042,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1507,Z2408,Z3439⟩,⟨⟨(R u71 Z740 71),Z4123,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1724,Z2681,Z3668⟩,⟨(R u84 Z948 84),(R u101 Z1941 101),Z2856,Z3873⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3972,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3293⟩,⟨⟨(R u28 Z558 28),Z4059,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1534,Z2463,Z3500⟩,⟨⟨Z774,Z4139,Z774,Z774⟩,Z1788,(R u101 Z2742 101),Z3721⟩,⟨(R (R u84 Z1022 84) u92 92),Z2030,Z2906,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1104,Z2126,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1346 28),Z2356,Z3327⟩,⟨⟨(R Z625 u5 5),Z4082,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1569,Z2541,Z3577⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4159 u60 60),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R Z1869 u108 108),Z2781,Z3782⟩⟩,⟨⟨⟨Z154,Z3941,Z154,Z154⟩,(R u71 Z1163 71),Z2193,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z456,Z4029,Z456,Z456⟩,Z1469,Z2377,Z3385⟩,⟨⟨Z697,(R Z4111 u60 60),Z697,Z697⟩,(R u28 Z1611 28),(R Z2620 u49 49),Z3635⟩,⟨(R u84 Z894 84),(R u37 Z1909 37),Z2813,Z3829⟩⟩,⟨⟨⟨Z287,Z3958,Z287,Z287⟩,(R Z1203 u20 20),Z2236,(R Z3234 u64 64)⟩,⟨⟨Z515,Z4046,Z515,Z515⟩,Z1511,Z2418,Z3449⟩,⟨⟨(R u71 Z749 71),(R Z4127 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1729,Z2687,Z3689⟩,⟨Z969,(R u37 (R u7 Z1974 7) 37),Z2865,Z3877⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3976,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1290 28),Z2333,Z3301⟩,⟨⟨Z568,Z4063,Z568,Z568⟩,Z1544,Z2476,Z3506⟩,⟨⟨Z780,Z4143,Z780,Z780⟩,(R Z1817 u97 97),Z2755,Z3746⟩,⟨Z1032,Z2049,Z2910,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3928,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1127,(R Z2142 u58 58),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,Z1367,Z2362,Z3335⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4095,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1590,(R Z2564 u49 49),Z3589⟩,⟨⟨Z864,Z4163,Z864,Z864⟩,(R u37 Z1880 37),Z2793,Z3787⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3945 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1172 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3198⟩,⟨⟨Z461,Z4033,Z461,Z461⟩,(R (R Z1498 u89 89) u125 125),Z2385,Z3393⟩,⟨⟨(R u7 Z719 7),Z4115,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u28 Z1618 28),Z2647,Z3653⟩,⟨(R Z915 u66 66),(R u101 Z1932 101),Z2829,Z3835⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3963,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1220 84),(R u37 Z2278 37),Z3247⟩,⟨⟨Z529,(R Z4050 u96 96),Z529,Z529⟩,Z1515,Z2435,Z3455⟩,⟨⟨Z761,Z4131,Z761,Z761⟩,Z1749,(R u84 Z2691 84),Z3708⟩,⟨(R u84 Z1008 84),(R u101 (R u71 Z2000 71) 101),(R Z2883 u64 64),Z3881⟩⟩,⟨⟨⟨Z334,Z3999,Z334,Z334⟩,(R u28 Z1300 28),Z2340,(R Z3313 u96 96)⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4068 u96 96),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R Z1550 u96 96),(R Z2483 u108 108),Z3531⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,Z1825,Z2762,Z3756⟩,⟨Z1051,Z2056,(R u57 Z2922 57),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3916,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1077,Z2061,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z341 7),Z4005,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2345,Z3319⟩,⟨⟨Z600,(R Z4073 u96 96),Z600,Z600⟩,Z1557,(R u121 (R u113 Z2516 113) 121),Z3563⟩,⟨⟨(R Z809 u96 96),Z4152,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1842,Z2768,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1143 7),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z3116 57)⟩,⟨⟨Z440,Z4022,Z440,Z440⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2369,Z3353⟩,⟨⟨Z673,Z4104,Z673,Z673⟩,Z1597,Z2583,Z3614⟩,⟨Z882,(R u101 Z1895 101),Z2799,Z3816⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3951,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1184,Z2224,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4039,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1503,Z2394,Z3427⟩,⟨⟨Z728,Z4120,Z728,Z728⟩,(R u37 (R u1 Z1677 1) 37),Z2675,Z3663⟩,⟨(R u84 Z944 84),(R u101 Z1938 101),Z2843,Z3861⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3969,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1242 57),Z2299,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,Z1531,(R Z2459 u64 64),Z3488⟩,⟨⟨Z771,Z4136,Z771,Z771⟩,Z1765,(R u37 Z2716 37),Z3716⟩,⟨(R u84 Z1019 84),Z2026,Z2896,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1098,(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z361 71),Z4009,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1341,Z2349,Z3323⟩,⟨⟨Z618,(R Z4077 u96 96),Z618,Z618⟩,Z1563,(R u121 (R u113 Z2529 113) 121),Z3569⟩,⟨⟨(R u1 Z823 1),Z4156,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1860,Z2772,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3937,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),Z2175,(R u57 Z3124 57)⟩,⟨⟨Z452,Z4026,Z452,Z452⟩,(R u28 Z1406 28),Z2373,Z3380⟩,⟨⟨Z683,Z4108,Z683,Z683⟩,(R Z1602 u96 96),(R Z2615 u49 49),Z3618⟩,⟨(R Z887 u20 20),(R u37 Z1906 37),Z2807,Z3826⟩⟩,⟨⟨⟨Z267,Z3955,Z267,Z267⟩,Z1197,Z2230,Z3231⟩,⟨⟨Z493,Z4043,Z493,Z493⟩,Z1508,Z2409,Z3443⟩,⟨⟨(R u71 Z742 71),Z4124,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1726,(R u84 Z2682 84),Z3670⟩,⟨(R u84 Z950 84),(R u37 (R u7 Z1962 7) 37),Z2858,Z3874⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3973,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1253 57),Z2329,Z3295⟩,⟨⟨(R u28 Z560 28),Z4060,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1535,Z2464,Z3501⟩,⟨⟨Z775,Z4140,Z775,Z775⟩,Z1799,(R u113 (R u101 Z2745 101) 113),Z3722⟩,⟨Z1023,Z2031,Z2907,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3925,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1123,(R Z2138 u58 58),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z368 71),Z4013,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1347 28),Z2358,Z3328⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,Z1571,Z2560,Z3582⟩,⟨⟨(R u65 Z849 65),Z4160,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1870 u108 108),Z2784,Z3783⟩⟩,⟨⟨⟨Z156,Z3942,Z156,Z156⟩,(R u71 Z1165 71),Z2194,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z458,Z4030,Z458,Z458⟩,Z1470,Z2379,Z3386⟩,⟨⟨Z700,Z4112,Z700,Z700⟩,(R u28 Z1612 28),Z2630,Z3645⟩,⟨Z895,(R u37 Z1910 37),Z2815,Z3830⟩⟩,⟨⟨⟨Z293,Z3959,Z293,Z293⟩,(R Z1205 u20 20),Z2238,(R Z3235 u64 64)⟩,⟨⟨Z519,(R Z4047 u60 60),Z519,Z519⟩,Z1512,Z2420,Z3451⟩,⟨⟨(R u71 Z751 71),Z4128,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1730,(R u84 Z2688 84),Z3690⟩,⟨(R u84 Z997 84),(R u101 (R u71 Z1988 71) 101),Z2869,Z3878⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3977 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1291 28),Z2335,Z3302⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,Z1545,Z2477,Z3524⟩,⟨⟨Z785,(R Z4144 u60 60),Z785,Z785⟩,Z1818,Z2757,Z3750⟩,⟨Z1034,Z2051,Z2911,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3929,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R Z2143 u58 58),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z389 1),Z4017,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1384,Z2365,Z3337⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R Z4097 u60 60),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1591,(R (R Z2565 u49 49) u58 58),Z3593⟩,⟨⟨Z869,Z4164,Z869,Z869⟩,(R u37 (R Z1888 u5 5) 37),Z2794,Z3789⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3946,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1174 71),(R (R Z2218 u105 105) u108 108),Z3200⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R (R Z1499 u89 89) u125 125),Z2386,Z3397⟩,⟨⟨(R u7 Z720 7),Z4116,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u28 Z1623 28),Z2648,Z3654⟩,⟨Z917,(R u101 Z1933 101),Z2830,Z3837⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3964,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1221 84),(R u37 Z2281 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,Z1516,Z2440,Z3456⟩,⟨⟨Z764,Z4132,Z764,Z764⟩,Z1750,(R u84 Z2692 84),Z3710⟩,⟨(R u84 Z1012 84),Z2011,(R Z2884 u64 64),Z3882⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4000,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u28 Z1302 28),Z2341,(R Z3314 u96 96)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4069 u96 96),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R Z1552 u96 96),(R Z2484 u108 108),Z3534⟩,⟨⟨Z797,Z4148,Z797,Z797⟩,Z1831,Z2764,Z3758⟩,⟨Z1054,Z2057,(R u57 Z2924 57),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3918,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1082,(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z343 7),Z4006,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2346,Z3320⟩,⟨⟨Z602,(R Z4074 u96 96),Z602,Z602⟩,Z1559,(R u121 (R u113 Z2519 113) 121),Z3564⟩,⟨⟨Z811,Z4153,Z811,Z811⟩,Z1843,Z2769,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z444,Z4023,Z444,Z444⟩,(R u28 Z1395 28),Z2370,Z3359⟩,⟨⟨Z675,Z4105,Z675,Z675⟩,Z1598,(R Z2593 u122 122),Z3615⟩,⟨Z883,(R u101 Z1896 101),Z2800,Z3820⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,Z1186,Z2225,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4040,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1504,Z2401,Z3433⟩,⟨⟨(R u71 Z736 71),Z4121,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1712,Z2678,Z3665⟩,⟨(R u84 Z945 84),(R u101 Z1939 101),Z2847,Z3866⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3970,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1244 57),(R u101 Z2304 101),Z3291⟩,⟨⟨(R u28 Z549 28),Z4057,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1532,(R Z2460 u64 64),Z3495⟩,⟨⟨Z772,(R Z4137 u60 60),Z772,Z772⟩,Z1773,(R Z2722 u49 49),Z3718⟩,⟨(R (R u84 Z1020 84) u92 92),Z2028,Z2901,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3922,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1099,(R u57 Z2080 57),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z365 71),Z4010,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1342 28),Z2351,Z3324⟩,⟨⟨(R Z620 u5 5),(R Z4078 u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1566,(R u121 (R u113 Z2532 113) 121),Z3570⟩,⟨⟨(R u65 Z840 65),Z4157,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1866 u108 108),Z2773,Z3778⟩⟩,⟨⟨⟨Z141,Z3938,Z141,Z141⟩,Z1151,Z2179,Z3158⟩,⟨⟨Z453,Z4027,Z453,Z453⟩,(R (R u28 (R Z1418 u20 20) 28) u60 60),Z2374,Z3382⟩,⟨⟨Z694,Z4109,Z694,Z694⟩,(R Z1603 u96 96),(R Z2616 u49 49),Z3619⟩,⟨(R u84 Z891 84),(R u37 Z1907 37),Z2808,Z3827⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3956,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1198,Z2232,(R Z3232 u64 64)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,Z1509,Z2411,Z3445⟩,⟨⟨(R u71 Z746 71),Z4125,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1727,(R u84 Z2683 84),Z3675⟩,⟨(R u84 Z952 84),(R u37 (R u7 Z1971 7) 37),Z2859,Z3875⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3974,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1254 57),Z2330,Z3296⟩,⟨⟨(R u28 Z563 28),Z4061,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1536,Z2465,Z3503⟩,⟨⟨Z777,Z4141,Z777,Z777⟩,(R Z1813 u97 97),Z2753,Z3724⟩,⟨Z1025,Z2033,Z2908,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1124,(R Z2140 u58 58),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z369 71),(R Z4014 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1348 28),Z2359,Z3331⟩,⟨⟨Z635,Z4091,Z635,Z635⟩,Z1572,(R (R Z2562 u49 49) u58 58),Z3585⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4161,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u37 Z1873 37),Z2788,Z3784⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,(R u71 Z1167 71),Z2195,(R Z3183 u58 58)⟩,⟨⟨Z459,(R Z4031 u60 60),Z459,Z459⟩,(R (R Z1495 u89 89) u125 125),Z2382,Z3388⟩,⟨⟨Z704,Z4113,Z704,Z704⟩,Z1614,Z2639,Z3651⟩,⟨(R u84 Z901 84),(R u37 Z1912 37),Z2817,Z3831⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3961,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u84 Z1209 84),Z2241,(R Z3236 u64 64)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1513,Z2424,Z3452⟩,⟨⟨Z758,Z4129,Z758,Z758⟩,Z1732,(R u84 Z2689 84),Z3696⟩,⟨(R u84 Z1003 84),(R u101 (R u71 Z1997 71) 101),(R Z2880 u64 64),Z3879⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3978,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1296,Z2336,Z3304⟩,⟨⟨Z574,(R Z4065 u96 96),Z574,Z574⟩,Z1546,Z2481,Z3525⟩,⟨⟨Z788,Z4145,Z788,Z788⟩,Z1819,Z2758,Z3752⟩,⟨Z1041,Z2054,(R u57 Z2919 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3930,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),Z2161,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z392 1),Z4018,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1388 u89 89) u92 92),Z2366,Z3339⟩,⟨⟨Z652,Z4099,Z652,Z652⟩,Z1592,(R (R Z2566 u49 49) u58 58),Z3596⟩,⟨⟨Z871,(R Z4165 u60 60),Z871,Z871⟩,(R u101 Z1889 101),Z2795,Z3791⟩⟩,⟨⟨⟨Z185,Z3948,Z185,Z185⟩,(R u71 Z1175 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3204⟩,⟨⟨Z479,(R Z4035 u96 96),Z479,Z479⟩,Z1500,Z2388,Z3417⟩,⟨⟨(R u7 Z722 7),Z4117,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1630 u64 64),Z2650,Z3656⟩,⟨Z932,(R u101 Z1934 101),Z2834,Z3840⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3965 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1227 84),(R u37 Z2285 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z540 u73 73),Z4053,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1518,Z2442,Z3458⟩,⟨⟨Z765,Z4133,Z765,Z765⟩,Z1752,(R u84 Z2693 84),Z3712⟩,⟨(R u84 Z1015 84),Z2022,(R Z2885 u64 64),Z3883⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4001,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1313 u58 58),Z2342,(R Z3315 u96 96)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4070 u96 96),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1553,Z2485,Z3543⟩,⟨⟨Z799,Z4149,Z799,Z799⟩,Z1836,Z2765,Z3759⟩,⟨Z1067,Z2058,(R u57 Z2925 57),(R Z3909 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
