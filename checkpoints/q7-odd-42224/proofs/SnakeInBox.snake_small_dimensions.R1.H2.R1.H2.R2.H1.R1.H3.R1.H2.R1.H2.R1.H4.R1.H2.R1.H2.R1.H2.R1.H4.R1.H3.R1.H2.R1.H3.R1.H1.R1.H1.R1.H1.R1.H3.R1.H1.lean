import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228243499) (lf 9076770979996205891734) (lf 16577781975)) (node (lf 46731190542357) (lf 94905178124558541550665754) (lf 139103053717661) (lf 141304358904001)) (node (lf 4228128799) (lf 1581121) (lf 129757741613220) (lf 3309881)) (node (lf 55528357437477) (lf 1679437) (lf 139104127393965) (lf 3342703))) (node (node (lf 11342585993) (lf 62126769446959) (lf 1008925627771322520) (lf 16980598971)) (node (lf 14429708439) (lf 68723570860061) (lf 123710025195679) (lf 3350935)) (node (lf 12819095703) (lf 1153027620231151776) (lf 7584145481) (lf 3227973)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 140203907735783) (lf 3506557))) (node (node (lf 11611119757) (lf 97318390276241) (lf 1810525) (lf 1153060609606910172)) (node (lf 720660063086346376) (lf 106115557073053) (lf 1585320401323032608) (lf 3211543)) (node (lf 53328528744465) (lf 15369609413) (lf 15906726059) (lf 3473749)) (node (lf 96768365985928) (lf 132506252353681) (lf 141303419363537) (lf 1409068))) (node (node (lf 82209907429036952849055752) (lf 12684927125) (lf 68725718491165) (lf 141304358887615)) (node (lf 1286173) (lf 106115691405487) (lf 7181492323) (lf 3522847)) (node (lf 106113677861009) (lf 4899512329) (lf 68726792233005) (lf 3408225)) (node (lf 33538393350181) (lf 121510599237843) (lf 811091) (lf 2064508)))) (node (node (node (lf 1613961) (lf 11879702695) (lf 119311441764505) (lf 8523849851)) (node (lf 14295441557) (lf 105016045559963) (lf 1826911) (lf 141304224555201)) (node (lf 6375596059) (lf 35738356228129) (lf 108203214782563297027211302) (lf 3277117)) (node (lf 15369314469) (lf 6241755205) (lf 1957999) (lf 3359091))) (node (node (lf 13490266249) (lf 62126769446957) (lf 6107586587) (lf 16846250171)) (node (lf 31337759301653) (lf 68723570745373) (lf 140202699612375) (lf 3227913)) (node (lf 1318945) (lf 46734412161093) (lf 7584129065) (lf 3195211)) (node (lf 26940786647049) (lf 53331750363153) (lf 140203773452463) (lf 3408255))) (node (node (lf 1302673) (lf 132503030833297) (lf 68725718605909) (lf 1153060608667254972)) (node (lf 972865490711117960) (lf 16980091037) (lf 123710025179345) (lf 3375385)) (node (lf 87046201075363972919787536) (lf 179226167279687) (lf 9224444023324234498218) (lf 3408215)) (node (lf 58827831877675) (lf 6107603027) (lf 1153054011731837136) (lf 138550948364346))) (node (node (lf 11879456905) (lf 1343636) (lf 123709890977949) (lf 140204578693311)) (node (lf 51129237020685) (lf 12953575583) (lf 15772475619) (lf 3227943)) (node (lf 7084274890716363292816) (lf 119311039013001) (lf 139104127639781) (lf 3539297)) (node (lf 90673421238059478307651596) (lf 990910679573217476) (lf 2023651) (lf 90673421238059478307651596)))) (node (node (node (lf 1351829) (lf 16040452267) (lf 123709622493385) (lf 8523833451)) (node (lf 1745045) (lf 1126003273486385306) (lf 53332690001951) (lf 1157563658807279808)) (node (lf 86441664369572614550798358) (lf 11806208975238779568160) (lf 1108016365720846502) (lf 3408193)) (node (lf 1876133) (lf 7315496973) (lf 69826572574767) (lf 3449251))) (node (node (lf 24740957921293) (lf 91882494582086001678942224) (lf 16846135515) (lf 1711436586065690684)) (node (lf 31337759285257) (lf 12685107373) (lf 1008928926708973726) (lf 3244301)) (node (lf 53330676293663) (lf 1459221259950293061) (lf 7449976939) (lf 3178833)) (node (lf 89462576903014139050622984) (lf 123709085556937) (lf 1974385) (lf 1245208))) (node (node (lf 1187857) (lf 132504104607889) (lf 68725987057749) (lf 69826438225983)) (node (lf 50031738724379) (lf 35738356244511) (lf 9445746397716005191840) (lf 3522841)) (node (lf 123705863954585) (lf 15436677319) (lf 59930565189677) (lf 3359067)) (node (lf 58827831861283) (lf 14698586323) (lf 1153054011731607728) (lf 1638472))) (node (node (lf 14027202705) (lf 16510337190) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 85837127663781805736230924) (lf 12819325103) (lf 6778560549) (lf 3244331)) (node (lf 8265006124671490523280) (lf 972891882211819656) (lf 132507057823949) (lf 3539303)) (node (lf 8707709976289488486564) (lf 990910679573102740) (lf 137455464104146) (lf 8707709976289488486564)))) (node (node (node (lf 22541666230281) (lf 1450033) (lf 1008925627905638600) (lf 8255135803)) (node (lf 47830836387863) (lf 35738222026781) (lf 12913153249393756520478) (lf 3252619)) (node (lf 14966595743) (lf 106115691421873) (lf 9076870067985174806694) (lf 3522881)) (node (lf 1324083581899038754) (lf 15906480325) (lf 13503521126143666995246) (lf 3391869))) (node (node (lf 10537279629) (lf 106114751783081) (lf 14967070875) (lf 141304224768237)) (node (lf 10330428900450345598984) (lf 139100906021021) (lf 1585320401457348688) (lf 3260687)) (node (lf 35736342732817) (lf 125908377215173) (lf 109412288176133265261609002) (lf 3342673)) (node (lf 96768366002340) (lf 132505178579089) (lf 13577312605488510795824) (lf 1277980))) (node (node (lf 3288473609) (lf 8855301943827497320592) (lf 68725987057693) (lf 14093884496544365527102)) (node (lf 120409073885339) (lf 69823216705583) (lf 1859683) (lf 3326235)) (node (lf 123705863938201) (lf 5436416071) (lf 68727060930637) (lf 3277151)) (node (lf 128654538801323) (lf 1531274456545771588) (lf 974899) (lf 1835104))) (node (node (lf 1220629) (lf 35737953443865) (lf 123709890863261) (lf 141304359002353)) (node (lf 8117414157133615939724) (lf 140200551866527) (lf 129757741859012) (lf 3522861)) (node (lf 87650737709102135901454371) (lf 1794253) (lf 132507057627309) (lf 3506539)) (node (lf 1433647) (lf 12618104422856248672278) (lf 7986798679) (lf 1433647))))) (node (node (node (node (lf 17314365458) (lf 7449468971) (lf 9076798001593970114710) (lf 2023655)) (node (lf 10537345173) (lf 94905178124558541550600218) (lf 139103053652125) (lf 141304358772929)) (node (lf 6375612447) (lf 35738356260921) (lf 1892455) (lf 3359035)) (node (lf 11611218085) (lf 5436448837) (lf 8855504637150434525356) (lf 3408241))) (node (node (lf 13490069641) (lf 35737416605737) (lf 1794139) (lf 17114816747)) (node (lf 117658348617879) (lf 35738221912093) (lf 140202833862871) (lf 3547567)) (node (lf 14966579351) (lf 1153027620231053472) (lf 7584145449) (lf 3211591)) (node (lf 126455515512999) (lf 1712209) (lf 132507192058031) (lf 3539325))) (node (node (lf 112711552966797) (lf 132503030833321) (lf 53332555817045) (lf 1153060609606910140)) (node (lf 972865490711134356) (lf 139101174472861) (lf 123710025212121) (lf 3227927)) (node (lf 53330676293657) (lf 15369674949) (lf 16040943843) (lf 3490133)) (node (lf 1400875) (lf 1080987069898653840) (lf 141303419363505) (lf 138550008840236))) (node (node (lf 10805715085) (lf 12617810068) (lf 105180088500219139439820828) (lf 141304358756543)) (node (lf 18143888236557) (lf 106115691405471) (lf 6913024035) (lf 3178785)) (node (lf 123705863905425) (lf 114912455614661) (lf 132507057873125) (lf 3440993)) (node (lf 59926672416781) (lf 119311307530437) (lf 679987) (lf 2080894)))) (node (node (node (lf 1220749) (lf 12819243183) (lf 123709622509769) (lf 8389615723)) (node (lf 1286293) (lf 855787295844155546) (lf 53332690034775) (lf 141303419248833)) (node (lf 4228112407) (lf 35738222010401) (lf 131407143526567) (lf 3277119)) (node (lf 15369314469) (lf 7315497029) (lf 69826572574827) (lf 3391859))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 104576584825608357357961242) (lf 16846119099)) (node (lf 18143619768329) (lf 11658900734477227884572) (lf 122610245099679) (lf 3326217)) (node (lf 18144022470681) (lf 55531042054213) (lf 6778593321) (lf 3244363)) (node (lf 3825541157) (lf 62128917192721) (lf 1080995317913796782) (lf 3441023))) (node (node (lf 1433745) (lf 106114751733905) (lf 51133398294557) (lf 2089087)) (node (lf 1269787) (lf 9298023808194401632412) (lf 123709890896033) (lf 3408153)) (node (lf 106113677910173) (lf 179227241021511) (lf 1941613) (lf 3424599)) (node (lf 32438747488291) (lf 5704933395) (lf 1153054011731837104) (lf 131954281152576))) (node (node (lf 14026940553) (lf 12617810068) (lf 139103053766869) (lf 140203773386943)) (node (lf 85835946946058649289785356) (lf 17114341567) (lf 128658297356515) (lf 3408169)) (node (lf 8264866511433774596240) (lf 972891882211819716) (lf 130307900350637) (lf 3391845)) (node (lf 90673421238059478307602444) (lf 990910679573217428) (lf 2056419) (lf 90673421238059478307602444)))) (node (node (node (lf 1613973) (lf 12819226791) (lf 123709622493337) (lf 8523833435)) (node (lf 1237015) (lf 1126004372998013082) (lf 69825498701855) (lf 3187075)) (node (lf 10805829787) (lf 11806208975238779502624) (lf 1071983720075411622) (lf 3440961)) (node (lf 1368103) (lf 14832771277) (lf 69826438324327) (lf 3187075))) (node (node (lf 42334217805837) (lf 97318524526761) (lf 14832853147) (lf 1711436586065559612)) (node (lf 10330320810210796666888) (lf 12685107357) (lf 1144037465621479582) (lf 3162383)) (node (lf 18143888220177) (lf 117111747322053) (lf 7315742763) (lf 3211601)) (node (lf 97318121824421) (lf 132505178579145) (lf 7584210993) (lf 102265050841116))) (node (node (lf 1140957193) (lf 7084346957107568115856) (lf 53332555767837) (lf 14093884496544902529118)) (node (lf 10404368998033204142098) (lf 69823350956091) (lf 9445746397716005126304) (lf 3195163)) (node (lf 123708011454623) (lf 15436792007) (lf 68726792478765) (lf 3277149)) (node (lf 10994736874783114616866) (lf 14698602707) (lf 1153054011597390000) (lf 1736788))) (node (node (lf 7674638256168252833928) (lf 16510337174) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 121508719730843) (lf 12819325087) (lf 13134568224772871192612) (lf 3375405)) (node (lf 2885984291) (lf 972891882211803272) (lf 132507057823917) (lf 3359083)) (node (lf 8707655931444491223180) (lf 1761367) (lf 2023543) (lf 8707655931444491223180)))) (node (node (node (lf 40133852274697) (lf 26941189365801) (lf 1008925627905638552) (lf 17114833147)) (node (lf 1252047977422446610) (lf 68723839311931) (lf 12913288357382577635358) (lf 3285391)) (node (lf 10671579287) (lf 106115557105825) (lf 7584145509) (lf 3547567)) (node (lf 1324114368627269666) (lf 15906611405) (lf 13503584177088541540398) (lf 3416479))) (node (node (lf 13758505101) (lf 132503030849705) (lf 14698569883) (lf 139105067180221)) (node (lf 10330428900450345582600) (lf 12953559213) (lf 12986944728738600452128) (lf 3293455)) (node (lf 53328528777233) (lf 14295834821) (lf 16040960235) (lf 3375445)) (node (lf 792726454291169416) (lf 132506252353737) (lf 141303419363565) (lf 1376296))) (node (node (lf 5435957257) (lf 8855301943827363070096) (lf 68725718556749) (lf 14093884494345342271550)) (node (lf 102265185861787) (lf 69823216705567) (lf 6913040483) (lf 3391773)) (node (lf 106113677893777) (lf 44535120453641) (lf 68727060930605) (lf 3318163)) (node (lf 128655344124075) (lf 1531274456545771540) (lf 1007715) (lf 1867876))) (node (node (lf 15944596496403) (lf 171528109367320) (lf 139103322218653) (lf 141304359002337)) (node (lf 8117414155484147122316) (lf 17114325167) (lf 129757741858980) (lf 3457327)) (node (lf 1351717) (lf 1925325) (lf 139104127590605) (lf 3211631)) (node (lf 3288719403) (lf 12618104419007622332438) (lf 17114783975) (lf 3288719403))))) (node (node (node (node (lf 1220745) (lf 7449600047) (lf 123709622509781) (lf 2023639)) (node (lf 10537345173) (lf 94905178115550791936065562) (lf 8265136760400524181660) (lf 141304224686305)) (node (lf 2080595991) (lf 35738356260897) (lf 7449927751) (lf 3440955)) (node (lf 11611218085) (lf 6241787981) (lf 9298240007368015970476) (lf 3457393))) (node (node (lf 11342651529) (lf 26941055115281) (lf 6376104027) (lf 17114816731)) (node (lf 1253401) (lf 68723839311917) (lf 123710025162911) (lf 3178761)) (node (lf 14966841503) (lf 1153027620096835744) (lf 6912811049) (lf 3227975)) (node (lf 1384489) (lf 62128917192781) (lf 140203907735727) (lf 3359103))) (node (node (lf 385041) (lf 106114751766673) (lf 68725987057755) (lf 1153060609606779068)) (node (lf 972861642219094152) (lf 12684992669) (lf 123710025212113) (lf 3277079)) (node (lf 53330676293649) (lf 1630279) (lf 16846282987) (lf 3539285)) (node (lf 32438747504683) (lf 1728595) (lf 141303419347121) (lf 105565599039546))) (node (node (lf 11879456909) (lf 1540260) (lf 123709890978005) (lf 140204578824415)) (node (lf 51129237069845) (lf 140200686117051) (lf 15504023779) (lf 3277089)) (node (lf 123708011454617) (lf 119310502125765) (lf 139104396091627) (lf 3490145)) (node (lf 90671650296583557193433100) (lf 121510330785989) (lf 13651140118577370775602) (lf 90671650296583557193433100)))) (node (node (node (lf 1351821) (lf 16040468655) (lf 123709622509721) (lf 8389615707)) (node (lf 14295474325) (lf 1126004373065261226) (lf 69825498701915) (lf 1157564759124213952)) (node (lf 6375596055) (lf 96716463925156082222497824) (lf 131407143297191) (lf 3350935)) (node (lf 1417381) (lf 5167947789) (lf 69826572574823) (lf 3424627))) (node (node (lf 110512261177481) (lf 62126769446953) (lf 14967087323) (lf 2072701)) (node (lf 31338296188951) (lf 12953559227) (lf 140202699612319) (lf 3178765)) (node (lf 35736342749213) (lf 55531042086981) (lf 7583899689) (lf 3260747)) (node (lf 2751766537) (lf 12396644407632368042000) (lf 1144046262788374702) (lf 3506559))) (node (node (lf 1433759) (lf 132504104607913) (lf 68725718605853) (lf 69827243663423)) (node (lf 32437673631771) (lf 1564735) (lf 9445746397716005191888) (lf 3424537)) (node (lf 123705863954589) (lf 127008023060679) (lf 68727060930667) (lf 3490135)) (node (lf 58827026554915) (lf 6107619411) (lf 1085498367919390896) (lf 1572928))) (node (node (lf 11879587985) (lf 12819161239) (lf 121510733455517) (lf 9445881521099734106334)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 1876069) (lf 3424553)) (node (lf 8265006124671624773784) (lf 936859236700815496) (lf 139104127639725) (lf 3424613)) (node (lf 103915728511147) (lf 972894631594852500) (lf 2056403) (lf 103915728511147)))) (node (node (node (lf 1613989) (lf 16040452263) (lf 119311307448473) (lf 8523833403)) (node (lf 17044108140563) (lf 1548349) (lf 69825364451415) (lf 3195139)) (node (lf 10805829783) (lf 11806208975238511067168) (lf 1108012517094375590) (lf 3473729)) (node (lf 56627600613411) (lf 15906513101) (lf 69826438324271) (lf 3219847))) (node (node (lf 1207006483456327693) (lf 106114751783085) (lf 14967070931) (lf 14020088513050138345532)) (node (lf 10330428900450345598996) (lf 16980091067) (lf 1144036915530088606) (lf 3211535)) (node (lf 35736342732825) (lf 125907840344261) (lf 7449960547) (lf 3244369)) (node (lf 92919941079177) (lf 132506252353741) (lf 62129856716849) (lf 105563585773596))) (node (node (lf 2214731789) (lf 8855301943827497320616) (lf 68725987057741) (lf 14093884496544902529086)) (node (lf 10404369013426501148690) (lf 69823350956079) (lf 9445746397715736690848) (lf 3244315)) (node (lf 88521223381137) (lf 1646665) (lf 68727060930661) (lf 3211615)) (node (lf 102816082665643) (lf 119861130461395) (lf 1007735) (lf 1753174))) (node (node (lf 1543675923) (lf 16510140566) (lf 123709890928797) (lf 9445881518900173848766)) (node (lf 121508719730837) (lf 17114325179) (lf 130307497681093) (lf 3391789)) (node (lf 2886000675) (lf 876635) (lf 139104396091597) (lf 3391851)) (node (lf 8707709976289488486540) (lf 12618104422856248672326) (lf 8523800679) (lf 8707709976289488486540)))) (node (node (node (lf 40134926082057) (lf 35737416622125) (lf 977398781112287384) (lf 16980599019)) (node (lf 10671562903) (lf 33539064438813) (lf 123710025195735) (lf 3293443)) (node (lf 12819095707) (lf 869299194305052832) (lf 6913040457) (lf 3178821)) (node (lf 11745435815) (lf 14832738445) (lf 132507192090855) (lf 3441021))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 16846119067) (lf 141304224653501)) (node (lf 119307280507029) (lf 12953559197) (lf 1585320401457348640) (lf 3326223)) (node (lf 53330676293661) (lf 15369576645) (lf 15906726115) (lf 3391829)) (node (lf 92919873962120) (lf 123709085524113) (lf 132507192107217) (lf 102266124582956))) (node (node (lf 5436088337) (lf 3959840803) (lf 51132995575837) (lf 115457101795695841518534718)) (node (lf 119857371906203) (lf 11732696719070832476190) (lf 7181475939) (lf 3440925)) (node (lf 123705863938193) (lf 5436416069) (lf 68726792429645) (lf 3342687)) (node (lf 1417261) (lf 1531270608053633044) (lf 1007699) (lf 1884262))) (node (node (lf 46730922074131) (lf 1531963) (lf 139103053717709) (lf 141304359002305)) (node (lf 8117414157133615890572) (lf 17114325151) (lf 125909249589412) (lf 3178801)) (node (lf 24741763391523) (lf 1925339) (lf 139104127590573) (lf 3285391)) (node (lf 4228259887) (lf 9076798002144061571270) (lf 17114783959) (lf 4228259887))))) (node (node (node (node (lf 1351817) (lf 91277957943850287122169894) (lf 119311441764553) (lf 2056315)) (node (lf 1253525) (lf 94905178124557991190806554) (lf 9298154428528259072156) (lf 141304224686273)) (node (lf 4228112411) (lf 35738356228145) (lf 61029808365639) (lf 3522875)) (node (lf 1384613) (lf 7315529805) (lf 9298226494919463764140) (lf 3482023))) (node (node (lf 13490135177) (lf 35737416605713) (lf 6376087579) (lf 17114816699)) (node (lf 18143619768341) (lf 68723839311901) (lf 140202833862815) (lf 3211529)) (node (lf 8191210140627843104918) (lf 1613893) (lf 7584129097) (lf 3162443)) (node (lf 3288670247) (lf 62128917192777) (lf 140203773485287) (lf 3383707))) (node (node (lf 148437157003280) (lf 132504104607917) (lf 53332555816989) (lf 1139548160517701820)) (node (lf 972865490711134344) (lf 16980091053) (lf 123710025212065) (lf 3326231)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 16040943787) (lf 3359063)) (node (lf 32438613270563) (lf 5839167571) (lf 132507057660081) (lf 1523770))) (node (node (lf 10805715081) (lf 1540244) (lf 139103322218715) (lf 140204578824383)) (node (lf 18143888187405) (lf 12953575599) (lf 15772459235) (lf 3359011)) (node (lf 123708011454609) (lf 119311039013063) (lf 132507057873069) (lf 3514795)) (node (lf 90673421238059478307651620) (lf 121510330785941) (lf 2056439) (lf 90673421238059478307651620)))) (node (node (node (lf 1613965) (lf 11745452199) (lf 119311441666201) (lf 8389615675)) (node (lf 14295474325) (lf 1126004373065261210) (lf 69825498701911) (lf 1157564758318907584)) (node (lf 6375858207) (lf 11806208975238779568176) (lf 1108016365720846534) (lf 3375425)) (node (lf 15369347237) (lf 7315628109) (lf 62129856897071) (lf 3252619))) (node (node (lf 1155085) (lf 62126769446929) (lf 14832853203) (lf 1711436586065690716)) (node (lf 31338296188949) (lf 106115557187757) (lf 140202699579551) (lf 3195149)) (node (lf 35736342749209) (lf 1459212463857270853) (lf 1925227) (lf 3342667)) (node (lf 3288670217) (lf 12396716465226405969936) (lf 1144045712696983726) (lf 85772107743256))) (node (node (lf 11678236816) (lf 132503030800529) (lf 53332555767885) (lf 69826975096895)) (node (lf 32437539397651) (lf 35738356244527) (lf 8302034753247350751392) (lf 3490073)) (node (lf 106113677910169) (lf 14362935495) (lf 68726792478821) (lf 3539287)) (node (lf 58827831894059) (lf 14430150867) (lf 9445818464107209818288) (lf 138551351017536))) (node (node (lf 14027071633) (lf 12752044182) (lf 139103053766813) (lf 9445881521099734106302)) (node (lf 85837127663781805736280076) (lf 140200686117023) (lf 7315693637) (lf 3522857)) (node (lf 8265006124671624741008) (lf 972888033719779464) (lf 139104396091621) (lf 3359079)) (node (lf 103915728511117) (lf 990909030104334484) (lf 1859795) (lf 103915728511117)))) (node (node (node (lf 1122313) (lf 16040583343) (lf 123709622395033) (lf 8255266875)) (node (lf 47830433718291) (lf 35738222026797) (lf 69825364418591) (lf 3227907)) (node (lf 12819112095) (lf 11806208974138999439392) (lf 1108016365720617126) (lf 3506497)) (node (lf 56628003266595) (lf 14832738501) (lf 69826438291503) (lf 3375485))) (node (node (lf 1207006484530069517) (lf 132503030849709) (lf 16846151899) (lf 1711436585126035516)) (node (lf 10330428896601853558792) (lf 103916399599773) (lf 1843297) (lf 3244303)) (node (lf 53328528777241) (lf 13758963909) (lf 7449960491) (lf 3260753)) (node (lf 792726454291169416) (lf 123709085556881) (lf 7583965233) (lf 125354795368476))) (node (node (lf 5435957261) (lf 8855234388183685070992) (lf 53332555702301) (lf 14093884496544902398014)) (node (lf 102815008792731) (lf 69823350956063) (lf 9445746396616225063072) (lf 3277083)) (node (lf 106113677893785) (lf 44535120453701) (lf 62129722662957) (lf 3244383)) (node (lf 129205167038635) (lf 1744981) (lf 974931) (lf 138552827412566))) (node (node (lf 1812127763) (lf 135252682260630) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 8117414157133615939732) (lf 140200551866543) (lf 130307497435301) (lf 3457325)) (node (lf 3422904355) (lf 181426532859980) (lf 139104396091565) (lf 3457387)) (node (lf 8707709976289488437388) (lf 12617996332616565440534) (lf 8523800663) (lf 8707709976289488437388)))) (node (node (node (lf 1188989886728896521) (lf 35737416622121) (lf 1008925627905540248) (lf 16980599003)) (node (lf 14429659287) (lf 68723570860077) (lf 140202833862875) (lf 3326211)) (node (lf 14966579355) (lf 1153027620231151792) (lf 6913040425) (lf 3195205)) (node (lf 15503532199) (lf 15906480269) (lf 140203907735787) (lf 3473789))) (node (node (lf 112710479126669) (lf 106114751766697) (lf 9224371956933029675162) (lf 139104127525053)) (node (lf 119307817394327) (lf 16980123837) (lf 1585320401457250336) (lf 3490065)) (node (lf 35736342700049) (lf 125908377247941) (lf 16846266603) (lf 3424597)) (node (lf 96768366002312) (lf 132505178546321) (lf 132507192107185) (lf 105564659515436))) (node (node (lf 5436219409) (lf 3959840787) (lf 68725718556701) (lf 141304358985967)) (node (lf 119859250970779) (lf 12953575611) (lf 6778806307) (lf 3522845)) (node (lf 123708011454621) (lf 44535120437257) (lf 68726792429613) (lf 3375457)) (node (lf 26941055131661) (lf 1531274456545656852) (lf 1007667) (lf 1966192))) (node (node (lf 46731190509587) (lf 94905178124558541550665770) (lf 121510330736797) (lf 141304358904033)) (node (lf 1302559) (lf 9371810785588751483038) (lf 1062975421309026468) (lf 3309873)) (node (lf 55528357404707) (lf 15705260236) (lf 130307497500845) (lf 3309935)) (node (lf 7449485359) (lf 9076798002144061571222) (lf 2089207) (lf 7449485359))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd2371c6b30f261b8a4cbc6090c651ae63be86b8932b10c4219828e903b0efc40e49938b4217424c8c0e1090d263e2cf85670b9d0b8e2fe84a308160b8c338498d869a0ff24c5c3c707b526260ce8270930f17442e9839b130b14ec1bf4983872e0e4c1b5488985d20b9c0274881849622022a2c5ff0ce619c42a28271033e16aa3fdc2fb0ff519d604f80c68ce719d42f386728e871d0c4448636930318cc2ee83d892ff0f1c1fd497d800e03024bdc4e50a1d21b6014886c92f31684336497789ca139c2d749758a8e07624b9c24f12e300b40df496f8f3a18ba4b6c6090cad1c863c787208d531e3c354496b8bf616842874969800e09a24b3c3ef07e20f3c20f49658c1e258e22c86328e5f1cbc1bb4961856209aa4afc19304ed257605c818b062d256e0d18276910b09d41398213110925664a788c50c65255e3b184c092ab0af41314953856609924a8c4e109c61fca4a7c45107b525362ee83da92970b1413249498bc60f6a4a3c635128b23141ed4245848a08d402746fd8dfa011a4a1c1370981250615d82648d9f222436746d18aaa18c2366c7910d991a8e35186d08d6b1ad4023493f811224f60c382689277023c13349398592022c13349378c361f8a49ac0470e621e4c3594803833e200a499c19f04e124c6163818304c924be0c884fe8ddb1e44376492d83120992495c18f04d5246604089189253216426043a7874e1302493c2991051209e0c388268e571cac1bb4829826a0c4239ec8290e7924961e383d892470afc4204921828602d248ec4531239247e195887c923b0cac1ef491b813e09ca48cc137122f007405d4915808603f2489c33509f11d4e14b830e8e5b1d4c34dc3770d361cb2488c04303ed243e10781da921b046c06f490b8ece1b3a484c5eb09ce1fd43204907867a13f2401c27504e2024c16680b5061a062e40186cc8013062c0de800909f9208e0a88822920b027c13a487989ca180443c48ad915a18c2481c813061d0a2e146828b0c56046c06e490182e2190c1cb88b091ff050c42e863091eb11ac47a47478f4e1d1a47ec2ad04c923ee02382dd0d721df438548f9823223de036804e91eb0f441f7485f857e217a479c4e5111523c60c588ef868613f2476c33d06d923ae2ff867091d3187c27c833506fd238e2cf88e291cf0dac472c00906e1238e2b285c891c31674274850e91bf12741e983fc91bb027402748db8476013a46cc56309ce13e244dc61b1135235e19983e891ab0afc32248d384a208f402748d18aca22ba467c3bf009d22be2ba837e8e4f01b4106804e8d271a4c3938376823b182431840db823a036a0b8c6490c8a15942ba88ae82db05b40248170919b047c21c84b28cb70f1c1fc46598cb6175432c48cb8c2a09fa464c5d90bbe195a463c813062523163ce873f8f221cfa461c33909f12306302827290bf19f442f48bf8e520dda45ec2b1051d22ee14b87c885f317fc13942f785ee0be402748b98cf622de25185fd0ce10b8e2f683fe85c30b8417148b5891e195a459c2f504e522c630e88af8c3e0dfa456c6571157211c3cb48a985be09ca453c4e509f122960c7857d09f51b6e3cd86da914715bc27d4169899a135c08c81689143060c12181c0913f0b1c132489d8c36190244dc5a10cdd22661a686010801225e304855f0c612256307863291271774319450d8a1a19da448c73f0f221b72447c2730bce0a3a37bc1eb0dee18c2446c1830381222e19c84fc85c70b8c02748898ece1e82443c20b110b045c0274883847206740df46df8d461b7a37bc79f0f0e1bda440c239009d1dae3cd876a90ff0b94147487d878e0f7243dc5fd07fd21e61a6851490ef114c1ef48758d821b4e3ca86d290e71c4437ac79b0de921c620a87d28edb1e443b6486f881e1f52436c189037920c62b4883090d71e941894869908e1d7a433c08904cd219602383770d6a218e3ca872890c309c413a812101450f8e2f783e309f9217e30d864290bb204c18b485b897a216638b87658ece1d9242bc4bd0f331e643cd876090ab02441344853831e0992416c29504c91e9641687a490a30d0c1f7484f88a604f425e484d8112212e0c882689093064413248478f4e1e92422c2790629210e14a884184ca20fe0088266907b024c139483b8c4217c241cc4e50a2120de24784bc906b04d418b4833833e09c428a851709d2085c2d6474b8f221d2a418c57b06fd20be1e885f0905b1e9c387482b879e0ff2414c79b0d951e262f286330f121e9c3cb4827810e09a2412c45f0c65208e0b1804e90431e242f246a5808e007c35987930d491af6047826a8d43011c35086bc903f116425e481d807a01ca40dc573031e13ea3fcc7f907b520660ed81f4902b050c40a481790260c4240ac3110c66204e38888118f361e62402c1891009203e1e084d2901b02240c682689017061c0e0480987a6201e06d843e8edf1e9c3b74805849e070403585d290071e44389480181da033c06687ff8006011c34a87950d691ff607880ed006e033c358869980061a5e34c86968e331a8c38c47fb85fa013a3fcc7110fef1e6c39e47f588ce11dc1bf47f380060ddc34b878f0e551fc615f86428fdf0f0412785d08fdb17fc33646fd8d661e4c37e47eb82ba053402747e9830e099222bc3a508ae13023f3c447091612f23f2c33907d1) (ReplayFast.packedGroup 6 0xcc24fcc25d0d3127c612e869487130f6c1c483dc88570f24068844b084a10aa4e2c12f05a20c4248cc21f059e0c3a474c12f021a02d2212c3c9084a0f6a43bc6b30d6a1c7434a83cb07b60f741c483308d8f185416c85910ca918ee12f8694812b02543dd457d85a6271a04ac0950fc115a617488d28a1f063413242978b1a17d432941ad8792110c1ed40958f8e1ec43e98297035a1f7c0b88295057e0b1c16487cd0f821ee413c8223026a020418b870f0e221c4c42386f50fee1b3448b87d1012a17ac303861d0c3e24dc31d837f05a60ecc48987db0a3e17242e987dd0b12168c12986590caa12242eb880f13aa1f6204ac08102e20a54320854b0ade15942ba87db06fe060421181eb03ce089401981c7038a0724397869f0d42025405a41ad852e1f1c3d887d3035a17ac30e861f126e0dfc28782bf059218ec3e687b904f20b4c09a8081124e1c4c36689170fa2244c3cd450f8fa61ec43e38297035a187430f837f0c9215ec3cd41ad8c8a0afc16382c90f721e6c3e68645052a04d404086410a9615ec2b4837f13ea1f3413c822d062e1c4c36689170fa21c5437387110dea1c3c42388e90f8216c427285f107a610d43ea80bb002e143c3f186710cda0bec3fd858904aa16e40d683a303d600bc039450f85a618544ef85f70caa1f642c484d109a60d9c2874297852e13ee49187cc852f1f1c3d887d304f213ec3ef86850cf21f643f182d30afa1f0411189f10e1e1c443898717108e1b6c366876513be0a5c3dc82c9011609ac00680fc852f0a5c0a182790102114c48c8921117e03b407884c1019a033c01983af01361b1c39c457d82861f1c16385770c8e187430f837f0afa1ee414c808108a6249c38887170db61fdc3b280f107be1304017832707460e822bec2c70c8e18742be44fb89f61e6e29487da8c7b17dc3ea457d8c3e0dfc021879a89f71f1c2be84fb0f8118e630e85690c8d13ee3e987b10c7205ec11689f10e221fdc14b827913f218f416484fb0a021ee4272832701021f744e287e30cf621dc3ec49f98fa61ec431c817b13ea09ac27289f7802613f24f9c1c303d118e613c822d052e18e4474c5ff0c061f8c4e287dc8c7318e431e85230fba13944de46398a5a1f4431c86470bd618744744639845a27c438986cd0e221bd414b854b0c7215ec2b481eb03ce0dfc0e281c913e617c427289f58a461f724f9c423005e09e41e9843b0faa03e43dc81350102089401980b50e5e026435049f1852e09e43a9831705a6050c3f189ef8cf61f622bec2c70af927b600984fe93d70b4c49349e989120fe24f3c2c90c890a16067828493b307ac0f3803503921a4c356440193b210024f2c3450b12143a2bec57d0c8e17ac4de49e385aa0b5c34e49e1875e1a4c39849df8c2a0b4c45a49dd8a7616aa4edc7470d91272613989c904e9276605084b307f9275e07c800d04c92756040845307b5274e0c884fc93a30cf428049cf89ca13ea4e6c29504cd272e0c889069393084c0d149c78c2a26ea2d6c50f0a2a08542d6420d841a16aa4e2c61505a6270e18787a5137527061d184d2937f140c0d149bd832213ea45ac5f7116926ee2fa858d0ca9227e0c6889e93731a74392834a936f12342498864917f00640a080ba90ff1804296850f069a1f42419c1c709c605e2112c225006207aa3d3c3cb07b51dfe023877f0b311e6e04580fc8f2b0e9443247938c8a192430e861f0b020dfa06fc0df01f11e461a6850f0f1f17bc1fe475384461d4a3c6c18b0175095e024825680c300c41d480608f1717ec2d3850e8f0f116409e80ec8f0b17b41f5477d878219fc26b42af878219fc2e942458d421d7211ac2df055e1df418e8235048a0274137477d847e0c72137c26f04e6180c0d147798c5610fa3bbc4e70be11dd601583bf00e51dce19983b108e20e823b3c39b07320fba3adc2f50c4e0a323a8c62710fd1d3626f877a8a2f17b41f645138a2617a428b470d8c0620ca34fc70d0d3d1b6638686d88d8f1c3436346ab8e1a1aaa023c75b008d000e3ad80028e6f1df439b46e98f1e1ba2361c78f0d851c963c787248e3f1e5445f46958f2a1a5238dc7950e3d1abe3ca86ae8d671e4c35941118e360442377c71b0ddd1be638d86f88bcb1e442f246e18f361b8235bc79b0d6d01863b380608df71d9c3a646bb8f0e1aea103c787040d1b9e3c387848d7f1e9c35f442b8f4e10aa0bcc7a702f117963c685e48dc31e2c2f245398ef214e235fc7730a711aee3bb85388d6f1dd429c442b8ea210aa103c6fb040d05e6373817882231b8408840618d7e0182023c6bb008d1ace35980468d3b1adc02340038d3a000a34fc69f0005200614e880091c719e447149b185ea26c24bac21112e926d64a68632936718041a6850e8d731ae402349b18bfe189c33b486389320dde1bb88630ea91a5634a8002935f00840db47078e361c1a381c7a70e05221e03688868a1b143413b4821894620761dd840b09991dee3d38820846f092411b804e8dab00ac40e469781a6000c34b86d4899f0ef4267472986ee166439487950ef526b630280a104e526ae218842d0ce126a62518676934f251431949a58b3e19ba4d1c3930736173a4d0c5730a01267e31485410519267606e828e93371e9c0e1870304fd266632a862f0b12152c2e746e38dc6011a1abc4b906ae)) (q (ReplayFast.packedGroup 6 0x1e5c4238a510e8e0f1c2fb848f07ea1e7439f83d90f421d941ab88b5040a196c08584bd0972017434e872506960e0c35987310b1a0eba12ac2550096096a30cc67f157510ae30c842a8f3317bc52d4401854e1e6204ac1a5012904ee302840080c304ec030428784ba0a1a4b2c2a112c929163068a448e5b09e439649fb84f227ea419c25d10651e1e1538786830b09040c24ae38d022b8a57fc5ff15fd2afe2fe8abe922713944894b2b8ae2244a594c56f114d1e2e274878a850f183c0e38286964f105c52e4901857e240239ec45f0e792c9621684b496470ce41f64b218ada190a58fc18b01692c763898314906b09e441a4b1b8fa60f3c3ea4a71833e180c5384b19962e2c2e1258adc935f0b7c1384185830a26ba441c883033a08e458541db83b607ca58bc889135a013a58ac19d05e209c2589c24b162300840e0491d81022472587c8ab138d0ea62c981c90d7d05161d4814509812c3613a812104e12c2e00381b896130f1c22f8081128d2c1e30d86710cda085c2d5837b06fa14ec320864305921212582c3d50be11e6622c813d0f312c0e136840293031fdc4088980960304dc22c87998f32130212cc1b900d2096257fc19d05f609c2446c24100422232476c02911d92bf62ad811c8cc3067c288827104ea0484330419989b617d43b7860910ca1a742a785930d7e1ba4284817503312bee2fa82d50b2e195253dc13d08a629ea054c5f7091e02a257cc6df14c52bde009826895eb0acc13347438102117c3a183da95e7020422f89a695e313f403c8aef864e21f2576c621056a0a3a056c18704c502a61e380a9015e02b44ed894e95d70c2442b4ae9854a225a570c60904d22b8413240a988a212f43af87610e8e1fdc32d80a91315276e4ed865a95cf1d1c32d4ae585be0c7a571c2ed0b4a19ba53dca7b09792b8614a807912b12b7e22c813710ad2b7601681c08c2f1ae436b886501a6185c1404adb856a0afc3e382d30f992b662ff86050fc6123c3ea4ad7828609e448b4ad58236028a0e7c72b039e1a72569c49f0c4a19c2568c0c3000a031a0dec45f131501a60dc806903792b3e3048acd88b2215a4b1c60912c52b2e1e78ac9880a11cc52d4a0f8c4a17f45074ac7853a0a02562c94d0c5d2a96305854f0c61111e223848d0979289e26e8a26889b11345524a598c0629620ddc1930375226e33c85fb11352b0e24185750c8d052e0ad814a9583167427489b28297052c02748cf93262af44674abf894619fc3364abd8b4217ec33681250cdd2aee2e786730782129c0274ab98746174255bc8110fee0f642ee8634956b00141344ab38c16154c3184ab18d361d6424d489390221fdc2288893129d2abe3d28a04955b050c555c451097921a632b886909792aa603e8694954f0b1435e4aa58c1a18ca551c6330c620e3c222872a954308ac0a28316953f12442458864953b0cec1f8458b8b22162c4324959878e11444ac485790ae18ca54dc84712d92a662a78864952f0c440c580b88023001400881bc952b04dc40f46618cc2085c17f4a93812224f2058c35f01620f7a53dca7b0ec11e663cc863693d30f1c4f4867095230a941874a8f8b6a1e543088654951b061c0dc4a8b833e09d2544c6b30d5a00d2543c19f10c12a0e3088a82950b0f1c1fa43e9879e0fa2541c61310c92a0627485f094ff184c329479587561e5253ec5e109e529ee3fb83da908b050c4224a79857e1fa253bc61d0c85276e3fb87488e7b04d41ed873d01690fe61fc89db016929d61e785f094e7004c28049018ade190c48085eb09f129c6272851494df24dc5004a538536294a4a2c08108be25145164a6d8452156c1898a6b902618c2534c3b30741299e10781d891b7093c46d4a6583060ac41324a6381da03c40838a61806e1abc35a4a5f8bae275252ec3bb06e5296e1f4801307d5145e28b83970f09296644488dd84e209cc0d088dc8fff026404b87fe94af0ce452b84fc934b18a433f82f50bfe269252bc5ef07d9295642e863680cb019406f47b3857a1eca529c295054a143c3de4a518bee123c32949e58bee1d1c42383f513ca194a527c08108be28ec5164a4d848e0aec1924a4b857a099a4d0c18f13412926140807704fe0a0429980d30db21cba523c279010204d448b4a458792112451c86329487114451d862e94830b144204835845a20d2095c0cd025603b251fc27908a228fa053c451078e17dc247894f07f2029c25e481588a2205251fc60f0536050c116885d0c6528f6408863291cf0d344734a3b8f3a1cfc1ef4a398f3a1cfc1ec4a37844623fa51ac5a10b9128ce2b9818f139d28c601e80fc945f097426f86e0945b183c15088249457167c311866c9453022c0c8826a944f1cac26f8698944b088c511c143062d288610f82d5061d287e00e8330943b0af44204a1b8b2a1952396c22b027e0c5a231c72d08c5286617582f8942f04141404a1588b615643174a13831a09aa508c18f1295283e1e985f08ad30c942b48320941b04fc34e400b801607da505c25d0ef528261c4872e83a714dc0e94a07806a07a2502c1430621280e49b8644940315bc32049ff876a134a099c019026602ea4fec3bb09a5257e166895e93f7006409f80ba8ea70a6409e83108e9b0b4c3a94443888612f238ec38507060f7a349c72f0d261a7c38e825d0e9a) (q (ReplayFast.packedGroup 6 0xc1432b48f3832223ca53ec79d0edb1db439f8a7d07b12d2e5a587b897ab1f843e087d5054a01725a5c1831695231e24988c683ff0c54023c4c103fe011a575c229074e2a3e42c831281b30ae406c4a83827a0a8c1884a3d827a0a9c18847c3827a116440b47bd8f860a6c3de46ff8b162a0c32a430b8c120c2c1818aea861718244b688690f520c2c51e404780be011c54786ff046125860c6896097a700541b74bd180a62a225e7c05b0981229627288a4902f0a9c40b8996977f2efc428c5ed10a12f364e487dc977b088c54840d981b22ef25e5c1930a252f26111892b0f812f1e00a83ec817b1f8c41380bc977314743e84b67877e0dc2567c08700cd21ae21d83d487e300541f840bd817a1f62062ca2112d20c445678316817b1f340628b670f7602243e380bd00ce1f544ef87a91022099c134886b0fc22ee43e082c512ca1ee2435cb6110d604f43dc4b67818a022405e80670faa2d743f082670dc60a543dc813d16cd2f1628f87da97870ce41b54b6788b218245b340c5810e0312382c2b504c9031605e80c50e092d2602e87d48e0b019c3e987e116921f52062c0bd0f762d8403382670f721f5409e886a80cf181404f80c50186019c4424443891a110a2f2c5e50e092f0656d87e0817b209c05e4bb58caa2bec2c989b6817b1f8c05e87cc8dc3021c42540bd8fb21eec05e86e10fba21c44e4c5250fa11b864e486e10fc22d2602e82a7176a1ee2370c0bd0dc1272605e8b610f7204f4370886b16c51b863ea8605013e2722270c4e10b261b845a44305860a12f25dfc6470c8a15bc3474bbd88de03da0d1c277051a083c0d14baf827a2eba5ddc8470e321d9432a83130982162410c8ab8965325f41344acf8456278a4b4c12d02721a72463c13109791066594856f002a273a05ec6030832067c13a80bd1279106630187d90f9a1f8c4b487b9027a10644378871091e114c25e875f0e8e211c32d89df01261f1c13982cd010e2d145ae87e088331f643e689690f7204f43f187bb08321f4c204808904ce1f5414a848f10d62b3c3f0486b852a2b6c16382b50f821f1c111886b13bd10663ec87cd027a1f8c3dd860307ae114c20c809f04ea09cc0d082cd010e099c134829512fa0bfc15a82b10fc21f0430486330446231a4b4c7e30f9a1f645b087e1176a25a4437805d10e125a65b087e1010a1f343ec87e312d21f4c204893b0dc609a43ea82c50f8e1f044ef87a910222ee65748bb783221f6a5dacb610fc202145d9496987ae180c05f80850832027c060808512d12ece14a82a517632eac1314baf88b20a9c42b497d822e25f2524cb350e52194a05fc0bf14911d4e16987530f4b1e944ef4bad91a2191a524c1551109285e50b8a48975706343e04ba98286175422888150c9e215a4abc73f0746255a540c61d15012e9e003801506d918f631e87e2974b11244ec4ba382c2053c02745678f8215e42b3837e974315c42b1837e8aff1894254866c8ad715fc2b5837e83a320c44e7408382aa020c06041cb871a073c34c81cb03a221925cfc33b07d91b5612481550da92e762e480710b952e6e238837e9733013c3fd89ac953f14bc54f48dd8ff623725cbc02b009d257e187895f03612e56569837e97271fbc3fd4b918c3619ec3364437820a10da241c46f09060dfa5c7c7d50bf21f725c6c6790c892e2e17a8276971310141a183e8970b11dc5c24b8788aa18ba5c2c57b11392e0e2cf837e970311b423f837e88d719145a1846b06fd2afe2d08abe931f263c1bf4b7f88ce0dfa5bec6270be1023604683f0895f1fec338866f095e2dee2d2804e96ef08a451149958b42144243ac48910ad18e61e788748c5726541bf433f89ca0cfc2f886290c560dfa1d8c19f08160d3446f851509d20ec41bf45ad88d611f41bf41c184320702004c4e5001106fe27286390b5901ae0358071037d260e560834d1056260c216837e957713a43148aba90eb101c3f2477987a61de221bc07701a621d404d43b1866e0ec41b5413b8fba1f5458d87d30fa20d345bb882b027610dc2f848798fba1f543e888790fb512063e987b909021f821c2c4bd070a12fa5bcc6c301352dde2f7834d080e20ac09d842d0f312d861648b6096cb02245b24b7583122152478c4e511e12dce463863696e3022c02080fa96df156c3184b6d82ae0c725b5c0e101b92da643589c6918b23143174941831a25025b3c48f10ad143e158850e96cb00940644b63810e099a5b0c08504cd2d7e30282709237181448d4b5d856a099a5adc18f12c11e3e3c78518954f06345534a4b811e292a5acc33b06d52d5e00281b696ab089c4324b53856a1fa25a8cb0d162a013a5a7c2a508a229525a6c2a51522204c44b4b4b810a098a5a4c7a90ca92d1e3ed87df0aaa1f825a2c60911692d0e321839b0c892d063f187d90cfe1f7a3d3c07d0f4d280e23d8a0283eb010c0fa4b3f8ba20e542e54b3d86a2100a27cc4f907dd2cee0c78aa69673167c2e74b378abe060437b4b358cae08143294b338282006405c4ac58fee20445624b318c5603641474b2f8aca190a596c6b90d8a026a54dca0515361c3a57ac45f078e269a371c08515e9051e37181469577075c2b3859d0a9129b6314854105251de606c877889f317bc27c473d926e11ac320435781021cf212dc2a514d9017622886090c66) (ReplayFast.packedGroup 6 0x1c261628b4a8d8b1f6c346c51f0f7516d61528afc8a9f0a9c41244e3831215bc48488a2885309c458688db009e085c2e843ab805222821afc4490c650d661be862913390d260c387ba8557147c5db422b8c0624ca0f0c0050026297206ac4290796035205cc0010fb102a609f86b4800308ac1558001015202e40f043058f7624c43e041e1828605ec3f0830b0f761854498826904ca1f0403c829505921ee42298bad10d212345ee87df14e61f6c0bf81e106261c3c3888717108e1b6c3fb876501e22474260803300ae286a0f0c21d044e1ad440086950dba1cfc3d340b984560aac054864b060202f40e087e101720b1c16487c1163a1ee205cc001055608ac180864b017a07040bd826b00f20d2445f814301722eb41af80bb140a211436486cb0d9a078411688470fee1d8c182894d07be130425e871d14361f043ef8bb506561f7451987da8557000405482aa8693114c0d4430b8fc21c143e342ab85a61f1c0bd87050fc1070613c87b0816306a413540a9800205ec05480b1045506a604587b8817322fc0d4835f108902c630481c08153192c31683010d1a0004115845106162b6424980a90faa09e43dd81430c1205ec134884300f2265c449879d0e221b2c3b087a90e7e13041d180b10caa0c4c2da821901721f7a058c279059a0b541388273135a0674049804f0166014405886a484570c043258b548383070441688148383050c228860905aa0b5c0e0826904ca2ab42608079052a123c44989a70e221b2c1e58a231242017c59641ff8306252a000c64b060200020f8c2b110a5070622887611022210c4cb40b98c1217442e985890a9602e432a40c5831e15cc40d85cd03e207544bb4047854e1ebc04589cc8003070405e8001008e0b34169830906061ec413c87e10f8e1eec30484510152215c4cb87d50ca22b643cb879d0f4226b41388b150ede1cfc3b2804f0326067c3d384c100a21f744f186990e4a138c28483590691011e346804716aa050c3f0860908a20a9412d89970fbe1e5c3d18bbb0f41011e5aa814304f21f84304845110d2123424980c5008e1f1a062c7c114ca1eea023c29b132e1e5c3d187a1108e1c643b28655008e0c4a000c0bd03821a3400080c5059a0b4c0ff81dd0f62050c3f0860908a20a944cb885717aa1f1c3d18ad9135a1c6458a804f062e008410c880a83ff0b4c3e08a650f8d05be36d86ca818b03140b787b0818b1ec40a187e10c12114440a881705361f043e387b901162d6c3ed80c50ebe1da43b088470e32204432a83150c5e162410c854b0b962d1a062c7c108a21824434848d034a13041d1822b018a1f7c12182ab03fe1ea4408862f0a96174a155c6090e1e1c444238811133103163048869091a0eac2aa8877017322ac3174001817a070405c87b100021eec0a182230fc21144152885d132d00063dd814305aa0b5c2a780810fc20a9c4b188930f3a1c4436587610e7e03145508835148e248439086c3055600022a7c14305aa0b5c16987e108a21ee43e087c70566022c49587db0886265c3d187a10e321d945118aa1045a0aaa221c7b901162eca155c6a10e7211443048443098208ac43283af0a9e0cac53e862e845715745ec896e817302f40e0868d0f6202e40b7c7e10c120a9440a40b982861eec05c8453102e1f8205cca15028602e438787110e2e211c40887650fc21f7c30484510caa18bc26085890a9605ba05cc7b9142a281405c8a530fc102e6422821f0456281414a814301721ea43d688110eca110c5f287e108a2022c31788c709822f241c38a990fb502e613e8845043e08ac5028be50cae124c35c87090556050c422821f0456195c24986b90d8a195445a8a05052a02e40458bc90fb626dc2288657092612345218ac50a560cb43b08a1b098102e62288493043e08ac0a1807900fa026c5e487db017226de298855d136d02e631787a30d4602e25f2c6090fc128563dd8143045a1f84422860908a21c3c38888690756211c408848d142a21da0ffc8c703fd2f8605581b0963f2c7c18a41c183821f625efc2450931070642082b5058e0b2414a8b5502861ee4040845317be09e456d87c70f821eec30a8869091a2b645ee87df127a09840028be10326067c3ee8be503820c4a5f2c6150e1e1c4442388330db62bec4008be3806203c25f0cb0d11b606da5efc2c90f720b1c3e08adb163b114c040814316392f7614c86150286114c11483130e1e1c4438b88470db61d9407883a5006221da58eca8312520d7e38b876502862eb41af48bf828622fc11586cd16392f3e045816c92531c4c38b86cd0eca2f3c05d43ab845e0eac4948314975b124c46388690ec21fdc4a6435f8982110c38787110e26211c3fb86cd01760f7c4a6871d06bd06be3f487ba817306bc05c435f86be21dc50d47798c421de45d64bdb83121f6a5ecc383070e1db250dc3af0e661cc438f86b30c22286a5ebc52b0fb51de623787789443020413c86cb0d9a1b6c3fb871301e20f7c18b831114421cb41c6822314c529ce2b78a7282df0e8c2e440fb801a2e9c07d80fd077e044c0b74b55817a1ec2330c4e50cc121de32a8bd70cad1bf65598b54889f117c40b400190ee000404d848f10fa0e14198432f8e420cba118c6fd04610e9622783a509812f5e249858a83ff07fc32a461389262322182c613091a)))) (q (q (ReplayFast.packedGroup 6 0xad4301879b09ca064441d826b07a620c44f642ff93ea180c081862107ae0b3409ccaed10d617c4272879a820716c421285f50be6192c18087dd02061eec0cf8271161a061c09c82ff04162a3209cc19f00d22d42081c5b1084a1f842ea85d9120208b413c830b0f7204e43e382d30536040c18787c10e1e1c443818811050218cc0658441116504e62d88425120217543f0830b04f209f409c810305231f040d48960827324042d884250baa1f841858279045a17d43cd88770ca2156c15288fe81df14b43e840eb856a188409c803101d601e4135817b044a07942a581c30c8e0a4422080cb01dd03ae31080f101d6110406586470522152c4f9492189ca274a37fc44b08ba1bfa480c7b1104e248215bc21d056d1986301866089c318442704779880e25ca37ec68712010ade15286fc83ab0adc0ea42b985721de2090c121165124a60a0892889c317d4270450d8bfe14324b9c601130525be090897c895f17fc25748a38d0a228a46ec60311b925a60168b669267186c5c649158bfe2df2459c2c516e1227e33d8b848aff17f42bf48498bfe2e2a3d7c5ff11651c265b087b88def227c3e045b58c061f722d9c0a1009d109607387e0846704d404080b481cf039c3ef41d78466013a0b9c8e9084a2192073c00901ce05cc214810310921f040ff87b883ab2cc414681d503ae1fac48a837e82e7039c42482d3059a182400487c702e61ee4159822b0fba146c49687da82e704d4153854f0f461c6418b822914ca1f02081c2a50452240c2da40e79092039c0b980b9096e00243d885b30f8e0a6c08186f70b6a1f0237bc7090f7116ce37187b882e7182400482a70b66153a073c84905aa0b4c00480b90f621f1c3d787d5078e1fa414a82b105661f043dc82290b6a156c22f87a314aa1be44b4845f0c12269c03f80e70d321bdc0b981e8909321243f0491588f22452424c7df0f762484424879b0c120c2c1168009017212dc3dc865112661c4440885b5129728443e04933977a0c3c14d88768ca31f74272860906161ee411682cd05a60b5416b87c710ee0acc15285b50ab6180c59887970f461e7c38c86e70e5a1a8439c865107020dfc4cf89bc8ca314b41d685b90b1219442c5887f079227943ea49218f761e6c37087b092130a9414d8905854e21de3e087c703522d6a424c7df0a461eea409c45b0aba18ba3dbc6051209011e14a8b63008d1c3629e84ea815304bc05445b38f2e1e8c42387190caa16cc18746f1948e062c4f541d38d321a5c37882830406074a227c1350102113c2a74591825e2832117c13508be2884523414794821eda081c6090f2e1e8c42387190caa25b418783110b22040c11781468d9f021c064444f8d9e02d2214c135089d0ec6159884886170a9c41a81f99026153a071c22d1385002605c885d04f21eec00488770fa2038c34283bb03c30784301819f12e610a20f0c7bb052e004c1dd802903c20db4205835281c7217443b87d104f21eec00489310f8202e432583010fbe08a418587dd0c06067c38683b104e209d45868199068a1f54166809316ba099c13483c70f8e0bfc164817b031225fc30a81f90f721f6c3a787490aae28bc071430b84f21eec49887c1045218b418588bf8a361f6a43bc85d04f21eec00480b906020a5c32588770c06067c0cc48618a421f72185c1890616099416487b9026a2096169829916d106661388b0d030e1c1417f820b16ad002642e82790f7602e43f0860900121f7c0cc884300221f44405c18904d201e404587b90a9e117c3ce873f13161f5420581e080230624134807904ca0c041aa8011033e022c1a887b9026a153c22f882515e61e8c3ce87d5078a1b7c39f860501da0f7c06583270a0213f44d085710ac617ac53382cb06fe0a4c24e8b028333217400487df04f21eec0cc8603033e0eae58688db03e30d240dc41998fb607c43ee8199075515f646d857d033a06e22bec8db15ba013a282c34904c50eae42e8279052f0d24134419990ba00243ef82790f761f441d587e10f820a9442e87e10f8218240cc86050faa0f1c2be419990ba1f843048ae90f2e211c57d879d0e7e1e8c36f86a300f209e414b86550cae109428281a90c122ba43cb884715f61e8c36f8719026a117c40580f101da00cc08481988afb2bcc0d4429780f209e416682d7061209cc049808b01661ee422f8be30d4907c63b787dc8013217405287e104f21eec05c84b700121f44484886104f21eec0c4826900f20994421860903e218c43cb87a30f3a211c36f873f0afa26ec14b8afb0f8e0b5c1848a6505661f043dc845f01da03c44c5842700622f7a0f8c6090ab61f0404581f1117d242642e80090fa2029413c87bb01721f6c28d88618fba180c0cf83b110c1002642e82790f7614843ee819f0012231e29387da917f1f1c3dc854f05a62c3a45ac8d106fe22ae23b864090470684411882c914705c423b846706fe234453b47918c021e4243bc7dd0a3a14843ed87df09c71a14271485d8f62209c3d886e10f6221743dd87db0fa2021c13480b9004e005459387078a521f7a071c2a30e321c1c37c831303d625a4071869904be0a0242ec82710a71b845eb87ba905b001c0644825854e2bd2405c2a30272202a40bc6850c0e18543e382b502e2190c23388d09017089c18947af881a2b3a3b7c51d0fb5) (ReplayFast.packedGroup 6 0x1f443e986f10f7218a41f9894b0c120b4c13c829b102a1bc43a6870f0e221c4c381884710221b3408e899715660e3c224872f0e3e1d54117812f015212640e288c904fd08be14d801d04f22a5c1178437050d18a60a287c7008e1eec13c87d10fa61bc43dc80690c961f5431e834f1296011c3f08609028a1f1c16987bb04f20a6c3e8801d00d2088c3a6870f0e221c4c42388110d9a1bb44b68655023a265c55984950b120e3c19f81e50e3e08bc0548afb0fba16d44bd422f922e01f434f41458f760514117827d008e09e403487e10fa2208c3c686050c521f6441c8a050f821c4c5ad86cd00f22b5a41cc0690fc209f4411877702eb011c09a82790fc22ef438986ed0d9a1c4440886f504461f4400e8a97017601d40ba4823854a24123c6c7d1008e09f400e827900d2208c3e0887716b604d403c878d0621208e3e880470faa0d3c325863d003a09e403487e10c12088c5de870f0e221c4c42386f510221b34376896d0caa12542c481e501d21dde35e87b881d3088c13c813512ba02ec04b869f067e18dc23080e90e5e14dc0f4433f8ac2154c39741e582fa06c45e58bcc828b1eec117806905aa0b5c3e88047003a09e43f080a510261f0411181e5054a1f640a18a2312ba1c3c3898717108e1b343b28ad700f201d43bb83f30c0a0f3c5968145179a110419f89668eef18243e887d5069e149452887dd0b6a16244bd41e580d2204c3e087e10ca21af43dc81e50c0a18a61e78b8908f618a43bb481381222d6a35ec2b303221af20f2c2230fa2011c3ea801d04f21f8409a895d062e025c38887130dea204436686ed017605d608e8997156611342b080e90e5e1a7c0be81b102ea0792117c7d1008e1f4c3f087bb00d2194411783b10f71203622483c9134d01a636380690fb21f843ab87c705a60a6c30987d3092e1f0c2c5c58b0f71184e304804703e2205224bc1f10efd08ee50b8613013501a63ed84b70eae1f1c36380690fa60c040e988410b160b2a0e9c18310a901a604a87df034a074c11d85f500d108ee0e983f303e21f843e880470656293c3dc829b148a0b4c11d8609008e1c3c3888713108e2044366896d112e204c55287c10d36060c162875904c6126403c88e883a707c43f087d1008e0cac527829b148a0b4c32587d50c7a074c11dc30f043214743ee819f1519074e1e386090e1e1c4438188470fee2044517896d0caa21f444b849700fa074a0f8c0950fbe069432580090bea18f4034c7dd033e01a411d81f09007101452d47578d8e1f6c3e888030c0a2c543ab8069834a06fc0cf85b3069201a2401c7d1008e029428e87dd0b6a2a1a3c7c2b301b11dfe54987d28eaf14743ee46ff8a561f42363c6030f751aa63dc818d0d79194615282a70521180e5eb87d08bcb2a9c3dc45d98af2174a2ccc93b05661f1a2c5c08f1279141613c82a50abe28da23dc465173510963428a0086eb086411185d30aee1f02179c4e70ac6230a155c2c7142501561118b4c808f0bcc02387b10fa624fc3dd404785e6192c18080470f621f4c3f0808904d20154567863d017a11cc1f840558c961024209863d0179011e179864b06020aac3d883750b621f4c0238055084a02f202ac08904d2192c4068413159e1f5431e81910f82088c0bd87dd0b6a18243ed88230abe225c59b82710f2e1e8c16688470e321be432a896d0626079c1018537092e01543bf44258c7a102456743758f620bcc1a8884d0fa50d463cd87de85570bcc3d887d301120aac13442ff830e15f2179c64b10ba17d43d8863d0fba027c567840f037e214c3e842f18caa195c2cc83750a6e14d424c88cb078e17920e8c10500ee2cb20dfc6031515040e3ab86a9003d03660458504812b0254081864b06021eec06c81998be617d40cc87dc81b3040c49c87b9001203620ccc19f033224f209cc40b06a103664808103012a1eec06c89310f8208a409a808105460c54387884702721f7430188028273271c3e3870501ef146c5ed40d985a62d4c3e34095845a040c48085b10c9603642f985d70bea18f43ee82ff012a1f6429688450fa21c441a687f713aa1ee416485290fb606fc23780f6812b03642fa87dd0c9618f42fb8901020618b405283d7084a04e423d80950fd60684294852d10f104e606c864b1202040c31e85f50fba10943e385f304f21ee437887d1069a102c46f81338f3603de0c881d081b30bfc05c890104f208b4081862d014a0f5c4fa860301b21f1c30a80f702661ee423d809502521fac18a81a10e1e211c32b865509121624077834d08161e3a099c2ff13ea036407b87c70c2a02e44808279124e1bc438787d1108e102c32b8655091216243c840f78f8e185430180b9120209e411681030c5a02941eb87d501ee1ee423d809502521fac18a81a10e1e211c32a858910721e6a07bc9010c2a09e41168135124e0a640408b1f0e1e1c443898099108e1b6c3fb86cd0d8e195c32a8133092a1bfc2c583df071a03c206cc9f50206109408182b50c4227d417f80b90faa04e417982f1009e19443dc847b0fd6191c2ec80f71062022c06c40f783ba188415a86470c0616c41eb808b01fa03dc01f886b1502160a328c90104f208b409a8081062a1c443fb879b15de248209cc1030c4227d430183d7027117663dc87c1035228c217fc2d30f8e27d408182ff084b)) (q (ReplayFast.packedGroup 6 0x24008801d83a61eea008c0550f82002408e86a90fc2007400480550f8203f40a287c705360044000841107ae182402389eb0e1e1c443818847102205cc4cb844d154a118428f872b0e52080c141827f019e27e208ec0010fc2182400483d7082201543e080fd003a05143e38047058a1ee44f5870f108e05cc2c4829b0e22204408e854b132e110400887df077617340f681ef0ee61e6452d85ed07a215241bf41738c96195432c85f30bea17dc31e84890fba2c6c4c64011845a240c008414580120154030c0610f8103f616987c700c302444b040558fc20a9444b87a30e320074004804700c2015418887bb026a162a030c7e1054a225c3d18719003a0024304804705a61f1c07382a504462cdc18b802f025204d43dc808f08ea0acc07e401d808e05d4004c7e1008e1f4c0048909003a1f6405c8069175100763f080090fa60074023806908521ee44a58001012a1f7c304806100d200744848001177a1c44408811d018b152c055c19113a101a6023827903e21eea00ec0950fbe182400080470c960b4c3e383bb003a018640587ba803b242413c83b10f7204d42a787a30e320c5c10c82230f820ac406240098fa61f8402380090fb202e400e80610f8e0a6c5d4861304f21eea030c0610f761e3c0f887c30f710186023827917521f0c221401d8172011c3ec8451028618243278baf0886215a004c7d30fb61f8400e80ab0002102c1f987d3012a1f7c1dd87db008e239c3ee85f509b6002421487b900c21eec3c787c700d207fc3e04069853600243048047112e2d3410e87970f461c0c423871912da0c4403480a908920f242138789050e18ea030c0470bea002403040ab8002102c3e980950fbe0eec3ed82cd11ce1f7428f87bb135a0bfa00ec7e10c9618f400487d5078e011c25b80950c1200744218af30f72036415982c50f8e1f041698897169a08743cb87a30f3a089c38188470e321a8c39f896d0622271424a80a90d421b4c3ae87810156034c12f87a700fa0bc4270845b02e502ae1e38283050e07245548a08803b02ac00e851f0b6902ae325863d0012011c030c42900aa1ee43e082c50352284a00ec64b0c7a00243ea83c7008e1824000835505a60b5c16a87c70ca22bcc14882230a3e225c0c087970f461d1c38c86ef0e5a0c5c4dc897f012602ac4af401b944621cc0f3400586720dbc003800514ad004630486d08003210402387d100361f64008800107e60a5415a8adb058e0b243e387c10f7205140ba80e715061c3c381884703ca1c4c36687170c2a050c00e8223122e01844ae807b0331079630a80cd092623245634199965a026c0e286c113e209fa0bac27901cd051600882c90f720ad43e3801b0fa2011c18087d3017205143dd82790de1039e54987ba8037004400083f30036228c3ef809501cd051632581988037004400083f301ce006c074801105921ee415a87c70fa2011c04a86f10fbe138c3dd40e9808e09e424b87ba8037004416487b9058e1f0415a87c715b60a5400080e91596011c49387130d9a1c443fb870f0e061f6c09a861500020fcc3e887d30656020411980bb07ba006c2f1827f050207140e840e9802200041f9804704f21eec0f880e78fa62c6c564407585a601d2000c0e9028a1f1c073864b0c7a1f54008862d060205d43ec80010ea61f4c3dc84810592023c5df4175802205d445187df0fa21fa429687ba82eb011c00882c90f7204d414a80e9028a1f1c30a82d301ce0d3c188870f108e07943dd84e30fbe29c40ba41e5828a1f1c1698047026a03a418887130d9a004407387d1003a291c05d87d300f211cc29687df10a21092074c0e70c9618f40238279001203a43dd4177844606ba0bac9bb0fb9051600880e703221c12073c6c70fb61f4402387d5069e192c31e80110c5a029407387d9083e00040a1848f0fa61fa45e082b50f8e185443484410a3a1f742da819f0f321452073c6c715261d5c3e382d300221f6c3e880470faa192c31e87d3012a00243ef88a305921ee4040891f0e8a1c6449340e58026098a03acaaf13bd01a6304881506220c3c097813f043a1ae43508759067e126445640118fc201a40088075008e0624134808b0f72039421480910fa5004603a80690fc20b4c411801101ce03a65ba87d281cf0b3416987c7092e039c3dc818912a5039e3048047089e024c460401180d201d43e8864b0c7a00443e9806916ea01d2008c0470fc2182405c80e700221f82072c49700eb01a43dd81450f8e10dc07280750f8205dc3f0829b05a6011c13c89270e2220441e787e10f86265c3ec8441100501d621b80e50fc205143e387d10f7603a402382790e9a1ee404787130d9a1c44408870f108e1c0c1e783f305360b4c00e8609156604744cb838f08820fac20287d902862b5c5518445152e01d4361823a81d31f840a287c70f760a6c169817481cb10dc1eb87e1028a1f1c3e880470f760074034864b0faa18f41a780e90f8203940bbcb3b0f710396023829b05a6007413c8609026a249c54b870f0e221c4c04b8703108e2044366896d0caa02ec24a8609023a265c1c7853101ca1cbc141828102ee1a7a074c29b05a609e430482230e9a1c3c3888713108e1bd440886cd0dda277c4b68655092a16240f280e9023a265c559838f08c510de3f081450f8e011c3dd827900d2) (q (ReplayFast.packedGroup 6 0x2d042ff89750cdd011622f808101c2077413e82cd01ba156c31b87a30dbe03b40788107006200cc47d810708be18dc3cf86e70f3a1cfc040874307be035402287370dad03763f185ff0f5e09c411d810b0526046c06e8439168219c2085c54714cd011602282050b720d741d6405583de117c040814703de09f400081fd01fa042c02a423b8fb21f542fe89a883ff2d040f8c8b70fa907be0f0884083db158431b41e185661ee20c5c6270fc505d628787c082e7117c040854f0c0e22f406580ed0dba1cfc4a6416988be1b6c40880ed0a9e032c30388bd0f8104ee22f80810276051e18b87110fee20444a6854e8277117c040813b0f461e7435186df0e7e02ec07883df00b20e34531413b88be02042a78637129a1d1435186df017603c402c839114c503f622785dd06ad015622f808105ba1c2c02a86cb0176016435c40e991261d8455540c5901a0e24432409593f6062c39640759256051a02ac811008e18cc31b89810c160e2c34d40478c1a0d7a00ec25d038e232a00cc02d00e500463de82a51175002e30f84670849002611187ba8003210400080090016004400c8339052a0b243dc80950ade1404461826109ce16b427c4019867211cc20881750fca0f44418892e802300443dc884105920022008c7db003a002400580110f8202441554011818a1f6402381350012002c1eb80010546004407480750fd21eec11183170e2e1d9400c8441106e03f200cc0550032191a03ac7d90012002c1eb8001008e0ad43e3807501fb2c6c075c091173d004615185b1008e04d4004800b00020d5432584070faa18f424780e90ea61f1c15a87e90f76088c0c083170e1e1c4438b88470db61bd43b280eb097e111c1c284bd075e110439980110e3e152c30881e70a6e194a07dc1c90b261aea062c0090016192c180868f018a1f04163879308fa16b44588b20818b1f7c15180950fd202e629487ba812b1f643ef864b017200240348047026a002c1eb800106aa0ad404a87c70faa2094302813a8173002437b800b0002101c3ea800900d2011c09a82a3108202560048adb056a0c4c3d287c680ab0154468406d805a1eea034c22d04520c1202ac3d114b500760008009001610442398091153900662f688d71161004631082b50c8d002e00087d3012a1f7c00580090ade02aa005c7d3012a1f7c0048001008e0294325830100161ee416488a3017217d4062863c8017002c3e98001008e04d404080110fb202e422985d700aa255c1ed4011808e000400487d3012a1f7c034800b0022228c15a87c7058e1f0400e83bb00aa0a5440b8685010204d407087db014a192c18080190faa239c3ee806d088211dc233863f06fe14bc071830d0e1e1c4442386db0fee1974078812b0856165c018803310c901b634284cd09ae05a424e804b00da23442e786410c3a16ba00ec29507761a1409a8489003a1334388863f061a038e10c85d280ab192c2fa863d11ce1f7200ec7f70db612dc0408489099a110423b8467131604ac07680f106fe0344019852f10c5004616987c7059a1f4c04a87df00120004023864b15b62bb445188cd0fb202e42eb85f5002218f200cc0950fbe00041dd80690012205c4518295056a0b1c16487c70f821ee400c81e10f7500660238081026a0f1c000835504460c3438787110e261fdc51786cd07ba0e24215823313f6025c3ff8693144e07142a885950d6d002e3e98069012a1f7c0048001008e02941808019052a007445180b90836175c2fa87dd069a2b0400580550f71002e14a88a30fb2050c15189d50f821d142bb8719062a0aac0c68219001500663ed87d3012a1f7c0048001008e0294180801d00321ee416488a30172106c2fa80c58fba0d3456080558906022c07d826a803301a404a87df00120004023813501020c4438787110e261fdc36680bb016a00643ec8a5f0171006604987f7108e02041aa864b0816205c45187d50c7a195415a83c7131621f404b87c70712112c3498a2f0b2a164c3ff87dd003206fc3dd401d80121f4c04a87df0002011c052864b059a0b4c56d87c711462bb43ec80b9083623342eb85f50023193c3ee8ac100221ee424182b88023020453d40098012000400e83390fc2242400887d907ae011c07180550f7609e40628a050e1e211c5a28b1b01220fb2062c0470002002400e80e300aa1eec13c87e1121200443ec82d30f8e204c3e0822314461c4440883b10f72116406240e3801200743f08909008e00443ec81430c12000432584070faa18f424780e3153621a413c84590f761ee40c4808f04d1038e004801d05a61f1c3bb80110fb2002400084070faa123c00e87e11212011c0a18459103e1d8440880c5818a18da00ec7db01c61f043f080110fb2002407e801d0f86179200ec7c10012011c13c801c81fb038c3e080fd001105163bc87dc81c71f8402380110fb20024304850501cd00463f080111212000400484110c12011c02a81450f7609e40b987df01c6074e47987dc82e705d420883bb1786230c0b9856308f505d620885ef09ce11ec3f2414585a61f1c3f08011121200040048411008e03f435e87c10f7204d402a87bb04f2088c18b8711102205143ef83bb178605cc179847a82e718e44798352828b156c31b84410fca17bc08ec191111501560c4809114ad00463ed80550f82) (ReplayFast.packedGroup 6 0x70c099807904d60aac0bd81910f82006c2ab87da82670b3415a8b310f7617fc05a80930266068a14dc03b03ea0b3414d88b70cf61f8214dc7d70cf60ad45a186430c8a0a342a08b7e848b09143ef429188a603b2122c7c70bfe00ec0fa82cd048a0a1e01d87e0848b19e415a866f0c8a2d0c2cf862a83eb186c31387c882770ee412485d8808b188c31287df0faa1ee4022837e81fb0dfc1c088648077000401d87e2812b18c42a585c8808b19fc251803f876a11e4143403b808a1f1c01d8095007e1f6451f87ba807f025401d80450f8e0b44167829b007e188c312860706fe1f643dd83810286114413c86330f461e8438c87650e5a037c26086b30f8204ec39887b9075e0b140d4852b00e902561668045007e1f1c16782d1007603f40fa829b0c461894303837f0faa1eec1e38279045a0c2c04a86310a461e8c294852d0fba1c643ed87d1062e244c02a856b0f8107d625b80010f8e188c31285e7014a0dfc3ea87bb0fbe2d041e383b5128a1ee423c8287094e07d405182768477086411185cf0af21f020fac4a70faa0f1c3e389450f721894311837f0536181c48781f50476011c122863084771894311837f0faa0f1c4a287b908f20ed413c829b0f461c6418b823b132628d411b854b00aa1f0211dc23b0fb90a1e33984d30b4a1faa122c54b0c4a188c1bf83b5094e19942e7823704121f04027833f00a21a8211dc3b504f217ac1eb80a50f461c6418b812909ae10745958bc483eb086411187c10af20b140fa40fd808a1f1c14d82cf05a200fc01d87bb059a03f4312862306fe181c18587b908f208b413c84a3012a18c43d1879f0e321b9c18b81290a4608ec2c4865f138216e211dc7dd0bd621fa04ac30b0f72156c3e082c5012903be25185ed10f6102c07740fd894612dc00086230c4a0dfc3ef87bb168209e433985a10b4a07b404985b303de03f43dc41ef8fd611e440741ed8946179c2f682e3167900ee01f82cd008a1f1c14d86070bce0294115827103da00ec1a983d70fba106c3ea87d912b201e413481b503122f4c5dc87da8077179c1398aff0c46189430385b3007616c431683010d221f642a2814308a221d201dc301014a00864d681a506fe1f7c1a488db077200ec0108269179e01ca0f6c2cd007e000402287c703da07bc11587dd0faa0f1c07b8945035209a20ffc4a7014507f60d4829683df0b3401f85e704e62bfc0d280450f8e0b3c14d86230c4a18b418085b306fe01441a48841070209a403c808b03520b2c09a8a2d08be077457c87a283db12dc2f3827115fe1f1c311862506fe1f7c5a083b503d21f541e3894503521ee413484790fd606cc2698665167d07a63ef8aff135a060e46d80c4828f19fc338866f094e2dea01fc03f027f00043f140dd814a028a01fc0450f8e0b4416782cd007d01060408958807f1f1c307829b000200fc3dc8135010228b422f87a30f3a1e8438c86df0e7e1d9407880ed131600bc06880410fb203a4260849b00ae0912020c7d5096e07fc06e823b0b6220d43dd818304562bfc5cc85ab048214ec2a381f2807f17fc3e3860f053618b418080a5007e1f640a1845110ae18cc24487970f461e7433886770e8e1c6439f86910b8216ec2e185a10b4a167c08387bb01be1f0416280411031041e3ee85ff07ae031413987d508360d4c5c78093078e0fec1ec8347064e0dac3e840df84f22892062cb99030e2c4201fc0e10bfe1f1c307829b000200fc16280c50faa02dc06f80950c621e7439f85230a521f743ed807509ca063c57840958b6218b45a385590a9a24ac03c8095101a219206fc2c501b102de25b8b410fbe19c43378ad3094e02da062c2c5096e00041f980d503fd00fe07085ff0c1e0a6c00083d7014a1f0406e87d5078e00fc2d8855b045218c402a87970f461d1c38c831704f209cc3dd809304562e3c32d8489018a19da01fc4b716821f7c338866f15a616842d2859f094e1f743f5837f009e0ed423c803f09ae107400c87bb0a3e1f6c2b883350741006646d801880db0864111806d00e503763e084b70c5a0fcc45b823b03fe19fc2c4855b045218c43d1879f0e321b9c2dc80c50f761cb449a85230a5214b43ee87db075a169c0c889cf07021612062c22b15fe1f742d5851b0a4214ec3ed80ab0fa10156307829b0c621e7439f87a30df204fc05486af018a07a402a8a06818b183c0e481c71552031206ac0e101b214a43ed8191016102de2d2859f0fd6013c1bf8479007e037a03ec0010f721f643ef807d03fe032c1e3829306ae024c42489a514cd01f63dc87d90102117c0ff80ed1122262a022c6510089016e22d81ec808b011409a81ee806b0f1c3d1879d0d461be439f81e903ce06040be803500ab116c1c683d8806b00d435887210d3201f404b887d143e02da022c27d059a00040ba805504f207bc040845f008a224c07486cb0ec2043c56c84c104e6024c059805b11f60814100845f0102224c3b084c10d9602cc02d874901d203541e3895909161d0c2ea833f12fe1aac1ad801e81ab020400080dd0ac2154c06a8047156103563d1879d0dbe1cfc3c3894f035a035436c833e81bb117c04086370e861e743cf85dd0bc20f2439f86bb09361c741bb4045800205d402a81ef060e062c22f808103ba0b3402283c713161d0c3a2855b0dbe03b406582930fc6))))) (q (q (q (ReplayFast.packedGroup 6 0xd413c801b07ae02943dd87b901b20acc1628aff0f8e1f0430780190fbe096c2ad8229025e02bc31887a30df20114023c7d503520f1c134805502f607140f340458fd617fc2518b99008a16242bf866d0c460dfc23c83b709a50116318879f0dce1e7439f85b90746134c26a844108160f7c1ae87d080331ee457f87eb008a006423c846906fe00f42cf87ee808b17fc251806517310066108849f094e013c46d83c10efa10743f780190b3e0abc1cf837e806b1ee401a82c9008a011c33c87df05560362023c5ff0592000449b89e70c862d0c220846f06fe0b542b2856d0cda12243ec87df0f82050c42d8b76808b000401a867b05621ee201fc67f104100f62ff837f0ff6188c0a34035807a1f8400d87b905660b143e387c10c1e07f401a87df0ab629ac5de40358f720acc3e382c50f8207f402283f30446006c30788150fb217fc1eb803f05f61fec02880650912127c334866b00e20dfc29780950fb6157c0c08075025e1bfc1aa80350c6a112422d869b10ca1b5c0e281e70de61c0c13f828304be034a01ac55f030201d409783c70446204401a81c7038a147c2c889b90dd2066c02340758446183c00d830d0e22204431a845b00e902562738b0480e3006c30788150fb20f04028867f0b62088c000838100e21f6c2af818100ea04bc04a8635089202a40e281e70de61c0c13f828304be097434b40a9825e157c111860f01521a8443286af0f0213740e48a070de61afc28f859a812b06042af87a3006a1be40e28a8903d501d6111860f00360c3438886f510222e9431a40718ae2172201fc01b0f720acc3e3860f102a1f6433f85ff15a601c4339803f170501c600d87b905661f1c30788150fb217fc16287c103fa01141f984a701ba09ca023c7490dd62f841fb40458036183c40a87d900021f542518bbd0e1e1c44389870310221b340238ab300b618c4319872f0ab611043ef8b41103a1f441178129101e12bc3fd804480cb19fc0f7403d8fc21ee406c801b00020f5c0528071007a0fcc06a87c70c1e01d433f87c70c1e03642ff809505fa0bec3fd87eb03de0f0424f866b016e1c4440886310c66152c22080650b9d02de1878bbd043208ec4c787c080eb1ee400d87df045a0c3c38888110c621b442ad87c1011601d204acad30f8e183c2d880b70c460dfc01f83b50cca08ec18787111022025206ac0d9034a17fc313875b05ea07541478ad510d609dc0d1891509d2299a038c01b0fb2050c40a83110c1e1c4438b87c703a21d943ad8079155a09ac244818d12ea26c201ec01b000212dc01e8b4101aa1ee201ec7d509461ee406c85ff01ae03bc3e382fb0ff6183c3f581ef0fbe08b41878711102218c4319854b0ab62d1c22087c1031e134c01e807103ed07be3f5880f03de11a41bf8623056d03be3dc87d50946035c3e3860f0bfe22dc022867315a6036431185b1045a0dfc18784790e22204431880ef0a96156c5a380a1121a1f040c8804312221c9c07c40d785ea035a0eac08b03a908464fe841d09a1035e313828f051a2cc406b86710ce617ec2a3821106fe16ac0f7804e859f0e6c26942b78cda167c1bf847913fd0a1e3e08229168107fe02d8047056d07463f088930fb106be3fb898a832b0f143fc4183826a0204076401b8002006c3f1405381021a8c05d8081026a1a8c36f823301da03c402981d0807711dc2c0889c803700ec00d82790fc20c0c18482cd032a06bc15a82c70f8e1f0416782d102df17fc1398093000224dc05287b90f7602041158aff0fba07d4229816f0bf2060c33c87df03fe1d7c3b487470d461b7c4bf80b301e20d1c01886a483ff114c42787e7098212243ca86770a5e16aa0c1c29b0ce21d7c2448ae682df114c3dd85ff15fe020413980930faa26b45cc80510d421d740c187df02de1da43b086a30fee02cc1ef83610d4905be22980810002213c1d3849b0d4a109c0b780b283eb07d43ec867b03fe19c20cac2c901b1006e421801a8267148c29487dd114a1f6a00dc13300360a1a056c4350be1006e0008937032a01a4169867b0fb2050c51187110e261c5c37a86cd0eca0e9416e8233016a25743dc8079059202b413587bb003605ec59987c7059e0b445e882e30c8e152c0f587c10a5201d2171c44109062a7c25e42dd859a0b5e2ff883c8037050c13e801a85a7065405282cd07e6000449b80690bfe19c416987d9094e028c17c42d3800224dc33782d30f7204d4511885905350b565a189850c850b4e16489e70c8614ec24142b982860204119816f82de0a420cac2cd05f2024c3ef80010bfe24dc1e383f30cf2226c0ca8671171e1ee4244813501020fe2158c2c9140507d645c87d8826704cc3ea4195859207d2099c28702660b34167819483eb19e456189330cde26ac5c14195832a000449b88b90fb201a451187130d9a07d2155c79b059228a214dc671091212f44278441048b279c3dc41f59182024c49c82330f7106560008937117217f418080a50fb21f7c0a18679113612bc338866f0fba014402584a90b3e2344321889d05920b1c22087b90f82020401087bb12b6024c11986c90d961b6c400817d82fa065441941338f8e091414d813302861f62099c287056a1fa43ec801b859a2bb4065803b03ea01a451187110db6006c3dc80810521006e0348a230e261b3416682b5051a) (ReplayFast.packedGroup 6 0x16f43e087db06ea087426d87bb00a61d143b883df13aa247419385d70fa200b4036836d068a00340dd850880ab17fc0008019006a00ec49b867105ea1f1c336858914560864070803d095e01443ee87d908a60c04052816d010204d41eb864300b20dfc21183d300ca024c11982b9141e1b2c48580cd09b21b6c3fb80f1129a0f7c1c682c700a9019643d840308420d9c2e94059843201442298081026a0e041c9839d00e6005c05d86cb12161b6c3fb829101e204ac4a680d1019e0b1c4a880558f8208740f181df0a722192004c2190002006401a803b126e1f7c257830101c202941eb84a911a21214321837b134619ac163802100121f0201ec5ff0c8a227446883d3095210fc338828901b500ee3ec808100361f840e88711147900d602c8001003200f401a89370bfe03841eb8065007611dc233837f07aa2a0201dc01b003204d401e8035000224dc02c85b10bfe191444e80550cda169c01d8069061a1c4c366823301260b1c0df85830f76139452389cb0fa100ee00c8035113e00ea02ac019007a00d444e8001126e006c07081350102016403287d5093e129c41880450fb6014401d837f0a5e13a42b680550f82112c22e82290e3e0c3435387110e261fdc366891f017614a400f403b8fb6006401e8035003604d402c803b0f8208a418687130d9a08cc04981bf017101962ff84a30cda169c3fa85ff094619b42d388b90ff60bd417e806510120dfa032c4a3113e0edc3ed84cd0816149c3e84063838a065c1034059803200f401a8081026a006c02c87d500c61104034804680c7018c17d87dd0002006401e8035126e16c42ff889d00ca27743364065893e20c445f406380b21f541e38b8f0002006401a89370bfe020409a867109120b5c1fc40598002006401e8035126e16c42ff8081026a006c25188b90cda0bec2d5837d0a76150c16a864108820b1c02ac5ff0f8208a418681950be100d6040813500361f8422f8311006a1c44303860f0fee1f1c4c582f503e101162ff804f0ff616a4337403f8bfe1fec0a3403d8bfe006407080010fbe00fc49b803d093e25e4005403d803203840008937008a1f5402a8081026a006c46888b5007a19042cf83c10882173c10c8047861a06bc388400b808a0d4c3ee85ff07ae0294233800b093e2b4c44e87db0cda0bf42de84cd083a2e9c2be868c808b015402385ff094622e451582fd116a119c032403f8fbe0064040813500361f8422f803f0faa0f1c4c583570e761d1404c87030e321a8c36f830d017603c402c80450c0e189c4a387c703c60e443fe803704ba1ab413f81fb0d65011600d8019026a1f8422f80810fbe00fc3ea898b0e8a1c641868219078e17fc02285a10cde0bd43fd87c70782183c2e7854b128d011600c81350fc2117c04087df007e1f544c587450dbe03c435180bb00361c64186805903060f1c1ab80970e762e3c3ee8045008e1f1c30780d1128e078c1c887fd12a2282a023c5ff134a0bd45ca40458fba1f7c01f8b8f003204d43f0845f01021f544c587450dbe03c435180bb00361c64186805903060f1c1ab80970e760e0402287c70c1e03444a3895103c61dec12e87fc808b1f7c00c87e10bfe12dc09a80e105ea01f409d8146807f011c2ff84a3145618941bf80450c4e1f1c1f980190fc2117c04081350036018c3fd8051007e0c3438880950fee252201fc01900c6199c3ee85ff094628ac312837f076a086407189a300e200fc3e840638c4e1f1c31286070bfe128c51583f308be020409a801b03da19cc04980a10b4a0d5c119804f0bc60f2436486cb00a2025438186db10220c3413f812b0c6a07ec29980fc808f12bc1e088b705ea2afc2ff84a314561f8400c806306fe0f4c05485e306ae024c023840281531f843e3860f00a20fcc22f81350036025418680e30a9618d43cb87a30e06014c0fd827e812b183c22f8081026a1c4404a86db102203c41c8863480cb0f4c251880680c722dc17a87c7095e01441f980190fc2117c040813500360e0403185e304ba0f6c3a287190dbe014c186821d0ff9018e1c087e1116e0bd43e384af00a20bec2ff84a314560fcc00c813501c2006c180806307360e7404a830d04320194165818d03b50256307845f0102006c38787110e261c0c36d86cd04fe04ac11987f700eb0f6c3d383c916f2073a032c219103205dc3e040638fc222dc17a87c70c1e12bc1e08abf0fba0bec2ff84a314560fcc22f808101c2006c180803f101e1f44443806300e20e84032832705960f7c0c6873b133607ca038c5710edd0196040813500360e8440c83270f820f7c3a2871900a6087418640558aea22aa023c13907fd01161da85a1167e19cc2e48887059d00d60fc8310803300d413c801b0f72015406c87e105660b143e387c10c1e00643ec814308a2011200cc03504f201543f087b901b20acc3e3860f00020b143e087bb0032006c18084b716820a1c12d855b025e18c43d186f900ca1f4402387bb15fe1fac06c84a3173201c407a829680e3102c26740658a4e1f6c3308860803300643f0805592721ee200cc019006a09e400d87b90fb203640a1845105660b143e387c10c1e011642b86330f461e743d087190e7e1d9418987a70982089c10e804500f20a5a022c60f0c661e7439f87970e0620344d3871d0bc60a0408486168033)) (q (ReplayFast.packedGroup 6 0x1f1200fc163174602f200dcb2108d5006600480e70fa5005e597846a8013210c004813e801b155452a400b810206f2004c0090032020409a801b00020f5c052800b04f21eec00687d908a6005c33c89310fbe1f040348aeb06261f4438787110e261c5c38186db0fee1b343b2818301e20f7c4a6884f0982032c084842700620c9c24483a3003e0bd43fd87c7005a033c01083f308360dca010c1990936040c059401f826a006c1898715000224dc2ff80e115da09c433b87c7032616240b781c5040d005e3ec8453001609e43dd8081026a006c18087e10d2207442d887110e921b2c3b0831309820e8c02f801f0f8e0bd41158016803f0204516860f128a1e5c3d185e30e061b7c13f80f1025607ec0ef8230802f08643ec8081026a03a422982790f762bfc2ff80a504e6041c06280930e7e1f54059879d0922005c0ff88a10f81003600c8009001609e433d87e10cfe1eec006819f04560bd43fd80350f8d003600c8009001609e433d87e1000212dc5a087bb15fe17fc09a801b0fba003417a87fb0f8e183c07b825b0f820904588400d84f21eec09a801b04e600342ee83c704b61f543e0888d0b65003622f8081026a0f6c4a287430e7e1f1c2ad879d02e61f02005c081026a038400d800106020294188870f0e221c4c38b87030db61fdc00586cd0eca1f7c006816d0fb200ec11980bb109e115c2298929052224dc0498077021a005c24480f1074e13041ef894d005e1f441d18327003e06fc01082f50ff61f1c039825503ba1ff412e898b00ea09fa010c50d06d9007e3ef83110e1e1f7429185ff0f76007c49886a70f5e09d43e0871b0d2a1f1c0c9833102fe20ca006c081003604d4188871100161f7c408867b0fc2117c51686370f8e156c17a8168801719e433f81d08013002413c87bb15fe17fc00c83010016067c1158b0d05ea1fec3e3800d006a1f84498818704b100362d088db00d61742005c0190012002c3ec84530bfe09e43dd8135003600041eb8301001a24dc49887c100421f7c583822909122a3c25e40218f761f741eb80a5004215bc2b288d10fb6011c3fd805308360d4c01e405389d6283a023c5ff0ce21c3405640218f761f74052864100420bf43fd88db100a1f6c5dc83bf0ba500862d88aff0bfe26ac13986710cde048c2cf804f004212c2006c01900161f642298081026a006c0e887110ec20c4c260800d0b6e1f7a006c0190012002c3ec845304f21f8409a808103a21d8426083a300361c4418982190f762bfc2e9854b0e860f1c06287d48017002413c87bb00320c04005800d033e08ac17a87fb0f8e00d43f087bb033e24c401fcaff006f0d2412c40358fbe09e43dd81350036183c12d81850f810036004800b04f21eec57f85ff003200041eb800d0fc224dc01a89dd0cda128c24f88310e1a2c1201ac009014a09e43dd84b70032002c00687e1000224dc01a87fb00a20bd43e389310f821f7c03487dd0bfe0204320844108ee119c1bf852f006e020409a801b0e8a1d0436f818301e204ac06780d1006621943f9858f00c500de233847706fe11044c583db0faa0f1425185f10a862e4201ac5ff03ea09ca006c7df010204d400d845f001a0bd43fd87c700a2183c5168a4f04b61e8c38c86df062603c40958221071a2982006caff0bfe09cc2a280930912128c3ea8b8f13b6262a005c00904f21eec00585a1172608aa005c00904f21eec00c80e100021f740068937007e002c1e0824f11a22ce445a400d8b62002413c87bb0032020409a801b0fc2117c006854b006a0bd43fd87c700a2183c31a89470f2e1e8c3ce85e307920f2c38186df0e7e09fc078812b03960f7a01ac5ff04e6024c01a83c70bf2262c4a3873b0c0e1d1c4f4403583d21f52006c019001209e43dd80e10602003417e87fb11b60aba006c5ff04e2003412781b3048600fc13286270595003657f85ff15a618642cf837f076a174a004c30100320384052803502da020409a801b00020f5c3ec8453007624dc2ff80090b620c4438887130e2e1b6c366876501e208cc05d884f098200bc14d8093002e12241d187fb160e01cc0df87bb02660952004c5ff0002006401a803b126e1f642298081026a006c3ef80091136168455e82fb05ea1fec33687c700a212240068219046e0c343e0870f0e221c4c38186db0fee1b34148812b129a08cc03b898b033100362d08453119e1f4420c87db123a1cfc3b18ab90975002600c80350fb2114c0408135003600243ea804700120d4c3ea803507ae029420d87dd0fbe17fc00c803b001a00dc2bb856f11a21f043ed89ab04461fec3dd803d92d22ee201bc7df0fba00243ea800d0bfe000400c8035007624dc3ec830101c202940b68643006e28ac338866d05ea1fec2c487c700b20dfc163842f0f8217c411187bb100a13aa01bc42d09620bf409182f8801b006401a803b0fb2114c04081350002227453785770fb61f044c58223043a089c3a286a3046602ec28e80990d4900263ef8001003200d401d89370fb2114c040813500360fcc257805100120c3438787110e261c0c36d87f70d9a0a44078894d07be08cc065810500ee0e3404d86c10d5e00dc0cc87c705ea2bb2004c0010032038401a803b126e1f7c01e84af07e61f742ff87d908a60c04052816d010204d410c80090cda162402a85770ade) (q (ReplayFast.packedGroup 6 0xa63dd81210f621f34004877e803304843d8802900321f32014c7bb006e00fc3e880290692011a014c88105d202543f185ff04e222041258239049a06cc01480a181d21f6a014c2e90bfe00a458c833d13a202ec139836d02460e542a2828703c50256440824d012a03a405087da81d3146c3ef40a185d209cc2f482f2812b1f8412687df0b1a08fc3e0855b11020ba410c80a1023602ec07481b30a361f6c47689d1074616e43c18811072a161453680950f8d03a63ef851b10da1f6a01fc0370f7600fc1268356807f04843d887bb0f9a000400487e30fa617fc0748b0d007e236c3ef40e98366215201fc7cd0f7600043f185ff161a07443e680010fc61eec2d8803e806f04843dd80e90b6a084c2d881b90f9a00043f18b0d15fe05bc0e880370f7505be3e680010fc605dc3fd80e902de25c43e8416f8f621f3400487d302de231a0dcc7bb04de06e43e8426f8b6a03a413882e9111222044b841b98f7606e43ed852704271eec3ef85b501d20eaa012c0250d9d048641387ba818f09b4109804f172e031a026c09d009a09bc0438120815f28e405740c782c6031a1aec86f0fa10d6e0f787de86af14843ef4353885a0a0202cc45f00b105460b18151009d0d363fd86708697076c1a3c21d04b10d060f68b64866b08742e44317908e0c5c1a58a510e46184438f43178c9a1dec18b853506961c943954069866a0ab403443358f661f1218bc8470e8e123c2f083f50bb6141c528431583920714432431183de05941914075849a01d40f7831e80eb07bc03a430f97460322185c0d30be10c2611385d2860f220c58b43058abe18da181c1ef1499027e10e8372803f02b404f801f11090bfe0f4864085f308f44df4113855a15a4572811311a50bce0c4890685e3080c0d742e3835e04bc140421182a6084413f40d191fa0ab441f40759112059c03a40cf819e03443f942dd872e121a16dc23104b50b66153882885af054c0b3804e82bf057c127827685ab00ac444891a85a70af40af85688567087411880fd11ca0aca148c1ef02ce054c14842cf819e01ec07642ab8b6a17c20d7c0e7035d065e07183cf032d07f60fe825883bf077c15542b983220ae212bc04d04ad0ae645885eb0af60d0427f414f829e15a215bc43b087a17c20c7c2bf0cfa217c18f8321049a08e447c818f0ce50886110816704fd0ace07e823106d506e60c4892d02ee03a418c81b881d7101c07542b1843a076c07e8b5884eb09041bf419781fa065a037c27500de096a157c1f7052d0aae0fb8648853708742e942998ad2054c0b388d311120c7a14bc24306fd046612d82590232059c148c04f11a603dc2e8412d845e059412c403d8c2a00f2010c2a50041045e14c812c8227045c089401f8096007a147c5f50fc50a3625b841a82d712dc0b54289896e1212143c4b707850a0e25b84b2850312dc258427f89aa1f6213bc4d30fb109d626887d884b713343ec425989ae1f620b1c1630fb1059e0b387d8829b05343ec415182a21f620a9c1530fb1095624e87d8849f11a43ec424388ce1f62120c4650fb105960b287d8847710143ec4233881a1f62118c40b0fb108be20b87d8845713243ec422989961f62113c3c10fb108861de87d8843b0eec3ec421b898e1f6210bc4c50fb1084625287d8841b129c3ec420789421f62101c49f0fb107fe25187d883fb0ed43ec41fb88e21f620fcc4790fb107de23b87d883eb19fc3ec41f388ea1f620acc1590fb105760ae87d883e3130c3ec41ef8d161f620f6c4130fb107a623987d883cb1a143ec41e38d061f620afc15f0fb1077e34487d883b710443ec41d7876605ca0eac7fb0ce5074612081d682270454089888e839f02f446141cb8b6a26ba0a3cae3025e234c0a341bf81ce035c33741bd832206620ddc45f118a002a0d0c19107c5053e0d0814f11a5019e2048066835f035c336412d85a204b418841a38cde2e743fd41a18ad20c7c1738ba2833f2224191419b8642082408a88f6833302f427e4197880e0ff201ac2b5006902ce28180b2832b140c106405380a61f7201dc03b0fb9063e28189dc808b01143ee418d91c21f720c2c7910fb9060e281870c82ff23743ee417784561f720b9ca350fb905be47887dc82db25ac3ee416995761f720a3c8cf0fb904ee4d987dc8273229c3ee413395821f72097cabd0fb9043652c87dc82131e2c3ee410793261f72082c8990fb9040e0d087dc81fb0d343ee40f78b461f7207ac5a70fb903be2ce87dc81d3067c3ee40e78bf61f72071c6010fb9037e28185aa81bb14643ee40db8a261f7206cc5110fb9035e2d087dc81ab142c3ee40d38a0613aa062c4e90fb902f627287dc8177140c1a940b98a0616ba05bc2ad0ea1025630780948167085c2d740af88a22252056c40f0ce902a6306880c81370c84192825105c1026633c889c812b0a7c5b7407d88a6250a03bc18711f901d6192832105d22202035c73f00d501c616d81e480db0bac48d406388b2018a00bc171002e18742d6406b8ec620da034c2b30f690196048884a80c7156c154863680bf1c8439a40598fee20444da4055877e1742029c60114e9011e15f8264807b0b6413f82030ca900ee2fd8994806b18843224031838a086c0f3402d86f20df42c340218302157c28280df0bb61c443b584f2802300443e787bf053e) (ReplayFast.packedGroup 6 0x13c1df802306e1010e01487b103760512014c1750f620ae40e787e1023a04fc3e681e90fc600a431e87d50376060c021875f0ec2211c40881830c1229442c485cd07660dfc297848f03a61f6c2d88101079a29242ae8b868087123c54a87b900860dfc077818d0b9a0d9c1b183a30972110404640438666010a080c1830202123c1aa83f5068a06341bf8381076617342c481250ebe2a540ec4101891e18243a3874b0ebe1eac32b8b3514a216242e683a3076612fc25c810106fe050422284550a5e21920ddc7d50fc6073c3f0813f03761f320bac1cf0fc607a409f87cd05721ec40ba80290faa1f842b381bb86521ee42cc829f0376076652587b882eb07a40e781d3005a051609f87cd039e1f843f181e9057205d43e383d10f6207640a2846d0faa1ee415081ba83b31ec452587b9054206ec0ec87d4857307a4157c7df0a52074c3ed41cf823a07a415787df0a521f6c05e81cf057220bc41842af827e1f3434382bf002d0a5e0d68052823b16d40f4851f0fb617a408e41e983d21f4429687de83d3180c4e481e9068604e213bc29f0f8d07a64e485b50c0627240f4424383d6079c019831483d32e8405e824309ee0f440f485f0848702f447741e9812207a210bc2c103062db417f8888820f105408341f788de1ee2021c47f008629a20f4c43107dd026e156809a83cb16c40f783591681077e31282f080df095416d4041808201bc30f81e504862352058c27104e6040c058406f80de010602083590fc501be0f2806f0aca18743f8409982ca0c92037c8af057e077c1bf404183ca186c02088d500de15d410b829680df217c020c06f008207dc04c406f8aea010602082170c3607941bf8203048601bc0f44041842e010410188af008207c404c40418c360794020822703d317fc1a640418c36079447587cd0ff6079410b804100121ec40b182af04ed010610b81e5008207a43e940418c3607940d782170aea0dfc30d87d307a2010210bc61b03ca167c3f688e30aca085c04c435980021f32047c08f0f71041e083810c86af0f3c2038b2280db0854138401f80da181400f434791a60c4219fc54b09122adc3b0884e85ab009c1b94047843a011a00fc2d5003d05660ac87b8867b0964592827e81a303443e34305845217420f9c1f30f710b860ed8283068d0a2e50e87b8813707bc04d80a8820f012c0834235854a0c120ecc40714b502d615685b505be26bc454810d02060274145816106b2076411a409780a2066a03dc09700f602d20b3c54b1611026e170816701350ca615481ba807b03c402b83af007a24d218bc2a901290c3e156814e83d3192c39e81e906fd0c2e217830a820b0df4311810481d303a4191400380061c02181c3cb00fe0f6a035c06b131508b60438256801b08b40064257975609a20eec1dd04ad05a60b487c0805b0774016401183ba004200dc01b0f81042e0ee810a85ff1b543e042f793421f0211ac2350f8108de11b87c0849309243e042f383ba161a129c1dd04a507660ee81d88087010c3e042cb83ba0b2a160c2c10f810b1616287c085770aec3e042c785be26bc45482ad016d0a4605e89ca851f28ec31a428d82ca0a1e18187c085070874148426f879e03aa125c9410f81091e0488766847f02f41554239858e1f02109c5730f81082e1df802b06e5054610e815083d311f404c41498d721b940a4414781ce1a040a341d1843a08bc148812d085a09fa034c06904cd04b610e812c8377182409b848f159906e630e8b2e836f03bc1bf41b58c12157c31a41ad880e05143cc419d90361f02080c491020212fa0a8c15104fd049624788470e8e294409286590bbe177418b83f48337189c17b8676831f114431741898ce606dc3374183848e1f020b7c459027a2952095c5a50ba2082c3374125891a29fa082c59f020a28aa08dc1ad0fe5045622c8942820f0224015830e81c710e408f82808053038c01441058cde0494140407382c2094403940fb81ae19da063c60b0c1a1caa054c1ef064202a418f40b783360c7a058c115009d02a60a988d281430f3c5e3407783de0a6a014c3cf080e00a203ac23b07d1011e0fa8106808317fc2f881e913de0bfc048818309ea0fba01fc21d03b6074c05d8bc2806f08bc063402981fa04144158123050500663dd818700521eec01f819d0162006401b81210f6201dc3e38041125a01d40504041808e1f8402080b70faa0c1c02887e30c1221543e9828f05760af43e087b90102117c51687970f461e7c38188470dbe04ac58c87d115e6293c05485e30bc20ca401e86a110ca0cfc07d40b78fc6011c3f0860910aa1f4c1e380b7052a0af457987b8816f1f8c02387e10c1221543e9892d00ea098c5a381bb035102c600c87e30f7600fc0148037024202c43ea848f14f21f8430480b710aa2b843e940b794f21f843d880bb036a06243ed851d0fa202dc52587e90f720a5456f40b7851a2f4a058c7bb00520d24589830680ef1eec03b8028803306e400c4041852a0a840584019805200dc3dd82eb031e1f8400c803f033a05bc50c81210f62013c5cc811502361f541a4831d016e215414a82bd0f8e1f4c3dc860f008106e601487bb06922c4a0b7c1e302dd06de3128280836707bc0b7c2d7064503a62e885d30a7602ca01fc349007d02562af8b08807f1eec00c8ab5036d)))) (q (q (ReplayFast.packedGroup 6 0x304049801f037a1f6a00fc02b00a20c9c117887108a221bc1e387b9000a14a427784f1065a1f7c31b80d7077e0bfc3cb87a306da088c3a386f9068a0fdc244848b136227643e3400f86aa0014073800f003e16c406b802308be00f4437840f045e01240b685eb028e1f340218327008a0da4015803b008d010e52280428077001400f804902da17ac0a387cd007a103c011800f01ce069402d803b00b9012601e822f081e21bc011845f000a007c007835506ce0d94023817f000a1a043e6813d078e117c06b85b100a201242e6854b0c6e10043d1879d0f3e1e8438c873f0eca0f64181884f0fce0e0c24889e1075e182c39a87310e421a64359833109be073410f86bb040a0c4a024c051000a1a043e682190b8a0924024855f02721f6a024c13d08be0014325863714aa1e8c3d081ab0e321be43b2831303ce213c3f3810f0402090c47d404781ae039c2e881730432152c0bf804904a206243e682cd027a2dca022c00501ae039c0b6810906da17ac1d183bf0766051c1bf87cd00b610042a581a2807b008c00f800f000a00f402280fd004e0dba022c00f003e008c0d28005007a082c02280d700760754002801f01ae06940078023007a082c07380450076066c3e3845f0b62192c5a0868112ca1f343d0813d0eca13041d182d48077117c2d8864b00762d040268280807700ec08687cc80771224073830100d2011c10e820d046e094c09582090bd600ea034c13d05c6181c42b4045800a035c31281470f9a01a402d812f0089016e3ea80050c4a035c2d880e70c962d0402d805d8ff603ea02dc13d0c4a117c24480e30cc612b44278857009e1d7c2ea860f0e8e1f1c5428293068a083c06d403d81ae16c41aa80e70c960c9c01e87cd066e016c211805d1682010c3ea806989520612021c13d08be0f1c1ec8981015e1cfc3b087c70f3a213c260854f0c6e122430583870085017631287cd08be035c07381df03460cfc0d7405b807a1f3419383d701ae0384316835501ce0b741bf81330c4604243ea836300b604140df85d1110e096202dc3c70a5e117c06b85b101ce192c5a0813d07b2260452280af0e7e1d843e3879d109e13040b4805b0912010e04b89e0807b051c34086230c4a0dfc1cc81d68047001400f808710e209a40bf80150415007e3ef852905221f6a007c2a7054203443e64005827e007c3e687db0a3e008c3d8803d000a02d43e34005803e1f6c29487df027e1f3400786870fc2079401e87b900461ec400287d30c060d543f182a100d1003e09f87cd00461ec401e87b9003e1f6c29487df0a3e00143e986030fc601f422f830f0f8e0a8400780fd0faa0174141821d050e08bc09681d104fe06042af81b5067a261c3d180ff0246086436f86f90186079c1128079038a071c0a48800801f04fc3e6801f0fb614a43ef80230f62147c301810d077e058401582510eea003c1b6403d827e1f3415e803d0f8e008c3d8801f0fb614a43ef80050fa604fc3e686030086079434387e1042e0d543f1829f00d301743ea835d159d010e01187b1027e1f3400f87db0a52053c3ef403d80461b8c3d840238fc604fc002801f0c061f6c28f85290fbe00f43e682ad0fa616d401f88a9039600a408180430f7204dc040806b0faa03f42d983bf00462e9c072836c808709f4070808b00d100f600f87db0a521f7c28f80050fa604fc3e6860306aa1f8c3e38043005201f401e87b9057a025407482cd11120efc07787d5168a1ea43d687f70df61d9405340ef81fa022c5d3895481d316d4138831d04e6040c12881830b660a7c5a440958b6a052c0ad82e7016100f630a8965128a293c09b82a101021e5c3d185e30bae13bc19688570e06211c36f8b01092600f203ec9230fc100a622984510f7200a43f040438fc61f1c30a801f0fb614a43ef851f000a1f4c09f87cd0c060a0c02082b30fc21f540f7856905a60a1c14a80950f7100a63438029058606e2014c6870586120c0b8401f9082007c4e480bd109609844fb401f852204fc29187cd0fc617d41aa80050fa61f7c37e87e10052010c055854b04262e84211819101d201743ea826500fa007c3d840e9853e23f43e3407d8c12063c3d087650f3a1cfc3d186df0f2e114415e82ad0f721f1c09b808115e601f4078871d0bc2015c1d489e080871bf43f081ef008603bc07482a90426060c14d40ef843a07bc3dc82bd01562e84127815f0872275a074c7d3008607bc37e87e10156117c10e87e30c12152c5d086350f3a1cfc05987d5001603bc3d8822f067902ce118825504fd010e10e81ef02a60b5c469829b0ba2158c059806c8053148c3ef813f0f9a00143e98029043a07bc3f186fd0fc2182430282d302261f543dc87c7054200fc02180e911a602ac077c45f043a152c5d08635040e1e7413f873f045e002c3d8404383de059418d87b102ce0a6a01fc1ef053100a629187df0bd2067409f87cd0dfa1f8400287d30fc618143ea805d052a0aa40d48266800b04fc3f181e90f9a00a428f85230fb61f7c19c88d9109a1bf417b87b10fc202441ab80bb0faa00fc00281a107de0ca45c087b8805307a40148043043a0aba046c1ef05c1010e0f4802903b6047409f87cd05720ac40f78283067a09fc174812304e500a609f87cd03d2041c15c81e90052010c07e8407032e06b409d84ab01ee) (ReplayFast.packedGroup 6 0x25c07382c704e21f1c30783170a3e1f5408180430462088458b40f3800603fc072c2bb00d101ce00787b080d7000c07f811d00d1007e11687b08007000c3e6801f006f1f4c00487b0805728e431a40039526000a011c0f11359007e41380038f7603cc3ed851f01ca00ac3ed852916821f7c00f862d01ae00dc07080910c0609ac0ed833500060fc200fc7db0a3e03945a087df012e008c06b809100d603c407b8237003e013a035c0e5020e0414053806b00e503963e687d300121ec407280f38fc201041a840e58056003e00787da811f025c0c58037008e03cc149406b820201ac11b8567027d02163e6822d038100ae3dd802b06a2079406287d303e6023c301834b03b604bc0968785009e03940084045808a1f4a01bc18b006d00ae3ed87bb00561c1c0f28159045e087412c81250256000c1bf80db066900ae042802b04d1049e05f8055167e02ca090c0e7012e262416b4119843a0cd400181188217029c0ca817681d303a4083410980d6056a05ac2bf016a01a205cc11d017103ee05f811d02420c8419280fd11a501a6073809700d103ce085827081b3048c02780f7010502e6042826680f701ec3f940b3816201fc0a4809c8153010c084409f81ae041a04ec0d7017e041a03cc0e701fe0c8a022c08f02662ec2008c09701ee041a001c39b03ca00441bf853f0a7601e40018037812e0502001c0410fc200442b380450f9a0a9403c8ba10fb60e6c1bf853d0a7614fc0f280030a9611043e3860f0c6a1e8c38c809d0032147c11180b1021a041c06c8101059a0c3401b87b1018a04d40f987d2813b00445d0860300310046008807986b2011601f809c802310c42168011008900fe029803f00f2027a04dc51f003101e604e80110ac607bc1cd854b0082087402987d30ba208f416b80f3132210b40598079020a026c0a6403f83de087400885d1063200fa04fc39b008202a407d40538022014c0ed821d03de1744469821101762d6204ec05313920062029c1ef00a600441cd8041013a17440c1809f015300b44c88156813f064457b8198813b07bc2e38229044e067a029c09d0a7a14fc2da82ab00a60f9c1f283e104d2001c04f834f031902761cd8274802301043f08127073614ec1bf8125055216ec12087d3085e10c417985bf0a9608fc04e80a9007e004405c814b02ba08545af409d84821f4c04e80c4824f14ec1cd80fb06fe08b406282410fa503ee15d803e81e704941bf40c58f6200243e6407f81fa03ec0274045808a01fa001c0030187069400c40a983de039c19181b304360394082407f812e0432008c1ef07360104146801d013a2642001c155073601040f287bb00060d6404b804d045a02741bf8ba100fe14fc29d87db02b20214083810d01ee07c402780c3002209b428f80c4813b0104370802c80ff08b41ac809707360dfc4c8853f0a76219c083804701c1000e3dd800302a900760b2811d01520c940a888d28007059418081e500821f84052854b0882053c14a809d059a039c44482df05ce182411387c701e601e413f87d103da08cc3e987d5078e18d44a387970e0614ac3ed821317420074092807f000609ea079c09d01ce0ba421681f1159e044a04ec1e5029e0594020839b06220d1c2e3809d01e607c456840f384fe049c0f680f3086626420aac54b008205541be842d086210bc12081250f6207943dd87d304f21f3404d803f02b60aec0a6802d0c0a17c405e815d04e226b44df88d3042a0c14191415d91120b9c18c8227017217420adc09701ce04220aac39b00820dfc0aa89910f621eec13c87cd02af047401f41558a7a14fc2b187db0f76147c15583e107ce0f941348007013e180a0a8c08512de098a0a6c7e10f8e0a840a5c7e10faa1ec43048b08829302bc053837e828f09dc3f041458f9601043e74141808e041a07ac18b008e043a06ec027010a0322062c0c501ea043406e8043069d04fe11585d281c30384165413b81c205aa09cc0e1051103e607c87b882670b143dc412f829a1ee2096c15d0f7104ae0fc87b8824b093c3dc412382aa1ee2090c1570f71047615e87b8810b02143dc40f381e61ee205cc64b0171044e32584b4821f19dc3f1410d8cda1f8a084c6710fc5041e33787e2820b19cc3f14101841a1f8a07fc1e30fc503d607a87e281fb0bbc3f140fb85da1f8a07bc2fb0fc503c617e87e281df12a43f140e985ca1f8a073c2eb0fc503962d287e281b7167c3f140d781ae1f8a05fc6810fc502de33c87e2816b19f43f140b181ce1f8a057c6250fc5029e31187e2813317f43f140978bfe1f8a04ac29d0485022e153816e80b7114c02d40838b6a02c203cc22f02a101de126807680e71e1428b827480d7080c3f1406984e202dc139405d83ca04b202dc081026e03c2024c2c90f71011e17a87e2808b07d43f1404383fe1f8a01ec24d03de026201dc18109be071c12e8179034e079a01cc69d10ca1a640e4825f050900ae0c886030691008e3f187df1682077c2b3400f8a3e003c301401f8fbe2d041844011845e00ac0b180c8800b1cfc438822f078e253c03c8257000a212c3ed400590e221bc1e3822f08a21cfc1ec83270e9618b4090851f0a5200143ef80d7001e1ee40bf802b077e020c1b68093068a0fdc01c848900e626c43e68011064e003c3dc8085000a039c05f817f0056)) (q (ReplayFast.packedGroup 6 0x2e10e82310422234c2e9803f00de0002003c003043a0052001c01d0fc20024001828b08b2030c00687b10fa61eec3ea81370102002c39d87450e7e1b7c3ce824b05520ca4031805b01da1f7c01980cb017e023c3e3860f02fa033c2a98b0880071f84145835504de001c3d880090496181400c87d30006039c0118271137e012c104813b064602fc29187de8007002404082a908b2148c4b180590f461e743b086df0e7e045402d83df0e3a015c00140098012006c13480130021000e1d7805f0005003e0f7821d0306003c2e940019742000200ec6e10001006e05e8000802f02ac000401591da0002008c4fd0001000e0018330801f084c000400d80ca0002004c1910001001607f80af0211000e27680018002000c1258358800300043ed8529003100063ef87db000a1f4400087d3152614ac3dd4001800a1f440068003000218243ed855f001e0aa40514005800a00440f780150fa6076c0048283011a04640398241036d002600880150fa600243624015800a0034052800300021f6c2af862d001e0aa40a5809b0565003e00281570021003600887b1000a07bc006801d0002003c3dd400d800a059400683410fa5003600280150fa200f408e80010c5a07bc187814702ca000c30487db0abe0cac22f8017001a1f5200bc2330049005602e803f00ed00461ac8002801b0f1c0154009800a07bc0208003043a01dc02981db005a0d2c12d833b02a601d40894001800a000c000807d0289001e18381871615001600287b1000600043e680070012006406887db00060aa444b87a30df2157c0c082250dbe1e5c423870308b204dc01d8071059e1a5401886b48013000c000828b0f99001e001800100fa1f32002c005000e1f840078018800f000c00084fa800b000c00080b90f99000e002824b002a1e6c3ef87db002e001c3d88015001a001400180090fa6003406b8005017e00540588603024e234c12880fd016602741d985ed048e1722004c0b1017e035c00887c70c1e18b40a3855f030200a437f8635024e1e5c3d1879d0432234c128823d0df21cfc3b681eb03ce03f4059803b065a00bc0e481050766002408f88f90b9204741cd80f8802f01f40024007800e1f843ef8015000a003c07d40158f76001400680e702ed00460c580e8801b026c3ed400988a60204181811a800f02d4002c0c30f76001c00280030fb61f3400487d30f3600e43ef8011001a0f3c29580eb0fa1003604b89370006003404b89370b5a008406d80f1020d004649b87cd028600243e98049007200443ef8017056a1f1c1518181044609e402382cd0a560c343e887110e26011414b86f50d9a152c46887d503d6079c21180330392071c03d40118472006a003c005126e000c3cd87b10072001c04487df012e0134033826900420054006c64111a2159401340078f361ec400f800500721f340308003027a088c3e987df009a001c48d87b701ee013c4df8097126e035c08680ef11a22e72003c7db126e003401a86410f8e152c468851f08461f541e380970fb6060406b8047021a00441668489009e021c0288269000e180c02a83bf110e2e9c060834501260fdc3a786f901220252006c003012e24dc0064021926e16b41a980db0219003601080d7001a011a024c049126e00e4122864303ee23443ef4061800a1c243d840478162027a022c0d700222e7412985ca807302dc3ef402781a620ba00ac097126e035c083810d01e2005447a8280804300841be830a80430f5409c85f106f6034a006c10d01e20d4a002c7bb0fc2001400187db0f9a09e4010800d0446157c045400d80121f4c001827908b2050c3ed82a7001a1f7c04b80610f8e25943d187a10e321d9416c82cd0a56147c06b80270702052408784891529009e15389650f461c6439682791232045c35087390f421d941d78114804300143e6800304f2050c00487db004e1414111855f054a008452a8455018e14ac197402780120112002c7bb0fc21ec4002808904d205ec3e689cd04ce013400187db003e009c070851f01b2180c20a80dc804f157c11180970316011c0f0827108b208d43d186f903ce147c0e180a10526035415b8b6a800b1eec3f087db0f9a007c111800502521f4c0018451054a08d43d187190626147c16680830f6201443ed800308a208d428f8079054a04a411187a30e320c4c0c0855f0df2079c10081c3059a07ac3d087650f2e1c0c48d80a102461f1c019860f00760b443ea87e7007100163dd87e100d61f3404287d3018a1f6c0018451046a1e7437f8087004e02b406480050fa9028604b818b008e03d4149891b01c501e606b870680d71eec3e680970fa6000c3ed87e1003e060411184510abe0a9411a87b101162d3c3d1879d02621c6437c86ef0e7e2a440f581e7059a080448d82710faa064c49281b1065a2f42001c06b00060afc035800301ce24dc07f83210142041410d864480d7000c07f806b01ce048403c824d11020404082810b02b502a604c80a88147020422f832b051d0286190831f02a61c9a048c0cd022101ce0fd81fc80d71f6c03587bb01e601cc052851f0006039c04b827304e203fc081809105ae09a419180a10146077408080d70209028611d80a080e701ac00187b102ca07b4044882d04d101ae035800301fe1f6c3dd87e10fa601cc079852b0fa2) (q (ReplayFast.packedGroup 2 0xa8430780050faa2c242ad80e4800f03fc1568068800b002400085b1001e000c07f823100860264110807f01520414053806d01bd00060048003001e03fc3ef800b0176001c07f80e7012e0014138800100120be414d400f801e00242918018801f00343e9800305161f7c1ad800f0552002c0a5854b002d) (ReplayFast.packedGroup 1 0xe800d006e1f3400087d100321494004400192461f8400e80030516003400780ff0fa61ec400080070f8e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h60 h64 h66 h90 h91 h92 h122 h124
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1143 7),Z2220,(R u121 Z3039 121)⟩,⟨Z453,Z1470,Z2374,Z3299⟩,⟨(R u7 Z713 7),Z1606,(R (R Z2593 u116 116) u122 122),Z3586⟩,⟨Z877,Z1905,Z2799,Z3825⟩⟩,⟨⟨(R u66 Z179 66),Z1191,(R Z2275 u124 124),(R u121 Z3138 121)⟩,⟨(R u91 Z538 91),Z1510,Z2412,Z3328⟩,⟨(R u71 Z748 71),(R Z1655 u92 92),(R u52 Z2653 52),Z3635⟩,⟨(R u91 Z961 91),Z1957,Z2837,Z3878⟩⟩,⟨⟨(R u66 Z290 66),Z1220,Z2329,(R Z3205 u122 122)⟩,⟨(R Z593 u92 92),Z1540,(R (R Z2461 u44 44) u64 64),Z3424⟩,⟨Z776,(R u66 Z1757 66),(R u101 Z2736 101),Z3712⟩,⟨(R (R Z1022 u92 92) u116 116),Z2057,Z2893,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z360,(R u90 Z1331 90),Z2349,Z3246⟩,⟨Z652,Z1581,(R u57 Z2499 57),Z3467⟩,⟨Z801,(R u52 Z1834 52),Z2773,Z3759⟩,⟨Z1087,Z2144,(R u57 Z2926 57),(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u71 Z1161 71),Z2253,(R u57 Z3106 57)⟩,⟨(R u90 Z482 90),Z1476,Z2382,Z3306⟩,⟨(R u7 Z720 7),Z1612,Z2620,Z3602⟩,⟨(R u90 Z905 90),(R u37 Z1910 37),Z2806,Z3833⟩⟩,⟨⟨(R u66 Z183 66),Z1197,(R u37 Z2294 37),(R u121 Z3149 121)⟩,⟨Z549,Z1520,Z2420,Z3353⟩,⟨Z758,Z1723,(R u52 Z2660 52),Z3663⟩,⟨Z982,Z2029,Z2850,Z3882⟩⟩,⟨⟨(R u71 Z320 71),Z1224,Z2335,(R Z3210 u122 122)⟩,⟨(R Z598 u92 92),(R u90 Z1545 90),Z2466,Z3432⟩,⟨Z783,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2748,Z3718⟩,⟨Z1032,(R u57 Z2070 57),(R Z2906 u116 116),Z4063⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2359,Z3253⟩,⟨Z670,(R u91 Z1585 91),(R u121 Z2525 121),Z3501⟩,⟨Z805,Z1862,Z2784,Z3764⟩,⟨Z1100,(R Z2164 u122 122),(R u121 Z2936 121),Z1100⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u71 Z1171 71),Z2260,(R u57 Z3116 57)⟩,⟨(R u90 (R u66 Z486 66) 90),(R Z1498 u89 89),Z2389,(R Z3316 u124 124)⟩,⟨Z728,(R Z1629 u64 64),(R Z2642 u116 116),Z3615⟩,⟨(R u90 (R u66 Z910 66) 90),(R u37 Z1915 37),Z2815,Z3861⟩⟩,⟨⟨Z261,Z1205,(R u101 Z2310 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z560,(R u90 Z1531 90),(R Z2430 u103 103),Z3375⟩,⟨Z768,(R (R Z1735 u2 2) u33 33),(R u37 Z2703 37),Z3689⟩,⟨Z991,Z2048,Z2859,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨Z334,Z1228,Z2341,Z3231⟩,⟨Z609,Z1556,Z2484,Z3439⟩,⟨Z791,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2760,Z3733⟩,⟨Z1041,(R u121 Z2096 121),(R Z2910 u116 116),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z370 71),(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2366,Z3260⟩,⟨Z678,(R u91 Z1590 91),(R u52 Z2557 52),Z3521⟩,⟨Z810,(R Z1869 u116 116),Z2791,Z3792⟩,⟨Z1124,(R Z2169 u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z1124⟩⟩⟩,⟨⟨⟨Z158,Z1182,(R Z2270 u124 124),(R u57 Z3124 57)⟩,⟨Z500,Z1503,(R Z2404 u39 39),Z3322⟩,⟨(R u71 Z740 71),Z1634,Z2646,Z3619⟩,⟨(R (R Z938 u3 3) u27 27),(R u101 Z1937 101),(R Z2829 u39 39),Z3874⟩⟩,⟨⟨(R u66 Z284 66),Z1213,(R u101 Z2317 101),Z3186⟩,⟨(R Z571 u44 44),Z1536,(R (R Z2456 u44 44) u64 64),Z3386⟩,⟨Z772,Z1752,Z2722,Z3696⟩,⟨(R (R Z1018 u92 92) u116 116),Z2053,(R Z2883 u64 64),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),Z1232,Z2345,(R Z3235 u64 64)⟩,⟨Z635,Z1568,Z2488,Z3449⟩,⟨Z797,(R u52 Z1824 52),Z2767,Z3754⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2138 u44 44) u58 58),(R u57 Z2922 57),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z440,Z1411,Z2370,Z3292⟩,⟨Z702,Z1595,(R (R Z2588 u116 116) u122 122),Z3534⟩,⟨Z833,(R u101 Z1891 101),Z2795,Z3808⟩,⟨Z1129,(R Z2193 u44 44),(R u57 Z3013 57),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u7 Z1145 7),Z2222,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u66 Z477 66),Z1471,Z2375,Z3300⟩,⟨(R u7 Z714 7),Z1607,Z2594,Z3589⟩,⟨(R u90 Z901 90),(R u37 Z1906 37),Z2802,Z3827⟩⟩,⟨⟨(R u66 Z180 66),Z1193,Z2276,(R u121 Z3142 121)⟩,⟨(R (R Z541 u67 67) u73 73),Z1514,Z2414,Z3339⟩,⟨(R u71 Z749 71),(R Z1657 u92 92),(R u52 Z2654 52),Z3644⟩,⟨(R (R Z966 u67 67) u81 81),Z2011,Z2839,Z3879⟩⟩,⟨⟨Z293,Z1221,Z2330,(R Z3206 u122 122)⟩,⟨(R Z595 u92 92),Z1542,Z2462,Z3425⟩,⟨Z777,(R u66 Z1758 66),(R u101 Z2738 101),Z3713⟩,⟨Z1023,(R Z2061 u103 103),Z2894,Z4015⟩⟩,⟨⟨(R u71 Z362 71),(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2351,Z3247⟩,⟨Z654,Z1582,(R u57 Z2503 57),Z3469⟩,⟨Z802,Z1845,Z2780,Z3760⟩,⟨Z1092,Z2145,(R u57 Z2928 57),(R (R Z4166 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u71 Z1163 71),Z2254,(R u57 Z3110 57)⟩,⟨(R u90 (R u66 Z483 66) 90),(R Z1494 u89 89),Z2383,Z3310⟩,⟨(R u7 Z722 7),Z1618,Z2633,Z3610⟩,⟨(R u66 Z906 66),(R u37 Z1911 37),Z2808,Z3835⟩⟩,⟨⟨Z185,Z1199,Z2299,(R u121 Z3150 121)⟩,⟨Z551,(R Z1525 u26 26),Z2421,Z3359⟩,⟨Z759,Z1726,(R u52 Z2663 52),Z3665⟩,⟨(R u52 Z985 52),Z2031,(R Z2855 u103 103),Z3883⟩⟩,⟨⟨(R u71 Z321 71),Z1225,Z2336,Z3211⟩,⟨Z599,Z1550,Z2476,Z3433⟩,⟨Z787,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2753,Z3719⟩,⟨Z1034,(R u57 Z2074 57),(R Z2907 u116 116),Z4075⟩⟩,⟨⟨(R u71 Z367 71),(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2361,Z3257⟩,⟨Z673,(R u91 Z1586 91),(R (R Z2537 u81 81) u97 97),Z3509⟩,⟨Z806,(R Z1865 u116 116),Z2786,Z3776⟩,⟨Z1102,(R Z2166 u122 122),(R u121 Z2939 121),Z1102⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u71 Z1172 71),Z2262,(R u57 Z3117 57)⟩,⟨Z493,(R Z1499 u89 89),Z2392,Z3318⟩,⟨(R u71 Z733 71),(R Z1630 u64 64),(R Z2643 u116 116),Z3616⟩,⟨Z917,(R u101 Z1933 101),Z2817,Z3866⟩⟩,⟨⟨Z267,Z1209,(R u101 Z2311 101),(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z568 u44 44),(R u90 Z1532 90),(R Z2432 u103 103),Z3382⟩,⟨Z769,Z1749,(R u37 Z2710 37),Z3690⟩,⟨Z997,Z2049,(R u52 Z2866 52),Z3964⟩⟩,⟨⟨(R u7 Z335 7),Z1229,Z2342,(R Z3232 u64 64)⟩,⟨(R Z621 u5 5),Z1557,Z2485,Z3443⟩,⟨Z794,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2762,Z3746⟩,⟨(R Z1046 u5 5),(R u121 Z2102 121),(R Z2911 u116 116),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨Z386,(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2367,Z3261⟩,⟨Z688,(R u91 Z1591 91),(R Z2566 u58 58),Z3527⟩,⟨(R u1 Z817 1),(R Z1870 u116 116),Z2792,Z3801⟩,⟨Z1125,Z2170,Z2999,Z1125⟩⟩⟩,⟨⟨⟨Z159,Z1183,(R Z2272 u124 124),(R u121 Z3132 121)⟩,⟨(R (R Z519 u3 3) u27 27),Z1504,(R Z2408 u39 39),Z3324⟩,⟨(R u71 Z742 71),Z1646,(R u52 Z2648 52),Z3620⟩,⟨(R (R Z943 u3 3) u27 27),(R u101 Z1939 101),(R Z2831 u39 39),Z3875⟩⟩,⟨⟨(R u66 Z286 66),Z1215,(R u101 Z2320 101),Z3193⟩,⟨(R Z572 u44 44),(R u90 Z1537 90),(R Z2457 u44 44),Z3388⟩,⟨Z773,(R u66 Z1753 66),(R u101 Z2729 101),Z3707⟩,⟨(R Z1019 u116 116),Z2054,Z2887,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),Z1234,Z2346,(R Z3236 u64 64)⟩,⟨(R (R Z646 u69 69) u73 73),Z1569,(R u57 Z2490 57),Z3452⟩,⟨Z798,Z1825,Z2768,Z3756⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨Z441,(R (R (R Z1417 u26 26) u27 27) u60 60),Z2371,Z3293⟩,⟨Z703,(R u91 Z1597 91),(R (R Z2589 u116 116) u122 122),Z3540⟩,⟨Z864,(R u101 Z1892 101),Z2796,Z3820⟩,⟨(R u7 Z1132 7),(R Z2194 u44 44),(R u121 Z3036 121),(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u7 Z1149 7),Z2250,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u90 Z478 90),Z1472,Z2377,Z3304⟩,⟨(R u7 Z716 7),Z1609,(R u52 Z2600 52),Z3593⟩,⟨(R u66 Z902 66),(R u37 Z1907 37),Z2803,Z3829⟩⟩,⟨⟨(R u66 Z181 66),Z1194,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨Z546,Z1515,Z2415,Z3351⟩,⟨(R u71 Z751 71),(R Z1658 u92 92),(R u52 Z2657 52),Z3645⟩,⟨Z970,Z2025,Z2841,Z3880⟩⟩,⟨⟨(R u7 Z305 7),Z1222,Z2332,(R Z3207 u122 122)⟩,⟨(R Z596 u92 92),(R u90 Z1543 90),Z2463,Z3427⟩,⟨Z778,Z1765,(R u101 Z2740 101),Z3715⟩,⟨Z1025,Z2064,Z2900,Z4050⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2356,Z3251⟩,⟨Z659,Z1583,(R u121 Z2516 121),Z3472⟩,⟨Z803,Z1846,Z2781,Z3762⟩,⟨Z1097,Z2148,(R (R u57 Z2929 57) u58 58),Z1097⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u71 Z1165 71),Z2256,(R u57 Z3111 57)⟩,⟨(R u66 Z484 66),(R Z1495 u89 89),Z2385,(R Z3313 u124 124)⟩,⟨(R u7 Z723 7),Z1627,Z2639,Z3613⟩,⟨(R u90 (R u66 Z907 66) 90),(R u37 Z1912 37),Z2811,Z3837⟩⟩,⟨⟨Z186,Z1200,(R u101 Z2304 101),Z3158⟩,⟨Z552,(R u90 Z1527 90),Z2424,Z3372⟩,⟨Z761,Z1729,(R u52 Z2666 52),Z3666⟩,⟨(R u52 Z986 52),(R Z2033 u39 39),(R Z2856 u103 103),Z3885⟩⟩,⟨⟨(R u71 Z330 71),Z1226,Z2339,Z3226⟩,⟨Z602,Z1553,Z2482,Z3434⟩,⟨Z788,Z1799,Z2755,Z3722⟩,⟨Z1036,(R u57 Z2076 57),(R Z2908 u116 116),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1384 91),Z2362,Z3258⟩,⟨Z675,Z1588,Z2541,Z3510⟩,⟨Z807,(R Z1867 u116 116),Z2788,Z3778⟩,⟨Z1104,(R Z2167 u122 122),(R u121 Z2940 121),Z1104⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u71 Z1174 71),Z2264,(R u57 Z3118 57)⟩,⟨Z494,Z1500,Z2394,Z3319⟩,⟨(R u71 Z736 71),(R Z1631 u64 64),(R Z2644 u116 116),Z3617⟩,⟨Z921,(R u101 Z1934 101),Z2821,Z3868⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1210,(R u101 Z2313 101),(R Z3183 u58 58)⟩,⟨(R Z569 u44 44),(R u90 Z1533 90),(R Z2434 u103 103),Z3384⟩,⟨Z770,Z1750,(R u37 Z2712 37),Z3691⟩,⟨Z999,Z2051,Z2869,Z3965⟩⟩,⟨⟨(R u7 Z336 7),Z1230,Z2343,(R Z3233 u64 64)⟩,⟨(R Z625 u5 5),Z1562,Z2486,Z3445⟩,⟨Z795,Z1818,Z2764,Z3752⟩,⟨Z1051,(R (R Z2112 u73 73) u97 97),(R u57 Z2919 57),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2368,Z3262⟩,⟨Z697,(R u91 Z1592 91),Z2573,Z3528⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),Z2793,Z3803⟩,⟨Z1126,(R Z2191 u44 44),(R u57 Z3010 57),Z1126⟩⟩⟩,⟨⟨⟨Z161,Z1184,(R Z2273 u124 124),(R u121 Z3136 121)⟩,⟨(R u91 Z525 91),Z1508,Z2409,Z3325⟩,⟨(R u71 Z745 71),(R Z1653 u92 92),(R u52 Z2650 52),Z3632⟩,⟨(R u91 Z948 91),(R u101 Z1940 101),Z2833,Z3876⟩⟩,⟨⟨Z287,Z1217,(R u101 Z2322 101),Z3199⟩,⟨Z576,(R u90 Z1538 90),(R (R Z2458 u44 44) u64 64),Z3390⟩,⟨Z774,(R u66 Z1754 66),(R u101 Z2732 101),Z3708⟩,⟨(R (R Z1020 u92 92) u116 116),Z2055,Z2888,Z4001⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1253 57),Z2347,Z3237⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1579 u27 27),(R u57 Z2493 57),Z3454⟩,⟨Z799,(R u52 Z1830 52),Z2770,Z3757⟩,⟨Z1076,(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨Z444,Z1447,Z2372,Z3294⟩,⟨Z704,(R u91 Z1598 91),(R (R Z2591 u116 116) u122 122),Z3545⟩,⟨Z865,(R u101 Z1901 101),Z2797,Z3823⟩,⟨(R u7 Z1137 7),Z2217,(R u121 Z3037 121),(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1151,Z2251,Z3105⟩,⟨(R u90 (R u66 Z480 66) 90),Z1473,Z2380,Z3305⟩,⟨(R u7 Z719 7),Z1611,Z2606,Z3596⟩,⟨(R u90 (R u66 Z904 66) 90),(R u37 Z1908 37),Z2804,Z3830⟩⟩,⟨⟨(R u66 Z182 66),Z1196,(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨Z547,Z1516,Z2418,Z3352⟩,⟨Z754,Z1712,(R u52 Z2659 52),Z3661⟩,⟨(R u52 Z977 52),Z2028,Z2843,Z3881⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1223,Z2333,(R Z3209 u122 122)⟩,⟨(R Z597 u92 92),(R u90 Z1544 90),Z2465,Z3430⟩,⟨Z780,Z1773,(R u101 Z2742 101),Z3716⟩,⟨Z1028,(R u57 Z2067 57),Z2901,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2358,Z3252⟩,⟨Z663,(R u91 Z1584 91),(R u121 Z2519 121),Z3477⟩,⟨Z804,Z1849,Z2783,Z3763⟩,⟨Z1098,Z2150,(R u121 Z2935 121),Z1098⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u71 Z1167 71),Z2258,(R u57 Z3112 57)⟩,⟨(R u90 Z485 90),(R Z1496 u89 89),Z2388,(R Z3315 u124 124)⟩,⟨(R u7 Z725 7),(R Z1628 u64 64),(R Z2641 u116 116),Z3614⟩,⟨(R u90 Z908 90),(R u37 Z1913 37),Z2813,Z3854⟩⟩,⟨⟨Z247,Z1202,(R u101 Z2307 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z558,Z1528,Z2427,Z3373⟩,⟨Z764,(R (R Z1734 u2 2) u33 33),Z2700,Z3670⟩,⟨(R u52 Z989 52),(R Z2034 u39 39),(R Z2858 u103 103),Z3939⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1227,Z2340,Z3230⟩,⟨Z605,Z1555,Z2483,Z3437⟩,⟨Z790,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2758,Z3724⟩,⟨Z1038,(R u121 Z2093 121),Z2909,Z4077⟩⟩,⟨⟨(R u71 Z369 71),(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2365,Z3259⟩,⟨Z676,Z1589,(R u52 Z2553 52),Z3515⟩,⟨Z809,(R Z1868 u116 116),Z2790,Z3784⟩,⟨Z1116,(R Z2168 u122 122),(R u121 Z2942 121),Z1116⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1175 71),Z2267,(R u57 Z3123 57)⟩,⟨Z497,Z1502,Z2401,Z3321⟩,⟨(R u71 Z739 71),(R Z1632 u64 64),(R Z2645 u116 116),Z3618⟩,⟨Z930,(R u101 Z1936 101),Z2824,Z3873⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1212,(R u101 Z2316 101),(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z570 u44 44),Z1534,Z2435,Z3385⟩,⟨Z771,(R u66 Z1751 66),(R u37 Z2716 37),Z3692⟩,⟨(R Z1017 u92 92),Z2052,(R u52 Z2878 52),Z3974⟩⟩,⟨⟨(R u7 Z338 7),Z1231,Z2344,(R Z3234 u64 64)⟩,⟨Z628,Z1563,Z2487,Z3446⟩,⟨Z796,Z1819,Z2766,Z3753⟩,⟨Z1058,Z2117,(R u57 Z2921 57),Z4145⟩⟩,⟨⟨(R u1 Z398 1),(R u91 (R Z1393 u89 89) 91),Z2369,Z3263⟩,⟨Z701,Z1594,Z2586,Z3531⟩,⟨(R u1 Z828 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2794,Z3806⟩,⟨Z1128,(R Z2192 u44 44),(R u57 Z3011 57),Z1128⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1187,(R Z2274 u124 124),(R u121 Z3137 121)⟩,⟨(R u91 Z529 91),Z1509,Z2411,Z3327⟩,⟨(R u71 Z746 71),(R Z1654 u92 92),(R u52 Z2651 52),Z3633⟩,⟨(R u91 Z952 91),(R u101 Z1941 101),Z2834,Z3877⟩⟩,⟨⟨Z288,Z1219,Z2325,Z3204⟩,⟨Z579,(R u90 Z1539 90),(R (R Z2460 u44 44) u64 64),Z3397⟩,⟨Z775,Z1755,(R u101 Z2734 101),Z3710⟩,⟨(R (R Z1021 u92 92) u116 116),Z2056,Z2889,Z4002⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1254 57),Z2348,Z3239⟩,⟨(R (R Z651 u69 69) u73 73),(R u91 Z1580 91),(R u57 Z2497 57),Z3458⟩,⟨Z800,Z1831,Z2771,Z3758⟩,⟨Z1079,(R (R Z2143 u44 44) u58 58),(R u57 Z2925 57),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨Z447,Z1469,Z2373,Z3298⟩,⟨Z705,Z1603,(R Z2592 u122 122),Z3550⟩,⟨Z871,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2798,Z3824⟩,⟨(R u7 Z1139 7),Z2219,(R u121 (R u91 Z3038 91) 121),(R u7 Z1139 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
