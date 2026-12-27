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
private def s2461407 : Store4 := (node (node (node (node (node (lf 286739) (lf 175926021586976) (lf 132507057823917) (lf 117661166649416)) (node (lf 1269787) (lf 132505178579089) (lf 2023639) (lf 1269787)) (node (lf 1417381) (lf 53332555767837) (lf 3227907) (lf 1417381)) (node (lf 925745) (lf 15772459235) (lf 3342667) (lf 925745))) (node (node (lf 1207006484530069517) (lf 179226167279687) (lf 69826438291503) (lf 1207006484530069517)) (node (lf 85837127663781805736280084) (lf 1531274456545771540) (lf 17114816731) (lf 85837127663781805736280084)) (node (lf 32438613270563) (lf 123709890928797) (lf 3490065) (lf 32438613270563)) (node (lf 94905178124558541550665754) (lf 1108016365720846534) (lf 3318163) (lf 94905178124558541550665754))) (node (node (lf 5435957257) (lf 1925339) (lf 141303419363505) (lf 5435957257)) (node (lf 14966595743) (lf 9076770979996205891734) (lf 1153060609606779068) (lf 14966595743)) (node (lf 90673421238059478307651596) (lf 12913288357932669026334) (lf 3522845) (lf 90673421238059478307651596)) (node (lf 8389107741) (lf 7449976939) (lf 3285391) (lf 8389107741))) (node (node (lf 1286293) (lf 14832738445) (lf 2056439) (lf 1286293)) (node (lf 270353) (lf 16846135515) (lf 140203773386943) (lf 270353)) (node (lf 7449600047) (lf 1585320401457250336) (lf 3326271) (lf 7449600047)) (node (lf 8523341883) (lf 68727060930661) (lf 3473789) (lf 8523341883)))) (node (node (node (lf 1613961) (lf 55531042086981) (lf 139104127590605) (lf 138552827412566)) (node (lf 10404368998033204142098) (lf 1008921229187940496) (lf 8389615707) (lf 10404368998033204142098)) (node (lf 1368103) (lf 68725718556749) (lf 3350935) (lf 1368103)) (node (lf 97318457409680) (lf 6778560549) (lf 3375445) (lf 97318457409680))) (node (node (lf 112711552966797) (lf 15436677319) (lf 140203907735787) (lf 112711552966797)) (node (lf 8117288054694580748428) (lf 990910679573217428) (lf 2072701) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 139103053717709) (lf 3326231) (lf 102816082665643)) (node (lf 1126004373065261226) (lf 1108016365720617126) (lf 3440993) (lf 1126004373065261226))) (node (node (lf 10805715085) (lf 6241787981) (lf 9445818464107209818288) (lf 10805715085)) (node (lf 14966841503) (lf 119311441764553) (lf 69826975096895) (lf 14966841503)) (node (lf 8707709976289488486564) (lf 140202833862871) (lf 3424553) (lf 8707709976289488486564)) (node (lf 16980091067) (lf 16040960235) (lf 3457393) (lf 16980091067))) (node (node (lf 2080563219) (lf 53331750395977) (lf 2056403) (lf 2080563219)) (node (lf 123705863954589) (lf 14967070875) (lf 9445881521099197104318) (lf 123705863954589)) (node (lf 11745452199) (lf 123710025179345) (lf 3440961) (lf 11745452199)) (node (lf 11732696719070832476190) (lf 68726792429645) (lf 3383707) (lf 11732696719070832476190)))) (node (node (node (lf 1613989) (lf 125907840344261) (lf 8855504637150434525356) (lf 1966192)) (node (lf 102265185861787) (lf 5704933395) (lf 8523833403) (lf 102265185861787)) (node (lf 15436464295) (lf 105180088500219139439820828) (lf 3244301) (lf 15436464295)) (node (lf 3959840803) (lf 129757741858980) (lf 3359063) (lf 3959840803))) (node (node (lf 1302673) (lf 4899528773) (lf 140203773485287) (lf 1302673)) (node (lf 8117414157133615890572) (lf 1761367) (lf 14020088513050138345532) (lf 8117414157133615890572)) (node (lf 128655344124075) (lf 1826911) (lf 3490073) (lf 128655344124075)) (node (lf 1548349) (lf 843877) (lf 3391845) (lf 1548349))) (node (node (lf 14027202705) (lf 5167947789) (lf 974931) (lf 14027202705)) (node (lf 270367) (lf 119311374647496) (lf 14093884496544902398014) (lf 270367)) (node (lf 1433647) (lf 140202699579551) (lf 3440941) (lf 1433647)) (node (lf 12684992669) (lf 16040943843) (lf 3252619) (lf 12684992669))) (node (node (lf 14429708439) (lf 53331750363153) (lf 8523800679) (lf 14429708439)) (node (lf 123156108132496) (lf 53332555817045) (lf 141304359002337) (lf 123156108132496)) (node (lf 16040452263) (lf 9445746396616225063072) (lf 3547567) (lf 16040452263)) (node (lf 17114325167) (lf 132507057873125) (lf 3539327) (lf 17114325167)))) (node (node (node (lf 1155085) (lf 125908377247941) (lf 69826572574823) (lf 1155085)) (node (lf 51129237069845) (lf 119861130461395) (lf 16980599019) (lf 51129237069845)) (node (lf 1333091880531165192) (lf 139103053766869) (lf 3244303) (lf 1333091880531165192)) (node (lf 12617810068) (lf 1892455) (lf 3391835) (lf 12617810068))) (node (node (lf 1187857) (lf 936859236700815496) (lf 1974385) (lf 1187857)) (node (lf 4228112407) (lf 12618104419007622332438) (lf 141304224653501) (lf 4228112407)) (node (lf 59926672416781) (lf 53332690001951) (lf 3277083) (lf 59926672416781)) (node (lf 33539064438813) (lf 925797) (lf 3391851) (lf 33539064438813))) (node (node (lf 1220629) (lf 14832771277) (lf 1007667) (lf 1220629)) (node (lf 6509830173) (lf 6376104027) (lf 141304358985967) (lf 6509830173)) (node (lf 7449485359) (lf 1843297) (lf 3195197) (lf 7449485359)) (node (lf 1135011022429847708) (lf 68727060930667) (lf 3375485) (lf 1135011022429847708))) (node (node (lf 153933775552532) (lf 123709085556937) (lf 17114783959) (lf 153933775552532)) (node (lf 87650737709102135901454371) (lf 51133398294557) (lf 141304291786976) (lf 87650737709102135901454371)) (node (lf 401453) (lf 7181492323) (lf 3162443) (lf 401453)) (node (lf 1441185969645944864) (lf 130307900350637) (lf 1409068) (lf 1441185969645944864))))) (node (node (node (node (lf 17314365458) (lf 175925887369248) (lf 139104396091597) (lf 1638472)) (node (lf 32437673631771) (lf 132506252353737) (lf 2056315) (lf 32437673631771)) (node (lf 15369347237) (lf 68725987057741) (lf 3252619) (lf 15369347237)) (node (lf 7583703057) (lf 15772475619) (lf 3178833) (lf 7583703057))) (node (node (lf 95118293082253) (lf 179227241021511) (lf 13503521126143666995246) (lf 95118293082253)) (node (lf 85837127663781805736280076) (lf 1531270608053633044) (lf 17114816699) (lf 85837127663781805736280076)) (node (lf 58827831877675) (lf 139103322218701) (lf 3211543) (lf 58827831877675)) (node (lf 94905178124558541550600218) (lf 1108016365720846502) (lf 3342687) (lf 94905178124558541550600218))) (node (node (lf 5436088337) (lf 15705260236) (lf 1153054011731837136) (lf 5436088337)) (node (lf 10671579287) (lf 9076798002144061472918) (lf 1139548160517701820) (lf 10671579287)) (node (lf 90673421238059478307602444) (lf 12913288357382577635358) (lf 3359011) (lf 90673421238059478307602444)) (node (lf 11658900734477227884572) (lf 7315742763) (lf 3309935) (lf 11658900734477227884572))) (node (node (lf 14295474325) (lf 15906480269) (lf 2023651) (lf 14295474325)) (node (lf 6509830161) (lf 14832853147) (lf 9445881521099734106334) (lf 6509830161)) (node (lf 11879702695) (lf 1585320401323032608) (lf 3350935) (lf 11879702695)) (node (lf 8523341871) (lf 62129722662957) (lf 3506557) (lf 8523341871)))) (node (node (node (lf 1220749) (lf 1459212463857270853) (lf 139104127590573) (lf 1835104)) (node (lf 10404369013426501148690) (lf 1728595) (lf 8389615675) (lf 10404369013426501148690)) (node (lf 6912532515) (lf 51132995575837) (lf 3547567) (lf 6912532515)) (node (lf 131953275027628) (lf 13134568224772871192612) (lf 3391829) (lf 131953275027628))) (node (node (lf 253969) (lf 15436792007) (lf 140203907735783) (lf 253969)) (node (lf 8117414157133615939732) (lf 972894631594852500) (lf 1711436586065690716) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 139103053717661) (lf 3375385) (lf 129205167038635)) (node (lf 1126004373065261210) (lf 9076870067985174806694) (lf 3490145) (lf 1126004373065261210))) (node (node (lf 11879456909) (lf 7315529805) (lf 1153054011731607728) (lf 11879456909)) (node (lf 1318945) (lf 123709622509769) (lf 69826438225983) (lf 1318945)) (node (lf 8707655931444491223180) (lf 140202833862815) (lf 3522857) (lf 8707655931444491223180)) (node (lf 103916399599773) (lf 15906726115) (lf 3482023) (lf 103916399599773))) (node (node (lf 5838659603) (lf 62128917192781) (lf 1859795) (lf 5838659603)) (node (lf 123705863938193) (lf 14698569883) (lf 9445881518900173848766) (lf 123705863938193)) (node (lf 12819226795) (lf 9445746397716005191888) (lf 3473729) (lf 12819226795)) (node (lf 12819325103) (lf 68726792429613) (lf 3408255) (lf 12819325103)))) (node (node (node (lf 1122313) (lf 125908377215173) (lf 9298240007368015970476) (lf 2064508)) (node (lf 119857371906203) (lf 14430150867) (lf 8255266875) (lf 119857371906203)) (node (lf 3288637449) (lf 123709890978005) (lf 3326221) (lf 3288637449)) (node (lf 3959840787) (lf 125909249589412) (lf 3408215) (lf 3959840787))) (node (node (lf 1433745) (lf 44535120437257) (lf 1080995317913796782) (lf 1433745)) (node (lf 1302559) (lf 12618104422856248672326) (lf 1711436585126035516) (lf 1302559)) (node (lf 1417261) (lf 53332690034775) (lf 3522841) (lf 1417261)) (node (lf 4094124077) (lf 925799) (lf 3424613) (lf 4094124077))) (node (node (lf 7674638256168252833928) (lf 7315628109) (lf 974899) (lf 7674638256168252833928)) (node (lf 6509830175) (lf 123159866687688) (lf 14093884496544365527102) (lf 6509830175)) (node (lf 3288719403) (lf 1008928926708973726) (lf 3457325) (lf 3288719403)) (node (lf 16980091053) (lf 16040943787) (lf 3449251) (lf 16980091053))) (node (node (lf 14362591383) (lf 62128917192721) (lf 8523800663) (lf 14362591383)) (node (lf 123156108116112) (lf 68725987057755) (lf 141304358904033) (lf 123156108116112)) (node (lf 1450033) (lf 1859683) (lf 3178821) (lf 1450033)) (node (lf 17114325151) (lf 139104396091627) (lf 117658213859356) (lf 17114325151)))) (node (node (node (lf 24740957921293) (lf 15369609413) (lf 69826572574767) (lf 24740957921293)) (node (lf 51129237020685) (lf 1744981) (lf 16980599003) (lf 51129237020685)) (node (lf 1400875) (lf 139103053766813) (lf 3260687) (lf 1400875)) (node (lf 135252682260630) (lf 108203214782563297027211302) (lf 3490139) (lf 135252682260630))) (node (node (lf 1140957193) (lf 972891882211819656) (lf 13577312605488510795824) (lf 1140957193)) (node (lf 6375596055) (lf 9076798002144061571270) (lf 139104127525053) (lf 6375596055)) (node (lf 90671650296583557193433100) (lf 69825498701855) (lf 3326235) (lf 90671650296583557193433100)) (node (lf 68723570860061) (lf 827465) (lf 3506539) (lf 68723570860061))) (node (node (lf 1946329107) (lf 15906513101) (lf 811091) (lf 1946329107)) (node (lf 2214830097) (lf 104576584825608357357961242) (lf 140204578824415) (lf 2214830097)) (node (lf 4228243499) (lf 1585320401457348688) (lf 3277117) (lf 4228243499)) (node (lf 1564735) (lf 68726792478821) (lf 3391869) (lf 1564735))) (node (node (lf 153933104447496) (lf 132505178579145) (lf 2089207) (lf 153933104447496)) (node (lf 1351717) (lf 68725718605853) (lf 141304157569248) (lf 1351717)) (node (lf 3288702993) (lf 6913024035) (lf 3195211) (lf 3288702993)) (node (lf 175926021685296) (lf 139104127639725) (lf 117660227125306) (lf 175926021685296))))) (node (node (node (node (lf 1220745) (lf 1613893) (lf 139104396091565) (lf 1736788)) (node (lf 32437539397651) (lf 132505178546321) (lf 8523849851) (lf 32437539397651)) (node (lf 15369347237) (lf 53332555702301) (lf 3285391) (lf 15369347237)) (node (lf 132503030849709) (lf 128658297356515) (lf 3211601) (lf 132503030849709))) (node (node (lf 112710479126669) (lf 127008023060679) (lf 13503584177088541540398) (lf 112710479126669)) (node (lf 85837127663781805736230924) (lf 1531274456545656852) (lf 16846250171) (lf 85837127663781805736230924)) (node (lf 58827831894059) (lf 123709890863261) (lf 3227927) (lf 58827831894059)) (node (lf 94905178124557991190806554) (lf 1071983720075411622) (lf 3375457) (lf 94905178124557991190806554))) (node (node (lf 5436219409) (lf 1679437) (lf 1153054011731837104) (lf 5436219409)) (node (lf 12819095707) (lf 9076798001593970114710) (lf 1153060608667254972) (lf 12819095707)) (node (lf 103915728511147) (lf 123710025195735) (lf 3227943) (lf 103915728511147)) (node (lf 12685107373) (lf 7449960491) (lf 3342703) (lf 12685107373))) (node (node (lf 1745045) (lf 8707854109071898083468) (lf 2023635) (lf 1745045)) (node (lf 794657) (lf 14967070931) (lf 9445881521099734106302) (lf 794657)) (node (lf 12819243183) (lf 123710025212121) (lf 3375425) (lf 12819243183)) (node (lf 8523341855) (lf 68727060930637) (lf 3539325) (lf 8523341855)))) (node (node (node (lf 1351821) (lf 1459221259950293061) (lf 130307497500845) (lf 1867876)) (node (lf 102815008792731) (lf 5839167571) (lf 8523833451) (lf 102815008792731)) (node (lf 1324114368627269666) (lf 68725718556701) (lf 3178765) (lf 1324114368627269666)) (node (lf 131953275027600) (lf 130307497681093) (lf 3424597) (lf 131953275027600))) (node (node (lf 385041) (lf 1646665) (lf 132507192058031) (lf 385041)) (node (lf 8117414157133615939724) (lf 990909030104334484) (lf 1711436586065690684) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 139103053652125) (lf 3408153) (lf 129205167055019)) (node (lf 1126003273486385306) (lf 7584145509) (lf 3514795) (lf 1126003273486385306))) (node (node (lf 11879587985) (lf 5436448781) (lf 1153054011597390000) (lf 11879587985)) (node (lf 2214846493) (lf 123709622493385) (lf 14093884496544902529118) (lf 2214846493)) (node (lf 8707709976289488486540) (lf 140202699612375) (lf 3375405) (lf 8707709976289488486540)) (node (lf 139100906021037) (lf 16846266603) (lf 3359091) (lf 139100906021037))) (node (node (lf 5838725143) (lf 53331750395921) (lf 137455464104146) (lf 5838725143)) (node (lf 88521290514576) (lf 9224371956933029675162) (lf 9408965512754617893054) (lf 88521290514576)) (node (lf 16040452267) (lf 9445746397716005191840) (lf 3506497) (lf 16040452267)) (node (lf 12819325087) (lf 59930162339885) (lf 3441023) (lf 12819325087)))) (node (node (node (lf 139273) (lf 14295834821) (lf 1957999) (lf 2080894)) (node (lf 119859250970779) (lf 14698586323) (lf 8255135803) (lf 119859250970779)) (node (lf 303113) (lf 139103322218715) (lf 3162383) (lf 303113)) (node (lf 1548437) (lf 1062975421309026468) (lf 3539287) (lf 1548437))) (node (node (lf 1433759) (lf 119311039013063) (lf 1144046262788374702) (lf 1433759)) (node (lf 2080595991) (lf 12617996332616565440534) (lf 141304224768237) (lf 2080595991)) (node (lf 26941055131661) (lf 69825498701915) (lf 3195163) (lf 26941055131661)) (node (lf 4094124061) (lf 843849) (lf 3359079) (lf 4094124061))) (node (node (lf 1543675923) (lf 7315496973) (lf 1007715) (lf 1543675923)) (node (lf 2214830097) (lf 123159866671304) (lf 14093884494345342271550) (lf 2214830097)) (node (lf 3288719399) (lf 1144037465621479582) (lf 3522861) (lf 3288719399)) (node (lf 16980091037) (lf 9224444023324234498218) (lf 3187075) (lf 16980091037))) (node (node (lf 2214780949) (lf 12396644407632368042000) (lf 7986798679) (lf 2214780949)) (node (lf 2886000675) (lf 53332555816989) (lf 141304224686305) (lf 2886000675)) (node (lf 3288719405) (lf 7181475939) (lf 3227973) (lf 3288719405)) (node (lf 4228358177) (lf 132507057873069) (lf 1277980) (lf 4228358177)))) (node (node (node (lf 42334217805837) (lf 15369674949) (lf 69826438324327) (lf 42334217805837)) (node (lf 85835946946058649289785356) (lf 51132995510293) (lf 16980598971) (lf 85835946946058649289785356)) (node (lf 25841543503907) (lf 123709890928845) (lf 3293455) (lf 25841543503907)) (node (lf 1531963) (lf 131407143526567) (lf 3277149) (lf 1531963))) (node (node (lf 5435957261) (lf 876621) (lf 141303419363565) (lf 5435957261)) (node (lf 10805829787) (lf 8191327264458147414166) (lf 1153060609606910172) (lf 10805829787)) (node (lf 90673421238059478307651620) (lf 69825364451415) (lf 3391773) (lf 90673421238059478307651620)) (node (lf 4094009373) (lf 925769) (lf 3539307) (lf 4094009373))) (node (node (lf 5704425491) (lf 14832738501) (lf 679987) (lf 5704425491)) (node (lf 53328528777233) (lf 14967087323) (lf 140204578824383) (lf 53328528777233)) (node (lf 7449468971) (lf 12986944728738600452128) (lf 3326269) (lf 7449468971)) (node (lf 4228341807) (lf 59930565189677) (lf 3416479) (lf 4228341807))) (node (node (lf 153933775552520) (lf 132506252353741) (lf 16577781975) (lf 153933775552520)) (node (lf 3020202019) (lf 53332555767885) (lf 3187075) (lf 3020202019)) (node (lf 7583703085) (lf 7181459491) (lf 3244363) (lf 7583703085)) (node (lf 175926021685280) (lf 139104396091621) (lf 1523770) (lf 175926021685280))))) (node (node (node (node (lf 1351817) (lf 55531042054213) (lf 132507057627309) (lf 1753174)) (node (lf 50031738724379) (lf 132506252353681) (lf 8389615723) (lf 50031738724379)) (node (lf 1876133) (lf 68725987057693) (lf 3326211) (lf 1876133)) (node (lf 132503030833297) (lf 1876069) (lf 3342673) (lf 132503030833297))) (node (node (lf 11611119757) (lf 14362935495) (lf 132507192090855) (lf 11611119757)) (node (lf 121506572230805) (lf 990910679573217476) (lf 16846119099) (lf 121506572230805)) (node (lf 58827831861283) (lf 139103322218653) (lf 3277079) (lf 58827831861283)) (node (lf 105016045559963) (lf 1108012517094375590) (lf 3408225) (lf 105016045559963))) (node (node (lf 82209907429036952849055752) (lf 5436448837) (lf 1085498367919390896) (lf 82209907429036952849055752)) (node (lf 14966579355) (lf 123709622509781) (lf 2089087) (lf 14966579355)) (node (lf 103915728511117) (lf 140202833862875) (lf 3408169) (lf 103915728511117)) (node (lf 12685107357) (lf 109412288176133265261609002) (lf 3408241) (lf 12685107357))) (node (node (lf 1237015) (lf 1712209) (lf 2056419) (lf 1237015)) (node (lf 6509830161) (lf 16846151899) (lf 9445881521099733975230) (lf 6509830161)) (node (lf 16040468655) (lf 123710025212113) (lf 3408193) (lf 16040468655)) (node (lf 69823216705583) (lf 68727060930605) (lf 3359103) (lf 69823216705583)))) (node (node (node (lf 1613973) (lf 117111747322053) (lf 139104127393965) (lf 1884262)) (node (lf 120409073885339) (lf 6107603027) (lf 8523833435) (lf 120409073885339)) (node (lf 15503581351) (lf 68725718491165) (lf 3195149) (lf 15503581351)) (node (lf 131953275011216) (lf 129757741859012) (lf 3539285) (lf 131953275011216))) (node (node (lf 148437157003280) (lf 44535120453701) (lf 140203907735727) (lf 148437157003280)) (node (lf 8117414155484147122316) (lf 990910679573102740) (lf 1711436586065559612) (lf 8117414155484147122316)) (node (lf 128654538801323) (lf 8265136760400524181660) (lf 3424537) (lf 128654538801323)) (node (lf 1126004372998013082) (lf 6913040457) (lf 3539297) (lf 1126004372998013082))) (node (node (lf 14027071633) (lf 6241755205) (lf 1007735) (lf 14027071633)) (node (lf 2214846493) (lf 123159866687700) (lf 14093884496544902529086) (lf 2214846493)) (node (lf 8707709976289488437388) (lf 140202699612319) (lf 3391789) (lf 8707709976289488437388)) (node (lf 139100906021021) (lf 15906726059) (lf 3391859) (lf 139100906021021))) (node (node (lf 1252047977422446610) (lf 62128917192777) (lf 2023543) (lf 1252047977422446610)) (node (lf 123156108132508) (lf 1810525) (lf 141304359002353) (lf 123156108132508)) (node (lf 12819226791) (lf 9445746397716005126304) (lf 3522881) (lf 12819226791)) (node (lf 17114325179) (lf 68726792233005) (lf 3506559) (lf 17114325179)))) (node (node (node (lf 598025) (lf 15369576645) (lf 69826572574827) (lf 598025)) (node (lf 1286173) (lf 14698602707) (lf 17114833147) (lf 1286173)) (node (lf 401417) (lf 123709890977949) (lf 3211535) (lf 401417)) (node (lf 12684927125) (lf 129757741613220) (lf 3359067) (lf 12684927125))) (node (node (lf 11678236816) (lf 972891882211819716) (lf 1144045712696983726) (lf 11678236816)) (node (lf 4228112411) (lf 12618104422856248672278) (lf 139105067180221) (lf 4228112411)) (node (lf 33538393350181) (lf 69825498701911) (lf 3244315) (lf 33538393350181)) (node (lf 8389107771) (lf 7584129097) (lf 3359083) (lf 8389107771))) (node (node (lf 1812127763) (lf 14027432133) (lf 1007699) (lf 1812127763)) (node (lf 270365) (lf 1794139) (lf 115457101795695841518534718) (lf 270365)) (node (lf 4228259887) (lf 1144037465621446814) (lf 3359035) (lf 4228259887)) (node (lf 139100905906333) (lf 1941613) (lf 3219847) (lf 139100905906333))) (node (node (lf 2214780937) (lf 12396716465226405969936) (lf 17114783975) (lf 2214780937)) (node (lf 3422904355) (lf 68725718605909) (lf 141304291885280) (lf 3422904355)) (node (lf 401455) (lf 6778806307) (lf 3227975) (lf 401455)) (node (lf 4228259873) (lf 139104127639781) (lf 109962706092076) (lf 4228259873)))) (node (node (node (lf 1207006483456327693) (lf 1630279) (lf 69826438324271) (lf 1207006483456327693)) (node (lf 85837127537679366701088780) (lf 1531274456545771588) (lf 17114816747) (lf 85837127537679366701088780)) (node (lf 32438747504683) (lf 139103322218709) (lf 3326223) (lf 32438747504683)) (node (lf 94905178124558541550665770) (lf 131407143297191) (lf 3211615) (lf 94905178124558541550665770))) (node (node (lf 3288473609) (lf 181426532859980) (lf 132507192107217) (lf 3288473609)) (node (lf 12819112095) (lf 9076798002144061571222) (lf 1153060609606910140) (lf 12819112095)) (node (lf 90673421184014633310388236) (lf 12913153249393756520478) (lf 3440925) (lf 90673421184014633310388236)) (node (lf 8389107757) (lf 1925227) (lf 3211631) (lf 8389107757))) (node (node (lf 5704491029) (lf 15906611405) (lf 13651140118577370775602) (lf 5704491029)) (node (lf 6509830173) (lf 14832853203) (lf 140204578693311) (lf 6509830173)) (node (lf 4228243495) (lf 1585320401457348640) (lf 3277119) (lf 4228243495)) (node (lf 4228341791) (lf 68726792478765) (lf 3441021) (lf 4228341791))) (node (node (lf 153933775536136) (lf 123709085556881) (lf 2023655) (lf 153933775536136)) (node (lf 6778363941) (lf 68725987057749) (lf 3195139) (lf 6778363941)) (node (lf 401425) (lf 15504023779) (lf 3260747) (lf 401425)) (node (lf 1441185969645944864) (lf 132507057823949) (lf 138550948364346) (lf 1441185969645944864))))))
set_option maxRecDepth 524288 in
private def p2461407 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcd419d866a8baf0054071807e8bab11f41de83a1044a180a1bdc061033103e6090837b01f105ee0bd801b0285174614882a08b9f018405845cb84d619aa2e4c4c1098a126424d840f0485025604a80ac8b7b08941d085bb88d60aea2cec1790b3909be06c83010daa09bc29786f08b7318b403f4047803609c402345b788d20aa22d6c28709e60dc22d1c5090b45168625382ec8b370e042364279841e09e418e82648ac707bc25181a888c70ddc2df43a988d20aaa1d2c3a508c60ea2001c563000515862b185608abb158c2ae453b8ac614ea294c5630a51144e2b18512805f168401745458ba21512292c5d10a4915de2e885768ae3175c34e44ff8bae13fa2acc5d70ab1143e2eb850e8a2b175428a454b8ae2152a2aac5710aa9117e2ee845e8a43177429045198bba146228ec5ad0a39011e2d680468b33172c2e445978bd2165a16dc5e905b503e62f480f888bf173c22f43c78b760f1a2cbc5b7078d150e2de83c68a4316e41e342db8b2e0b6a28ec59b05b514662cc82da81f3150c07c40478a42011a017c51d005d145628a802e8a0f146401740038a0e000a315c1b90c5508ee277823a8cd307bc334470782da1c1a049c0a701251cbe23e82250741146e28d802e8d5b000c35685228cd311ec25184ec847f0cfc11f86690b3d13fe27f80028aaf17a42ab40bf809a02fa1cfc39f03351cb61a485cd85060b2c1b545bf8bd217320c2c187030a00da280c0890006140429b457b847e108c2bd85d70b7d1cae17082dd09cd1ca61a484ec8e4f174c257472583961c8e252812b03511c8621484e48e3f096412f84488e3b10041cb471b894a0f3c0d444658bd2046c2ab819e845f0d6c11782b2858710c427242bd857a119416145c1890a12ba28dc5c10a351c6617082e303551c5e215844a8e2b10a41fa84488d2711e41a482cb0d26139a389c22505751c4614682a08e1f1054267462584ba096411b44eb83e21892274c4eb08c213a215cc28d05711c361bf83a08e1710ac271470986fe0e0421b470787a604ba382c5df09551c0e24284d08aeb17442ba470188ee10ac1d042d3855a0abc14982d28dff122c37ec307095d16062c0823e8df707140cc46f98212066a37bc07d0c5a080a37ac11103351bce19082cd055d1bc62d4836286f30de41bd861c8ddf0bfc15046ed88ae0a82375c45d05411aa625885d38d520a82298c0d906c505960b285308a670f84256452f8ba614ba285c50b0a65145e28b802e82d700a4057863f029a1b240b4816b03351ba624b86148dcf00bc2c185d50a291b9608383948a93174c2a446e38206066236ac05f0da91b8633083628dbf09bc1b146dd836a19222bec57d047d192606b81fc8b1719242c546db81ca01e236cc3010daf081c15246d581b21b4e00b807e8da300a405846cf84220e3a2cec1b303f515fe2ce8505847e14142bf46cd8052053a365c16902611b2606180948d8f16b429846c5842e0e4a316c62d0a5d19d61bf847d0ce91b0e31b81fa8d83039433284ac8b2317a42c8409385c6024a2afc02f03d2146c2e0855e8d7f086415346bd86fe19f235dc49b071e0844121423b88521aea004c237001208ea35dc3f308851ae61a2829705751ade1f88381071d1ad623384e48d07125c34146b3841e0a9a358c3f30af11abe14280368af3100c1214167809a059c01b44fd89fa15e411f46ad8bae13fa062c4850959024606280908d57131426083f308061a2a079c46b074d03be077803101e5031e06382e906a9135614682b689a7135422784d288b3114c22c84d08d53177c2c6c5d30b191a9e04681ed03551a6609486988d4b154409f46a384260e3a350c46709851a7e11282c48d3b15ec11f469b838a06aa34cc1eb03511a5e2788695869211e4273469388d20afa348c32b05260aa2347c33709a11a360e784c08d17126c121468986fe0e3a343c10308160e4229ec5dd0a7903b61b58371018203b2342c49709791a0e21584e48d0312141f584ac8cff115c257439f873e13b229fc58d0ba614fa2a9c1430aa612b233ec213072505962d685e2817f059405f80368a83142c2a045538bc2172c2a945b18bba16c233dc405097d19e614682a28cef11e415f4675844a0e9a339c301054914d629185d70a6919c62b3854f8bba153a326c64d0b1518ee31d853c8b67174c2d9465187ee1942337c5e703fd19b632d85a48cd700bc11f85170cd3175c2bd466786561302332c6370405198e1af86618ada16ae2d685aa8bb70d7c2ed864d8bba169a2f3c64d0bcd197e10e82ac8cbb0c0406f835e8cb717a42f34659893a11b232bc37f0745195619b835e8ca7035c10146518812090a327c29508d919362f485648c970a4c15d46498bba14b2323c30d095d17362e6845e8c8b018c0cc451f838e0662284c02f0a12147a321c30706bd190620081030721188e31182a08c7f04c40a6463981ca18e231ec63703f918ee2ee85668c7307f425786378ace18d62ee85da8c670a1c1b74631852e18be04882ec8b6b17a42da462d8ba615a2315c0a1010a020c314c003005e13fc2eb85168c4f02940508021010a1444281c0030a03140c280456f8a1615ba312c1f3006d188e2b386218bba162a30fc05903311876001823f0a0217442be461b88f6138a30cc0eb01d200da182c26b060a0d8a30bc213054d) (q (ReplayFast.packedGroup 6 0x7240f085fc8f87039436940c3818601ca092c57d024a141a3e0c3470942139a37ec4850df91efe163831f07511d7625084790eb906e60dc81a08f7b1bb425547ad890e0f6c25642f585ea0cd41af476f86ea1dba17dc2fb0f591a0e27784770d051eee19684030985109e21383830e5d1abe38b80c90d5d1ee61a484f309c50326215847709c6032427247b784ce112a377c48707be12b233fc6350c420bfc33f86ee8f6b179c36a45958ade16523d9c0e50f630bfc1af466d89a219b41af44ff80ba13fa3d7c1d10c891eb624484ae8f5712bc256825305e615f219cc17f01ce080a199c339066619aa20dc215055d105e20d84170cd5176e2ed84ae8f53196c38147a787b619aa3d2c1fd0c5a01f206cc0d90c851e8e03f807d00ba01ba3cbc7970b4d1e860df81fa8d6b11dc21584f30d6a0eaa3cfc5150a1a007a326c64d053d1e76246879c854f0a4c153479d891e19aa3cdc38308d91e6618c82a88b9709cc2e5445b88b60e2a3cbc62105411e5607282008f27126425f458b81ae0a842c580788f1b005c3c6473d856e1cf403c4791852611b22e9c05f061a174c3bb478f8c6e12b20b7c16f02e2139213dc27b04c91e36297807e825f05a409740b78142029405b80210a1e145a3c5c4510e750ea6153800f055109761d4825d0b6d18a6036806b0c511c8625284f303de11ec39047898cca12ca025c04b01291e1e239833709991d1e23985910cb60acc3a384cc8e3b040c38e453b8342015c0cf81a10786022429d85808f0b017c06b86d28f030bfc3c084aa8ca7060432940cd81060334050478385fe1e0a31cc2ff0c711e0e24581b701ca060433284ae8013089400447818bbe1634152477f82f21b023bec2830ef710ac22147798802040c362445f804602c21bbc19106ee117a3bbc48b0376191a3bac429093e138a3b9c0610ee3041c0cc476f8afa0ddc281461f8206187a3b6c1790ed70394101476982ee078c0fd4767802e08323b2c41f099d15fe0bf80e104050c462bf83108ec702d40d0476186120f94255475f820206621bdc10303a20dea3aec29708d91a7e23e869e8eb7038428347578016053a3a8c1910b7d1d1600f81408e6f017430e42918522017415146f982020dea36ac0e503f91aee37484c08d5b0ff425e46a184fa0dba06ac01501aa01fa339c1db0df1173e00a80e100fd16760da80df03f915ce0f0859c8a530bc41af44fd8492091c15244638b0213f400185730322118c10644b78322140a16dc19109fd093e150824f05450b66147808705f20b6416d442d82ee07740fd43a18816130a16cc28f05b20a821c8c6ad00dd0b9628a85170ae613fc14882a10546093c10641e78922079c20d84ce822b1a841ca40698c2617f43028391022a184435581b103a607542fc85f502f2035c02f82030aca159c2b4865b0a9e188429786d30c0601a423384830932126c37484b70486078413d86cf0c1a0ec4221844d0c1e1054216818909a6133c19884510c661cec305406980be1aac0d884bd07ae0ff41f984030c1a090c07f82d7028604f40bd801d0242047c0918581000614240348078822b0e442fe8605022a119c24c849b0dd2090c17281d5096e17d40f080d700be1b742b4852f0da6180c367818c85cb18142fe8391022a126424d8243098a10240c641158982074c0ea85f5031a13040d880d700be12f41eb840907ee090c3aa8181040615a429786d30c0615ac2cc85670a9e159432d87570bf210e41bf846d052e0b94303807f00260e8430a84e709c607c42758415031610ec08a82670286006402943a183c212443a08473099e182c20a836d06de08d41d043918bfa18141c8861109ea13bc305861503c2173c2fc81790ea215942b385690ada196c29e852f0b561d0429485f503aa01840cc800d016114a60d980e500be0c0436a86db0bae028405283630106021400e827700de14a42c345cf81ca17f40e984050986126424d82430b9e17d40da805f06021b742b3856d0a7a18842d580a5054a0d8c00c820504ce09922e7c1d3098612642e74391872206361dc860c806b11cc3034031806a00c40c645cf8936090c01485ce872317f43a283910bf112e624c83f709850e4630286bb01f606043a885670c4206cc3ad84b903aa0e441cb85f506fe081402f860f0e6e185427886730c151d6e30286bb01f61d540cc837f001e0e4a3acc11b02811aee0c081b30d761d5e23d847f0c2a1cdc30746bb8d7612e41d9860f0ea70dfc39846bb877a180c3a984c308ce126435d475383021d442b4852f0ace153c0d983d7096a10241fb8143027a090c08f81230ea611b41bf87558766183a3a9c2d700320a5c1758607015a17d406b805f02f6007403c858100da14223a8c1b30b3a080c0f080e50c2a1d3e278860a8e8b074c3a2474d801e0e523a5c1e10db91d260ea84c086ab050c09e801f024613f428642c186aa0b023a3c21f082a0e823a2c40b0986119c398474383c6079428346d780be0c0436a852d0c421b5a3a0c49103c21a3a39fc3c908651cf62c8852a86ab01c41aa82ba8e77017c18082a08e73041c1c94217842e0e5a362c37f07211a7608386c4886b124434e43a787420e9c0b884348e6f12440f0873583f6179c34e473384ce0dba398c10707211a3e239868e8d3b11c420c84ce8bd3141c2bb82228bbb) (ReplayFast.packedGroup 6 0xaec2eb80150f52017408c81090cea042c1c842bd89fa01643b842bb84ee16142c185710a2a12343b2426d8bf20aec320838107ed095e072822d002e0b5403e806704ae0d7c26882ef090620bc2834257845a0cc419b8607057a08a40b5c6890a0d02ce072809709521b54100817302f205dc0bf826d05de0bf412b80b30676146c2ad81c3033a17e42ee8405104e20b41df849b048601840b542bb905e12e4233846908c2126c40482d50bee18043bc82ba816710e4254836104ee16142c185590a2a070c059819d00d203c401980490bf20bc420283bf0c7d095e13682ef04ae141e1dd860c84af08b400b84a907fa20bc2338483093a213c034804f04ad09b6072820102fe05dc0bc86d50a5210e404b84a901a60d7c1b1851b0a2a099c2ad8583038612442838277047a091c12587a3106a09b426785ed01ce18323d1c17307fa111c20a84cf0bd6188442682a48a0f0394100817f02ee141c2928337002e214c2f8850b0f45214e24884cf082a099c0bc81730bf21014223484f81ca08040b983fd109e1fda428c779106d213e07285f10a1601fc426c05910511fde2678415088d1da618d87f6850b017c296852f0a7a18842b480a5054a080c0fe87690afe09440bc80b6817b099c221400d801a001c05780b1050a02f407844098812130a346c49d0d191fd626787f509a10b96186828880030b94000806f066e19e4124820c841715d4105480d87f604ac0a4426b85fa09ac1b147f58676105a392c5af06c5103e24e81cf0e4a20340478243081e1fd2418c33b08b11e6624783351062134235ec1070d790e561c083948b670a543cc445b8bbe039e2d9858d08b60a7a069c33b01a501160738201008a0d8a415c1cf1055212e06f81bd03f9212606f81c103f909b62e584230af617141368508908f037c1838288908b105c3ce84ce8c9b19b41af84570c99210e1b1803d013d210619b865c907f1ac427c483d836e06fc2fe85f90df7040437d483b80761e7a343c04106c518f61bf86868513070431e85c084af0e3c12b8288907320bc32fc4690cbd20de419860e8f4305e43d0482b811e20aa1d2c109074920a60bc86e30bf10bae0e784c1097e1c6c1fb42af85d60a62008c011055d1d0e3b4882903fa1d0c10148358762183211bc213046d14a619a8528883b133c3e8841d0bb920ce1da86029037127440d483183ea0d7a417c4c309820ff427c482d88c2209a415c31b015505a60cd81a902d20442412c0df10491d0e0bf87429053033c06d8506874307341d042f186be09241788570904f1304261840509f1034e069835e8d131a241fe80110d89209618381c10bb516760f0859d0bcf179c3a0482388d20a5c3b1c6b1098514ee3b1853a9043039422782ff0c7213242ed46f18b1a099c378479b89321e6a003c007002208e2348c0630d2100d601a8614903f0bdc1aa42c3893e0b0a1fac5f9080e0fd4121440d87fe0fc412143f9881a0fe4121481d8ca21b1240dc1cd097d206610a82aa902f110c0288444902b0c741214333877e0cca339c1fb0ce60462409c7c104850b9e05a82e687ef0c6c1968242872b0fdc1ca44758c0e11d4307481189de1302407c1ef033520360e781aa854f0b1c10e82a690170c8c204868490131f8412148078852090a18cc4c10fce0c6412147b988561ee238ac715048520161918803862a090a400c4a308d90d4627584e709ca0d443ffc42f006d0aee11482ba8ffb05bc08847fb82fa1daa3fcc2930ff1086e206821b072d129e38c824284330dfc10c846d094a129c12147f18fe217e2333c1cf0ccd192e18c832904850e9e1bf84b9074d189621382250c96189416e82428ff30b2430b468b89321a2a3fbc29706b51fc62e48323062a090c29ac4990fb90b9e02b80890a6a01ba06ec60f0c0e1f5c3028603044a1fc432580dd05ce11b23fac49d098519d630786070c0619d4306432b8c0a17d4195861284930d7c12483608fe7149403747f188d60894164864b01ba0b7416047ef87ca12ca337c061004e02ba21ac66f086916ee08186fa875716ec1d547af82021eba28fc0630a3d1fb60df87a10c6e1a023f5c60d0c220f843094667893a199a3f4c4850d1d1f9e25f825f09811f9622784ac8d77185430584f30c21174602e85d088970c9c35d414d8052053212dc44b04b611123f1c229058908be11782ac8f7b040c3d7455387d603fc2a947a981c6005403e46ff8c4218d43de45a1894e023c0d5458b87e612fa24ac51b0a4e01ba20cc6d50f5215921adc08f0b4108be235838e84471ba418c84bc831f017c2c5404385fe121425785d90cb61e1c2c8828d08e60cdc15985df0b1a0a7c2f185ab045e1a3c0b084d501720d7c1ad80430a0e15dc11182470a2a160c20c82768317062c019818e85b3125416c42c188d60ea206ec4810581011e06e8046834b06440d241bb83761bfa07cc19101f11ee623c87b88d9f0dfc36747e187fe1b3a344c3fd0d11069624581210349162e186858a8fbf084c15547dd87f612fa3edc62d00f11f662b482008faf18141498606826304c40a546d980be1b62138c27101ce0d8a3eac29908d91f4e1f380c48fa311c40f18421099d1e5e06f83010f2d1f3e38384ec8f9b017c186872687270e4c02c87cb840a19e23e4c49d039206aa3e3c2ef09811e5e3cb835e8f8b))) (q (ReplayFast.packedGroup 6 0x44c24a807c820b01842fa40bd822e044c02287948003131c14d80008167040c2008641088e05240948708808314f42964001808202cc00080e502f2184c17f81bf0cca1702000c0e503c60794082805f0c26070437e867f0bbe159c29685a70b1a1d0c19c86530f0a1b6c2ba8525017a0002082c0e503c607940f0861305fe17d42fc85fd038e0184371860d01a617042f285e30ade16ac3b58339030202f2069c5f500c220f205ec5090b0e0bfc242852906c602f4335827707b6081c22d84aa817b0fa412387048167010427b80b30c2612140df86388167039405983010512184a059c0b301ca034c2b285670ada196c31a85ab0c26184424282ff099e12ac1b1841507ae02f2069c5f501661b540698613036e17f2069c79502ee05fc36a81b101ca04142f585ef0c6a16ac29481550c260bfc03084ab01a60d8c414824b0f4e1832082c19d0f2a05dc0bf86d502aa134419d851b0ab6070c072879502ee05fc268833b0a36149c267868f0daa06c40828061105218340ac82ff09a20cec19a87810dfe0eec10485a705760d8a082c2ff067605dc0bf80e500b2017403788290c1a04140acc3c107d21772082c4ab0bca142c0824155890a184a059c0e50302184c3ca848505fe15942b3866d0166196c31a83350ec21fd2096c07702310476196840881271f6c10040418c1601040ea85f503a617e43e2808b8602017c072808a808b15b42d580e5011e0112018c71901260cbc018825f029d045e07285d702fe14bc3ec40e78ad215b429785ab0d0e01fa059c18304e61b84100408f8676034c33685a70c421bb2022c3630a5215942b385690cb61884297807f054a1bb427e8044808301040f081db01660bbc18085fd0bea12743e482eb0986023c41f40b38166039402081e303ca07840ed85fd0f9202040bc80e70072045c2fa805f027d045e24e81a905d61a9c04784f9006e1eec096824281cf12740d4811b0f920204072811d027e17d4175808f09f21eec358824309860efc05381170332041c073860c827f06f4101863b0141047624e81a902361f24040805900be06642fa82eb011e13e43dd8107048618341df811701cf047410483ed06c6039c2d4411d848e093412586a4822f1774335879d06be0a3c28c85a6816701040f081db01660bbc18085fd0bf2103c2fa4105822e01f2059c0e50082078c0f281e103b617f42fc8723093a1f24413808105c60fdc19785f5048a1f9c02f84f9087202cc04fc09f01aa14b4297853d0b52210a04fc5090a2a161c28682770e4a1504010809e816708b436b88510c19010605985f50602017c0728041011706f442585650ace15a42b6865b0a7a188429785ab014a0a94376807f0a52034c1b182510036011611987f50575010607280450c2201042f8856f011501060228611016617d4180805f01ca04142b385690ada188429785ab0dda01fc29480d306c609ac2678041082d0416072808b83020802022c0b30bea0c0402f80e50872022c2f885eb0bde15bc28586210b56080403f82a501a60d8c02284fd046609dc2c181770a29022e21c80b30bea0c0402f80e50116159c2b4856d0c4214bc2d582a500fe14a40698363008213f4082408b8bf202cc2fa805f01ca08043a585fd093a209c04585af0a16045c03f408b8bea1d2c07282010602017c294865d1082034c1b180450662181c08e824504d2093427e832f0c0616242c782df0b6a142c2a08079013e019c02b808b0d3e14dc29c860f0aee146c3e8822102b2055422a839a823b0394180836304ce011406982010bf210140b981770f3a1fda082c233057502ce05984f90c2208f42fc817d012e039410085650ace15a42b6865b0a9e14bc2d5852904d6047417787490d1a131424185fd07ae1fd40d98104823b03942b685ab04d614a42b386210a9e159432d817d01a60d8c13988450fea120c24685d1097e16041eb85130006007c08e813e847b172429a83f6820b050c09e803b0246048439b807e81e712743b487628167025c07284a9016616942d7865b0ade1b54100817902ee05fc2fc80f30c06041417782fd104e095c1c384d0820b180c2fc840501ca10e404b84a9053a08f4082833106760cdc28d802f04da156c2e1860d0386124426783b10845041626884830c9a130c102820907ee18340828394853b17e420280970952095c33683870bba130c1df83f684af1244246848f038615742c040f381ca02cc2d7856f0402142c3e180591052141a059c0e50a5202cc2b285670ad2155c32d85b10a5e152412b860301e60bbc17e82bd0c1a0bc40bf85d7002a017414e81190ede0ec4084838b0c1e0f5c261846708c2120c38783a285e3180c21c82f106620cdc3038823070e130c41386b10bf21da417685fd010212440d981a3099e048c0ae85dc870f0cdc30384670906133c20e84150e5e183a178c36109a209dc24682f10b090af641784b908ce126c40440f38166159432d85690a5e095c07285290872034c1af836306620cdc079817902fe09b415d82470c1903ce059856901ca0d7c19b860706620d8c06985650cb614bc2a482570c0614a421c82bd0c1a091c15d80150f52046403383b10212183c23e822501e61a7a123c2470496039a15ec0b30ad203941af833706c6034c2b2865b0a5e152412b85670c4214a421c8387057a) (q (ReplayFast.packedGroup 6 0x3d606b86130f4215a42a4852f0ace18d42a781790c06005c3d2807f00aa03d2125c1bf0495091e301819d002e0cbc1d285f9048e16ec06b80590b7207f21d2c6030c0e089c2638035002e0cbc309848502f21e842b285670ad2196c2a786350a5e152438184cf067a1054138809b07370e7c2fa409b82f2035c37b807f00d6000c16984b3061e026c2c083c502810b4e1f783df0b0109c607e8119074a20da10cc183065e078c0f28603002e184c1d085f902f20e6c0df860b01ca1dac37b85650ad215b432d852f0b561f0c02c805507560ac42408293092a09c441b82ef04320b4a1d5c4850c06181c11383b50f0e183c14484150e190e6e19783a10bf2184c19a839f0bea0e6c24082a785260a9c13483a7894a166a1d0c0650b750e7e0e381070c890e6e0bc86030c0e005c30980d70dee080c03585670ad2153c31a852f0a9201fc07ac0c50b821bbc17d83ef0136160400180fd023203d409d41838c061814309832f066a060c2fa838f80c20e3a1c8c2f7051e1c9a1c7c1c70ee10e1e29d883100dd0dee16383a886a30eec30143398bea04043224335837e07040bd432f8a0e180a196c1c101a50c9e3d785f486170ffc1c742f1880e1132161c1bf07d61dfa134c313102908ce24e83a0845313d435641ed82e605e422684050bf107ae1c083f10d45079e0e9875e835b05e43f640db816a015c24a4093859608a2045c181011610e4263809308de114423880350c1e06b406d860b077a1e543018567044a188439d85f503aa0ee430683a70636029a06dc09308e2183c263803508e6022c254829b0466036c19380690c32043c1dc83bd0ce9073e0ea86f881b7024c263808b006a11c430782330bfa11bc2fa82070c06089416586b901570634053c1071039024e0d6800b0302022c254829b0eaa11fc05585fd0922024c05385f5064e01a406586190402043c2b2865b09a2133c19884150146089416583aa814f06b43aa80ab012617f4248800b0dba081c2b286030cb60b2c26884cf0662105405340938bfa124423f800b0302022c254829b0c0e024c2fa832700d2032c30c8201021e159432d84cf082a195c0c640938922060406b86dd036a017c04985650ace15a4036865b0a7a188429781e709a2133c06a833d039e105c1528251014902ae3aa808b0466022c0e4849d0eaa06b4005860701b607b40f58037058617d41938619098609a4055865100c220aa055c133093a0724261847f08720a6c03080b101560094157879b08210b0e0c080d700be08042b38621031a1f2c17840db811612743aa847f0536036a134c5f50bf2041422f41ad83c217f43aa808b035a08ce0e4847f031a0dfc083865903320a5c328874c835b1d5423f808b093a0a6c0ed80db8f920abc236837f0319022e21c82330c26113c229818102b217d406d85fd03c206dc04581fb0bf215942b385570c6a0684257808105de0b0a06dc4390466113c3098159033a036c045817b8bf2041437d40db887208cc227861302b20604238818d048e09a41f381bf0d81028e1de8602813b072424e80db0036027402c819901f605ec09d83d70236130c0d682ef0102028a04ec49d014a02741778081098606b41eb875885e30dfc39c41cf85f20c2c42241cb851e1472094c2c905e103ce0e5812881cf073c07940e381c6039a17ec47b073d0bc623e862485d711ec1a840bd89ea02f211ec1d7047907360e6880c85cb125c40842e389e61df216fc47b10010b0e0e8866e857b13c440542bb88f6203a14ec47705850a2623f860e84db01c401b412b81ae017c03c41298b4206a4094812b0c3209b4121408b837e05f4361808a846708cc309426d864a1b42119c6110466063424281590302002c1ac85f504d209b42b3863501160a161bd85f884db1e840fd81b7048d09a6307837f090a05642fa818103b607840f181e50bfa091c0e381bf01160f9c23f85a10bb217942f0856f0b3215fc284858704d20914121871b0e6109a61de82750876105426584170baa0a3c3a3860684af06fc0db824b8382091e2fc85fd020a16ea119c3b30c2108860b480c30d35086e06b805f012508261e583848063034401842078f0a18b43a5416581ae017c0b28044838703443ad418381ae0c34142878482ff09d421d416582ca01e20bbc0d705c905660e0865302ab18dc022414983021cd209fc3ad0c1904de0f081b50869045e358824302270c8c25e40bd8d560c8c18a82430d621e4a053c47d0b79027e27a8483092217f40e486ab097e0c54358408f875e1832045c1bf0fa501160e0864680870bdc257403181c2145a005c60b0003002c02186130002074c0ea85f9011617d2000c001001603ec0cc80590062045c07280bd011e011403f86d50f2a14ac296852f026e060432d86210b521e6437682a506c60d7c27e82bb0bf2184420e82070c1e1de4306400b83c217f426380010086076c0f181e501f6184c0e48199001600c61808104801703ec0e4819900b21f24040849d01ca002c2fc817901fe04fc30685f5014e20ba005c1c903321f24040849d053604cc41380610e320cbc0058245006210e410d8059020a183436b809e8087000402184850c7206c442380fb00f9010e00080fb008606c40e0807d820a0662021c1e503c6039417f80430b8217942ef856f0a1616342bf876b0ba2) (ReplayFast.packedGroup 6 0x1844001800101ae017c0fe85650ace15a4310852f00fe01e400a860b0f16002a00ac6210cb6017c11684c70596027c05e8607006a133c0e4828d0e2219e403585fd049e0be42318377083e005431440b18006181404586110002131c0ed81e10f8a17f405e87c90c16002c16780c708a211c404cc4c90c1e109c04c85f507ee039a04cc05f0f2d000e04c80010162084c30982570006182c14d814702521b542b2865b0fd21f5c03282aa8253000404c80b10c26095c001860b03c217f41d085f902f21dac2b38635071e17d41838128828f0264058861304ae000c3058001098e0b243038035066e106404c80b103c217f41cd80030c16026400082c90c0e0cdc058861304ae039418386430b4e18d4094c1a1096502c630680b10bf2184c001860b013204a44238326825302c42fc817701310316094860e8163184c001860b090a0b0a001c6130006095c0008099090a02c4062861102921af430740c5828a0b3414182370d4603141f88268828b0b34235838104d2185a058c1e10bfa184c0018257000202641668177073e17e42fa80d702f2080c2b38635016218441418237018a07ac13440c58ff21af411540b187ce12cc177861708d6041c33e40038c1a02c42fc8099018a0ce43098099016217e40bb81ad0bfa06dc0018001059a0a6c242874b0aca159c2ab865b0c6a06e42e082fb0f5a0c3c1d8857d0af605740d1819f010a12da062c0010c26121404c829b059a02c42fc8177035a17f40e885f50e96159432d81b9082a06dc2b38635018a0f5c2e082ef000618441418447028a051c13c82c1075211a414a83d5048506e626384cf09a611bc2388473006a0cc430787d70e25000e0c086c3000506b604c80b1016702cc2fc417783c217f4059c0650df502c630981ad0c2606fc34085e50ade026424281e10bfa06fc0bc85530406006406580d70bea018c19081c70161026630986050132095c059860b1042002a059c6130132181405981770bea0a14059825700021e842b38635018a06861eb80d3820e085a059c08b0c22121400084c703c217f41418257071e17d406b80450bca15bc101817302f217e40e280b28133181430980990c16002c0d08821108e034a0d0c00b0c160bfc07284850992209406985da81331814306809900020b2c302808b0c220a0c306800903070ec430740998c26060c04c83b10511060e0bb81ad02d717d42fc81d1020a1d7a04cc4c7006a181c1468485000208b40f081e503c617f419a87cd02f605e41d8868101fe17642f285910ade152c2bf82030bd20ae403380770ce5011e3b586710279005e02a85fc800712142994001808e026430580e500020ac43018003098e05ac19781830bfa078407b86dd036a15a400b852f0bf2187c36940f7853612a42fa832b01ed060e149849d105e192c24083a682d7026400186030c0a022c005861108e205ac30740478c060264305800300020ac40d881c90f8a074c0ea85fd0bf217d400bc84b0aca155c32d81830ad214bc2b6849101ca005c0bc86d3008e1bdc02d809a83071244041833b08b206e204dc49500de047c29182db033d026600180010562026c05e86110116026204dc00300020ac404c800303aa17d40e485fd040e180a04cc6050fae1efa02ac1e100a9000604c85fd065e131c01a8607000612a404d860b0002167430285f50656075407bc0631071026e001809b017a03d605186108137000c0ea85f5036202642fe81e101ae07f42b4852f00060cbc30180170f0a01fc3028059063e0ef4308865f045102661978607098e00d400184a9093a0264305800101ca0cdc302809b105e0bbc325832b06be16bc2b780f50402212c0b985f90206073207ac0e5066e0d7c2d7856f03b61c8c2fc81bd02f2080a04dc1c900050266001832f0c06072405e86110116181418f82330bf205f4083851f033217d402c80d7037a080c3c6856880ab1ed43a04003865e060c2fe8247000601542fc80990c2606dc0f086dd0ace18d41498613108e170430582ef06f5015612380030c26060c2fe8603013615cc2fa80630ad214bc2b386350aca196c2ab8293056206dc0f08017090a1bbc06285c104a60bbc15482c70c1603943e187ab05e61e9402a8525070d026e30981830bfa06dc0f080f48007091c14d8613030617f43018017065e131c3038035044e026c2fc800301331ef42fa4003836e078400b848501ae1b743d285650ace15a403585570cb618d42978703099e01fc19e8485018a170412983c1013216040d181a101ee000a04dc1b703c212140bc85730aca159c2b4865b0a9e18d429785490e821c0c267833d082a09c404d80c50b821bbc1298310848f184c0c185fd065e180c30282070bea091c1588285090a07840db8639040e15cc2b285670ad2155c32d86350a5e03142e086ef04a60bdc2c085710b3e06940688031067e047c22c819e834b06dc00b87a504320b9c0d24247830617f43018605040e17d419784c70c0e00d411382850c2612140c185fd03c206dc3018017065e05e42b985650ace15a432d86350a5e152438184cf018a1704377833d082a094c16982710ae2086401887d10c1e0a2438642198da6017400141838432060c0ce832f0c26180c125824709020a9c30583a50daa17e42b485bb0a5e01643e143a5865e184c0ce824b0736)))) (q (q (ReplayFast.packedGroup 6 0xa3403e83e702fa12b400d866480fb0d6435d861109ce13943e0842b085e10a41a5860f0c32090c01b827d064a00941b882d1076218341ff821104c900b62fc835909520ac434a80e701ba13cc20a83e702fa12b42f285e10ade166421d857f0dce0ecc1dc83bd0c1e183413a8431020e1b1412284128037122c0db84ad0bbe16342f2855501c200c4287801b028200b43a2401b8916048c09084ff003501ee04b807787721834083807c80eb10bc2148619006e090c19280250129017600085f50c16184402e80dd01020a340d7818f00ce0aec390812e80bb17d4305805f061a0374050853f0e21003619a800c80570c24058400d813a035c0bd809d03ee039407080d101ae0004063800d0562076c05e81ab0186185401583d707d6183423d875302d100ae05e819d0abe056c0af828d003e002437787e509660c242b8857d0056167c2ba854d0aa20d042c885490b1a0adc159807500ee19e408c83890462083200fc28d0bca177c28585550b1a050409e80ff01fa007c016c30904a20a7a00fc01f0a2215d4281805d00d619e43b3807a801b02f40ce855f02b605840ed860b0c2a03741f3809f00121bbc00685710b02161428987450a9e171c1de802c813f17842cc85e50aaa050404f843b077a093413a87450a26161a04fc0dd0c1500b6016816102fd027604f830d00be02dc04e402b833a076c0d4811b0282160428985610056007a073c60b0c0e11e439440c7838e17d204fc09f016e039c10185670c6a1bbc00485690a5e18842a780010bea071c05e80c681cf0c241f78788818f06740ed81a9023616040638561005700b401581e8818f1604063857c81bb1aec069c6950c0d031e2ba8513003e050409d83eb01fa0864281820d052102f62518614816f05e404f40b187de12ca04fc1db02f602c42b3809f02ae080a058c05f0089027e02a817a808b0c3429e86350142011404084830d3617e202ac30d00be015404ec2030ace188431a86ed00890156186805f00aa17942ef850b0a82163403f80a5054a00fc12880b680ab0c3402f804509661bb42c7850b0a8201fc052803f04aa02da026c16508ae063a021c67f0b4e1ec201ac48905ee072a00dc391049e19aa00bc5cf0c5a15fa00ac6e30c19003618487ee80131224021400389360c5411440018012000c000800d042600542fc840b03a6040c1ca864b0229005600080030012003400a860b01ca0a6c263801b01ee06f40bc82030ada16ac00b82ef0652192c32a868b0c0e1f5c240859a802f00040018009001a005430584c70ff220bc303849d002d006e00080030012003400a8213036207542fa804d07fa0e5c35181970702192c117401584260c7c16681450c2e0a5432886e4801b000c004829b09520004263800d0bea0cac00a801b0bf2075c11e882709f212d4345820f005209ea00dc00d0bea005400d860b000612a4004829b0656000426380350bfa06cc02a860705921a4201ac063093a199c353800b09f21ac414a85b306b60b241ab401b83aa000a00ac001001200342fa8063042a1bca006c60d002a000c004800d0bf201940f3400d8116182c06b800300120a6c00081bd006a027c0bc82030ada16ac00682ef0caa0272006c01b001a130a04fc60b0006002414d8001039217f402a809d8fae02660328818806b06f421c80d700060024000822d098e0b243038035066e16742fe817901fe080c2b285670ada196c29e854f0b5602741b082f504920d7c13b82ef0b0a002c2b883d7091a04f41e284cc81170ee4308404d8c16184426384f90116000c0c080d700120a6c000822d039201342fe8607026e120406e408b8006002400082c90c0e022c2fc81d30b92167432585fd07f6206a045c00900020b2430383370006060406b81bd009a194c02a856d0bfa16ac24e87c706bd013600187c5039207fc2f385fc80371ac414a83a8802b00040018009059a0c7c032841a801b11a4359868a801712740e484c280130004302808b0c22002400183fd01a50026302808b0c22000c00084c7001217d40ea80bd001611c4073803480130034302800101ae017c004860b00160c0422880c70de20a82004c001000618140458611001a026405e81c90bfa074c2fc80b10506031c0d8809f09ea017c06b80970c1a131c00a86070012183c02682ef06460c5425d8243077e04a40fc85650ace196c29e862109ae029406682d90842006c00e866a809b13d41b5837101da0d14019804d0d62112425e8499086d02c60d8828309ea035c19880b106d6159c25d81f9025305cc22640c7898e11c401a80090c1d02c6310853d06b2017c198836b05de0c8c18a8711019a02840528243010e00741df823e813307842fe81db0c0a022c30880030002131c3e287c9017a031c305800b08a211c404c8034802b022c3088003013e02f40d881c903a607542fe85f90bea017c06b828d000208b40bc81f90aca159c2b4862106ee14bc151824f05b204ac2e7806b0c52118c3b7811f07ba107c290400d8c0a022c3088003000200540d880b1017a002c167845108e2183c1128427025200342fa4129836202f430580e5037a1cec2fc858f080a15bc10081e7020205cc3ab40158c1a181404586110006000405880150bea075405e800b059e11c4073c60f044a109c006c3f700c200340cc40158116) (q (ReplayFast.packedGroup 6 0x1ba40d8847b00d213bc006809503ea182c30385f50c2206d40de85fd0bf209bc39186990c0600142d7850b0256019c0b4863d03190016180847b0cba0d8c198826709da10cc11281e7001e001411c40b987660ee4307863d0c19029e02380b1014e02be0d981cf0bf1029e2fe80470362000405886e903b6168423d80d50c220ecc1dc860f014e183204ac6e909e21a5c07b80c70be606d42fd4047812a011c05840ab88f61ff40cd406989ca1304395810a808f000437480ab030203f4278860b01ca1dac2b385690ada153c29785ab04d601a409580790dee17d402c81d50332011c07d87a90bfa07740ef883b015e130c1eb81430bf20ee400a40af85de0fdc199835e80d30a6c0ed80ab00021ba407e84f10c1606043b585670c420a3400680b9008e17f40ee80690e7617d2034c5fd08f6019c0cd856b0b3215bc158860b01ca06040ea80c105ae0c6c261806907ae02bc2768415087609cc2e5862909260df40938542815f025c174834f01e2012408280ae818315b42d5860b08f603042768171023610c4088411b8486046608e818c808f03940ce804681830cc41a9835f01821a9c177806881fb02ac0ed82b100021ba40c0847b09ce03f4305834b00e6045623d8115033503f600086e909ca03f42fa80d70ed61984070411580021ba40b787c1022a090c14e8110822b0af40c6410b8fce12fc1e4824281fb07543a484bf07920fda020c0e500be04ac02080b681f306a43e485a1011a01841a981e70f9d02ae00086e903b603f40338611000211ec374828d056213bc34180ab09ce11d42fa833101f103f623d819b0c2213bc34187fc81f3035c02f873c81ef07542254095812a181a076c4f1089502ae0ea80d4812b02c404a81db03ba02aa06ac4ef0f760b94272872b100d02ae00086e90d2e02ac0c0860b0ed603942b385690a7a14bc07385f500be0c0409580a101aa036a073c18d03aa1dca070c4e706620d7c32e82ef01bb1d242fa40ab80021ba434b84790c16184407284ef0d060bac273860f007200cc1a686b1097e1a140ea81d305de17d42fc805f0dea019c095852b0a5a14f431580fd021603e204ec34d0ed102562fe809d01ba0254072860a812b02c4305804783b61f24040800d012a06043b585670a7a011c2fa805f016d011e0c0876b0ad214bc0ed81c90352046c05580590332079c07d81070bf2011c1f1860c8157076c0e485a108f601e403380ab02d10376006809503b6031c34a84f10c25031e30484f103921f9c25f84c103520f3c401409d813a184205bc301014102762fe847b001a02540ed809d01630034309409d89de072427284c10fce10a42534095892e128c2ff40558502061c178402f893e128430886070bea00bc121404d84860914335400d8002003430a4035895a0f5c221402f89e60d2400dc27d064a02c200bc6110942127c121827d09061184233832501620cc41a584db016e0c9404b82450c2217f414d86cb002e1f84306801b0bf20fac07f83b10c1e043c17180610c3200dc1318039015200bc04085c3084a00d425882f70cd60dd4091813d0aaa150a01ac5e50bc61554013c03506a9006e20381850129005e192827d05a20dc430c816304b5003600685fd002e006c3c1860a8037005c00685fd03be07740db8027093e128424182430c16091407282ff095e17942f1856f0b5615fc3b683630a2a17e402a85830bea09dc0e881050776005200bc1db001a009c2fe81dd03be013404e81b7093e128424182430c0e0a340c08159002e12b41d985e507720ef4307856f0c1a180c10186cf00360fe42fc409d86b200042fe849f0942118412186070c221aec146827d0ba617d419280b10696027405bc0730335028e14684d5056a11d410f86b4813f05cc0bc8449080e17e204ec34b0c0e0a342fe85d30bea128424f8243036e120c365809d013e002405184ac813f128424f82430c0e0a342e985f5064a09f40db85e50ade080c04f87170ef606141eb801b0bf1027e04f860e816313a41b7842f0c31028e1eb84a1093e090c13e834b09b611240c281630bf200dc16980390a11027e13e8467053617942b7820301960dc416887e1106902760b981790bf2101c04ac1d10299013600685fd036e07740ef802703b60134250849f0486120c0ac85f5064a06041a48017095a17942f0856f0b32080c06583b3012a105426c87330875025630784670ba9005e0ac85f507ce17e40e8801680fb0d2423486770596028a026c34906b2000424f84a10486184435d84e9085610bc021806704da01ec02685f480f71864192863280870d2423084690d261f8a01ec4f309ce13941a587fe804f009c016c0010c29009e00685fd03be07740ed85fd036e000401385f501ae017c3bb830d0bca177c2f1856f0a8216342d580a501421c44043802d0c16010c1b18343007a168a016c3590ca60372013c47b0bfa122c0db84a9005a182c07282ff0bb612bc19885e509ce13b42b784fb087a110421784290eda17e40e880270c7d00b623d85fd091606dc000802d03a201ec3038075002e12b42ef858d07660ee4307860d002a0dfc0818392802f10e425487eb07ca0f643718059002e0e44335407586b21aec30884e709ca1f041a5807480f707441ac8001056201ec06e402d812e11ec24581b700020a6c2fc802d0c0e) (ReplayFast.packedGroup 6 0x2406b8613061a017c30387110b1e1504052850b00fe00342b781f9007e011c146818f00d61624122801f0bfa122c04386a906f204e42df81910c4d007e30880090c2611ec1ac80d7012e07bc02e80550079005e011847b06921dd42508243003e128c2fe82b10012184c186805f01ae003401384eb0072005c0fc85670066188437540178012009c26e860f08f60d243ba84a1048609f40b981290e3e00a400b8602804f128c2fe84a1090611ec1a4877505620c3402f80d7001a010c274806700e210bc0c7812b006e1174147852b0a5a00e401985570a7a18d40fc819f019a12c40a983c30099008e17582870d2a07bc3dc847b06921dd43098009004e090c14b803508ba063c0338023058900d630985fd091600e4158830d01ae003401981f902520f5c25885d90bca155c01d8153033d00ce245830d00be035c2b380330a7a18d40528255096100be14b83490c5d009e34a81ef0bfa0bac01c82b10012184c186805f01ae0034122802708ba0644150858f0ade150401d81f902ea189a013c2450c261a540f785fd05d600e40f8847b06921dd4158800901ae025c006802704be098401981f902e600bc0ec8101026100ce245830d00be00342b285670ad2155c29e852f033e0334095862100630a842e8828f0fe60492017c1730c7e00ae0bc85f8804f184c34a81ef0bfa122c17582870f72183c0f8847b06921dd4158830d00be025c00680170c66180c05f804900520994013820503b20a94080858908ca052a014c3ff011d009e02f80d7001a099431f82050bf20a942c7856f007605d40fc40258806044a011c093057d007e13e842b04b613a422180bf0181006e0aa81fc801317d4004801b003e13bc0738610803f11ec0ea80010dd21d2425f87e705de0c6c121810b07e60fec27183310c1618442fc80e50cc61fea00dc001001213c407b85f4802f13cc396401588f6090c275849f0079002600a8613001a17d40e381d10bfa17e424580090c220f9c3c787a0801317d40e385fd03a217e400482b102f2003424586390c1611ec14d801703e213ac01c802906620d1c26f84e10036090c1df80250c1a0fac07f802301a20d44116801f09620bdc18485050cd614e408f813d0a9a155c0cf81a30326022200fc3eb01fe008c068828d02f218d400f8121023e0ec40e185e90a8a0434015402382f2122c00681f90ace18d42588309004500961c087d48037003424586390c160a1c01c84f3087205e40008245003618341f580ff0046034401284b105ee009c08f813d0a9a155c0cf81a303260644280402781a20fac0bc848b00621424335850f0b8a0dd409187450a9a165c1d88424804b03fc1f585e5003e155408f879f0285008e0bc848b001a07e42b3854f0c6a207c258401b87fe110a00bc00d0bea071c2fe848b0c72182c279847b0f82005c274801b100d005e00685f5038e17f424586390c1613cc23d87c103a217e4004828d056205e414d83310696005c30c80370072008c233849f048609141928073004a16b40cd82d1032a04243f080a90c1a02041f580ff0762183c380821f004e0344015854f0c6a04f42588123023e0bdc026402b8b26151c09682b4804f05e400681f90ace15b42a78026804713cc23d84e5085601cc0554017801a17f424586390c1613cc23d87c1087205e40008033007a127c121832504fa008c1b880cb03f2165400b402389e611ec3e08033007a127c1218467085e0ac414d82d100461f843064009801a122c31c860b0002181c1a487a10aca159c2b485570c6a14bc00486ef005612b4257858107ce0bbc30886bb0b9a180c0d280cb0c660bac275802e805313cc03d4015802a184a00bc61108f61f0424f824300360cc41588151002e01b426a80a3021e11d2011c47b0306043c1d140158bea0034000829b0052008c15880510bfa122c00a84f30bfa122c23d803503e607c4275861900f60a1c1a384e100b2159c31a84ad095e0f5c177804b089101660fd87a102e6027c38a85f8802b17d40068611030207ec2b38635095a14cc1f385f900c2005201ac7c10bfa122c21c8075093e090c00d827d09b6027c0fd85670c6a00d2028c47b0946158c0f780c70356030c157819b02d20b7c1c1812e8053003430580e50c7207f424585670ada17f405785ab0ac601643d98199066204043838668804700340008359004601dc35d40238c0e0d242fa847b011a00a42fe81f109d6122c30c807b0c2206040fd85670c6a12b425783d707ce1fac17785f902060dbc0118051029d01ee30c863300f60c5c121849f016100a62fa8607069202342fe848b08f61a5401784e90f82127c21c8181048607ec19285670c6a12b403e83d707ce1fac03886c90bf2041c01486cd02ce02b2046c1ef0119031e03080f2811b128c0d581a90b42023427384e908ee0f4c0b68243086601ec01b40c184be0dba058c4e30852090c19286a0815f184c33f860a814f188438840a18516188a023c0d700be0282006c001001a185201dc05f0a1601fc02f80d70a16150409580a1014a00ec06d400d8162003402381db014e025414682b100021ba40d8829b0bea06d402f85fd0f92030c157847b05760b7c0b4839d09da0cc43cb4095836217d430581bd09e21fc2034c0af0bf9003e27786ab097e0c6c358400d808e02c405381db0002))) (q (q (ReplayFast.packedGroup 6 0x1be183853080cf00bc0334033890e12242be402788f611b4019874f00de0194013838d0559017e16e805e80af13ac2734049805e012402b40718092110a025c04b089901be01984bc80db010c015406983821922033c29500a2185a015c02300550176164809880b30144121404f80ba013c02c4013837e004a014c1b5005101860df876c80bf0d641a9405d86da182a02cc36b0c15015e1b8860a80ab03a43054053862a182a028c3130c1501361b4860a80970a1c30540498506182a023c3670c1501161a5860a80870d1c3054041863a182a01fc3230c1500f6279860a80770c84305403981d6182a01ac3650c1500ce18f860a806313d4305402f859a182a015c02109c500a60ef80cf03f9005600a860e804f0e6410440258ef2183a011c4770c1d0086215860e803f0e641c2401b86fe183a00cc3990455005e2778684800b1aac00284990c95005623e8790802703fc1f582c30eda11542b385b10715003e10e8738801b1f7418c400b843a0c2a002c58b0631000e0168001002a1ba400181b1001a002c2fa80d7036a017c0de85fd0bf2005c04a8611060206041de821b0402180c03385670ad215b4310852f0b560a9403f865d06c60814009833104ce07bc002847b00420882002c1ef0e461a64002400b800200543748003036203b4005806908f607bc07c400b800606c400585fd03661be42fc400b802a02740008003036203b430580e50dd2003c308800d030208042b685ab0232090c00582ef06be0cc42b183d30cd1002e00583cf0ac5005e277867a802b184c1968003800600b2004c3e10f11000e001800900be035c04b800d000207f42b285670ad215b42ab853d0c42005c29785ab0c22006c077860b002a04ac03f865d060a0c0407186e900ce02ec0098331014a1b7c1b182a50dda00643018267040a007c01081ef09d617f4029818b0266189c0c887110062067a010c2fd0471007e3aa86108037017c00680d703fa159c00b86110c6a13c4309830d0eee12cc2fe83e703de011200bc4ef09e602ba001c009012e000c077805f01ae0034000860b06020054374847b002e10e40fe85670ad215b429e852f0b56029403f836300320384009826709d6014c05c818a802f11ec000800900060054374860b0602017c06b800d0c22005c341842b019207c40f784eb09c617f401c8331003605cc0c281f90bf215942b385690aae14f4310852f016e0334376812b00ae1c4404d401b88560c0435786030d12183436c858d0b521edc1ae40178012000c305830100be035c00680170c0e008c00186110012005400f80010012000c00a86e90035007e202802a802f1844000800900060054374860b0602017c06b800d05620bac01c801703f215942b385690aae14f4310852f016e029437682a50256020405a805704a201bc291850f0042026c2fe81ef0f91005e000800900060054374861108f6007c2718017087e07b200bc47b0002002400180150dd2139c0f785fd09c610543ba8173012e005c17580390c1e182c18080ef00be035c14d84bf004e090c16b82970052019c09580410eba14b4363808306e614f431080a50dda0a9412881d3004900a633b82c505aa08d4226402782e600e4180805f01ae091412c826100a6004c03f852d0d8e14f431080b7014a03343768087010a074c1bc80258bf205d409c8135078e19aa00fc0010012000c00a86e90c220d34358801b897e074c015401788f6130434286b1052e0d3417684e7034e024200ac60b00be003430980af0ace2122001c0170002002400180150dd211ec04b829b0036007c191831504860a643cd401f801a002406b8003002a00043748017087211ec2608685004a138c218801f030207e42b4852f03a610441bf87850d3a180a00fc009002a0af400f40258012000c00a8685068e19440c6401f8c1a0ee4001401b88f60d242718431100a11ec1a484e308621a5c27581ef03e6006c318824280370d2415e827f0c1a0dac16583b70c05005e004800300be035c00680170c0e006c17781810045006e00d81f10c1e00040048003002a1ba421c847b0d0a007c39f84e2803f0d1c328813e8037005c303828d08ea00040048003002a1ba423d805f01ae139c198873d00ce045200bc0010012000c00a86e9087211ec02f80d7001a0d2434b84e303e210cc12083c907a2042c25e82ef03a611ec2fc817d03f20284236401580be035c0068613061a07f400d85670906122c31085fd0e2207bc069400388f6000430880170dd200541a3870b00050056004809700021ba400f8607004a017c06b800d0d62045c00a84bd08520a1c177844902e6008e0fc80a70acd000e30780031069007e012802308f60d2434b877503e6045c18a802e802f1844004805f01ae0034309830d002e181c1468711031e16242c7806d0aae15bc285854103f201fc052803f003e120c25186a90bfa04e412a862700420644286819f02a6145200fc00d0012035c309830d00be184400b86070e22163c2b781f902e60a3423d801f085613940f784eb0bfa0a1c245844907ae1aa200fc00901ae184c186805f0c22005c30387110b1e1504052850b00fe00342b781f9007e011c146818f00d6162423a860f003e008c2fe848b010e1aa409c82550c4e0de43a8402388f61c840f78812803f183c308801708ea) (ReplayFast.packedGroup 5 0x1ba400880dd097e00c43588610802f008c03940138042014440b8081088900460218610801f007c32740098c26002c306800f001205e41f580188013000c302800b060e039430681c10012184400d80b30bfa06ec2f285e30ade16ac03481db07760ec40108011048a00fc033833101b100460e081bb0bca15bc2bf842d005214242c385e30b5609dc037400f80160394001860d02d60b0c0bc83eb037e004c3c4830300660eec105400b8016184c0c68016801718341d8806d005618341dc86bb0c22002c2548021007a01ac032832f033200bc038802d0021002e30683b100da1aec308801b004e0084032800b009e014c0418035006d002e036805900ae0094005800e802f005c308400b808a002c04183f5009900ae03a802b0006181401d8063065e01240178055007216dc01b804b00a101d6045860c807b02f401e405b80b61872039c02100b1014600d805300b100b612f802b005a090c1e683c90002014401ec01b0079014600b8613005a0fd40df8001081a183412f824307920f3401583d705de17f424584b10bca15bc1d88179004601640ed81f90006035c01d8604805b000417082dd005a0f2412f824300a201b60018604805b00b400d8060807f00fc0128242807b00f402c404d809a1132035c09700fd015602a85f4807300e42fa406789da1852030c4e30c290166272861480af13a430a4045808a1852029c1f10c29013e0f98614809710bc30a404788521852010c0210c29010e27786148047008c30a403f89421852012c49f0c29006e23d861480330704039400f8b6e097402c400b80861852003c00f007e0094235801b07020194419806b0016084c00c82ad05de192c30980e500c206fc2b3856d0c6a16ac259836307ae099c0038396807f184401f80f4804b00940428213106501060ea85f4807f0ecc03e403d83de1852016c03d0c29002e033802f04261adc121800b08d600b2013c6150c221aec01383f4806b184435d804a802b01d400a4031863617d2016c0410d7d00ae21c80010d75009e250806c802f00b40158027007e005a015c403004f009c02384970062090c0218053009e00aa013c047004e010c2bc8027006a005a015c47b00ad009e00180470062009c03b8604804f125c018802b008e100c12184970c0a0a540134047892e00c4214861b04760fcc023801680c7018c2fa406b85260b243ef403b807617d202dc06b00b601e203bc4c7044601dc121400983020022012c0250bf1003600685f8810b1c742fc4083830a17e2040c133031101fe09981d880fb006c34e407b83a617e203bc329002d01d616480c5058101ce18380df0f11)) (q (ReplayFast.packedGroup 2 0x3600d86e90016003c00d86e90c96007c023804f00b1001637480e50006181400c8011001a184400281c90bfa06f407f8179002e076c1dd81f90c06159c2b48013002a153c29783d70d62181c0a1813d05ae0074091812100b5003603d800c801f12f435883f3001d007e374864b00be011c03040198082) (ReplayFast.packedGroup 1 0xda001c0008009001618340018605031a00443088005001a0a4c1dd805d0c05)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461407 : (runProg 6 (evenMask 217) (s2461407,get4 s2461407 0) p2461407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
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
  intro h44 h52 h58 h60 h64 h66 h90 h91 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2461407 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2792,Z4106⟩,⟨Z599,Z2053,(R u121 (R u91 Z3041 91) 121),Z599⟩,⟨(R u90 (R u66 Z907 66) 90),Z2342,Z3321,(R u90 (R u66 Z907 66) 90)⟩,⟨(R u32 (R u20 Z1200 20) 32),(R u121 Z2519 121),Z3670,(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2824,(R (R Z270 u2 2) u5 5)⟩,⟨Z675,(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121),Z675⟩,⟨Z1028,Z2368,Z3397,Z1028⟩,⟨Z1470,(R Z2641 u116 116),Z3756,Z1470⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1901 101),Z2894,(R u7 Z341 7)⟩,⟨(R u71 Z740 71),Z2220,(R Z3207 u122 122),(R u71 Z740 71)⟩,⟨Z1100,(R Z2406 u39 39),Z3458,Z1100⟩,⟨(R u32 Z1516 32),(R u37 Z2703 37),Z3823,(R u32 Z1516 32)⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),(R u101 Z1940 101),(R u121 Z2935 121),(R u90 (R u66 Z483 66) 90)⟩,⟨(R u32 (R u12 Z775 12) 32),(R u101 Z2310 101),Z3257,(R u32 (R u12 Z775 12) 32)⟩,⟨(R u7 Z1149 7),(R (R Z2460 u44 44) u64 64),Z3612,(R u7 Z1149 7)⟩,⟨(R u32 Z1557 32),Z2764,Z3877,(R u32 Z1557 32)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1729,Z2796,Z4145⟩,⟨(R Z621 u5 5),(R Z2059 u103 103),(R u57 Z3111 57),(R Z621 u5 5)⟩,⟨Z917,Z2346,Z3328,Z917⟩,⟨(R (R Z1229 u84 84) u96 96),(R u52 Z2557 52),Z3707,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨Z293,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2834,Z293⟩,⟨Z700,(R Z2166 u122 122),Z3158,Z700⟩,⟨Z1051,Z2372,Z3430,Z1051⟩,⟨(R Z1495 u89 89),(R Z2645 u116 116),Z3760,(R Z1495 u89 89)⟩⟩,⟨⟨(R u71 Z362 71),(R u37 Z1907 37),Z2909,(R u71 Z362 71)⟩,⟨(R u71 Z751 71),Z2251,Z3230,(R u71 Z751 71)⟩,⟨Z1124,Z2414,Z3510,Z1124⟩,⟨(R u90 Z1533 90),(R u101 Z2729 101),Z3829,(R u90 Z1533 90)⟩⟩,⟨⟨(R u12 Z494 12),Z2022,(R u121 Z2940 121),(R u12 Z494 12)⟩,⟨Z788,(R u101 Z2317 101),Z3261,Z788⟩,⟨(R u71 Z1167 71),Z2466,Z3616,(R u71 Z1167 71)⟩,⟨(R Z1579 u27 27),Z2770,Z3881,(R Z1579 u27 27)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1750,Z2802,(R (R Z4162 u60 60) u124 124)⟩,⟨(R (R Z646 u69 69) u73 73),(R u57 Z2074 57),(R u57 Z3118 57),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2351,Z3375,(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u57 Z1253 57),(R (R Z2589 u116 116) u122 122),Z3716,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z320 71),(R u52 Z1821 52),Z2843,(R u71 Z320 71)⟩,⟨Z704,Z2170,(R Z3183 u58 58),Z704⟩,⟨(R (R Z1075 u69 69) u81 81),Z2382,Z3437,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1500,(R u52 (R u20 Z2651 20) 52),Z3776,Z1500⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1912 37),(R u57 Z2921 57),(R u71 Z370 71)⟩,⟨(R u32 (R u12 Z764 12) 32),(R (R Z2273 u76 76) u124 124),(R Z3234 u64 64),(R u32 (R u12 Z764 12) 32)⟩,⟨Z1129,Z2427,Z3530,Z1129⟩,⟨(R u90 Z1543 90),(R u101 Z2738 101),Z3854,(R u90 Z1543 90)⟩⟩,⟨⟨(R u91 Z538 91),Z2029,(R u57 Z3010 57),(R u91 Z538 91)⟩,⟨(R (R Z809 u76 76) u96 96),Z2330,Z3293,(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z1174 71),Z2487,Z3620,(R u71 Z1174 71)⟩,⟨(R u91 Z1597 91),Z2780,Z3886,(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨Z247,Z1755,Z2811,Z247⟩,⟨Z659,(R (R Z2112 u73 73) u97 97),(R u121 Z3136 121),Z659⟩,⟨(R (R u20 Z991 20) u28 28),Z2361,Z3385,(R (R u20 Z991 20) u28 28)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2594,Z3735,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨Z334,(R Z1867 u116 116),Z2859,Z334⟩,⟨(R u7 Z722 7),(R Z2194 u44 44),Z3199,(R u7 Z722 7)⟩,⟨Z1092,Z2389,Z3446,Z1092⟩,⟨Z1508,(R u52 (R u20 Z2660 20) 52),Z3803,Z1508⟩⟩,⟨⟨Z440,(R u101 Z1933 101),(R u57 Z2925 57),Z440⟩,⟨(R u12 Z771 12),(R u37 Z2278 37),Z3239,(R u12 Z771 12)⟩,⟨(R u7 Z1139 7),Z2435,Z3599,(R u7 Z1139 7)⟩,⟨(R Z1550 u96 96),Z2755,Z3873,(R Z1550 u96 96)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z2048,(R u121 Z3037 121),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z833,Z2336,(R (R Z3315 u96 96) u124 124),Z833⟩,⟨(R u32 (R u20 Z1193 20) 32),(R u57 Z2499 57),Z3661,(R u32 (R u20 Z1193 20) 32)⟩,⟨(R u32 (R Z1627 u28 28) 32),Z2786,(R (R Z4014 u60 60) u124 124),(R u32 (R Z1627 u28 28) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2793,(R (R Z4111 u60 60) u124 124)⟩,⟨Z602,Z2054,Z3105,Z602⟩,⟨(R u90 Z908 90),Z2343,Z3322,(R u90 Z908 90)⟩,⟨(R u32 Z1202 32),(R u121 Z2525 121),Z3689,(R u32 Z1202 32)⟩⟩,⟨⟨Z287,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2829 u39 39),Z287⟩,⟨Z676,(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121),Z676⟩,⟨Z1032,Z2369,Z3424,Z1032⟩,⟨Z1471,(R Z2642 u116 116),Z3757,Z1471⟩⟩,⟨⟨(R u7 Z343 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2906 u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z742 71),Z2221,(R Z3209 u122 122),(R u71 Z742 71)⟩,⟨Z1102,(R Z2408 u39 39),Z3477,Z1102⟩,⟨(R Z1525 u26 26),(R u37 Z2710 37),Z3824,(R Z1525 u26 26)⟩⟩,⟨⟨(R u90 Z485 90),(R u101 Z1941 101),(R u121 Z2936 121),(R u90 Z485 90)⟩,⟨(R u12 Z776 12),(R u101 Z2311 101),Z3258,(R u12 Z776 12)⟩,⟨(R u71 Z1161 71),(R (R Z2461 u44 44) u64 64),Z3613,(R u71 Z1161 71)⟩,⟨(R u32 Z1562 32),Z2766,Z3878,(R u32 Z1562 32)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z1734 u2 2) u33 33),Z2797,(R (R Z4150 u60 60) u124 124)⟩,⟨(R Z625 u5 5),Z2064,(R u57 Z3112 57),(R Z625 u5 5)⟩,⟨(R u20 Z921 20),Z2347,Z3339,(R u20 Z921 20)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z2566 u58 58),Z3708,(R (R Z1230 u84 84) u96 96)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2837,(R u7 Z304 7)⟩,⟨Z701,(R Z2167 u122 122),(R (R Z3179 u58 58) u64 64),Z701⟩,⟨Z1058,Z2374,Z3432,Z1058⟩,⟨(R Z1496 u89 89),Z2646,Z3762,(R Z1496 u89 89)⟩⟩,⟨⟨(R u71 Z363 71),(R u37 Z1908 37),(R Z2910 u116 116),(R u71 Z363 71)⟩,⟨Z758,Z2254,Z3231,Z758⟩,⟨Z1125,Z2418,Z3515,Z1125⟩,⟨Z1534,(R u101 Z2732 101),Z3830,Z1534⟩⟩,⟨⟨(R u12 Z497 12),Z2025,(R u121 Z2942 121),(R u12 Z497 12)⟩,⟨Z799,(R u101 Z2320 101),Z3262,Z799⟩,⟨(R u71 Z1169 71),Z2482,Z3617,(R u71 Z1169 71)⟩,⟨(R u91 Z1590 91),Z2771,Z3882,(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨Z141,Z1752,Z2803,(R (R Z4165 u60 60) u124 124)⟩,⟨(R (R Z647 u69 69) u73 73),(R u121 Z2093 121),(R u57 Z3123 57),(R (R Z647 u69 69) u73 73)⟩,⟨(R u20 Z982 20),Z2356,Z3380,(R u20 Z982 20)⟩,⟨(R u57 Z1254 57),(R (R Z2591 u116 116) u122 122),Z3718,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1831,(R Z2855 u103 103),(R u71 Z321 71)⟩,⟨Z705,(R Z2191 u44 44),(R (R Z3184 u58 58) u64 64),Z705⟩,⟨Z1076,Z2383,Z3439,Z1076⟩,⟨(R u32 Z1502 32),(R u52 (R u20 Z2654 20) 52),Z3778,(R u32 Z1502 32)⟩⟩,⟨⟨Z386,(R u37 Z1913 37),(R u57 Z2922 57),Z386⟩,⟨(R u32 Z768 32),(R (R Z2274 u76 76) u124 124),(R Z3235 u64 64),(R u32 Z768 32)⟩,⟨(R u7 Z1132 7),(R Z2430 u103 103),Z3531,(R u7 Z1132 7)⟩,⟨(R u90 Z1544 90),(R u101 Z2742 101),Z3861,(R u90 Z1544 90)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z2031,(R u57 Z3011 57),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨(R (R Z810 u76 76) u96 96),Z2332,Z3298,(R (R Z810 u76 76) u96 96)⟩,⟨Z1182,Z2488,Z3632,Z1182⟩,⟨(R u91 Z1598 91),Z2781,Z3972,(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨Z261,(R u66 Z1757 66),Z2815,Z261⟩,⟨Z670,Z2117,(R u121 Z3137 121),Z670⟩,⟨Z1023,Z2365,Z3386,Z1023⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2620,Z3739,(R u91 (R Z1393 u89 89) 91)⟩⟩,⟨⟨(R u7 Z335 7),(R Z1869 u116 116),(R Z2883 u64 64),(R u7 Z335 7)⟩,⟨(R u7 Z723 7),Z2217,Z3204,(R u7 Z723 7)⟩,⟨Z1097,Z2392,Z3449,Z1097⟩,⟨Z1510,(R u52 (R u20 Z2663 20) 52),Z3808,Z1510⟩⟩,⟨⟨(R u12 Z441 12),(R u101 Z1934 101),(R u57 Z2926 57),(R u12 Z441 12)⟩,⟨(R u32 Z772 32),Z2299,Z3251,(R u32 Z772 32)⟩,⟨(R u7 Z1143 7),(R (R Z2456 u44 44) u64 64),Z3602,(R u7 Z1143 7)⟩,⟨Z1553,Z2758,Z3874,Z1553⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z2049,(R u121 (R u91 Z3038 91) 121),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z864,Z2339,(R (R Z3316 u96 96) u124 124),Z864⟩,⟨(R u20 Z1194 20),(R u57 Z2503 57),Z3663,(R u20 Z1194 20)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2788,Z4057,(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1712,Z2794,(R (R Z4137 u60 60) u124 124)⟩,⟨Z605,Z2056,(R u57 Z3106 57),Z605⟩,⟨(R u66 Z909 66),Z2344,Z3324,(R u66 Z909 66)⟩,⟨Z1212,(R (R Z2537 u81 81) u97 97),Z3690,Z1212⟩⟩,⟨⟨Z288,Z1799,(R Z2831 u39 39),Z288⟩,⟨Z678,(R (R Z2143 u44 44) u58 58),(R u121 Z3149 121),Z678⟩,⟨Z1038,Z2370,Z3425,Z1038⟩,⟨Z1473,(R Z2643 u116 116),Z3758,Z1473⟩⟩,⟨⟨(R u7 Z344 7),Z1905,(R Z2907 u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z745 71),Z2222,(R Z3210 u122 122),(R u71 Z745 71)⟩,⟨Z1104,Z2409,Z3501,Z1104⟩,⟨(R u90 Z1531 90),(R u37 Z2716 37),Z3825,(R u90 Z1531 90)⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z1957,(R u121 Z2937 121),(R u90 (R u66 Z486 66) 90)⟩,⟨(R u32 (R u12 Z777 12) 32),(R u101 Z2313 101),Z3259,(R u32 (R u12 Z777 12) 32)⟩,⟨(R u71 Z1163 71),Z2462,Z3614,(R u71 Z1163 71)⟩,⟨(R u32 Z1563 32),Z2767,Z3879,(R u32 Z1563 32)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z1735 u2 2) u33 33),Z2798,(R (R Z4155 u60 60) u124 124)⟩,⟨Z628,(R u57 Z2067 57),(R u57 Z3116 57),Z628⟩,⟨(R (R Z943 u3 3) u27 27),Z2348,Z3372,(R (R Z943 u3 3) u27 27)⟩,⟨(R (R Z1233 u84 84) u96 96),Z2573,Z3710,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨(R u7 Z305 7),Z1818,Z2839,(R u7 Z305 7)⟩,⟨Z702,(R Z2168 u122 122),(R (R Z3180 u58 58) u64 64),Z702⟩,⟨Z1064,Z2375,Z3433,Z1064⟩,⟨(R Z1498 u89 89),(R u52 Z2648 52),Z3763,(R Z1498 u89 89)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1909 37),(R Z2911 u116 116),(R u71 Z368 71)⟩,⟨(R u12 Z759 12),Z2260,(R Z3232 u64 64),(R u12 Z759 12)⟩,⟨Z1126,Z2420,Z3527,Z1126⟩,⟨Z1535,(R u101 Z2734 101),Z3833,Z1535⟩⟩,⟨⟨(R u12 Z500 12),Z2026,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u12 Z500 12)⟩,⟨(R (R Z805 u76 76) u96 96),Z2325,Z3263,(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z1171 71),Z2484,Z3618,(R u71 Z1171 71)⟩,⟨(R u91 Z1591 91),Z2772,Z3883,(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R u66 Z1753 66),Z2806,(R (R Z4166 u60 60) u124 124)⟩,⟨(R (R Z651 u69 69) u73 73),(R u121 Z2096 121),(R u57 Z3124 57),(R (R Z651 u69 69) u73 73)⟩,⟨(R u52 (R u20 Z986 20) 52),Z2358,Z3382,(R u52 (R u20 Z986 20) 52)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z2592 u122 122),Z3724,(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1849,(R Z2856 u103 103),(R u71 Z330 71)⟩,⟨(R u7 Z716 7),(R Z2192 u44 44),Z3186,(R u7 Z716 7)⟩,⟨Z1079,Z2385,Z3443,Z1079⟩,⟨(R u32 Z1503 32),(R u52 (R u20 Z2657 20) 52),Z3784,(R u32 Z1503 32)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 Z1915 37),(R u57 Z2923 57),(R u1 Z389 1)⟩,⟨(R u12 Z769 12),(R (R Z2275 u76 76) u124 124),(R Z3236 u64 64),(R u12 Z769 12)⟩,⟨(R u7 Z1135 7),(R Z2432 u103 103),Z3534,(R u7 Z1135 7)⟩,⟨(R u90 Z1545 90),Z2748,Z3866,(R u90 Z1545 90)⟩⟩,⟨⟨(R u12 Z547 12),(R Z2033 u39 39),(R u57 Z3013 57),(R u12 Z547 12)⟩,⟨(R u1 Z823 1),Z2333,Z3304,(R u1 Z823 1)⟩,⟨(R u32 Z1184 32),(R u57 Z2493 57),Z3635,(R u32 Z1184 32)⟩,⟨(R u32 Z1609 32),Z2783,(R (R Z3977 u60 60) u124 124),(R u32 Z1609 32)⟩⟩⟩,⟨⟨⟨Z267,(R u66 Z1758 66),Z2817,Z267⟩,⟨Z673,Z2135,(R u121 Z3138 121),Z673⟩,⟨Z1024,Z2366,Z3388,Z1024⟩,⟨Z1447,Z2633,Z3746,Z1447⟩⟩,⟨⟨(R u7 Z338 7),(R u37 Z1876 37),Z2887,(R u7 Z338 7)⟩,⟨(R u71 Z733 71),Z2218,(R Z3205 u122 122),(R u71 Z733 71)⟩,⟨Z1098,Z2394,Z3452,Z1098⟩,⟨(R u32 Z1514 32),(R u52 (R u20 Z2666 20) 52),Z3809,(R u32 Z1514 32)⟩⟩,⟨⟨(R u12 Z444 12),(R u101 Z1936 101),(R u57 Z2928 57),(R u12 Z444 12)⟩,⟨Z773,(R u101 Z2304 101),Z3252,Z773⟩,⟨(R u7 Z1145 7),(R Z2457 u44 44),Z3604,(R u7 Z1145 7)⟩,⟨(R u32 Z1555 32),Z2760,Z3875,(R u32 Z1555 32)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z2051,(R u121 Z3039 121),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u20 Z865 20),Z2340,Z3318,(R u20 Z865 20)⟩,⟨(R u32 Z1197 32),(R u57 Z2506 57),Z3665,(R u32 Z1197 32)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2790,(R (R Z4062 u60 60) u124 124),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1726,Z2795,(R (R Z4144 u60 60) u124 124)⟩,⟨Z609,Z2057,(R u57 Z3110 57),Z609⟩,⟨(R u90 (R u66 Z910 66) 90),Z2345,Z3327,(R u90 (R u66 Z910 66) 90)⟩,⟨Z1224,Z2541,Z3696,Z1224⟩⟩,⟨⟨(R u66 Z290 66),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2833,(R u66 Z290 66)⟩,⟨Z685,(R Z2164 u122 122),(R u121 Z3150 121),Z685⟩,⟨Z1041,Z2371,Z3427,Z1041⟩,⟨Z1476,(R Z2644 u116 116),Z3759,Z1476⟩⟩,⟨⟨Z360,(R u37 Z1906 37),(R Z2908 u116 116),Z360⟩,⟨(R u71 Z746 71),Z2250,Z3211,(R u71 Z746 71)⟩,⟨Z1116,Z2411,Z3509,Z1116⟩,⟨(R u90 Z1532 90),Z2722,Z3827,(R u90 Z1532 90)⟩⟩,⟨⟨Z493,Z2011,(R u121 Z2939 121),Z493⟩,⟨(R u32 Z778 32),(R u101 Z2316 101),Z3260,(R u32 Z778 32)⟩,⟨(R u71 Z1165 71),Z2463,Z3615,(R u71 Z1165 71)⟩,⟨Z1568,Z2768,Z3880,Z1568⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1749,Z2799,(R (R Z4159 u60 60) u124 124)⟩,⟨Z635,(R u57 Z2070 57),(R u57 Z3117 57),Z635⟩,⟨(R u91 Z961 91),Z2349,Z3373,(R u91 Z961 91)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z2588 u116 116) u122 122),Z3715,(R (R Z1234 u84 84) u96 96)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1819,Z2841,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z703,(R Z2169 u122 122),(R (R Z3181 u58 58) u64 64),Z703⟩,⟨(R (R Z1072 u69 69) u81 81),Z2377,Z3434,(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1499 u89 89),(R u52 Z2650 52),Z3764,(R Z1499 u89 89)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1910 37),(R u57 Z2919 57),(R u71 Z369 71)⟩,⟨(R u32 Z761 32),(R (R Z2272 u76 76) u124 124),(R Z3233 u64 64),(R u32 Z761 32)⟩,⟨Z1128,Z2424,Z3528,Z1128⟩,⟨Z1536,(R u101 Z2736 101),Z3835,Z1536⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z2028,Z2999,(R (R Z519 u3 3) u27 27)⟩,⟨(R (R Z807 u76 76) u96 96),Z2329,Z3292,(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z1172 71),Z2485,Z3619,(R u71 Z1172 71)⟩,⟨(R u91 Z1592 91),Z2773,Z3885,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R u66 Z1754 66),Z2808,(R u20 (R u12 Z161 12) 20)⟩,⟨Z652,(R u121 Z2102 121),(R u121 Z3132 121),Z652⟩,⟨(R u52 (R u20 Z989 20) 52),Z2359,Z3384,(R u52 (R u20 Z989 20) 52)⟩,⟨(R u90 Z1331 90),(R (R Z2593 u116 116) u122 122),Z3733,(R u90 Z1331 90)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1865 u116 116),(R Z2858 u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z719 7),(R Z2193 u44 44),Z3193,(R u7 Z719 7)⟩,⟨Z1087,Z2388,Z3445,Z1087⟩,⟨(R u32 Z1504 32),(R u52 Z2659 52),Z3801,(R u32 Z1504 32)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1932 101),(R u57 Z2924 57),(R u1 Z398 1)⟩,⟨(R u32 (R u12 Z770 12) 32),Z2276,Z3237,(R u32 (R u12 Z770 12) 32)⟩,⟨(R u7 Z1137 7),(R Z2433 u103 103),Z3589,(R u7 Z1137 7)⟩,⟨Z1546,Z2753,Z3868,Z1546⟩⟩,⟨⟨(R u12 Z551 12),(R Z2034 u39 39),(R u121 Z3036 121),(R u12 Z551 12)⟩,⟨(R u1 Z828 1),Z2335,(R (R Z3313 u96 96) u124 124),(R u1 Z828 1)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R u57 Z2497 57),Z3645,(R u32 (R u20 Z1187 20) 32)⟩,⟨(R u32 Z1614 32),Z2784,Z4005,(R u32 Z1614 32)⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z1765,Z2821,(R (R Z269 u2 2) u5 5)⟩,⟨Z674,(R (R Z2138 u44 44) u58 58),(R u121 Z3142 121),Z674⟩,⟨Z1025,Z2367,Z3390,Z1025⟩,⟨Z1469,Z2639,Z3752,Z1469⟩⟩,⟨⟨(R u7 Z340 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2888,(R u7 Z340 7)⟩,⟨(R u71 Z739 71),Z2219,(R Z3206 u122 122),(R u71 Z739 71)⟩,⟨Z1099,(R Z2404 u39 39),Z3454,Z1099⟩,⟨(R u32 Z1515 32),Z2700,Z3820,(R u32 Z1515 32)⟩⟩,⟨⟨(R u12 Z453 12),(R u101 Z1939 101),(R (R u57 Z2929 57) u58 58),(R u12 Z453 12)⟩,⟨(R u32 Z774 32),(R u101 Z2307 101),Z3253,(R u32 Z774 32)⟩,⟨(R u7 Z1146 7),(R (R Z2458 u44 44) u64 64),Z3610,(R u7 Z1146 7)⟩,⟨(R u32 Z1556 32),Z2762,Z3876,(R u32 Z1556 32)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z2052,(R u121 (R u91 Z3040 91) 121),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u20 Z877 20),Z2341,Z3319,(R u20 Z877 20)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u121 Z2516 121),Z3666,(R u32 (R u20 Z1199 20) 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z2791,Z4063,(R (R u32 Z1630 32) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461407 ok2461407)
