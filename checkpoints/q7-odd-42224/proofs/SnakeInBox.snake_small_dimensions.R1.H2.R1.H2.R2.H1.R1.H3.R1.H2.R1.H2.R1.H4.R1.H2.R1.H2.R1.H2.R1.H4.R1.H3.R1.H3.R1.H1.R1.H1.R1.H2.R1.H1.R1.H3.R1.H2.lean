import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2292862 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 12483067962) (lf 548899) (lf 548899)) (lf 59926403964965) (lf 1794255) (lf 110620845065368920025317422)) (node (node (lf 14027071633) (lf 131956831289446) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 51682885648406) (lf 69827176546366)) (node (lf 981886983952629915) (lf 12953559227) (lf 69825364418591) (lf 3178801)) (node (lf 123705863938201) (lf 141300197744825) (lf 130857454854342) (lf 100065759117336))) (node (node (node (lf 9740205138888510980100) (lf 688195) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130303739125901) (lf 15906480325) (lf 508967238281003088)) (node (lf 1237015) (lf 34638307581975) (lf 123159866572952) (lf 141304291786976)) (node (lf 2214846491) (lf 35738356211759) (lf 53332690051105) (lf 3211591)) (node (lf 6644097059) (lf 55531042054213) (lf 132506789404873) (lf 102265050841116))) (node (node (node (lf 253969) (lf 688207) (lf 253969) (lf 253969)) (lf 7449600047) (lf 53331750395977) (lf 8892402629997261095088)) (node (lf 1253401) (lf 12953526455) (lf 53332555817045) (lf 3326217)) (node (lf 14966579355) (lf 106115691372719) (lf 141302345474209) (lf 3277149)) (node (lf 15503581351) (lf 126457663258823) (lf 1941613) (lf 11543273516))) (node (node (node (lf 1140957193) (lf 819284) (lf 1140957193) (lf 1140957193)) (lf 35737416605713) (lf 8265082710607389065360) (lf 8523833435)) (node (lf 7969822190145161576596) (lf 105015911211163) (lf 105180088500219139439820828) (lf 3277083)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 59930162274341) (lf 11543085063)) (node (lf 1044936280432230536) (lf 119310502125705) (lf 132507057873069) (lf 13893025846)))) (node (node (node (node (lf 4630585349) (lf 12885450816) (lf 4630585349) (lf 4630585349)) (lf 59927477723173) (lf 1679437) (lf 140203907735787)) (node (lf 1269909) (lf 16174686353) (lf 999917878962077846) (lf 141304358887615)) (node (lf 3394345040695296950284) (lf 12685107357) (lf 105785658223678075989245982) (lf 3195197)) (node (lf 106113677861009) (lf 7121298999747529801888) (lf 1071984270166769830) (lf 109961363914776))) (node (node (node (lf 13490135177) (lf 15435874371) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488486564) (lf 15906480269) (lf 508966138500743216)) (node (lf 10256632915856673923078) (lf 279253966913847318) (lf 8255152219) (lf 3162371)) (node (lf 2080595991) (lf 69823350956063) (lf 53332622835744) (lf 3162443)) (node (lf 55528357404677) (lf 55531042021381) (lf 131957033582792) (lf 10469629980))) (node (node (node (lf 385055) (lf 15033172047) (lf 385055) (lf 385055)) (lf 16040468655) (lf 62128917192777) (lf 1007715)) (node (lf 252219172996694036) (lf 106115288719513) (lf 51133398294557) (lf 3211535)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 9445746397716005191840) (lf 3318163)) (node (lf 15637733541) (lf 40136939708425) (lf 59930565189677) (lf 11543412780))) (node (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (lf 11215908654132681342992) (lf 12470404365078758056002) (lf 8255283293)) (node (lf 1269787) (lf 104466155389082) (lf 123160135155868) (lf 3178789)) (node (lf 53330676293649) (lf 35738356260913) (lf 486444291670442020) (lf 548871)) (node (lf 58827831877675) (lf 7969930299079227113608) (lf 130307833036972) (lf 12214632502)))) (node (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 3984766960640735870988) (lf 6241755205) (lf 140203773452463)) (node (lf 46731190542357) (lf 3959840803) (lf 122060220711062) (lf 140754603065534)) (node (lf 88521223348365) (lf 106115557073053) (lf 140202833862871) (lf 3326269)) (node (lf 8264866511433774596240) (lf 9445602264933327044768) (lf 7047274597) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 13893173320) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 647239) (lf 132507192107185)) (node (lf 12282175639) (lf 104465954168982) (lf 6376087579) (lf 3252619)) (node (lf 6375858207) (lf 69823216672815) (lf 141302345490653) (lf 3293515)) (node (lf 1368103) (lf 1671365) (lf 7315742763) (lf 123155772080156))) (node (node (node (lf 1302673) (lf 15435874383) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 101553310987325458780586000) (lf 811059)) (node (lf 119307817394327) (lf 1515673) (lf 53332555767837) (lf 3326223)) (node (lf 35736342749209) (lf 140200551866543) (lf 6913040483) (lf 3285391)) (node (lf 11879620745) (lf 57729259970569) (lf 62129722662957) (lf 126455380754476))) (node (node (node (lf 5436219409) (lf 139652339056726) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 51132995510293) (lf 8188166204)) (node (lf 1270064576834289691) (lf 4362575931) (lf 53332690034775) (lf 3227943)) (node (lf 88521357631641) (lf 292768064666533936) (lf 61029808365639) (lf 14362001415)) (node (lf 102816082665643) (lf 8560262142083443753096) (lf 69826572574827) (lf 105565599039546)))) (node (node (node (node (lf 581639) (lf 131954281152576) (lf 581639) (lf 581639)) (lf 95119232770189) (lf 14027432133) (lf 62129856946257)) (node (lf 10537345173) (lf 1499191) (lf 123709622395033) (lf 141304358904033)) (node (lf 8117414157133615939724) (lf 35738356244535) (lf 8265145767599913156766) (lf 3350935)) (node (lf 2885984291) (lf 680003) (lf 7584161893) (lf 131951596797976))) (node (node (node (lf 112160656195725) (lf 13422592072) (lf 112160656195725) (lf 112160656195725)) (lf 3154468903) (lf 1695943) (lf 132507057856721)) (node (lf 12282224791) (lf 35737953558553) (lf 14832853147) (lf 3326211)) (node (lf 12819112095) (lf 106115691405495) (lf 123709890961617) (lf 3260753)) (node (lf 10846928735012479320070) (lf 98531217785703672605851654) (lf 16040960235) (lf 139648446742556))) (node (node (node (lf 1695903) (lf 17046683727) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 132506252353737) (lf 1007723)) (node (lf 119307817394313) (lf 4501284810151336230954) (lf 6241820749) (lf 3211543)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 6913024035) (lf 3187075)) (node (lf 828759099600830600) (lf 468414498119122952) (lf 7315693613) (lf 105565330604086))) (node (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 12953460909) (lf 50583239688212) (lf 2089087)) (node (lf 14698127515) (lf 4362575917) (lf 53332690001951) (lf 3195179)) (node (lf 123705863954585) (lf 292766964886405152) (lf 468430992672604198) (lf 16107044871)) (node (lf 128655344124075) (lf 12175328519692063703106) (lf 69826572574767) (lf 13893058618))))) (node (node (node (node (node (lf 1161964990027055108) (lf 126456320278586) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 33538393350181) (lf 1925327) (lf 110621361578709332567638062)) (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 47834259308566) (lf 69827176415294)) (node (lf 1286173) (lf 106115557187757) (lf 105784551419033653416149022) (lf 3211569)) (node (lf 106113677893777) (lf 141300197744817) (lf 130857454854310) (lf 102264782405656))) (node (node (node (lf 10268844169) (lf 14362001475) (lf 10268844169) (lf 10268844169)) (lf 130304812884133) (lf 13758931085) (lf 508967238281003056)) (node (lf 30238650343447) (lf 279253966913945638) (lf 1794139) (lf 141304291786944)) (node (lf 2214846487) (lf 35738356211743) (lf 53332555735073) (lf 3227975)) (node (lf 3615787041520735256611) (lf 46734143692805) (lf 16175145191) (lf 105563585773596))) (node (node (node (lf 385041) (lf 1695828) (lf 385041) (lf 385041)) (lf 11879702699) (lf 62128917192781) (lf 9445818464107209818288)) (node (lf 18143619768341) (lf 1515703) (lf 6510321755) (lf 3178765)) (node (lf 12819095703) (lf 106115691372703) (lf 141302345441441) (lf 3162463)) (node (lf 15503646887) (lf 126458200178887) (lf 62129722712165) (lf 109962706092076))) (node (node (node (lf 2214731789) (lf 15435874388) (lf 2214731789) (lf 2214731789)) (lf 62126769446957) (lf 5839167571) (lf 8523833403)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 123709890977949) (lf 3326235)) (node (lf 35736342700049) (lf 9371806279240076607646) (lf 486445941139456068) (lf 12214255623)) (node (lf 1044936280432214152) (lf 128106595147913) (lf 132507057627309) (lf 12214501430)))) (node (node (node (node (lf 2483134469) (lf 109964048269376) (lf 2483134469) (lf 2483134469)) (lf 3984766962290204688420) (lf 5436448837) (lf 140203907735783)) (node (lf 1269911) (lf 132504104607889) (lf 122060287959190) (lf 141304358756543)) (node (lf 3394471143134332141588) (lf 103916399599773) (lf 123710025195735) (lf 3244349)) (node (lf 123705863905425) (lf 9445602264933595545776) (lf 130857387475110) (lf 10201194520))) (node (node (node (lf 109961364504713) (lf 16107044931) (lf 109961364504713) (lf 109961364504713)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 132507192107241)) (node (lf 10256777031044749778950) (lf 105015642742935) (lf 6241869851) (lf 3187075)) (node (lf 6375596059) (lf 34638576148511) (lf 53332488618016) (lf 3195211)) (node (lf 1315075282931302404) (lf 97926090784102505085681668) (lf 1925227) (lf 13892812828))) (node (node (node (lf 647199) (lf 15034081376) (lf 647199) (lf 647199)) (lf 11745452199) (lf 53331750363153) (lf 1007699)) (node (lf 252215324504653832) (lf 12416639129) (lf 6241869853) (lf 3244303)) (node (lf 1318945) (lf 105015911309487) (lf 9445746397716005126304) (lf 3342687)) (node (lf 11879637129) (lf 44535120453641) (lf 7315742765) (lf 117659287601196))) (node (node (node (lf 5435957257) (lf 14362116182) (lf 5435957257) (lf 5435957257)) (lf 11216124826914795126800) (lf 51132995625029) (lf 8255283261)) (node (lf 50031738724379) (lf 1548349) (lf 121510666272924) (lf 3227941)) (node (lf 87045020344130017658339344) (lf 35738356260897) (lf 486445941139210276) (lf 13422362631)) (node (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 131957301805228) (lf 126456051843126)))) (node (node (node (node (lf 73735) (lf 123158187999296) (lf 73735) (lf 73735)) (lf 3984766962290204639244) (lf 7315497029) (lf 8855513644349823500462)) (node (lf 46730922074117) (lf 1548453) (lf 123709622509769) (lf 140754602934462)) (node (lf 121506572181645) (lf 12684992669) (lf 123710025162911) (lf 3211583)) (node (lf 8265006124671624773776) (lf 9445602263833815416992) (lf 57731273498697) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 13422461000) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 778319) (lf 141303419363537)) (node (lf 14429659287) (lf 101167352037526) (lf 6107586587) (lf 3260675)) (node (lf 3468267126628559306774) (lf 69823216672799) (lf 123710025212065) (lf 3342667)) (node (lf 30239724199971) (lf 1630279) (lf 7449960547) (lf 10469802012))) (node (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 101553901283135817486237712) (lf 679987)) (node (lf 119307280507017) (lf 12953526425) (lf 6510321741) (lf 3195157)) (node (lf 53328528793625) (lf 140200551866527) (lf 7181475939) (lf 3309935)) (node (lf 15637717129) (lf 57729796874249) (lf 7584194637) (lf 131952938975276))) (node (node (node (lf 9731940489) (lf 15033204832) (lf 9731940489) (lf 9731940489)) (lf 12953460911) (lf 50583239802948) (lf 8188035132)) (node (lf 10671595675) (lf 4094124077) (lf 69825498701915) (lf 3260711)) (node (lf 106113677910173) (lf 292768064666533920) (lf 61029808136231) (lf 15033171975)) (node (lf 129204361732267) (lf 647245) (lf 62129856929839) (lf 12482797626)))) (node (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 130303739125925) (lf 14832771277) (lf 62129856946225)) (node (lf 1253525) (lf 34638441930803) (lf 123159866687688) (lf 141304358904001)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 9371954918371161129118) (lf 3178821)) (node (lf 3422855203) (lf 811075) (lf 62129454227529) (lf 139648178307096))) (node (node (node (lf 112161729937549) (lf 126457259802696) (lf 112161729937549) (lf 112161729937549)) (lf 4228243499) (lf 1827023) (lf 132507057660081)) (node (lf 14429905047) (lf 4362543159) (lf 14967070875) (lf 3350935)) (node (lf 14966595743) (lf 106115691405487) (lf 141302345474265) (lf 3342673)) (node (lf 10847144907794593103878) (lf 98531217821735768159698950) (lf 15906726059) (lf 100067101294636))) (node (node (node (lf 1695919) (lf 17047347326) (lf 1695919) (lf 1695919)) (lf 35737416622125) (lf 123709085524113) (lf 1007707)) (node (lf 119309428072601) (lf 4501284810151336230938) (lf 51132995575837) (lf 3227927)) (node (lf 53328528777241) (lf 9371810785588751548590) (lf 59930162520133) (lf 3219847)) (node (lf 1044936280432230564) (lf 468418346611163144) (lf 59930162339885) (lf 12214362166))) (node (node (node (lf 10805715081) (lf 15435874404) (lf 10805715081) (lf 10805715081)) (lf 11879686289) (lf 1761367) (lf 69827243663423)) (node (lf 120409073885339) (lf 4362575901) (lf 69825498701855) (lf 3260715)) (node (lf 123708011454623) (lf 106115691421857) (lf 495452590436827174) (lf 17046683655)) (node (lf 1417261) (lf 1695949) (lf 69826438324327) (lf 12482936890))))) (node (node (node (node (node (lf 1409359877) (lf 131953878499386) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 1925339) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252833928) (lf 139654083887216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 51682885550102) (lf 69826371108926)) (node (lf 33537319477275) (lf 106115557187741) (lf 105785658228184424664121374) (lf 3309873)) (node (lf 123705863938193) (lf 141300197744801) (lf 1071984270166769830) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 15906611405) (lf 508967238280806448)) (node (lf 47832447000599) (lf 279253966913945622) (lf 6376104027) (lf 141304291655872)) (node (lf 4228128799) (lf 69823350956087) (lf 53332622934096) (lf 3260743)) (node (lf 1351717) (lf 55530236715013) (lf 15638257865) (lf 10469531676))) (node (node (node (lf 647185) (lf 14362001487) (lf 647185) (lf 647185)) (lf 11879702695) (lf 53331750395921) (lf 9445818464106941382832)) (node (lf 13745439023113) (lf 12416639129) (lf 53332555816989) (lf 3326221)) (node (lf 14966579351) (lf 140200686117047) (lf 9445746397716005191888) (lf 3211615)) (node (lf 126456052433063) (lf 1646665) (lf 7584194667) (lf 11543371820))) (node (node (node (lf 5435957261) (lf 16107044948) (lf 5435957261) (lf 5435957261)) (lf 62125695672337) (lf 6107603027) (lf 8255266875)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 123709890863261) (lf 3178785)) (node (lf 53328528744465) (lf 1581121) (lf 486445941139456036) (lf 12482723847)) (node (lf 1400875) (lf 128107668906121) (lf 131957302051020) (lf 117659958689846)))) (node (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 3984712917445207425036) (lf 6241787981) (lf 132507192058031)) (node (lf 10335994004) (lf 3959873587) (lf 118761685827734) (lf 140203773386943)) (node (lf 121506572230797) (lf 12953559213) (lf 140202833862875) (lf 3277117)) (node (lf 123708011454617) (lf 9445602264933595545760) (lf 1908841) (lf 13892780056))) (node (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 1695823) (lf 141303419363565)) (node (lf 10256777044239291965446) (lf 855785096552431766) (lf 6376087635) (lf 3195139)) (node (lf 4228112407) (lf 69823216705591) (lf 123710025212121) (lf 3244363)) (node (lf 10773348923200854310916) (lf 97926681079912863791333380) (lf 7449976939) (lf 10469670940))) (node (node (node (lf 647215) (lf 819279) (lf 647215) (lf 647215)) (lf 12819226795) (lf 62127843385361) (lf 1007667)) (node (lf 252219172996694024) (lf 1581241) (lf 53332555767885) (lf 3260687)) (node (lf 18144022470681) (lf 105015911309471) (lf 9445746397715736690848) (lf 3309933)) (node (lf 12416508041) (lf 57729259986953) (lf 7584194661) (lf 123156845821996))) (node (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 11879702701) (lf 51132995624981) (lf 7315628093)) (node (lf 1270046982769180699) (lf 35738222026797) (lf 123160135041180) (lf 3309861)) (node (lf 87046200935750735069642768) (lf 35738356162593) (lf 1892455) (lf 1695751)) (node (lf 10994736881380318609451) (lf 8560262138234951729288) (lf 1957999) (lf 131953610063926)))) (node (node (node (node (lf 188423) (lf 12885721152) (lf 188423) (lf 188423)) (lf 97318390292645) (lf 7315628109) (lf 9372022478413690945710)) (node (lf 46731190509573) (lf 1351829) (lf 123709622509721) (lf 1153061708313116862)) (node (lf 6936696433977169445004) (lf 864795044787617948) (lf 140202833862815) (lf 3244351)) (node (lf 8265006124671624741008) (lf 565315) (lf 7584161895) (lf 10201366552))) (node (node (node (lf 112711552868493) (lf 117661166649416) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 909391) (lf 141303419363505)) (node (lf 100615985504407) (lf 104465886920854) (lf 4501428942933745877018) (lf 3285391)) (node (lf 10805829787) (lf 96114251527134608856825886) (lf 123710025179297) (lf 3178833)) (node (lf 56628540137507) (lf 56630687899719) (lf 7449960491) (lf 126454307012636))) (node (node (node (lf 1695889) (lf 16107044943) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 101553901350691461298487312) (lf 67076786634802)) (node (lf 88520954912905) (lf 1531963) (lf 53332555702301) (lf 3227925)) (node (lf 53330676293663) (lf 140200551833775) (lf 6778806307) (lf 3342703)) (node (lf 12416589961) (lf 468418346611163204) (lf 7584194605) (lf 139649520484396))) (node (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (lf 16174686383) (lf 50583239802900) (lf 67077457805372)) (node (lf 102815008792731) (lf 4094124061) (lf 53332690034719) (lf 3309863)) (node (lf 123705863954589) (lf 292768064666468384) (lf 495453140528414790) (lf 819207)) (node (lf 129205167038635) (lf 745551) (lf 69826572574823) (lf 109963645616186)))) (node (node (node (node (lf 40133852209157) (lf 13422362691) (lf 40133852209157) (lf 40133852209157)) (lf 103915460059277) (lf 14027432077) (lf 62129856716849)) (node (lf 1286293) (lf 34638441930775) (lf 123159866687640) (lf 141304358772929)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 9371950412022486253726) (lf 3195205)) (node (lf 2886000675) (lf 1613893) (lf 7047258185) (lf 94568469331996))) (node (node (node (lf 112161730035853) (lf 131954818023496) (lf 112161730035853) (lf 112161730035853)) (lf 4228243495) (lf 1958095) (lf 9445818464107210014928)) (node (lf 118209782210711) (lf 3825655833) (lf 122060556427418) (lf 3178761)) (node (lf 10671579287) (lf 106115691405471) (lf 123709890961569) (lf 3195219)) (node (lf 10847144912193109417990) (lf 127008023060679) (lf 16040943787) (lf 102266124582956))) (node (node (node (lf 113261375897744) (lf 14362001492) (lf 113261375897744) (lf 113261375897744)) (lf 62125695688749) (lf 132505178546321) (lf 1007675)) (node (lf 6789122479188201341064) (lf 4501275802401721630746) (lf 6241820701) (lf 3277079)) (node (lf 35736342732817) (lf 9371810785588751548574) (lf 59930162520101) (lf 10200743943)) (node (lf 1044931881714614408) (lf 468418346611146760) (lf 7315497005) (lf 109963377180726))) (node (node (node (lf 14026940553) (lf 16107044964) (lf 14026940553) (lf 14026940553)) (lf 16174686381) (lf 47834326425623) (lf 69826438225983)) (node (lf 12550660251) (lf 4094009373) (lf 69825364451415) (lf 3309867)) (node (lf 88521223381137) (lf 141300197744829) (lf 131407277777095) (lf 85772107743256)) (node (lf 59926672416811) (lf 1794253) (lf 69826438324271) (lf 117660227125306))))) (node (node (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (lf 59927477755949) (lf 128657491869900) (lf 132507192090855)) (node (lf 1237141) (lf 16174817457) (lf 122060287959238) (lf 141304358887647)) (node (lf 2213753419977885646860) (lf 12685107373) (lf 105785658228184424395685918) (lf 3326257)) (node (lf 123708011454621) (lf 141300197630113) (lf 127558852591782) (lf 10201096216))) (node (node (node (lf 13490069641) (lf 819267) (lf 13490069641) (lf 13490069641)) (lf 6936768500368374268044) (lf 14832738445) (lf 508967238012370992)) (node (lf 47832447049751) (lf 252231819058266134) (lf 6241869907) (lf 141303352131776)) (node (lf 6375612447) (lf 69823350956079) (lf 53332622934048) (lf 3342663)) (node (lf 55528357404707) (lf 55531042086981) (lf 16175145161) (lf 109961632350236))) (node (node (node (lf 253959) (lf 14362992726) (lf 253959) (lf 253959)) (lf 12819243183) (lf 62127843418129) (lf 9445818463007429755056)) (node (lf 18143619768329) (lf 12953526455) (lf 6241869909) (lf 3162383)) (node (lf 14966841503) (lf 140200686117039) (lf 8302034753247350751392) (lf 3277151)) (node (lf 11879637157) (lf 44535120453701) (lf 7315742821) (lf 13892943916))) (node (node (node (lf 2214731785) (lf 17046683732) (lf 2214731785) (lf 2214731785)) (lf 62126769446929) (lf 6107619411) (lf 8255135803)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 123160135155916) (lf 3277089)) (node (lf 53330676293657) (lf 35738356260921) (lf 468429893160960036) (lf 12885426183)) (node (lf 58826892337187) (lf 8560262142083443769540) (lf 131957302050988) (lf 123157516910646)))) (node (node (node (node (lf 4630683653) (lf 12885590080) (lf 4630683653) (lf 4630683653)) (lf 3984766962290204688396) (lf 7315529805) (lf 140203907735727)) (node (lf 1220629) (lf 3691405347) (lf 999917878962077846) (lf 140754603065566)) (node (lf 121508719730843) (lf 12953559197) (lf 123710025195679) (lf 3309885)) (node (lf 123708011454609) (lf 9445602264933595480224) (lf 62129454243941) (lf 10201235480))) (node (node (node (lf 9887797112474236461060) (lf 13422420040) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1433647) (lf 663631) (lf 132507192107217)) (node (lf 10671562903) (lf 104465954168998) (lf 8255168603) (lf 3227907)) (node (lf 6375596055) (lf 69823216705583) (lf 123710025212113) (lf 3260747)) (node (lf 1417381) (lf 1638597) (lf 7315742819) (lf 117658213859356))) (node (node (node (lf 9961593105864873607174) (lf 1695844) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 62128917192721) (lf 811091)) (node (lf 252219172996677640) (lf 12953526425) (lf 6510321749) (lf 3293455)) (node (lf 35736342749213) (lf 140200551866551) (lf 9445746396616225063072) (lf 3211631)) (node (lf 15637733513) (lf 44535120437257) (lf 62129722662989) (lf 11543543852))) (node (node (node (lf 5436088337) (lf 131955757547606) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 46734814781461) (lf 8188166236)) (node (lf 1270064574955225115) (lf 35738222026781) (lf 1826911) (lf 3211559)) (node (lf 87046201075363972919820304) (lf 35738221944865) (lf 61029942616135) (lf 688135)) (node (lf 10994736881380318601250) (lf 8560262142083443769480) (lf 62129856929895) (lf 139650191573046)))) (node (node (node (node (lf 319495) (lf 126456722931776) (lf 319495) (lf 319495)) (lf 130304007577771) (lf 6241755149) (lf 1974385)) (node (lf 1243008891927830532) (lf 103366442385556) (lf 119311441666201) (lf 140203706269886)) (node (lf 8117414157133615939732) (lf 1564735) (lf 140202699612375) (lf 3277119)) (node (lf 2617548835) (lf 581699) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 1712335) (lf 141303419347177)) (node (lf 118209782161559) (lf 1515577) (lf 14967087323) (lf 3293443)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 123710025113761) (lf 3211601)) (node (lf 56628540203047) (lf 98530627489893313900199942) (lf 4501501009324950700074) (lf 131951865233436))) (node (node (node (lf 1433759) (lf 16107823216) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 132506252353741) (lf 1040507)) (node (lf 119307280490633) (lf 34638710399027) (lf 6510321693) (lf 3277077)) (node (lf 18143888220177) (lf 140200551833759) (lf 7181492323) (lf 3252619)) (node (lf 15637880969) (lf 360328107062231048) (lf 7315693645) (lf 102266795671606))) (node (node (node (lf 11879456909) (lf 131956428636256) (lf 11879456909) (lf 11879456909)) (lf 132504104607919) (lf 46734747664404) (lf 7248511036)) (node (lf 12550643867) (lf 35738221912093) (lf 69825498701911) (lf 3326247)) (node (lf 106113677910169) (lf 292768064398032928) (lf 495453140528414758) (lf 15435874311)) (node (lf 128654538801323) (lf 876623) (lf 62129856897071) (lf 12482895930)))) (node (node (node (node (lf 40133852274697) (lf 1695811) (lf 40133852274697) (lf 40133852274697)) (lf 130304812884139) (lf 14832738501) (lf 62129722499121)) (node (lf 10537345173) (lf 34638307680279) (lf 119311374549144) (lf 141303419248833)) (node (lf 1302559) (lf 69823350956091) (lf 1843297) (lf 3227973)) (node (lf 3422871587) (lf 55530505183301) (lf 7584161865) (lf 100066027552796))) (node (node (node (lf 139271) (lf 139651399532616) (lf 139271) (lf 139271)) (lf 7449468967) (lf 1712209) (lf 9445818464107210014896)) (node (lf 963870386419859607) (lf 4362543129) (lf 1810525) (lf 3211529)) (node (lf 12819095707) (lf 140200686117051) (lf 123709890896033) (lf 3293523)) (node (lf 12282355879) (lf 117661570236615) (lf 130857723322538) (lf 105564659515436))) (node (node (node (lf 1187857) (lf 15033172052) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 132506252353681) (lf 8523833451)) (node (lf 7969714099905612644488) (lf 4501284809600976371738) (lf 6241755165) (lf 3195163)) (node (lf 53328528777233) (lf 9371810785588751483038) (lf 59930430971973) (lf 10469212167)) (node (lf 1044936279761125512) (lf 128107668906183) (lf 110016382146554406048989228) (lf 12214460470))) (node (node (node (lf 11879587985) (lf 17046683748) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 51682885648454) (lf 69827176546398)) (node (lf 14698373275) (lf 11658630518499585654812) (lf 69825364451359) (lf 3326251)) (node (lf 106113677893785) (lf 106115691389089) (lf 131407143297191) (lf 94568200896536)) (node (lf 33538124898341) (lf 1925325) (lf 69826438291503) (lf 123157785346106))))))
set_option maxRecDepth 524288 in
private def p2292862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f4309451b8876146a28ec43b0a39146621d85188c2b10f430a49e7849e279a4adc43b12b5295e1a2869b072129562fa895494a727043394a51877a1602527c463149b029424049c5877a2712525c69f0f611b36366804e91cf140c1fc88e70e891ab635680029493195c523c4cf0cdd243603f890c948b02ec1584271850609c402e48c78b7a07e21aec025118d0d6e1ae805706b51cae1fc86010e561d6c3a748cf919e27e2521c0bd0561290605b8488947f1fe402e4a3d8052039a51dc30b147307d41714a378c121a4251ac6570cdd106e20d84250c8528ce018822a946316642b24a2f8a0213f44744a2d941a11ca515c33f060a232c4b54a298d36182c31f4a27944e013a0b5c04f02d6289e36387590dc92896029805106c525f60eb83e8891f0ef42474335866a25f402746cd8ea21b32511c42509cd28861fd840109cd287e3ff880709ee1ff2463c45d118d2876018811494370c0c19f838e91af235c3d04a198b42182c32244eb820613aa50bc6090bc2190a50ac2d30725284e05082a694230ef42434a0f82860232506c64f08de159a497c2b1055e02d44974a0b81620372504c1bf055d281e3228647084a16e420348df8bda237a483c38d0726050c4834a0586860d0402e4a03873a0f9a500c5150d2927fe142890693fb0d541ab805c93f702dc07249f9804602124fbc43d086e19124fac67313e7192c23949f188c6120a4f7c5d90baa21f24f6c40509cd27ae224862889db0704308858289d313b41fe84e893d3195c33949e78b7a07da4f2c0f7022d278e0e0860d0b05278614489df804e07824eec60b0b42160a4edc46709e211fa4a8c6570d050d361a6895102fa0472354c7590d52000a38fc7570e3d276601481e093af182c2c04909858e24224eac07b01aa00aa4e9c65d13a3135c33949cf859a0a5a399c73307f1273615881cd0569242e15982b104a2242a4e5c48b07c212424e4c2f11159271e1878296938b00a41f649c3899e11d24e0c64b08e926fe05186b093430e844d049bd814a0a924ddc3b50af1228613f826f00b909a613488a1009d26e60ad852a8d931b2402749b78aa215d24dac119011204724d9c04f0e6a1d6436349b183860aba4d7c16106f126b6231847493571124295458783620ecc2c349a985de26924d3c0bb05651cb639683f8934b05641b949a388c611ca4d0c5510ac5267e29080c8933b0e842cd856a9337059c06449998ace193c23b4997874223fa4cac3a108f11d0605b82cb05611cbe3a086b587f21ad439749938aa206c42bc4991806e08b24c7c24b03f1263633a898b8c921592468c17911a126262ea88ac930f005400b82a6930b15944c1c6490ce1260619c82e492ff013c19b897d8d9a1d4438b497b8b9a19c24bcc07f00b915fe2bf81dc92ef181c2c04975864a0dc24b9c5910f6525c613a805c92df16643d9496d8b4e191a4b5c28b04ee01724b4c45d00b91ca6059848a8d571aac39483f892cf15442b24965889e18a24b1c3c30b4a0efa4b0c6570ce1257e034806706ed25762d685b30ac5256e0a084bb0a352566231848092af0f6403583d492ab15442bb49538c9a1a0a4a8c0310699253e30782750c8925360bf81811025252e129824903c1252619682a492831934339434d9282017407a834d05c925060f8894092230b344884947877a12424a2c72b07f1250e18382e492830d2c171493f85f21f3249ec2bb06f124ee1a8835300b924e6288869292270cec489493789ee1a0a49ac13512570b941738139125524ce1a782b092630d1c1a4805c925f06fc02e492d84ea0782495c24d00b924a61928680924f06bc13e81e2924b0d5c15849238386077a392c7510e49248632b891f8bb219c248ec09b01b9246e32e8672923315442c88566922f0b4c0d7830d120124561138229085200e2489c33d00b9244613c890f835e078a484c1bf12112436123890b82720172484c3410559241e139805c920b0cfc172490385a2240604d829691ff118c23b48fd877a161a47dc4d108f11b7e3ad86de91f309e40d782cd03b123de47b827904fa206247bc7bf050e1f4a37cc75b0df123d616881de91e706bc3e748f188b20fba477c84300b91bee37087510df523b614386448de71d4437948eb865a1a0a474c04f07f21b24473c75b0e55239604482e491c702c415848e189a2058429348df89de19fa46ec1c30b0d236e09f84bc91b312f409f835891af1394271840691ab0be440548d389ba19ca468c18b00b9233e213803c919b0a1c0bb83908d7b013c01086c70eb21af2465c0f505c91b46018822c8d77013c35d86d09193135c29348c780620212462c17b031e0172461c39d08ed08ae0fc822a9183059c1b948bf88be152a45ec2c5116922ee0b0837291730b341c548b7897a022c24848b581620aca358c003009e1ab43ad86c88d5f000c35886ae9167028415248b180a2014c1ac48af838a0782456c65d0ce122ae22f82890c8922a61fc87330d73000c35d86b8914f09f431f48a580da228e027826b11431b1c3ac8700913f06bc116489d86160b84115489b830a05d402e48998b46070c0f048978fea20043fd8895874211ca449c651054522460528482911f06dc2fb8576911b029c27c83231117120432982a49113222443d859510f922262cc85911101221e3f485990fd9) (q (ReplayFast.packedGroup 6 0x23a25c7c5c5171d2e4612f81cd11d22e3e32c8670971b17e42f888e89717056c4644b8983860f0a5c3c0bb09212e1605680cc97070ed41ed4a558b1e29525c0c6490cdd2dfe326866e96fb13dc27c897e96f70fa41ce856296f30be41b84b778c16162a5bac0870919107e20f83b08c3b1874535865f0d012dce0e182b296e3039404380e696d3197c5b44b6f88c611fa5b6c95305452dae193825f06ed2da633088e896cf193c2ba4b658aa22002535c44f14d50926323863d049218525b1c18316c30a141c94b5f911e26fa5aec15b01912d6e05084ef09152d6632e87d696af0c8c0aa837296ab092c0fb4b5381ee0b924b8c28912e12d461db8b4f8e461cb25a6c45907e12d2e326868096930b141594b47851e1ab25a2c3ab0e3a1afa51bc699069e28da5a1c30f0f412d0627b867e9467095414089310c1228ca59fc281061a0e4a59ec5630c9e11ca59dc2d905b616c407786e30e652ce6263867296470c345914b3789ba27a259ac2f313d126d601d89b496670c5c34a4b31899e19ca597c5ed0cfd2c064248b00965b21e441f887108b2124c2a74b2b906e0ef44344b29813a1ed2593c167099e14ac239840b08a51b4613f86d0964b08ec1074a7189de14445384b23871a0e4c13f89309643048c097852682430c7409083728e930a443a44b1f8cba2c7617a88d28243048416d4b1b846e1caa58cc5530ac52c5e14680a306552c563278578962718243474b118e5a15543574b0f8ebe1e944744aa38e622b3455188e8961b1a7c34d8a498ffe29244034b0b851a1d32525ca4b0f6d2c2619686808e9b0cb416f45df8bbe0fe43a64b0788ca11ca2fec5fd0d012c163bd882d11d12c0e3bc882b11d12c063b9882511d12bfe0b1837895fb1edc18987d295f71ec418987cc95f3054c05180cc95ef17c4340472f8712290c45044e18e5e138257ac34505612bce187830d0f392bc609482da95df02743d84aed89b22bae2e9866e95d301bc3144ae7885e10cc2924ae587320e542394987930e1d8a571c42f086a1882570ca8b156623a23e2c7c50ec21f0447448c3811e230a56fc84d104e1dd44744a9b85820e4c54d838c953f192c3328667156e1cca195c32b0549173e2e18a9f0b9e1cc256ec74f0c0926ce3118629047e26cc2284adb89de1a0a56cc1f304512b5e421840695ab115c2a54ad3836215da568c4590a952b3e05082b0959b0ccc19886c885df0bbc45d4acb8d5a1abc36485f30e592b26552828d0fb52b1e26085268027005400980cc958b13d42934ac3885e10d43134ac1881a102c23c4abf8e661aac35c871b05221d241d64abd885e10cc2944abb882611e255cc443099a149255bc475082211da075c46501d6132455584b4956b2aac2814ab387320e5423b4ab182a20c741b94aaf8e8a140a556c151025e0322555c465094a11d2554c125024e1a0a0b7ca2702dd2a9e21a84330cfd2a961cc839b0ca90cbe331832f154717e43404aa188ee0ea43564a9f8b8615ac1d38730953b17b42c14a9b868625aa54cc5f50cfd170e2e185530ac92a5e23284c108e92a562f885c30c452a4e18f89a8952317b43484a8f89de1202546c0a105692a2e00a801301952a2619383290d6d2a1e22986ab0e692a16331831f126d2a0e0b381590f612a063f0840694ff0244268847494fb17d43404a7b8d6e29e639183b894ef15442bc4a7589e613ec4744a73901a101a538ca4f0ff91bee07786fb03d529be2e8899c94db013c3a9860094d7110c4744a6989de149a533c7470a050e8e1d1847894cb098c3144a63861600c411346b1904a21243b986b094c3117c34c854e839b097c2e288e881bf037c0e680e094bf0c2c3684a5d8cae25441b983710ce6049c252850300da258e35d874a928b09e416983888eb728e42034759869e0ba20ebc1cf03ae0aba3abc0ff05c91d462a986548e93155432a47438cee19c426584df0cb21cb239ec0ff05cd1aa6421873c835b1aa435786e90e5a175c0d6473f901a1cf60fa84068e3310e44b143c388720f0a1dfc439077d0f0621c83c0877710c41dd43b988620ee21dbc431076d0eee1cb83ba87730e5c1dc43b7872e0eda388c7190e211c1e38c87068dff1c6437f46f78e321bda371c7190dc51b1638c86c48d831c6436044698e9211a21fcc74907f1013e3a4804e80071d2400146b38ea21aca39cc7510e711bc63ab86f08dd71d5c37546db8eae1b6a36ac7570da91c8e3ab87228d971d6c36547318eb62512356c75b0d591c763ad871c8e131d6c38446d38eb61b4a363c7590d8d1b3e3ac874288d31cfc23446cb8e7a11a21fcc73107f1013e367804e8d8f1b1c02746b78d96013a001c6b700051ace3598002869b0c2c1a6492f859624ba503c9f7140d26fe00a89be8e5710d4395498985f2262249ac05912691af600986bc919b0b4c46649e18b4e278246bc7f911ad259e2c8896692930a344a441b9802e06e2054c015015106ee00b81ba837b005c0de4469873211a2301c4350c05114e2178452875b0e541d64601886a1802302c4350c09142621985088a0710cc2814505886614121d5c395075500860098020877700641dd43b980320ee21dbc019076d1146217845088ab10bc22a45078866141a056c015015902ae00a80aa93c7168c4f14a5b869e1a5a230c43708c1296612581c48c27) (ReplayFast.packedGroup 6 0x1eec3eb8b5919670bcc5984caf8d36315c654817312d532b665784bf146a06bc6564cb18d06090433f4caf813a273a656c7e90bb21eea655c04f0ea532a61c9838d051624c2653c13f00760452652c5d90ce9328e321863f0b4e1182650c4e309ca2a0264fc0fb05c931fe63f82e4993b026c184818113c9326e398806b0db22e1264cc87f064a1fa264bc5d7192b134c33b4a27944e05b2649c4ef14b52a760d88a9c992303ec25e4c7585a6318e01180dc8c3b10bc30e49b3802e26ca60bc2c7182d28ce19f8a3296a30e5c5a84b91887210f42c245eb899e27a22f3c5e707fe17aa55fc395157d2b0e1338b9095472a9c55141cd86d207324d9cac3136528ce21e8a32959710d45654bdd8b462f725c6c39518c52df62198b7c94d710d45c64a2f885e29aa27cc43309f1199e2198a2e81d7199c0754a75886629d25a8c43316a1311e1638c4696730b1c63a4b0590b22c12581c85516052c3e3d48b0e93a70bd44e94b0d86ae2e5a4d0c5e316191b4632d8b388b27164c4d0431186221b4249ac05112692f3e2d08bce991f1fe42034c8d861627925a6c4991699322e0f882e2991307d41734c87887e14aa5aec0a516b9321613e86409907216c2034c818aa2164c2b24c1d83ee0b9a3abc0ff080a1d5c60e82e698ff0b9c19d81f698fb01bc036862496cf2d9c2414c7b850a2ff263cc339055d31de24883df091523f62d288fc96a313dc2798b5084bb174412e862298eb31b45b18a0498e7195c2e6866e98e32814521805c869706fc1a582ae98df260404582b098db0e2c1c68273149129de2c98a7698d7070c2c2863503b531a622581690a55319e225852898cb0c2c07b811a9377164c2a889ba98c70e7c1d288a898c313dc49b864b08fd317e1598143055d31762e0863e98b7195c33f4c59869e1a4262bc39307160d1c5244c5589ba19d2629c2f50f4531460ad84d70a55313e0458758989b06fc1aa82ae962b2c542414c4b8cba19d2624c5d512c1311e19c830505620abc0df8c1f050a017409e8980988b17d42e6858f0c45237e1de8a5111be121a621c5510cae23a435b85c70bf616dc378857b188306740dc4c3f864e17fc3404c3d8172249261dc4210c8d30e632b8a7c986f133c27b86570cde149430c8b40986b17344b04c3393ce1a5a618c317185f021c1584c2d8122137423a4c2b813a1eca614c9e70eb1309e17c8920984b10841d84c239022098c3e54c21901e098c3e44c1f860a29241c447078e0e1cca60ec24d03ed306e04e87a298330ce41c54c17868a0abc1c881bf149130563078690982317346084c13959a1b2427d8682982315442c78564981b28146064c0f86260a5a606cc0100b9302e21e843b0d1d30262dc8614980f15442c78576980b0fec21b843918070ec41f34c0181720ac25ffc02903c52ff601381e297f714343494bf989ba26b25fbc65713a12fd63d5840692f30c943414135826a25e22c4c5a5077a16225f9c80705ea1ee25f8c9c10cdd2fbe34d834507152fb632c85c70ce12fae23b864f0ac52fa63288564898b1314279852697cf11242924b118aa62c425eac69b1432182c22e8bd497cb0e8426e89f4973f132c5cf49238596248a5f1c1b103b92f8616580b501c92f7e073813701c52f7616581c303c2039c071813712e12f6e37886b697af08dc119857697a308b411385e103f129260c18a48979f181c52849dd850e27725ddc6070b052c3613e899092530b4414b46338c6624a44024a4982e601724eec2cd03b524a62cc88008c6718cc3f88bcf0b1a292416182d10fae1e0c4008591100624a40d889dd100e182c4eb8a5107661ff444884630ff5277632b83250d020aa42f680a517ad24a64ee8583100e17b432b892894930be43de81af05f61e841758a1f813a0a5a319cbcf0b1a0bac3fc88010b22200c14386330f7a176417e87a1059a1fec586838b07262d8c0c38931149118ce14382eb0ff218cc5e887ff177610fc22e8bd5100e287c5ebca510ff92f5634d89310d21287e32b84f7143e052c2944bbb850e191432085c1161a1fea50fc937062e0e244a282c70f062eec3eb4633850e0bac2f686070c1a182c40386570cfe1a0427783170c662f5434f862d143e08ac1de8bd717b30b341c44bd78ff201d402e813709212f5640387f90c8e0e3c2e088c5146a1ffc26787fa8c6713bc305860d0ff218cc22c845d071e287c02e8137128d2f4e08b8115084e00ea5e8c69f08b219125e7c7f50b3a20024b4ca19178a25a25e6c2cd07252f2e034806b0c512f260bf8a1497332e643384bc78a221a643474ba3977e2f1c33986770cb217745d14bc78986134c5cd4bc58c161a3c0a386909787169c3224bc1804e0faa5ddc0a51775073619083230d761b1c38081cd0986134c5c8873304d62efe32c85cb0ce1073636387010ce619dc32c865b039a23a42ee826a977b059c1bc4bbb890212145a08653076617b415381b10ae616144014bb98f7a17644004bb784ce07362e981cc976b1d142824bb38986134c3984bb1854e15e405083b309192ebe0b38bad899e149a5d5c65309052ea604780ce974f024c3564ba5881623a25d1cb9f17352e862618b9f8cb619ca5cec31702960e225cdc37106f22d5c190816911d113e627c84f111d12e663248562972f04dc1584b959702158a5c9c3270652))) (q (q (ReplayFast.packedGroup 6 0xbc4671884f0cde1c042eb82148e03214c4258857042e10dc21e870112a23382380c4ad0dcb169c4278831112a210a10ac84b080610041fd8c8f17ea0c4c10a81fb0576215c10b881f085a10dc21e86e5009201043c6837704b2190c34c885b0d0216b4355870104d51e360a8878c8dcb212c201840107f6323c5fa8313042a0aec42b8217086e10f45c186e519c3216c34c827d0c851b961bb881f085a1a0c34085ad0d561ad437287470a063384021823f02da02941544ce186ee207c3b6842d11d2058c3c6c2d10f192e0e42b884b0b1a085c40f876d085a10dc21e82590c861a6442d86830d0216b411b8b1b11d21ad403880690e8e140c2d38b831061332e40f876d085a332c42d8657064a25d4341868112c227a41b985ad046e10542528ce099c7207c3b6842d05f62e7c665885b0cae0c944ba868112c227a41b985ad046e1054670caa900da23a2605c85310963354200840307f6302c17582f905e20bec3e38c8f17ea0b0c10ac21710ae10dc21e809d052e03dc17382150432190c08a85410235302e42b884b0802100c1fd85a70586213c4188c0b10b6309c3e381af19c602746704ce38802100c1fd8297062633865fa8be51085302e42b86991815336e0a5854a9997085c42b8437087610f434c86430d2a096418b837090a7335466d8852944305a435d485390ae216c28f83650b1a100402c805508060fec2d185a7109e214c4188ccb0fc20aec67082eb05f20bc417d87c7191e2fd40d788431442133c4ca808f01ee0a5c08b82d1032933862a8881f0eda10b45f68b5719c2130c2698b9b0e661cc45eb87450e9e1aec301816900e215d429483b50a1133865ab8bed0aa2207c3b6842d0cee19cc63485d70cb623a45eb8b9a99bf133c66ec3a113e9332e21d843d14fe296c3fc82f1199619ca66dc51f19aa0d9410b8857086e10f433c86a50c86336613e884f184e1f1a66ac21710ae10dc21e880d0b46169c143884f10a620c4321869b0d3e216c4258cd91086133c1d08cd513293366175830d12421f1a66bc1af139d335648c8cd3811e33460d289ce944b0a345124ccf88fa15e25cec4f7126e2e742934cc9874215aa53fc401080610ec1fd843d0cba195c6478a5b10b5085e42b8a7f109e170410b827d087a10dc32288478b4e20c42d1884710a5085e42b8a7f042e3322666c56d0389332613e85c119921fe432e866f0ce20bc4406869f1096332e2678842999306bc02a8307122a03dc18382e6998b09840e64c0584c223a25c8c2bf02b20de253fc40307f617a24fbc2bf06e10886398825b04c21b2210fc67906c1085e02d8403042e07da10dc1870a95085e10d88570b82085c5c889f7043e1a6c34f885b199a212a10fc21713ee087c1108cc51086213c2a885c1087210dc2c885930ac620c41ce8c0507d600a442185c10802100c1fd8a7f0d32150c29d885b199e28d426e8bf494ff1e3442185c10802016402a840307f6212c5118195148e333c3258a7f17e92e46427821b0b82215c2d38831108f164c421421b90ae100c1fd88530bd2086c10f88470b462e440e187e105760af4406878d0136273a423c85710a6211c2d181c31721211e3f0885310ae33142e0840307f617a410b8221043e168c21e84370c8a332442d8657172206c44238325101a1a7c665884a908f195c33784bf12c2100420183fb199a212c34f880d05f62fd46678543108e0aa2667c0f70231211e0508439086e10ec2a384890302211c052878c999b195c665ca471085332621c89d6998f08fc4494cc580b6100c0fc4cc3860a2d8c4898c6c9983317c1a5805c997f04b40644cbd813e0a5a65dc08f17e132e62318890996f06942b24caf8cae24da650c5cd0ad52f6608b811b00ea00ea512c32d054527b61ff89ec940318642fc852b0a4a059453a45bf8fc608943f687e9110e17342df866f15da131c50f87df0ec61f6c0d285650b8615ac2aa873307521ae22dfc7e9044a221c3f685cd0b7e1f9c3f08b590cae1fbc34e833f18d916fe2678b8117e21594047841b834a271a1bfc33f05c508963f082251492060c2df837f1226093420d45bf859a2d4c3eb8a1f0b7e06bc3dd45bf8fc232bc650441b844a1f840b9896b0fae32bc3f7841b0f760bcc519441b835e0a5c0888226844b28041408bd9044a2804140841b0fc2244c0188119113a03ec2f185e115010896500828108361f841668caf0712289404e87e1023a045c4e38037027e0864112805d04aa03e42df8a8094031f8450087ef059a32ba500ca010836027408b828b059a19e41c480f7144932d62ce8cad87422faa653c4cf08f128ae1438388940302743dd841b0fc2045c5008caf14561f5c650c2f30fde28ce49087e89457244c07a896b0711280620d811701ee1eec3eb82f308360474515841d0852045c07987d70cba1f844b5805d14660e3c34f8a010fcd28ce1c082550c8528ae20d803b0239280659887e288371f8404e841b0d3e13940c38ca1145625ac140828b194e28cc3048a0094671fbc20d8187013a139451587e112d60a0414587bb097e27a4179803b0fae03d408a4a2b8836061c34f8bcc88371f8c3f087e7195a1fbc34d8a2b196a0cfc3eb8b5908362cc452382f30b8228cc3dd441b8836139c25b868e996b1a6c1c78a490c1e1a5425b841b09cd28ae3f082811456) (ReplayFast.packedGroup 6 0x38403d88429a0313dc2404ac780e214a2542c4f3158d036e04d80b101b60b2c683881b150a126c01480dd01b621e41658d0710362a1424d8867005234043dc84d10786210c04082fb1a560fac1ce89f49a57169c442887f1a4b173433b4d0185963402689c74f0c052a1643c849710ce0f0469587b91a5e23824adc4f71a49036e058809b150a341c409895b00520b2c06e80db0f620bec69b81af1a2534e661388729a6f0ac443988d10cae25ec0f185a710ed34d614b83071a27344c43940db859600a406d4d3186e60dc4036825b144d2b6e2a88bd6950b02c45428adb1022126c04d880f005213dc16580dd029634c43d184d10a4d34c60148d3895b7341c16584970562203c1e0880b062e34ac3d184d115b611cc1d08814950b02c4542495b8782126c04d895a950b34d46988a8509ee217401482cb1a6e34ee3d784d10cae0bec3394a8580522a1269cc2cb1a6d2a161658d371a7234943d68a8517ed34e642e88e10f5d34de04f80db81b6037269acd31093534ce2cb8591107134c61658d07092e0ac41e08d2d1a5f13bc5c34d2d862e2542695c09f12b52ce623f864b0c9e1a0c59c85789a53008c0be80dc99db05c46764c5798ae0ab256dc64b15b61242693c681187e17ec53a4a85950a13dc3fd8d2305f60be425f87ad0f920d3604f834c8a4314841b94d258bd6133c691c9511a430dac2934d1f872e0e6441184f708fd2e0e5c187ca9a3b0ed43d34d1b802a00642424d1981ee287402e4d1785f6274268ac2eb052d344e61387cc9a230bc4633c65d1661057e0af8c669a1f13dc5b74a7b886229ea630c39718c2208a686c015003227c43b84b4f89ee24dc63089a30a4a197c33083b908162d3a516c3a1145a2652685c1550a4d342616581c30566317c0698cea9a0f0b2c682c1c31169340e658872b0cfd34060688d0081b7036c680c17d1085256e05d808d12b62e1a578caf1167533fe07b808c99fb03d402e4cfb8596070c1564cf988ba286267bc0b5124933d60c4817700b933ce2e687ce914f168c4534cf18166038a677c32104be0dc2676c17d00b933ae486889886bb0a0c0be835c99d318f4041863e99cf01744628a4299cb23144254ce1862e17b42778694998717343d94cc1816a0172654c02500b9320e2d68b1a8a17142c641458b8b161c642c14c7198da21f42ce883c98db167c2cc883898af06fc02e4195822e046c09b80750329311e249854c983f114c2924c178c162f1a508c4931421303630585a10c792f762d089d697ab183c02e4b3983620c5c1564b239122142202ac05519852ba602a8cc093ff01544ff4a9b80aa315a53fc0551951292602a8c1e826b015409a4a0580aa31b24fec05517a926d602a8c4692e30154606496b80aa31c24b4c055167124ee02a8c16926301544b4492f80aa2f72495c0551491244e02a8b22921b01544b8472f80aa1cba485c0551535101e02a84068eb701543ad48a180aa2282483c0551409234602a890c918b01544fe489b80aa24ea42dc0551261213e02a890690970154497427180aa09c2421c05512150d3602a834c903f01544b5480d80aa23423fcc05511891f8602a892a8f8f0154489405d80aa01723d5c05511351db62618730887709640f1443780fa020c0f041f383e6095a200c527081a14a210dc2bb06320dc210ac2bd1379016e04582e480b30b1c15740559086015442d8059101a100432e8215163e1eac10d805b0cdd086e02a885b00b2203421b843b097e133c425869d04351bb60478296885b0f242ba4055909e016440682cd042a173430b8679085a1a8432b897b05d619bc42184bf09ba1eac0c3805507f702744e3405580aa0fec0d789b4887b118c44a442d90860854216884b109e195c21cc5cd148d10b602c880d085a0c3c1668657042a10dc21d81870726152c13c84bf0f8e1754337442d90861eac26e8215146a016e2e6884e8007000c37681aa80b3016453f87e1109e08542e6881f0eda10b42cc82bb0ce2193432486590cb6158c670867708220c841918ac311d22ba41bc405986ca0bac17882f905f61fe43e387ab035e027414b82c305a2085430b843900b6016421d843d01ee2d4c0468361017e1a3c24386a70a76150c08b4ce385b60dc4090867309562b0a670c2150b9a29fc3f0881f0eda10b415d8599054a0dc41b98b990cee048c133825f082223a253fca7f109d336e01581d894ff29fc4bd821499b30ed423f4cd58ba619da665c5d30807137c33b4401880610041fd8c8f087610f419f8696981717543384ba382fe0e225c1c4f712b1215e04f89c690a715540d14847897e336a3c6c0a10909085e26b82fd13d1085621e8437042e215c10a863d0f1a1a7c34c880d10b610f421b821710ae336432048318162038a3c6c43d086e085c42b82150c7a19043c687e11062211c143880c908f1f1c4258259103e1db421682f905762e8a418c857042a085c21b843d19091e3653f884b0802100c21d83fb087a213c42184cf148e17643e386730502203435282f114b6323a380c4bf022d1b960d7822885df0c64177421599aa215c429884b18161f8415d8ccb0f1a0be43e387010dca08523c6c43b087a0c5c192885b0d321a52372c64b0dc91c0666a88531096302c3f082bb199619b4427884710ad085666a88531096302c3f082bb1996)) (q (ReplayFast.packedGroup 6 0x21da358c04f0cf20d943e681af01b61e4c15f8d3715123564577829705861f9c43986570d022544412884902a2058c35888e70dbb12fc36e48e7955628d44d685d70b5a239a544c1af063e0c943ff87e7058634d469b8aee950b058c364495b86263562392ca25153a1a0238ec10315dd1b7607b8195011902b602d82b0809f133c32b86dd056e1c740b38013009e1c7436e82b702ce02b400981a50e4a0bac17c82fb12b60c9418b84cf05c60b9416187df0f761e7c5b581f501f61fb44d08a8092b70b0c6a24725864a0b0c6a3471d899e02b433c836501b61e1c3c589e9146a34dc60787950ac2171c2eb86f3969e11e236ec4cf0cae02b437986dd02ce004c38e804f9aea013a38ec1a502ce133c18b89e905d60a5c04788e5062e351456780c88de70afc36ec4cf0cae02b40d283650cf2036c3ca8a470ac227d4342c2eb0dda11e2056c67906ca02b21e9c0bb091502b605683d306ce17aa1e9cd0b057e0adc35280db0efe06bc1e981610efa16c61898a1e87a7133c3bf83d30f060bc44f443d3835e133c1838297011e1e5464384cf0cae2fc451686810b8217343c485ed0f32169c31e40ad81b61a943428d0b01590f2e1618a4484930c2414b40ad863e0c946b481670026133c32b8167064e0ca419285eb148e2a9c691895b15ca2dac33e80ad099e326a056c1670a56103c21f8a8515ca17041938329064a177c2d585af0b620f2c0358c69019e033404980ad0db21b7438e8ba70de61c941d683b708e6194c0d181bd0ada15d42c6824910f90f2e5728167064e0ca41928a890d8e1b2436d86f10e6a02b422980cd13360f3c1e983cb174e11cc2ba8653037a068a6b4c77f0f021e0c69b81af05860c1c693ca1f0ef91a16685868502ce004c32b84cf009f1a0c279843315ca013a342c7870eba1dfc32b84cf0bd6291c2e089510d02358c60786850bda35a43cc8795114e175c6934c9b950a14ac6bd85d70b8e326a6bdc4cf0cae2a146bb88e91af3171c3374d778bae19ba6bac2f91181013e342804e8d63024c06182a5055219341478681047e1ac26b9cc5f121a07626b8c2c3159d0f5e1eb83dd0b2e0eea6b7c23711452dae194832502ce0afc5b585270a5626ac27b844f15121b6c05680cd0192001435e4d6d91f6033c0048d5a9ad7093c30a4d279a4e1e5a60fc6bb14ea1cec60f4d698ba629aa6b3c23d0aed356e23c852b019e01ac56083cf08a60084360873a980b2efc6024d599a6e1ec2690c71f0755331623280ee997b118c32a404f809e1a02330c66109e61a0a607c66109e63484341422196ae0882487c09f181d08861108b9a899b0aec5ab8bbf180a2e6a06dc4cd1036036c3f782bb10f22164416877b10ce133c662887f05a222cc59889f50cee2fb466f865b074e17642e6883f17361f5444280290b4e096448748b385a20bec17c87b9197a1f5236bc0f70dae22cc0464cc58576344440384cf10b220b43bd82eb06120c1c59889f50cee1ee43ea86590cb6104c6af8cc5173534ee0d2856a9a2f27c439083b8899b133440980db0fce345c42f4c6185a20bec630809f0f61345e15d8657064a1dcc42480c11a6e1ec434082d1013e31844ba837300da08dc5548a2698c30bac6b2893e8a430aec1b944cd81b613343f1880f1ab21eb42908b6d85d60be46ad87c88a430aec29044cd899a0bac2f544cd81b613346b382d11a1e1efc17e85ea899b34dc68b8b6d064a0aec63084cd1a760b4404f85eb052e0be40d787ca9a2f1f6432b8d691a2e1e7a6b4c2d1013e0a5c0d787bb05f2351a6b3c7a30cae0b4404f8297102a06bc55c87be9acb06bc14b4d5b85a232f25b6cb6d05a2343a65ec1af1979343e0d7890096db2db43ce8d0b8cae0be45984b6d8bd60be46a88b68957317645234a6d8b3617442248a64936f16444db4a2d8b3a28b2446c1970375133619284f7099a2db236bc653051e11d423983a90dad1a1627d8d0a809f0ddc2958237009d1336192873d1aae13dc6ad84cd111a343c3428169076a08fc55c8a6c9ac705a41bb80710a55133619284f7099a343c34289530ae60a8a39ec43508661a1210cc115022e00dc10c873d09cd2f9e27b8be69ac3119c25a4b5b96b61a0a6afc1611abb0bec1b94d5b89ee0aec19289790c9a192c32f86610546223423f86850a5208fc2b98445945e18043958755088a1aea5b4c2f10f79148632b832513d214844bc4ab98d0a1a0c2fc8ab916d11c1607b8c89080d1876119823716960a8a027c071009e1874382826a9aa302646a84d598cae345a510c1551441355e00a80170551355607a81169aa719b42394d51816633fa6a7c65715da29aa36bc6b3012f1b5c04b4d4d80de289a563c06d158d2d3e396800d0dab1b5404b49378bda06c42c244cd88f63184687893708620ee432f8661169e1c84266873094db25e44a986850cbe261c21a8a6c9a971f3c1d087c29a93195433d85769a8f17ac3f14d45864a0c7c3eb4d43874224625d9cbbf0ce62ecc36443e387c60f02369c463076a120c23f847508e604bc00780a9012e1b4c36c4d4184c60de206dcd4100460b2c06d809b0162210c0704d418596036c4184d3f859620c604d88309a7b256469e478d8b2e0ed43c64d3d890a0ed44194b398b4e34f23c6c78d167134f622e83ee9a6f0bec59b4d2f813634ae05b80e381c6) (ReplayFast.packedGroup 6 0x9c59c470586161c122dfc30f0b7d31b60c48c74955b0c3466b4857859e215a52ec02303b1269e2aa83a10ac6187c1ee48a5817a0172443c15d06f11d8e5a382a4869b12646c640ad815a20ac42a8779009e0d3469b87b71ad213fe32b86811a16013c28f84ff06e208dc52e44ff93d2131c26c86571a162544340837106e6140411b8c0511490d36056831f100a0c5c69b8c9b0f6d09b6136805c815b342c056834d0cae1a0464382f105d62a9c4a88aed0be217e46c08aad011e28cc3b1863316d206bc14b82c309fd1d8e68580ad14660d3432b8a7d12a22bb434085f10bf236045538aad011e269c2f684ff0b1a16644448c6d110e161c528886a89ff342c32b8aa712a22bb434085f10bf23604556809314fa1d8c6ab8d83104e35f426384ff0cde1b2430d8b4706ee030c1524d839aae17e42e68d39146a131c6be47638fb61d8c3f485cd146a131c2388b110ac5269e32b82c31b0606bc3e887610f82070c33389a70f95360e14b82eb060e25ec3e74aad955a2aac5704d8182c6099c1bb40ad863e34dc51980ad1a8a1e843de8d5585860c4c6c14c99814227c2056c0ad06992e4e1bc8163172502b669b8325062e326417580ad16a61e7a056c2eb058602b264cc6571a162bb45198aa71a6e0ca4193867912f627a42638d551932356618381af058630ac14b4d55971e1d843e087c508772b0c57f434d8cf20d94351834d08763552643c6571ab21a02624c2f116d21e84544c2d1151110ee5198d370876166454ec2d1153910ee6858657009e34dc34085f912a213bc5768a3314fa2a9c1688a9d0b9a34e451a84bf098e303c6248d7f074223c424c80290a92321c0a5879d0f6a0ddc0d785a50875303e1688c0e9ab335643384d559a160d3432b875d0f0e1e2c6aa878305e227a45768d809aab0d346aa85990f29355669b877d06121e2c3c3804f1a16195c53e868114662bb43cb85ed0bf21dfc6c38781013a1e542e68a35097e131c6bf83a10f1216942c181c10f56355468c4d8f835e0b441838900869b0c5c1928327065234dc1a64d8d8052321a1a6ca3318920d346c5c2eb1b13238c6c3c77d0efe36161618d83835e287a1a6c65712f627a42638b8f0cae2bb46c1834c98931e041688c489b07099c56f434d9a160d32471c2c311c53606263837106e62aa4561434d9466195c338897513d20dc42e687e9097e0c7c3ca87b30f9e0d344004d6985f20bc43e98d69100935de26c8d768b0f118c05282a90b0e120a6bfc5631632155444987310dde06ea6bec5f114d61cc40518d7b8dde35ec1524a8582a22a126bdc2a9051e06ea6bac23f0e5535be0938a269ad30c246974d598c360dc26a9c19d0375351e3ed87309a730e541cd85629a6b03dc69181169a5f027407b8d2318ca045c693c0310fc1348e27184e50e09342e15f80a89a0b169c4868bfd037e076a05cc0b901e602325fec5a7121a2ff402e4c9b86122d4a643c181013e039a642c657190d312632b8a33190902a60548c9b1891328e15d87ea99370adc15d86570fd2321e6138c858f7606bc48788d30f3d31a615d87dc989302a4621c2bb0f010f6e021816c815302a41ed82b7181f34145f2c65710f6234c3da8c2715121f425b5c499005234fa520c5c112cd12ce24a8d2e87b702a415b83db0cae013c46984b311e320e43d38c2715121f0a418c5a711e112ce24c802910610f6e2b683c50782195c054829909660adc02785970e7a25443408c3f11a613bc2fd8a411a1a2b3c0c0809f169e118c1da84830da6028426c80dd00360f641ed83950742199c54e826100de0dd617c8374969f21ac1d08919184e069448787ca959f1ecc3d287af0742164c1da84fd0a02175c4ab8c42948312545204a9d8f661f3c544c1af121d28ce17c8c4891a70bec46948e788c63362054c2b701521e5c0e18c5f11ce1e642d1890d03b606bc544879491cf070c15980a111ce1e242d288dd07660ef44f8879091cf195c2cf87950b9a25ec1d0856b17d60bac2d8c1a50dd902a625982b7009e239c3cc8795015216c43c485a7134e06fc51989271513309c3bf4a3389262a222d8c3a11232309c0d2877f0b621df417d8be481531e540278c270efe06bc05487890b4e116451982eb05f6349a054c7950f22118c05483a11aa6164a544c02700ba144c1e94a338cae1a043388c270bda1704642877e81531e4432b878b0f0e0a643c683b509fa14044f886810ce617ec26c87310db202a2473c657096629f236ec0fd00b912ce36e84b3064a0d9c51944b389660c5c47349918baa1eda259c9910db903c625980f093230d9c49087948dbb1b7432b8367063e26443de831311a61e824c8c65706ce0c1c18488d30f39256e3c183070efd1b761928317056e1b744738d0f0f75239e15b88e28dbb0adc18b83250f021dfc0d786b1985e0a5a027c04f06ca19e406d87930d621b74473895b0f9a0bac41287731092356418487ff13d213642638b791562096c60248e785d60c7c3ff8309166e1ec236ec2bf0f251ac6358804f1a711ac6027867906ca1f3406d8793057e2a2441287731092195c34086b10ffe0bc455889e90ce20dc41b984c7176e01b46b746b1809e19e41b287cd01b61e4c15f8a890cae1a042f686a51a6e35640d78aef10e61ac41bb825911ce1b7451a48e78b82173452f89911946)))) (q (q (q (ReplayFast.packedGroup 6 0x1e7a382cd3719060afc369832706520c9418b80f91afa0de4009870504b2228c047805f12c217043c58b530f391e2e0d7829704520b0c4a181f119fa1e7a2b3cb110acd1c1630e86d38cae2a9a30ec0f9057e0de4067806900260c9c1948d7d114503e617d861d01f213fe17887a083e7009c04240f98c3a0f6c17580ad035e268413e81f305e213fc11685e101f2323a27fc03101f203cc02e8c8f0bc22b620f9c2f10cae18741ed80ad05d60afc027867906ca02740d7827d13420a5c1618d450fae0d6c4a8868109de17b404680a1054a0aa432981b109fe045c25e87ab03e6323a27fc27d097e235c44b85e109fd187630e86d305f21e72369c0f70da51bce1618d048da7187417586d3188217a4214804f05d61bca369c2eb009e1b4c379c09d022a06143f046d385f21874056865705d6013c1b2809d0cf20b9418b86810bda1b4c01d84e50fc2045a369c05300a206141448361022e13fc6b784bf1a96268c3e5461d815a1b4c30e85e10bc62fd407f85e10bc62fd42e08a35097e250c18b895109de12f230ec6d3015a0bac0d7827d045a08a40f881f50c3a03f407f805d006a2fd230ec2eb04fa06bc11481f503e208b432b87b3009e0d943798457006a0174382808f12860c5c34085ed09fe19043d3858d0c391c1650789428de706bc33c803917ea01444a1831706c2254416184ef17fa0a5c25e87a7011e12fc4ca46d3809e31d407b82eb009e02746328d2719ad18761d08cad0cda11e2259cc65006e1c121edc2f916d102a63b48730803300641ed87ad0f1e2db400c83db0f5a1e3c0548a890f9102a600c80a887b700643c786d31a06218417d80a905f61f243798c8710ca0b4439e861d0fc612cc1ed473d85a2169c64e43db90ba0bec64388650cae2084420867113d217042eb85c709961ccc4a8850107b51bce17d86571042210415b82bb0fc612cc42e8c3510ca09f44a8868112c22fb45cf85010bda17042eb873307b613fe22c85a70c810f6e37b86810bda21740d787e30ede210441983bf09fe218c61f89bb07b61aec0d887fb00be2ba227fcc6b114d0f6e61f8acf13760a440dc40a99242218200cc6d31a0600641ed87e91a6e1e5405482f915390d36168834c87b72c1c369801909fe340c69b80a9015a0be417883db0b3a1e2c17c883087b702a417882f90cae02b428f873d0d021bcc1ed878b106300a42d382d1069a249c3ce46f38cae35dc2a885fb0de623c424c85a7005220c45a683b3073a15e448c81b1034a23d2478c2d111e11bce1d085931a861b5c3368ae50de502a628f80a90cae355c39e89510d0224bc1b8461d8e7a355c1b8837302ba053c30e88a2960f1b4c00c84ff05a232123c5c7a70fea1f0c0c0809f19ad0f6e32b86811aee25441d0895d0dae0f6c572866d1a710f6e3408d7d07b6331a36bc4c7160d0f6e39e80a91afa13f428086b516361cac37383db06ed13fe681878101521d743c3878b1a6e1df432b8d7d0f32147c27f82f105f22f944a886810f061dfc27785ed04fa1b5c3c484590b4e19042e085e10cde101c25f8c908daf195c6bb868112a21e2c3c3859d0742257460786d70cde164c2638cc7955e012439546d78efa02743c3875d0cda1b5a607c3a10b3a13f44d1866d0b26158c6638d7e97cb0bac17c877f035e268200cc0191b2924be11b8d3480330a641628019181d1b4e192892f0fc6218468186d3097e0c5c61389e905d60bec6c4492f9a061b4c4978d45097e0c9418b8d3713d21e7c17582f909c613943dd8a39150124be4978325062e0b1400c8d9117c924be68186d30f1e0c5c18f8783097e34dc4f4877d05f21394497877e9a0719e41b280db009e1e3a64ec029124d1b4e192831f193a218440080ad0fd21e5416280190da621ea557caa70e622abc6814c9d864a361c17d8d8b0f0232746a24d8b85f60be418b8d8a9b0f0c946c387810fc6351469b8c9d993a1e7a6c3c921062e361c471878e9b0f0c5c471831f12b634dc6c34d9b8ffa0c243d74d9985460a940db81b5137d365e26c85de9a1717ec3404c8386120c1c3ce4c418b760b9a5d5c96113d210542528c8296d717742e58732915722ac02e4b4f814a2d3a5b2c2f90f752d6e3318b5b12912d3e5d589bc926f02945a5893705512b3e16c89bb187e3102497c30b1476327c20346d3813634240e1892f00462ba200ccd950da6013c32b8d37189212cc5b58d33009e147c6858aa7187e23c46868019169e239c1da8d350cfa0c7c5b285748da7365432b8d37009e30fc55384b31a1a2dac478859700322d3c36984bf193900663d78acf11cd005e00c80170af136563ca8d9505d60bec17c8d869b2b195c3c3878b0eba35f433884ff0bb20c5c18f895b11a636226c9c09b01c10e6e1ca839b104e16642b34d91858626c25b9c2c316e5123e249848e9b1b0b0c1584b4b969626f26c1c493078135f630b80ac9adf02ec67f4d6982462aa432682a49a9b04ac0948953054912d623284b49a6b0dcc1b8806d1add301612d8c04999316746644c4985f231224e2c5a51389307e5738c1e980b0be460244cd85f21332500c5f11401111621a844498930bec6244d23885e3532259c2c5096522ce17588b296230e6c5884d1986163462635c5a318d5335e1858d34938b125c4e24a7f8d3629fa63ac30b1a4529ee00c8a7a9673) (ReplayFast.packedGroup 6 0x18cc311866b03e5042e0cd810a83e700041908323057e1fcc3fb876515da042c1b486330343188c2e6880082171b445c78ac311d2058c49e40ff8c1e1824138805d150200c42f1822a801724340f9400180020c5c005802f9092059c55e400b81f22164218843316de21141fb83f507e601340258045086a10bc49c869910aa002c3e28c9b12861ea4074815905f6024426e810a8017098c2ea86248003000417d82eb062e03e4017831700020bac172800b0a3e0be417d836b06ca06843ce80ff0f3e2eb42778a5b0d261a9c3168089106103fe1918321062e000417582e305f60be40d0879d03e2002c28f84e90ebe0b94267836b06ca03f407f875b00ba102401a805f0d761cec5d6852b09de10fc34b86930d4e185c316845308560f141d7400b80020bec175831701f200bc18b800105d60b9417d800b00821e7c11dc08b07a1002e18b800105d60b8c17282f905f60dac1b4836701f20c84191808b03421e943af879d0f6207d40f8823b0f5e118c05280fd00ba017c366874712b2141436b800b0012033211dc51112721a5c34c85ed0c261edc24787a70b3e330c31141a1862e0004020c2eb16a5002e36686b70d921d1c3578b470a0a010432d865480030c5c07c800102b2002c641802f062e00040ac800b19060b9411d808b03420f443cf423b8016000418b832102b2058c0a881a10f4a1d7c102c39b0f6506866418b52801700041b6816702c605440ac82d5062e03e4102847b1a1a1b445df820b034225fc117823b00160c243dc87a50f3e1cc43a2850512b202841e8c2c31265002e0ac80f9005e0b8c1058bbf0da207ec0b1815916a62a0c3d2879f0e661b140fb800b146e2642102c00106da059c0b1815102b20b5418b80f9040a0f5c18487050f4a1d7c2ea897f04761b445df820b07a10f5e0008159062e03e4017831705c60794000836d02c605641088a830f4a1ebc49c86990f6e1b445df820b0baa0f4639986c50015084618b8b52840b07ec000816702c605440ac831701f20c843688bbf04162c045878b0504220c2410282e28423208c3b888e88417136402342058a2230ca017cb530f71002e107820b001600ba000c2bf000107b64f38690837b16f45aa40018b5e00020d0c0f90646293c052850513e21d141cb8730815314144f887450e8e0e5c39884d9007d011e2ee867680830684153400187ae0de400080f904c6098437f82d50da22efc0f686730cee19242ee85d9040a07f405489f5008e04b41ca80cd01920fe4396800500821bd43a9871f075a06f430183d1085907b65df86d105aa0c5c26c80a9008e04b409889590192136426786d1011e024c5df81fb0e0a0b8c0f689e7042219c42ec887f0bb227bc43986c38d321a42108c669042107b6412882d104607b441542118e5a1aac35786c3005e0842382c2d50612366c3dc87b703da1ec2108c2e303ca08440d281a7052e0b0c3f440a9866e25fc05487128dff0c5c19180130da22efc37f89f515ca19dc2098c048dff098435d874b04c603e426784d9160214145828c051606293c0f68822800300042d7c8d30c9630b225ac337007e1c5a000c2bf00020f5e11a837887371b445f683d711d1068e32d84c7096900562778a4e8003000465f800105aa03e40d183370e2e0e6c366801501910e6e1bc8069019d068e49e8013019e2acc36880691146066c56140418da225040d188a8807f1b44339867713ea2b9432c84130d69000618b8001008e0104191812d0262024c07c837912b22eb401f839b07af13641d389f48737023c01f86d107360f5c2e684710ced00fe01f87ce87af2c442e685990ac50e6e641826b0e060e6c0d7803f052e2fb41618d4687371f543e687d30f9607b634c8938807f35643f44001807e0de400986d10d8e1ba404988a30002066e26c8cd480032b0c00081ab073500fe07c837904b2099c0348071019a1b4402f819b190607b44fa8ae50cee104c01f41ed80be066c6418317099e136401f882510561e943e0882d12861a6407a869105c6093c02e419b811e320c18b8bed0cb219c433985c10b5e11b432a829f0f161f3a01fc03f01260b5418b87310e661c4c3a2874f0dfe1ae419b860303da0a84052828f0a122eb40cd89f50ce619dc32485df0ac2068a0cdc03f0e621c8402f847108da0f5c1db819b0ce2192417282e30af60ca40f88cfd0c3b1ee43d887b70f6a305c3d743298faa1f343e987cb13ce2f1a0cdc5df0cd22c4432a40f981f20afc0cd837302a20dc403686d31afa195c4f489610d02131c26c82370b5a0ca46138ade8653228c13587690e0d066e38286d301f20c7c3b287f313d2131c26c819b06520afc5df8c051725066e382831f01f227a426c84c70fe61d9419383290da6066c30e816311d22fb4400419b8e0a0c7c6a280f913d2136426386570fe61d9418b86d3012611c4236880117da2c4439986550d72066c6c8891910051c1607c82bf0e0a0dcc0a8815902960dc403686d30cae27a44b08681097e131c26c82370b5a2b84587808f112f0c244f247058e0a0afc193832901f227a45df8c27098e136444b816315bd225e5df837904c22b7a382cd37057e1b4c1938329064a0c5c05680f919061c140b189e912c2131c26c85c1112e20c40478ae117da30aa44bc7c517da1f3a418c1af04fa1e2c14b8a5f0586)) (q (ReplayFast.packedGroup 6 0x17340cd8ae31a722b0a38bc5910aa2005c4158855033915ee43e8775104e213422640c788f6185c06384e9104a21243b98873033a21d422a883716562f7222ac4e900020e842ce86d113ea13641b98bed02c61cb435587230e6a0eec22a83d4833b00042a885910d8a05440b1837117ae0e6a063c0c70a22305c37d869912720d3c5e3860f0a222c4c45286ff0d8a052c45f84bf1236235a063c4e9018e0674227c82510921dcc2268876833b1444063847b00021c5c5088c7106e60dc4368815102c61cec000837302c605441b8844f02961bfc3db87ed10fa20f43e9819d074215ec4fa84bf013a323238bc0c7111200041b983710da205440b187170e772e3c0cd825f15be25ec2e6864d15c634e44c3844c8e2f00041b8882b0ef22154440887d15b6189a063c61709d211ec39d87170b46182c4eb858307662cac0d880c68e77000460b86ff0e75031e00087e710e616741d086c50552031c1ec471789d21c5c000882510921dcc43985510b220dc45eb86268e771a645e389390c1e1cec35b814b0f5614843cf473b8c1e144434c83c10922050c02e803308be1ecc3cf87a70742148442389f48e2f13a443a471581222fe2389c45d12d91c1e462810a8df71bec2484705892231dc1e046ff82b21b1237dcd8309151b1600083728a2f145c45b444d8002113235bc69908b21444623436780020dcc0a88371105e1dac41e825f06cd19ae36886490aa2155c3398d970ce118d61a782ae8c4f00041b9837102a2058c21d88a28c4b2e9c55045af95a2127c2a444ab88f634340528b4f149e0aa421885050466258a226c37306e20544226419d8cba00041468ac91aae0a8c58b82db05b212ac1b886d10ce208e40ce83f70b5d12ae1468001054a0a8c58b837306e2030c1198163150a1aec36f8a9f05b603bc66284ab08e916be0fe86fa8af700041b287fd0fe61d943fb84e90ffe0dcc1b8814b02a211344028699178e15ec49c8255027e22c451f457b8a221a3c3d08609056a235c25e8c8e89d3000446044b584c60dc2227c6d104c6082c5df825b16050ad62728ad480671eac45f84e300660ad2226c19b0da22b0a223c3710877082c3688c04885b01a435e442b889e14aa204c1fb13cd0cde19b869287af16f4127861287a3058c1338378879b119423a436b879621ba1b4c77302ce004a15ac609080d08f62198282840b049465f41f38af615dc1e683b681ff196c32c81f280671eac27288be8003000407c8033100e0c6c18e83190fde03e4403865d05e220b442c877b057e0d9c58f86d10ce61ee426c836b0faa0c4c07f8163073621fa07fc0f90faa21643bd8379058606bc451829700d22ea2019c31701fe08f418d831d0066197417886d10ce6133c26c8849104a2c7c3b9836b0f9a2bec16181af15de0a5a019c65d05e200cc15a815902c608144bd86d1171e066c56f433789de0f5a102c8550ef220ac3db86bb0da219c45b58204856b0bc415f83790066197417883cb1a1a2c7c36886730ce2136415a826712f6171456f42b58da2215441587b7180a08163e98afd1b0900ce32e82f1057e030434c810b12721a4c3488bfb09de18246868b1f0ce619c425f85c1050608141bc814b14c2127c01983d70f5d00ce0a5845f00a2101c019800a850710c45b78844840b117c34c82590c8e017c14181850f4a0812141ca610b4e127a11ec0ff05320afc000831701f20d943b287f705061ffc0b384cf066e18cc2958baf09de04c434986970d4e17b43058803100215442bb81b1047a0ad44bf80a100d6033219bc16706d208d419b813117590da60b382bf06f10cde26780f909690a0e07f8317057e00041b48337045e090411a83d105d60bec31983db0f4208ac0d0880484571a64085869117f600c414186090456178c64743d18a3e1fcc3fb80f907a220141e587fd0da22e3c0cd87310e8a14141ebcd7112b10f4615f8699021624e4349869117f6014422f87fd09de182c3048b9116de200c64783790f420ed4019814b00161fd21b4c0ff00020c5c096813112b20f2c3fe433780021fdc3b280ff062e03e414c82bf12fe0cdc02f81630e2a1c7c36d810b100a099c1b4863307a21ff41eb86970bda189c311844700d6113433685cd019e268c04983ac87af13bc28a895900ba02840df82b487a311ec28886970bda189c0358b8486d31fcc3fb876506cd042e34c86930d2214545ea40ff81fe042c18c8d110fcd042e07f82bf00020c5c1b287650fee1fcc3eb87ff06420c8c0b384cf0a562ebc277810b05f618cc1b683690d4e1a4a1b6c43f018212743fe8463014a268c44880cd073a0f1c1d9801b07d21fd21b4c7a107b60bac27783230fe61d9418b80f908f61a4c34b862d0c6a17b4305860f0c12200c1158801006e1544647857709460a840da850913362e9c3a2410b82ce133c29582bf177a1b4433989f500e219645d240ff80020c5c1b48d0d02160bc432e831b063a0c6458f86d10ce62b243ef879f09b20d9c3f6836b0f760c4c34c86930d222fec28a80fe86d70afc5df8c0515fe23a2085c36900020c5c3eb87fd149e13bc1b5810b0bda1a5a1b5ca4f09de1a643494369862e24e428886990d2e17b408582f10cba0c643f6897b0fd10d9e15f86d1171e066c0f9c43b11d1042e15f80010eca20143fb87f30fae0c84191810b06d2) (ReplayFast.packedGroup 6 0x24c22387b3014202943d7849109160ecc25089cb128e31dc3da81dd0b22264a020c51f007e0bec3cf82f90f521d7c3d2800101f20104085809301861d8c15482a50f662a140db81950b9a166405441958f6a1edc30e85a30b0d042e01f82fb0f3e01040b181510f521d7c3d282f90002042c0ca82a9054a032c32686510ca60a3c576847508ee131c336800911521d8c5658a85047216da0cac03f06de058c0a882fb0a3e1d7c3d28001014202943d785110342330c0ce87b282171e740d7879f0ebe1e943db827d02160aa415280cb0362194c00d847508ee077433680090b1a02a43d9410b8f6e042c3cf4041807e0bec17c87a90ebe1e9416a800106ee010404987b303e6099c12f85cd0b3202a410a82a51b321ebc05080c5137e1ed428889a7032907ce1bb875f0f4a1edc08582a9019a1d8c119895f0e0609aa085c0a1014a1ebc60b844e808300fc17d800106ee147c3d4875f0f4a0be407c80cf0192257c05080a3014a1ebc288804104be1b343a386e10a0e03b40d18bb703e6007408587a683e71ea435e8cb50f6506862ca859f0f6a065624787a680831ea43af87a50c3a228c11b823311260a8c0f986530e4211dc0048b46805f00fc017804107b6031e1758d84808300fc01783db007e0bc43eb86330fe61d940fd8001018206bc02087ff02ce133c5d783771ac614ac2778259066e0db4049844701422004245849109420ecc1de83df07c2200c4c981dc808300fc17887d7008218cc175800106ca031c0a8816306de1f5c538851f035e1fcc3b281fb032a200440285cd033a024c06180a9054906763148cb517d62b0419440c7807e0bc43eb800106ee010453881af0c661fdc0fd82eb06ca20040ca88051b02097c2e680c7196a2fac06480cf0012028c35e419582061a644d08b130d1e323c46b860f11b1042e249848a808300fc1788a710c661a4c34b86990bda2014020836f034101060d7803f05e207ec175800106ee09644008041018e201411580530215031e049803f05e218cc3fb87f30eca00046c0825f0b9a02a410a82a3054a36643fe81b1018a26fc40188fd134e1fd2054c28f00062fa2020c0c9019e0284052801b0ffa1444226844f092215fc34b402f805e00fc17580a8805f06540ce804106a60d440d7803f05d600bc3f387db0fbe1fa4267805d00be09ec52f8a630b8216ec170809d0236288c21284a30bca185c337864b0cb211cc1d383a10d561cd4593402f86a60d440d781fb020600fc175800106d200bc11e84ab02ce133c1bb8d6315ca14ac12c83370126111c05080c700b912ae1a98351104a017402f827b14be298c2e085bb05c2046c25f842517e219bc2f280930c9a366415188750362115630585a30b0508f6000808f15de059c19b8376832b06740208351007e0bac1b280c1013a03dc04682e7047a0652020c041007d067601f82eb1a5e0672227c5110df50ca64d983a908a20a8c5a38736833b00fc17580a9007e147c175800101f203045b2819d045e1eac04e80f716a60234173811706a6028405f84bf054a11ec32682f90cde1f3c2e68328833b00fc2778511149e0672226c51109221a5c2be86fa888f0aa41528763046619343818a470c3e09aa19bc4cf0a5611e45f880cf0012187c6ad423d93da07da08dc11b00ea045a117c35105c6093c34b419d85f21f2a063ca6305c20232054c34f16a500fe15f80f9007e20b442c877b0152113444240a9807e03e437f87b9105a21643bd800110fe02a436280c70faa05440b1808f018606bc189839b052e0dc411982c305521fba063c0f9007e21fc41688590ef6067444186170dfe1ee4274887901521b143ea8151035e0c4c4d086d117da08bc4388455107e28445e7850a815303e401f882d10b21dec00086c502a2111a01fc2bf018e113c01f857b09d203e438b86c502a208f43688bed045e030c0548958845f118c55b899715661cb439887230e8a0ee42828b6e807f13a411780c7066e00fc41288490ee6067443a860b0386162a01fc337089e031c34c84e908c603e406086c50296054411e8d0d0da22fb401f895916de030c1cb8ab7132e067453c872c866f13a443980c7089e08f43628151029613a411780f901821a6401f895916de030c1d989ad097e0cdc43d8bdd093e29843834337889e1b1406080f9018e13a40a58151047a1a6401f8959018612ac19b403f8da213bc28285af0e8e12fc01f44ab845e1a64000837104b2031c686823d0d8a05440a5861701822acc4d6843b097e19ac2d7868d0c4e2f5c2c6864508be1c1a19bc699089e0cdc117444f818e1dc4422882310d6113c226886e889f031c41188450ee2067443684e910d208bc30b86990e0e182c22a845f0d8620d4606834f0b8222b43fe422f818e08bc274800110d2209442487730fce029443986c502a2058c1cd82a904660dc2117c0c709d2000407c86c502a2058c11e8d0d06e21b4422784ab0fd21f6c1cd844d033a08bc3f687eb0d32182c5e285a31155113e000837104b2031c411886b089a06741cd886f10da11541178699126220d21b3c05d11363052063c0c706ce13a42274367818e11ec288857b0e2e1cec5088c710eb625ec2e686491a72158c1d083668eb720ac42a845510791cee44088510eee20a42264717800215442c886c502a2005c1b886d10e2e))) (q (q (ReplayFast.packedGroup 6 0x33c06488fb152e270429386c3079e01ac051800908160eb438d86cf0d8e1aac28483310bf9035643d86fb03220e1c50287b510c627fc0bd887509a203543cb809104f21f4414388810ba22fc20c8c0d50f2e218c37d814b062a1fac0c8892b0ff21ed443a809109a207143e882bd08f20ea41cc8d5a838b1bec18a819112561ed443180d50f2e02440a587eb057a033c00d81c511f106461c580d510c61bec02980570e6e0a5c3ac87b503221da634f869d1102220c3adc4dd18e51d660818b288e6f035443186fb035e1f4439b818716a621d4401873b8cba32ca39bc05700a61ed40c8869d11061c5e2ec870785fa258206ac8630df60c540bf818d19ea1ed443a827309a203543e885d9072d03560c4817f035e2ab406a891514b223e213bc27707151bee43d886307121bec381c4dd050e09e437fc88107321f4237dc38d07121ed443186fb10ea1a7c34e88811106195c13c89ff0fa225ec17988cb10051bee3da86cd0cba200c37cc2e501ea27fa366c2870d8b10e444046c389a226e230dc3a90d5d0c5618a861b10061ade1808339058231ba328c393071a0d0c4ff463393ba31ec0df89708c4f0b04058809b0052242467a80dc8c37197430d81af0fa221ec179891e8c37186c58f88628c3f06bc30ec87b0bb21f4230dc31505821ed459489c68bcb13740fe45af85f215f62ec8b98862b205c43180010f2e0b142be831510ea3134672880d0046167e04d8a0a8b1702c4499457d902e15f44418019102d0c5640b851f062a013c43143159106205c18a84e88afb000443143158afa205c17d84d7062a06bc43d87d10aff176433b4315858a040c04d80b1052e24cc431857f0629161e15f80138026357a2bfc4cf05d60c1c48d88028afb1ed404f85168af7135c33b85cd10f5145e16580b11a523392285c8510eee141e32e82f106320a3415d821b06e60a8c16c8121046601b45ed8d5289ff027c274c86300021e5a270c2d10f2d03e62ea8b8f0ce219dc314865b0a4603e2255c5cd0b36158a1efc2bd0b2e0ed41ef44a39702159224ecbbf04161b44396442388460ec2247c4d7073104b61c9838b03121f1a055c2a7054604b4055444f92fa0f9a15accef1996113419182b4889b2e3c5cf8ccb11d22b0c44344478f9e24643e8442d8cc62c2220bc4dd0cdd103626c847287fb197432a43a381260e8a1efc0a5169e2d9c670848487b70c243d143d18cba1fc21ccc5d5072f0bf433b436f8cb235e21b6c4dd0122294a1b4c2e307ae1a4219bc65712a21a041b889610c362eaa194c4f709090ba619d8c8a85c319dc269872c856b2e7c1b88373029e2b0a135c5991941099e15789e1118908f61fe84050bd108ee057891c843b0ba410e82e48027059c15f82fb09ae27a45de82350026274c5cf86770ce62e2c2958abd081e192c32c813100e223a4366897f072e1d1c591403f96a603dc01f4239902a1efc3f885d9115908c63f382bb102508ae1ed87bf05e61fc2109cbed177e1f3a0fec6730cee19745dc41f385e2197467141ed8cba19c416c812106e208c40fe88a283bb062c67a80da839b0ed42cb8578821710d4655860281ff045c08d87e080670e5c1cc8482805f0c8412d8b78800b19e40008365018221043b788210f920be4002802f0fc600cc42f86a702ce0b0c07f8c4d177e217424e837904c2096c46083171b220ac443183c30142042c32e8ab10ce219cc36485dd0ed9042e4bf8b7d023e34f459c805c81ff000407f4033800200bc3e482f910421dbc420867906ca147c34c8865184217545c88d4107a212d40a88bbf0ce219dc32d865d09c225fc20b8b24805f00043e488210ede21041b281a110be1a644328c2113120be40174005800200143e482f90586073442f803310ca175425a8671062e1974158869102161fea0e6c0010f920be4410876f108223045de8317046a0984158808b039a1fec32e8ab1176507360f6875881ff0be416180ff069e2912019c2c3189a00043e482f9006603fe3fd865d01fe19c2019c933011628dc0fb8758800b00043e482f910421dbc42083650fc606840028c21131200be6a08151096a0c8454286f9005d0016000885f0fc61f2417c8865000a1fec1468319137a21742888c17162626a41b987ad02960ad435b8ad70782138c28b40058002219442f87e30f920be4060803310ba02945df8005029603fc33b8671097e192c54785ae800b000442e80a510ca20843b788410cf224f41b980c9019a098412d8323000a1b2435d842d168e1d541e282a70c060efc0d88b7710c60ed42cb8b6683430be40b3893d04c2073446040338002144449c8bc7062e0d441a988ef006626943d6419d8b9a21820cac1c316ed042e0458c2881ff176443040f9881a138201fc351183900be5df85d50cee19c407f8417041e084c0cc81ee80030afc017803f01f200041788806800300bc01f80f900020bec3dc400181f200bc01f82eb05f21f546c2800081870b0c6b2400181f200bc3f7803f05d60be43ea8d2f10f200042678d6302ce14ac1bb8103105a1dec11e83370126111c0508cfe805f0afc0174041851a0852017c03f005e0104054c2fb09fd0106017803f05f60be43ce8041069e08ec4a14041807e0bec17c879d0ebe1e9400080c10f3e06bc0208a830f620ddc2678baf04b20cdc6b1852b09de) (ReplayFast.packedGroup 6 0x45a46bc87910e624843e648cb8f9a0bf443c892110e51f6e2d287da917f195c14682f3065a06ec4a489610da2082c57848b7916e22bc40987cd05f2247c43948b7915e0b1432e80db0b161ffa458c02303c522be058809b058a31b448382b091570b2c0ca87f900520efa453c1c3058e2784483880c8c07090430148a585a6276244cc60b0d21224626e8ca482ef05dc40f43778c161a3a12fc25f06420dda154c0a5057e0c945a78b4b05520ecc2f681b10ae622262d1858486b31d5c1b142478d221a3c31f8ce9028e226c12388c506b1221e3e382e4910716342c887768413082410186228df31be41c44245871a091409b807f00b9179e0fd85e691031f1c02e8935071121ee19f8b5290eb135c33b486d833a2192112c7d90f3e08943f6486989f62aa429348638b4e11745e048518b461d62427c60f068e1a5238dc9c10ce9187626785cd0e36192c337456d8ada187215ac56d056911562b68d6a87af15b41eb43698ada0da2027c455009d111e2b684468e0b15b43824195832a013a392c725009d211e4bb804e908b24dc027483b9a0e013a418cb73009d20a66c8804e902f342402743e38ada0f8a406c9b1009d200e67c804e8ff333ac02747f799f6013a3f5cc0d009d1f7e4e2804e8fb7237c02745898b12013a3e8c9fd009d1f16498804e8f6b294402747ab979e013a3d4cbbb009d1e5e491804e8f172f1402747779452013a3b6c9e3009d13b6276804e8ed32864027475991ba013a0e0c1c1009d0ef61de804e8c1b183402746118c22013a303c607009d070e0e1804e8b47168c02745a58b4a013a2d0c5a1009d1d562b68a588c2715b430945858b0a013a2c1c583009d16062c0804e8e6f15b4444460b8c16013a1e1c56d078518562b686148b5315b42d443c18ada0f02395c899009d1c6e26788948e070c0448243cd898e0f32366c6af0d991bfe4b380110ac51bee0b2852a8d9b1c2c17f46c5949e02944cf46c3857a028c0a980c88d83000400c468b850a1f1a312c3231a45187e34889e705c508ce32e82328c3b095430a460188d61952274c029016e13a44848cf48af705fc1698029092e039a285c4cf062913fe2228b8f12c219dc269873115b913a624b89fa88770e4c1c6827f0f8d09de182834d030624ac3e38276869b0e341c9828b0f8d0ad622e80530b4e1914604871281ab1b043aa404f8876142c15a87b50612035440b84ff1252218c21d82b50f6a013c43a81a5069a2a2443d883b0fa213862ec8cc8887703542748816856b035440b82fb10c6000426e879705a2294c33b808f0c3e142c14b83070c39086617d82b4809f035440b84e904321f440d7850b060e013c44082d1121e0a5c3da886310f6023c26b83158b9a2fc210cc04f1102035440b83151946142c3f5885110521ddc17c85d503421e5c168857b0f6a13fc184829710f6218c0d28889099e2632027c86301aa205c027800109c1013e28f850b01aa205c21d82eb05f60be43da87d109fe0a5c431804f00022d4c07b88830f2e0d4467682188877035440b83150fd6328c42888290eee180431287d110c62d5c21d462581aa205c43d886300021e5c66f873d1075180606a8817062a1fac651885110521ddc43d8863099e2cc432c865b13ea0e9c5cd45fd899e19da285c0d5102e0c543f5850b1005035616680d4888b196c261866e875b198c47543838c021d5427984fb088a1cac269852b02ca1aea119c2f31815071605180c9040a049c445414d8146053406440d590f6035418687d10bb20c04401865d061e1ed41758c5510c506ee26e82f513d1035643d886301aa0e0c2fe87b50376222414381c510ea133c52383ad0bb2023c55687d0838b061c34f8392837717f43da81c5062a1fac06a8233099e21d40c381bb08da11ac5f585d90b9a1f44440869f167d06ee26384d9070621444148777037619542aa855311520ea404984768377133c263868b07060c5c4148777051e0a3431288030dde0cfc4418681047e06ea345c2bd062e20a43bb82a90546028c052828f051a18944018745067e140c4a9888284670c543f581c5057a17f43da80d5062e1a2c0478297034a283411982a9054602841468cff100508ce239868b01260e0c18b88290eee08cc4418a350d020dbc2e6855b047e180432a8b470e9d08ce1d083a7057a0e0c18b885110520cfc1a3885b100624ac02f828d162e1d2453f8655054a26fc44086c50ab608cc4d9468b857a0e0c18b8829135a11d423c886d0ca611941d383a1054a0a8c41d80a103621b0c441834910b627fc5b180270d161c140f046c3946a1a041b785cd1ae917f60e2809109ba0c543f582bd01aa0c5c2fe847508f2194c1d082a3107606c401389e111f21bfa1d6ca470abe11e20e2c0d50f2e21ec43181c507060eb43da86c310ea1b3409688030d9f0bd44e846c3831a1c0c1c945fd8f8e2c7c40143ad838a1e5c0bf809f10ae0e4c0e88b63109e03721c1c65d0cae200c19f8882838b0c543cb887b01aa0e0c0e288750d3e0eb440187c7067617f43da8023069a16a445745fd8ed2218a1d6c1c510ea1a7444186570f2e21ec34f888110c60eb458e87b4879f0bd433943ad92f62a2417987d0838b03541c2886310f60714441833f14fe200c32e86c4838b195c431879710f6291c2ec89170fa1064626882bd0122)) (q (ReplayFast.packedGroup 6 0x1b1e02287308d7b011439946bb808a1aea333c0450d91184e02286c68bcb011439641ad808a06b22acc045176d142e0228742886b01144df4433808a1af2218ca7d0fa50fde5598463156e199a1f4c45b07d10fd61c68393068622821f9c27104590f3e3bf80010f7d01362888495090d00ce26782cd00660d1419f85bf0f3e1f5c5ac83ce806700cc166843107ed00ce02683f3068a10c4019404d859a0bac0198345067e16fc3cf82f50fad00ce02683f5008a118c23d84cf059a2bd46268059014206c439b8d0d12b200cc4e1847309de13c4047800f052e071c34b83890bda184c0a585770b5614ac2ac840b115110c6180830d05d6133c0fe43f78d360a1c1c5404d809a0fd616685bf0f3e2c7c3eb870307e60bf43dd808915590fce16685bf0f3e1fa4268836b0cee023c2ec8aad0f750dae2678a52809b01341b584cf059a0f2c435850b0b9a304404782838cee069468a404d859a1a6c1438bef0fce24ec1758301079617943d7404b82f60172022c3f707ea0fcc026804b008a2b7c4018282885f116c0c7804e850721343698433086a10c4417842f10aa0a0c1d88c2508321fac62d885885072134218882f10820a0c4248458850721042198283109a10c441785a110f222961de849307cd10c6218884090ef144439446d387ee0fd41f9804d0096011443c86d310ed21e6424884090ef21542178ade90e7125439446d38d321b4c42c48038b22200a217c435085e17342cc862090bf19140e585849007154440148518a9202042a2482588b2191a218c431085e167441242b985e207b20c8c15b0321036e2e680da83430ae40d04239845608e2427c1251ad1204e19f88d68017014400546a78b4e204a274c139172d0b2616484e88ca30b1c32846a18d36213a0eec05303b9147e28f86a08d4b147c352449b8a3e126a250c51f0941064e28f819289cf147c273454d8a3e1a9a230c51f08c1146e28f851a8a33147c28c404f8a9a013a2a3c547009d152e2a5804e8a93152402745458a8a013a2a7c54f009d062e0c5804e831f063c027417582ea013a0bcc179009d05ee0bd804e89c7138c02745418a82013a29ec53d009d06360c6804e8a6b14d402745438a86013a24ac495009d124e249804e89331264027453f8a7e013a29cc539009d117e22f804e8a6f14dc027445b88b6013a22cc459009d14ce299804e8a5f14bc02745138a26013a28ac515009d143e287804e8a1b143402745118a22013a298c531009d115e22b804e89cb139402746998d32013a0c0c181009d06160c2804e8a5b14b4027469f8d3e013a29dc53b009d1a7634e804e830f061c0274849899e2b9a412c3a107a9204e14388a4900710c421a85748fff308443244f98a56149c03884f885c32fb41704725865a1c923e2c2f104351ec6181843b02e624ac450833b07151e4e14082cf03131a6c0c4426d84f609b238ec65d079d013e38e87b10f8a1ffc17a865d009e233443b404f809e06bc3c947cd8e26290440147938f26204c166882500a61f343c988130d361f140278279061a244c41bc07517a120963e6879310261a6c027885b0fcf09e418688b88f9b21e43e287ff0e3a1ec40dd885e8f8b1e4c409804f06061c743d88279035e2ab4166808f10be0ba443984dd110201443e2839307120cfc3508bfd132a20da3e2c7931026013c13c8303059a06bc17488810e3a1ec442f84dd155a01d411685c10f89095e14682a305b206c40f282568e3b013c3c988130e3a2ab21b4c34f06d11e4e3f388770f9a1e4c0278a8918c2217c3d884dd1a4a21ca3f3c7cd0f26013c5448c610e7a217c3d8883709ba337443947d18596162a108c5a717fd013e02787930422204c3e6c00110bd1f160448703146a21e2108c211011e217c3e688730bb21c04577471b83622772380c2fd09ba1c6a108c8ef0e021f9c1088831114e21443b9c0bb077d1c06477804f0f260af43e688730bb2217c1088849104a0a1c3b687730b3a20dc3e288790cae22fc3ff83010e0219c23e2c69b0f891c0643987730b3a20dc47782110eda0a1c3e685d905e60bf43ff87d10f6221e449580f70e0228d23b9c211050e23bc3e688730bb2217c424877311d6273c0d28cc90ad6159441b83a9074e2c442638a350fa221e2475c2eb061e23aa477c7cd10e6176442f82cd12ce069414b89c705d623ae3d888d989ba19da46bc69b0c3d084642f87cd009e1e4c000881304220bcc17e87ff0f620b3402a80f70e061a82466c97b10e5084610881a510ee1f342ea8873116f16644c5897a8423084443b87cd0baa013c3c9885f10f702441fec4dd17e108463d88aef10be013c3c9800110260c3c4e740db8b3219c432485630aca19dc665874300221374690404f81361f3443985d901b60b44027821110f6236433887b10c9232dc42b4231851a0ff2108c58d0b2216742cc883710ee00a434d828703c2200c0e0885b119a0172027c87b01b622dc3f382310cee19c432e87ff0c921934168804f0612235c3d8404f852e013c0d28a3110ed013e14b81a512ce013c42f81b109ba0a8c10887b0831329fc1c5818910b5237e180812c91bb0a1c09648d98cee235e26e885e9197137c023487b81b61f3417582f305fa24fc3ff87b110f6204a06dc7cd01b60d9446587b1129a0c3c04f88d705e61ffc07b8c7f13da) (ReplayFast.packedGroup 6 0x8760bd818f1142216c1c54035805a1fec32e80350439113600c886686c308b41148075027100d6186802d0ff6197401a867105ea1eb40d782cd0fce09e45b1822902720e4a10ec80f05e219c209cc139122900d6430803510ca0874407802d0ff60d8417a87ad07e706bc166830d143d0d8601687fb0cba25ea10ec02d13921fea01ac0350fc608746aa87ac843b00b43fd82f51159041e13e81af061a242c3f38907068220da01ac03510ce041c13e802d0ff619744e9866f0ce21eb425f82eb09660b3454d41079262185c01687fb0ede143448781070f1e0af408d880f127624ba08dc2f10571041e13e86170ede2a2416887ad123a0bd415c8922806b00d4083878f00320b44407818d167d041e01a82bd005a1fec19681af1262197451289410cde25840d884bf09660bd44ee87ad0c7224da01ac27d035e00b43fd89d30f5a0c4c544878f057a28d425f8a2512c206c425989dd11f20b3455685a713aa0e4a016c03510ce00b440781070502046c3d6821d059a0c2c26b8a34843b00b440781070502170418382cd035e1f9c21d822d00ea1f1a083c02d101e0b34016880f0f6221b408387ac823700b440782cd0f61041e01a8867146a135c016880f0fce00b4407833d11420b34185402d806a219c016886d146a258425f82fb01d303ec3d6402d806a219c00c82bf060e06bc13e811b0f5a0bec0ac8361071e08b418b8325005a08743f180e90186023c083411b81f612fc08d89e8871f0bec4d243618b820bec4b04035806a1a4c183838f006a0ddc18b835311360cfc1a78271101e1f8c15d83610f5a0bec0d7837302b21e3c1688023052e0764044875505cd0d8644d803101f60cfc4078353060e06bc54483f306c21e3a1c7c0350d260c5c1a98351067e0d3c40787e305760e3c3d680c7013a0dcc0a58d18871f219401a8693069e1f8c19f880f05761dbc410833f069e203c10c87e2806b0c1c01a896312f2161c2868943113625c43d6868718b21f8c1c78977089a203a4bcc4ef006a24fc4bbc307062e0b924b1c38f101e161c29980fb0f5a0bec0a58035060e250c3f0831703161e3c15f8372928313bc286893f92a2219a2c3c38f101e00d4183893f0b0e258c343814b05ce250c62c81f1062e1f8c15d89410f1e33b46ae87ac92c700d41c7893f101e0c1c2c38943062e226c4b182b712e2357c3d64971813a28724b1c38f006a24fc2c3868718b21f8c4a1880f060e0aec4a08d0f0f1d250618b8013113e01443d64587901e219c28d84b701f600642c387ac927f0c1c0a382e4871f0e3c3f348c182f6063c02e438f806a1c0c433831709de254201ac38f0d0e06bc460889b00690e3e27788671a5a050425d851b011213bc183893f00ba0e3c40788670cae0c1c06189790fc50e3e450818f071d24fe1838c8a8d0f1a3434381af006b0c1c17284bb02820b8c0fa8ad703e2017401a83f310ca24fc407876f1042022407b82970f5a0adc10c80c30fc50fce49883f2927f0cfc3f348c18d2231643f184bb062e0cfc40780f70f5a113615d876f10420bec10c88651abe1134498893e913f0afc4604361862e0d3c3f180c7113d046e175805116a5031e4a08051818e027417887fb01ee0bc43fd82eb05f21f2417381f100a2283c02e405185e21fec17c87c906ca0bac17381f10fc601441b082f90f920bc43fd80fb097e0aec18b808d01420a9408d864d10da19ba44fc2bb1182138a08dc89b05760c5c175811b097e250444f85c116fe0a924a0c2f90f91227e44d803104e2227a096c2d3025a2f244a087fa92bf216c490886692a717644b3494d88b20fba4a3c2cf072206340bf894193a61eb249fc45f0c8524ee0c789370f5a1a7c2a584bf0b820a0451a886714361fec49cc2f5189524de0c384e30a9524be140869f10b624bc186838e9263178c2f08ad6925f0a0434f817b00ba183c350850d0a6e285c32185e315ad0ae614683190f8a0dcc03682b892471a64407828112460c341c549238d32216c0c78b3e923b0aec15e880f0f1e0c340c44915849a0172487c6990c5e1a3a412c5a71049242628886928d13191c3448640920b145434688fd921a1912125c279035e076c125891486170c0c21d838b031e1f1a07dc30b01f512ce175880f05f60bc43d687fb01f7027407d84b291f7219407f8a330f92321c17582fb1b0a1eb207fc2bf003103ee07d80fe91eb12ec28d48f1861e061c48548ef87561c7e38f85e491d72d14010444d8d32096413883710a2a2cca07cc2f906f204942ea862301f2090422642e180ce05ba022c04505c1036e02280da917f011445f4383808a0e0a10cc045043113fe02284fe832301140c84507808a141a07cc04501f11276022849c91d3011454342b9808a0ae20f6c04503d91136022844c83e701140f9466b808a19aa0d0c0450341235e0228b6a91530114454439b808a0e6a2b3c0450acd23360228d989173011469a48a3808a301243cc045114508860228220899b01142664859808a34c242ac045162121360228a2082d701140b54849808a289a134c04504d121060228b8c905f01146094803808a2b0a3a1c04515e11cce0228b3a866b011419a4731808a2d7a0b7c04502dd1cb60228acc8da7011447446c9808a2afa2efc0450bbd173e02285ce87f301141fc46ab808a1aaa35ac0450d69))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc01a843f08ba116442d838b061e31443d642db834204b431c878e85b30b0c13341df834204b43c78035005a0a1c259880e834300d443381a1050e0b6440741a1825a1e3c01a804d10660ad40ef87e3005a1f243b7882105b60bb40d0880e85db0b6c4338861005a1f241668921042e0bcc3d680550ff50b6e01a804d1066219c2d38861005a1f2422c82d9104a191440785b90ada05c415c42b585120ad216cc861005a309c3e441df90ce218401687c90e0e0b0c01a8861005a1f241438907071605c61758920825b01344198035025a11740b882d919ca219a0b8c035009a20cc430802d0b4e0b4401482d910ce0b6c486827502e233340ef42db8052169c10881e1034a33344b3860f18b90b6616880350182218401687c90032203c143870283d30bcc490412d818201344198035025a219c00c880f059e169c01482870d4e19144a58627199904b60968057009a20cc01a802d0b4e0b4401482d902e207a40ef4171850e203c12c802905a21f240e3823b04ce052c0b887e30f5a0bdc49e42d980520b442d3805703c207a667b8ccc825b01344198861006a169c1688029121a04b40f1805d034a1f32096c5a7129d031e17c857e817b169c1438a06809b00d401680c710ba01344078287059a02f446f812d092a06341c883170f921fec17981e90a9212fc0fe41e989de144449f412d806a013440780bd059a0a1c46f87fb0cba00b43e482f3025a274418787ac817b013440783c5018e217416683c110c200b43e4878f0bb232040d280bd0942121c5ba84ef138e2e2c3d640bd805a1f2443080bd0fc61e3c15e85d9190206a40d2804d101e00d41e280c710ba0b3414383c1104206f4175830112421fec433828d1212216c18b812a837b0e4c14b8b75010e14d4248419d85e622b2095c05f1199013605e87e310c200b415d804d02561e3a026c8610b2202f43f182bb078a0f04063885d005a1f242a8876f1042030400c886705f2176401786710ac6196c1cf84cd009904ae3e48c27033902f616180c710ba218401687c9017a203c17c85d9184e19c433b88670cba1fec1a78c590c6a24240de84d705c60c243d640bd818e217401a80bd10ce218401687c90cae176433882eb05fa25a43d640bd95ea02f440f8bef14ae0bac180830f0ff61eb432e89d10a22063c350896a818f21842a880c70ca2219c095880f068a07a402c412b818e194443080350c2e00b43e482c3025507a60d881cc8257219c1da83c50b2215443b789bb036218d415982af0ff6028418b88c50aea0bb469e848300be08fc329864b05b60b6409581e902151946430802d0f921944383cc27101d19460638861006a00b43e482c1055223c438b87ac855313dc3c640c790c200d401687c90fc6031c43382a9101e0b3414386510f1e1c0e46f89210d0f0bcc3fd4651876a0f142c882bd014a2d3c5b3867d1a790aa61548018818f21843f1802d0f921dbc06381b1036a0f7c3c78651101e16442a882f90bb2158c3388bed0cb62102328c2d110c200d401687c9050e062446f85d905d61fec6408947034a29744af4369834a259a063c9bb10c100d6430802d0f9221942e880350ff60da43f180c710ce194440787ff064a0aec5bc4651805a1f2416680550e0e1eb20a0c2cd07160e3449a89fe818f21943f186510b3200b43e485d1018e203c381833f059a1a4c1c5814113fd031e432802d0f92098c06346518ede208418483010f5a203c1b8c2bb0431031e3118a910fc60aec18b837105ee031c3d643d786020cfc15c4369806a1fec1eb836906720b04274cc19071a13a44ff4369901e00b41eb80350ff621843e48369184e219a1b4c34f06d220a21ebc0350ff621841758301101e0f5c18b834f11f6219a1ebc2c310ca20a461a886718b224cc1eb8c4e8c7300b4259c2bf000911861a4885b13fe063c1c9444d920e063c32842b9859a0e2c1c6817b13fd06760028866806b219401682330f9100b601a802d05720674083886c833b067440742478c161684123419d806a21b40ce81d705711076306860b06bd075e0d782c30386168c13e81da833b0ae401a85c1033a075c41981af058621b413e822d0c720afc2598079083a11842264639806a17040d7819d057221b413e822d01860b0c0eb8833005a1fec178865d0ce612fc31c80c1151212cc3d68079083a1184343463985861e3c04e87ad186226a20ebc19d057200d42e0802d035e21b413e85a70de608a431f8057118d067618987ad033a219431c81d7106e1164009873d0f1d20de0eb819d10ca00d42e087b184fa25b20ebc639033a219418987ad057200d42e0802d0ff620cc2cb87b1035e0b0c13e84b30c8e190c43089a90bda154418b857703ae06c46b947b1805a1fec178865d0c7219cc25f83130f5a274c0ce886505721a1e22f802d0ff60b0c22680c1152626a44338317189a339c158805d093e2c340a285488c73067443283130f5a00b43fd82f10572197401a85c1056e0afc3c781af0e7a20cc25989d1089b1e3c22f8ce5089912ce2cb827d0f1e190c43080190bda15444338ce500462b4c0ec419d833a00d215cc02d0ff61dbc41087e309660bac189830d0f5a203c15d821905761dbc15c44b38fc600d44368617005a1fec3b784b3101e161e15d811a89671f9c14081af006a17041b082cd167d) (q (ReplayFast.packedGroup 6 0x4166578331066604140af443d853a2562082c4f71a3611ec68f810518b5057e657832d064a0f6c21e861902be1ecc26d87ac82bf186421e8caf02be135433d832d064a0f6c1e2831709ee28ac143817f12562e74267878f014a34f43b64619859a10f66578325101e2054267843c89ab13dc62d4441859e2e8a0afc6790a3e32bc196815f100a19e428f815f195e0c9440c832d07b60c5c0a0415f82be2f9a1edc44106020f6a220cb430fe1057e267802c820b195c27b84d711922fdc0af8a350a4a04142d684411ac21b4a200c425080d01be037852682d717c45358a2f0802149426a816a853f194c14f84808b7f16fc153447f89ee193c2b8847e8b7f333c6a445718c9215c45a0456d859a0b443c2406580c60194294406f80de149229ac69f031a0e42270c4f7158d0b26163828705921a7c1c544db8cae0d9452384cf186e176447b8b9c85931a7c22641f9861a2ab404787b30f5a07e404382cd056620c457a82b103621ee42268a55149507e62678bf1135a26540fc87af0f4e0b243be41f983f2092e2ec87b283f31ecc2e085cd0f6e092c3d385a703f1092e267899483f31e7400087a30f6e0a0457987a7059a06bc63d824b045208b401c83ff110207e2170c3170f8e254434082a300be16b411f8a74843b0874489416f81920b8406540678ebe1e9405281c50192032c033816f14d60cc4340440d8cae254434082a50be204bc35a8a6687f71364263832d057a085458b8951085a2ad42f886b50e8d0e5e2df879e86b30b1c0e18c78820f1b7444340bf88b2060424c854e809b01343cd80bf0002219a05fc0bf0586206c08383fb103602fc08389b5100e21fc0d787d5052b17640ce41079036041c35b80be820f206c3dc880717e6274c32e80bf052a221434f81070faa21fc4488866852b19744bd887e817f219c43f804d0f360d641d0883f0002206c1cb87b9061e103426d87d5033a201c27081a5052a259c2d280f716a631fc173808d067a16f43da80be89c301343cd800110360b341fd44db809a1e6c000881b074220fc1cb83f30f71103640d85d907e61f521cbc04d0f36000440d82cd0122137458f8bf114a6201c2ec85cd05d61f5447b8885035e0ba444085a718f50d66026879b06b210341cb87b8881b01343cd800110360b343bd830f0dae136c0478093052e2ab40d287d50bb215a4327840d10a9136e23c88ff097e133c0c383d5110a1a7c59643d58b3217345f54359809a1e6c1cb83590f710e5e048856c86b301343cd800110360b341878359011e0a5c55681a509c21f521acc59d195a11e42ec85cd099e1f54442818704931a7c59f410b876a15441d088e713e226ec2ba859312ae0f54097823f12ba18640854193887e18645bd414389a20e5a026c535107e00a443382d10286064c02687b909ba0922026c09f0099092604d8535107e050c35c835883bb169c22c83f0832714d441f81430d72219c43f802905a209243dc84d101362f7c073828303ba17640c98aad0fa9050e29a883f10ce126424b8871028609243dc84d1135a023c43382490f7213441acc87f05a20a0c2ec85cd0faa1cf444242838506128a124c86710fe0b4404f8627148e19744c58807034a09220a1c535107e126426d802910ce21fc168858d0b3216442af88850e7a15fc32887030f72027c67680dd0116050c40d88b30bf9050e676809f05a20c3c1438117022a0e24213814306b2139a381c73d0faa126431cc2fd10e9136e29a883f10ce136c31c86b985a200a42c6887f0b221664442865101362f7c07381dd00b919460e0892c8c73126424b84cf134621c22bfc1c318be1fe226dc535107e15fc26d87b9013e00a443f82d10ac615ac2a881a50b4a215c14b81e30f2e206c175830904b21fbc10d880689b714d441f857f10fe219c416877b0ac6136c5f5457f8052219c16886270f7215fc239847908c6023c438849719e1189e43f8a890bb21f522bfc4dd10cd15f62ce83a10ac632b426dc56b1632193c2aa800d08e61ae426484db0d7914d6433887f0b3a0e8429a881b116627d426e87b9151215f43ea453590ce21fc2ce83a10a6a15fc3ea85d9195a334c2b5457f90ce2a2455687b9011e15b626e84788a6b0bac180830f061a201c3ea865d11221ee228cc5a303861ea2259c47308f2119404a8a0d034e22a2176c6c71a2502e605880991a5202e402e42478b2e0ed42ba40f981f22de211ec18500b9012e249804a83bf12fc2a541a18f8e0b8a026c18101cd00d62868376805b00b43e48035009a077c40781a105b6219c11e80050f1d08f6026886103be203c11e802d0f9200d416d886705f217642d182d10ce2261432e81a511321e2c3fd8351121a22c402e423d806a013401687c903be203c0d082db10ce21842c6859d000a20cc3c78247047a0bb425983770f161462259c7df0f5610842f442ed8052116424c8c2507e10b6e613886083bf218401687c905b6219c490802d0f9200d416681de85b700d401687c905b61fec179865d10c2247c3e442db8602204a0efc2fd05e61eb413b87fa83430adc15f82bb0f1e00643f18867025b33dc41880b71155012e22c8511085e1a84025804e809b0b6c40781df006a013441985a710c216442a8812d0c8e19142e085ed12ce15dc0d2871a825b0b6c40782cd03be0684096878f009a) (ReplayFast.packedGroup 6 0x62e52280b9893602e415a83b08173126c1a287d506721ef43318907062e15c42c58a7d0fa61174479852107da009c2d389e10aa2108c1f581b1017102f624d8573017a0df421840bd893615cc1a287d506721ef4331890708b60d0446083170316124c217854f096e162c53e80bd0fa5162e1d8849a856b126c1a287d506721ef43318907062e29f415a87d28ae729140c5c7cb03161dfc2c585728863126c18b834506721f543de866307620b24218458b8f92126c38a8af28ae7062c24d857306820d0c460858f0fa61a7c2c5458f89360d143ea83390f7a198c18b8a7d076115ce3e5877f093615bc3e9858f0ae61f522c7c7c909361a741c68715030e1e722b7c69f071a15bc1c545738f961dfc3e4849b0e2a1e740c3838904b21f3c6228828831722bc24d402588c6126402980250316230c07345718f92126c2b883390f7a15cc58f8af28b17207c1c94573893615c419c87bd0f920a5c04e8b1f0f3915c62b486b0848b09141c5456f82f6207a293c2990066149a2b4c49b06021ef432e87c915e6137417586728a4f313423f45218b1a241c16083b118f6164447943b1838616941d844f58d3e2092270c07104d1119e4ff846689b706c44aa81c289ab1a643b444bb8aea15e411f81b889371f2425d849a816f126405b44bb8f7e0f3c01486c111c634fc3ea834f0932133c255c22b03f9126e3e187bf0d820f3c16287d519ee020c3b087cf0742126c2ce810a8937020c23d88ab101a1f4c1a785cd095608ac4c14497867231ba1e5c3390795119e34e846688ff1a7c233c8c107211066483837d05690fb648383850017117400543e98386169402c83b1858e0d0c48389ff13bd0ebe13e869f0592088c32341018b4e0402155c27d0421062e02e8ca903160fa407283b3193102de155825100ba32a405b40e3858a038a089c18b0046021407384670226153a0e4cab71556064e3638bb4820300a424c894c81bb008c05bc18b01c9020e05b808281730ecc2bc40b7859602dc4188b491b1a026c0df8d2b092e0f041658d2b092a02dc05c808d170e04fc25d88f512660402041c2cb116a070c041839d10d611fc16580b1124a03741d78d0507da21ba06ec083059611fc672802307621064210805f01620ac40e183c30362037443588af102207240e38689093621bc2c782630ba2064a1f6c58f0aa217342b14083810603763e5847f05962a2467287af004602c42c5809b01ba1ff44e9818a84cf33940118266810721ac04183ed10de168c2d3883510ba17642c943ed90d6020c38c858d08fe22bc408861707da1f2c61185d1107616a40148ce5117a017c0d88193878a15444118771180e15e42b186290bde17dc1db819308161c8439384990d8e1aec426885d09822b121f6c2cb07da185c041886b0b52173404d82cb08fe3394061830710ba1ff432e8a4703160a72041c083093711fc6728023059602c469f809b01ba126c0c542678316167a041c47f19ca099c437886b115e2044165808307db070c45a408380be00a41e288230ee20f0c2a8858f07da0fac24c843f010610dc42e81e3036206942bb85790bee0edc39087270b9e1aec42684f50a51099e23f82cb19ca099c5c4886288ff22bc408810710e111f6457880b018211f40118ce5003220fa23ec8af1016030400c883f19ca20cc05883c1059634fc04d80dd0a2e052c0c587a7093613445348b8688cf233c2a744538c9215da21ec0290932039220ac3b50b2e2c52207c4dd14a50ca60c5817900b90c2e3358654853f116c027429b8a96152422c849e841b11642a7406780da1df415e87ad149e13f4052894900020f6c3d186570f6635dc3af8065059a0a6c3ce85d9124228d4033808f08e2024c4e78855034a15a2033c7a30cae02940648067029608343db429b8f460b3405289490f422ab413c808f0616019c525406d80ca01b415b82bb01361e8c3d6818d053a0a6c3d3429d893228f214dcaad0f3a1ecc49085d9074216741758d3b052d01b603687a3020f030400c406d80da041c17989170f39041e032806d059e063410687b705d61e8414d831701360b3c1c487ad052e069417287b30116166465083a101ba041c01287a68537019403682cf031a08343db865705d61e843d6875f0f4a2544340850109fa353c02f87c70712041e1718243020d08361b2869f167e0834179879c80db195c06087a500ca27a44b0841500da1e8c167818d02d61edc34f820d065a0a344a483ad09fa1d0a106c7a30f420f6c1a6416b92f61eca036c6570ebe1e94192833712ea148434085ff109e01b4424415f88b218f2082c2d31455019665784f7020a10f427b810500ca2dba082c15f195e0cb419283170cf204143c782bd014a0194194410587b61eb43fd880f005a110428f82e501ea207a032c4f718b632bc14f847b1a3e195c0af810506620cb4192829b00de019427084d3098605ac23e86550ae216cc1dc87230bc905ae153857307721c8439387090d8e1bdc2da85ad0ce20bfc446820c82bf135c27b8c5b195e0ccc27b815f1a360cc403786130e6a149c0ad852508f6347c08283250536276c0b58453081e28d214dc4f7053e0cc41998a7b08fe15bc2b985be82bf0af4657829d053604141988333064a135c32b84f700de14945528d1b0902316c30984670e6a05ac229840f0cdd))) (q (q (ReplayFast.packedGroup 6 0x9061208d668683176c2e4859d07422b94259433388ca1324239423d82ea08f2055c6d901550c2e132896485c3026c14e413382a60ccc09942b38e86252213bc301028109ae30b88f70b4e18fa134c5cd0b322e62003c0070f9108ee03888e883e72c840dec3230549062e0b4842a8267028c6a684fb0265046e1d5800f0012033a089c65d06320a3415d811b0ce2174c0f940fd8166038206cc621046e09a200ec2bd0b3a019453a833109e61a042f2823f0bfe1c8c15183bb051e1abc420801d07b102fe1b7866f0bae1af205cc08b091500fe30283f90ea500562b18b190aa21812003c00701721eec3e08761002a1efc1e782bb007e086417d84dd11a61f4c5cf867713ea1964209839d1a9600a405f849903b902fe35a87470d820aec45d88e1135e2d5c0b0832109f2142201fc3cf05a21efc000808f0f3a02fc14b87cf003206943ea80d9095600fc07b87571aa22d4c1ff87cb06a22f644d18ced09ce0a746a540d9811e02e43dd8761097e11c426789190302141c44b87bc817f02e43dd82bb0f821d841758c830da21ef4146865d0f8a048428386710ce61564236830a802b001c04782cd0f9e00542e68599050611c426e826b08361e7200ac7cf059a0d94003808f01721eec3e988f7002a1e7457989c7034a02fc13b83930f7a24ac146865d0eda1544223846f0ca902fe3ce8365000e023c05c87bb0f821d8434f869b099e1f5432b80650f9628b43e185a70af61dfc15e80930ce628d42eb85c7017e03643de8a250e4a0eb40da84f31151036632b82e116a502fe05c87bb0f821d84146828f0d9900561b288f70fa60b34003808f01721eec048877f002a1f540c5830111be1a7c03287570f9602cc636808d0f8e220407e810505c61db428d87550e0a1ca406c81e0802b001c048877f09ba0d9447b87d3059a1a6c0c488df05d607f2003c007002a012e2678bf0802b001c1fe80bf022606f43ea865706ca00543e9800701721eec3e087610f3a012c3bf82a9146a0bfc26c84c70e161c3435a87cf0aa60f541be86008097001c05f8113037a1f5402582cd002a1f4c42b809f11e60a746a583d483a327fc0e8823a85530a341fd8a34837b0b34175869d07ae0ae43de885b05ea2d8c3ce41b38c4613843104113881e001c00a87d3022602fc166879d15e6287a089c1a5116e23ca05fc0150fa6001c05c87bb0f821d843df82bb04320f3c3ce8181013a0b4454e829d196a1f0a00ac0150faa02fc36087be817f00543ea800700961a7c143896105d62f32025c1870f3a137451a401581721eec02587cb08c602fc00a88c1031a1a843bf84ef1499005602587cb0d3202e43dd81130efe26b425f80150535044e05f82870d320b4c1c8885b08be044c24c81b2817f012c3e58699000e0f3c5f884bf09ba23fc3ce80bf1a95012e34c80070a22012c1e7849517e212fc26e854903021e72025c699009606ce3e18007196a1f3a003ccf3056606cc00380b90f7606f41e687c1017a177c00c87bf0ec217941be86db0fa61dfc2e088f7055213d43538065036202aa154c1b3000e00643df877f05a623dc3e98d4b08f2329c26e869f031a2bcc1c941bd8fa6001c3bf80b90f760adc15d87bf11ee06f434f818d11be0aa41c941bd81721eec0d980070efe1f043b080650f960f3405e8ca70bca177c1ce83a10752156c391855f0f861abc1db87df036a15e20d9c1b3099e1f543e980070efe1f043b083cd017a329c4d685e50bbe0e741d083a90abe156c3e587230f861abc1db81bd0af21f7a0dec0b90f7606c40da860b0b1106ce0d98669138106ce3b087c101721eec3ea81b3079a02f42f285df06fa1ad43a387d30d32001c3bf81bd0f7a0d043df88d30f3a0f7405083df1136027c1688d2887bf1a6448488990f96154465e43dd8faa02e43dd82a5062e0c8c484850512b21f2a1bec653051e186c23b4341831a0b3c1808a7e837b06cc003877f0b8206f405c87bb051a1f4c34c876108b21fac2a8811b0f7e012c32a84630f9506f605c87bb0ec21f0c6a5859d133211e408d81a509ba1efc42b879c83671f4c34c80070efe170405c87bb056e0aec3df88f7031a13d41c8885b08be044c6a5849511fe1f2a003c2b3079a03041e780010b8233cc3e988f7000e1a7c27a8d4b08f21374166879d15e6061c1c94007817a1f0467985df01721eec15e80070cae0fe438786c700021d8465384cf16620ea46ad88a902b6059417f882f03662892003c7d5000e33cc3e94007817a1f042f280c1079e170430b82870bbe001c2d18776800f02e43dd80c1079e0a1c441869b000e169c3e18d4b07820f7c6a18479194e1f2c0d284dd059a2bcc0de40078aa202e43dd80c1079e0a1c37587230c7e191c2f6843f0aee15d40da83410742350c1ee800703550d0605c87bb057a1f0c1db84590d8a26b215ac67f0d020ccc28142b38b8e1f3a05cc49b058e02e205ec4d9157502e605c87c30ae202f42ce88f2817b15a405e80b90f8615c40d287c909360b2447987d30742328205ec0b90f861f2424d80bd0faa0d1402c8af50ad209143e7869b0c3a1f4a154caf303172c7c3de40bd817a02843e480bb170502f624d80b9056602f43e588af038612841e0848c817b02e43e182a9038502e605c82b10f92062c3e58463017202f424d8299014220a40198d010fa9) (ReplayFast.packedGroup 6 0x2ab400344b383f631fa257c1fb0ead12b64a18006895707ec5aa44a9967e001a253c72f000d1296354800689371cfc003448b928a001a237c8a1000d11b650d800684e309c400344699472001a220ca3b000d10c648880068627249c003430d91f2001a018c031000d09be1378006807b07ec01e41f583ea001a183c1fb0bd109e613c8006807707ec01d41f783f607da01bc037000d08a61148006845b08b40034283913a001a140c5e1000d09fe2f180068447088c003427d860e001a13dc27b000d088613e8006835f06bc003420184fe001a0f7c313000d07a61868006828708040ce81ee825732ec1414055905601543db81e90256050c3cc8221050220641ac87ed057a219404884dd17e20b34180814d17f202f41e689c107f621f4442836f155d0a060a18430844301543db81430f32135c0ad812b03d221f44328001012220641ac87ed057a0a04653414383d20b44095882b0ef2050c40c88650d82221423387ed0442111c2364221888220f424c822088cf0d3c406444190ca01543db814310320bec26e8cdd10f9088643e80550f6e050c40c8221110a219426e82fb0882337441e444185a204ac2d2802909da0ca45b8414383d20b4402a87b70602110443284dd02860fec233414186020b4446f868b0281050e432844100aa050c3db4467946a22120a1c4670286001a095c12b0f3211a4236c467000d11a643e80550f6e0bf4234882b0ef2254c0d481a70d5e142a234c12b0f32119c4f7800688cf363c0f4444193de0fce48b8006825711040f4846710fa01543db882b059a0c04234829707e6023c3f6886509ba11d423c8653075204ac472446980aa1edc0d7800710ca27bc048870088cf1cdc43e81e900aa1edc15b82bf057a20643f683f3034a06bc003886505fa27bc4c5889087e70ce418086b082570c5c09587c685030ea46ad422f8d3a0b1c1a28c4d05021a4a0f4c1e910090886360886483d301543db8b1f10c901561108799088208bc23383f30a3e01540f443f3845e221432b818703d20fcc00389ef0cde12fc04e889683d320140f4842f87e6001a0f4c22f10fa07a4442422f84421e644328001103208bc233830f07f6093c402865d085e216c52385c113de0c4600381af062110be233822f04421e64432800110320c3c127880507f60e2439d88f6849f0cfc37c422f829611a440c892b030e060c187827310ca2eb4277822f085e2014127865d18ce291c17985c10dca001a234c221086310c43cc4467859a08843cc8441903210c6000886484430b4404f8221103205fc2188a89061e215c003887d13de07442208bc908ce0fec29d8885112e2484179880488cf147c19f819d1009088641587791512001c23384690fda0aec110886488d32a2400382f910fa145c490888488cf219423380ad0fda145c4424467857610c4432849510de118c0c0829d107a2a2400380c1020620ac3bc82f9015a221401786d104162efc2308cd90902141c05088051a520c2444d8b5288c322e40988192886321f4230818101ce008c0708a89086221944158779061e0c2440c88050d82044c4428ce50fd91186432846101ce00a4638883d07422a2400384cf0bb22e52230c82b0ef205fc67688190d8222145448007189a1fb4223c2bb044110c60458bd283e307c4003442f8d2e1a3c42d854c844f089c003442b81061f6220dc65f15ed03a6074800688330bac2b74403831a0b3c124c249000d0fee34e83fa87fb00643c243fb88c20ae21f6c90707150ec620c83b082270bc408943eb87e2124c1e143e58b421ed219bcb5306a63462193c3a713e635da130c657187e0c9c19b41ed84c207b211bc629046e1882176c45905d90ace15984d316690ace179832d051a197415e819d17420aca1efc0a5174e345a1eec4b7009d0f1e0008794874b1e44000885c86fb17543114127831a1a741c84123824e048c445437596f2098417c8bbf10b21aec5cf88d708061af2181c2f906e60de419188a285db0ca4027422185f217f42ee85cb17420882023c2f9174200bc26684d3008d0ba62698aea8127024c42a42a989b22152140c51508cd096e19f8690843b17344f542138502001a0fcc303000d06660cc81aa802b005431141b986060ba2037c06f1962307a0cfc4590b4222920b4c3e5005505563d981550cba05a43cf81f912f60bcc0034169859a19742e687a502d21df433882f3000e2ab43d6808f148e0aa43dc869d043905a604d8aad0466001a0aac65d0f660bac4bd40458b3a0f741d0804502aa096c2a8824106ea059c5bc837d05761f8a0aac3dd073e0e542a8859d002e084c2ba8577078e067c377815502d2176417c8985099a069c0dc419f8b3a0f742a882130aea0f1c2bb8045074a0e7c1d08395002e0bb41ef86f507d619540cf86ac82d305a429543eb87d611a21efc59d0aa2005c1ee839507420e7c02282130aea0f1c1768577074a0f7c32a83eb0d950bb617686590d8d0fae25684a70a490f7e0cf8b4703710bb625784a90a49084e53683dd072a0e7c1094169894a14a20aac15502d2199a109c1fb0bb2309c17c844504260bb2022c3dd073e0e542a8859d002e0ed44dd857513b608fc2ec84cd05f2259c02281a70de212ea103c2070406259a1eec5510b3a17642b143cf898211ca1d5c47308ca22a21bec0830f1d)) (q (ReplayFast.packedGroup 6 0x41c3d2875f0336080c13287b30b9e2fa4396840c8337019c3d780430056175451a819b020e08cc00083db006618a421f87b3025a05dc3d383d509260ef42d28a028337010c00082cd0f4505b619f869d09d9041e0158233008600041ed87a30baa133c5238bf1011e0b340158297034a1ecc2cc898a808700ac01987a50efa041c3dc80430f460b3c0e640438baa0be413186d103362e3c5bc83790bfa1ad41fc81250dce1d4c0b680430c0a31f20e6c02b04661e842ea8301067e13b43d9869d0b320626267812a820f00ac11985d50c2e1d7c05686570f460f6c576866f098e1ecc2cc81070ad615941d48854820f0b3c0834177811e11c414b81a5194104b62cc899d0b6232b2090c51508dd00ae01587a300021df401987b70b461d7c16886c10f7204b4090879f0d32141c3d083770f1622641b3845f1209048601587a300021df416880330f6e1e943af812d0f3e141c22380fd8f4206bc13e8900805700cc3db85a3050e00ac3dc860b0d361ddc12d86450b821e8444c865d10b6291c22f402b80561e7c03387af02421df40bb818d092a0b4c04d80fc82ef195c1b281890f420f6c0bb8a46831304843be8c6705e60fca090c02b0f3e195c01987a50ebe0af409085eb148e0bac0bb87a1144a10b41d6823f0b5a0e0a0bbc2cd0b821edc14380330b461ecc2ec81af06261db411680731101048616687b700561e7c14380330b4606240bb81210f41062632b85ed0c1a1a0418b847e82ef1a7c322863f08be17043e3841912c1048615e80330cae1edc2d1872480571edc14380330b460d6445781c3114e0b1c3d087a70e56076c015843702421a7c1d786470b820672090c1a5099e28b43d940a98cca1d4204bc221104901b601182c50b3d0096012805c8067025c01987a300021df403684cf0f661644053c2d1025501b604b80330f4600043be87a50ebe04843d783c301521e7c15d806d031205dc33b86710da213643268659014e064c4ac80a105a2040421e87b70296200c1bc418980661e8c000877d05a200cc3d182eb00021df404b87b312ce041e0d28900815304843d780330f4600043be82c5031202a408387d10f7106264b980330f461b043dc8097139219c43d08635126606c4050845312b217b4649417780661e8c36080970f4a1e9c68e88e713e219dc33886d1025e136432c8192824300cc3d180010efa125436088770f71025e01987a300021df404b82eb05f205da04bc12100661e8c00087a50ce627d432d865914a6104c35a800f012d048612584c709b2133c01987a30d821ee4000877d0f4a048415b82bb0f3e020c0d78c4d19ee0ca402e826d004607640d880250f4e073447384150aae04bc0c94121824215443d941218cd206243d084c709b20484329829105ae0cec23b800d12321eca19dc3a90f650b5e26384d90f4a1d7c45485c70f65048601987a300021df43d281210caa1ccc231831706321ebc3a0879e831300cc3d180010efa320c0bbc1af120500ce1668032824f0bfc38886bc8067049c01986570f4a1d7c0bb879f146a06243d9828f8b2215444b385630dfe11ac001828f0ca9062601981270cae19c417582f30f421ecc0c489670b260c5c19d833d034a1e9c61c8bfd0f6d062609380330cae16444908a470ade1edc2fa8209182105de0bb87a106720d941ed81270066195c63c87b30362291c2b78a550f6d05de09380330cae1d7c3d985910aa2164c2b186710cde35dc1d4846b098e195436482d71a1505a615e88be824f049c12581e8824f049c66187b6824f1ecc2e085d90b8e175c25d80330f4a023c1e683f90d6a1c3c37081af011e0f341098657045208b40f280870112049c0fd8075108615bc172879f099e21a43d0828d01de1d32093c3cd0426195c1b282490712133c1b5886913860c5c17f80ef0ca60b7a019c7b9024e133c16680330efa0f5c0c481690baa05da0c4c36505d6246c1ed416980661df416687b902d205de3db8a7f02ee06220b4c2cd0f72049c267859502d10f5e019877d059a1ee409384cf15e613ec02a8595046b330c0b4c12b0f6500ce3dc812700660b343dc8127099e05a412587b30b2204aa0b4c7b9024e0a6406082cd099e2bcc13c81af0976023c4d68bf10f5e1704114822d0eaa07640ed808707c601cc0b4848c824f0b3409387b70d3a0f5c1fd87a1046607a2093c2cd024e0cfc42d83450f42063c3cf865d04920a3417982350f65049e09385210f3d049e1668287024e11fc3be86a109de144452787ae8a430d1416082870a4d08d62c885510bb2158c32a846b0ce908160aa87a0803f08d40678205003e21e228dc7c7031e0d320dec2fd1121029e05381bc899b0c0446e44418f12000441942838e26309443142718b2216640eb8054821b1334220810d01ea09c4141432b851a2c84195451784fa07a43f8450b84f20e4a284c7d90fc600043c043c790c20f1c40a4505963e306a19bc2f118a5001e19b8006875f0ebc00342ab8556001a07dc0fb000d0d863d8800680a3014400341d783ae001a0fdc361000d00160fd800484db09b400343f587ea001a27dc793000d13e63f38006887710ec00344ed83f6187a0dcc1b9000d07f60fd81fc89c307ec5e9422b83f608aa11cc1fb0471030e0618006899b322400344c99512001a260c73d000d0d761ae80068977) (ReplayFast.packedGroup 6 0x9862d1885e815b0b2c0564245872a23ba10ec59b043908f624c82ec844f11941e741fb868a0ec20cac00911d505c632b868082cf0b0c2bf4163835e089a0acc28709e905462d18650821b23440fd40ff83f210ea05bc2bf016d03ee360800481f3001440740e9901e0bac59b802b02e207ba05bc2bd0fb101a64088767102a202c699810a80a31fa414a87d6808f0aec25a4045847a00aa021c50d0099007e1608059048a0ac200cc4571875004e44d804c800f0c240154005800a1f8c15d801300aa001c00c804d005a011c34c4005800e0064026801f0106001200fc01300aa0064026847b003e070c0ca82d9077d007e43080071042164400f804505f217642d78985018e2e840088042803f004c02a8019009a1a6401640058f1e0afc0024013800e218400c804d06ca185c2cc802d0a9a004c15b82bb057e1f8c133878e8027098c410876f01f1001e43080070f1e007c410876f00a2015403480130fc501a61b28051003201341658083116a30f405881b1005a0ac44dd88330a9a02da028c019009a01443f182cb010622d43e88ce503621fec0168699189219744e889bb00560d7441940518032013415d802d05a206bc264809b0d3200ac14b82ef00a1007e003878f05a20064026801f00aa00b40d784c901361a64015829713a6014613e87fa803f20ec3f188210ede004e26483710055001e430801300aa001c3fd865d05e225ea003c02d06ca153402a827d000e0b8c0288c9f003e1292028c05510421dbc01583710fc609f417280890185007e27280fa800f09f400c804d10421dbc44d834f06a21f8c1b8802b013a06140034013805a0afc00c804d0d32004c015801f0ff601a418b8051113d01a60f78b52803f00b400c804d0d320bc444f82f110c20afc0168019009a1a64009802b03de059c410876f063a0c6418d87e3177a2fb45d08c970da601a418880ce80330b6c1b28679005a1a8c30b86a5003e03fc00c8365005a19e435186170ff60bc418f88210ede0dcc130816302a221e44fb401f80aa00b434c804d0cae007c2e086710cde0bec25f80e8803f01540168699009a006402a810d0056056417d82bf04fa00b434c804d0ede0e3c1bc83250fc60b4c419801f0623023c06142d380aa00b434c804d0cae116400c82bf021a00ac17d867105a619ca086c27d01f6138c272810d080d0b4e13e84bf0cda03ec0158159071e0de418b82590b4e06bc0eb84690c821154114424f8d3201320cdc45903361904597804c83031444026407380e6026c25d886113de133c33b82d3013612ec03982fd05e600ac400817f0282093c28f407385a60fec0268073013612ec4f7896080e70fcc17e82f3005601cc40040b9850e1a7c0c0405383c221ac02987e90646200417982f500f310bc0154053899e0784145805310d60bac32b8775104e0af40c88a470056170405c82cd14920c5c34184ef00f2195c2678869148e17040f0828b00a6017c0608775104e0b3452483170d0217b432085a70b4620e425083c10bfe0e8c244866701421d8a05cc80105e61c74188802a80f3030421f845d00f23144250802b01720462191c3cb03c10b5e0f0825b05920a462f5886084b70784430830f060200ac125cb1f1001089e0f48279044d090e0d78296823b0474015424188ba190211fc2cf099908d630682510b09019e1808066845f0c3413c898f044d086e1968b5a840b217405287e283db143c46d4041865a01020f0c8150d8221820c0c18d142903ae1d083a707521b2204cc5530b92159203bc09101d501ce07b809903020c142708115022e01cc5a98077070214ec5b84077860a03dc04c8181022a138403b8bc8808f1f8c3b78821008d076614685030e8a1b7c36380ef0b6a1d3200ec44b0039061e0c3832306f22e7c46588a2839b262418c828d03da086a0dac8a9092206d450941b3868215f20cdc45909a9061e17d802f06e60e3c0a78374806b00d4026416d830200aa0b5c24300b905560118b708263090409881b2820f174c64a40fd979610ca065c4330195009624c802917c20092056c32901ce03840118cc080e3061c015c02b0f59019e34f851b0add010e20888ef05f22efa019c5c1045100ae019802b00860adc03387a100e21e8c6be82bb0f72119c3cf4071815a019c3d080710efa010c01982b702820c043d9802b01360fcc14b81a514de1e9c2d2802903c20e1c0e840ad80ce1e84038877d008600cc15b814106021ecc0158617038233d404d8297034a071c1c4833f0a3e0fcc537829d0f4d01c603387a1008600cc00082bd039a1e8a033c0670cba00ac21c87b280cf010c01580710f3e0aec033407180e21ee432e802b045e0cdc0b540718056185c056806782aa1e8a021c02b0c2e019c05687a3040a010c015861700ce02b43d282d503361ecc32b8aed0b9a30d421c866f05fe131c38687390d6a2c642f88a9507421884038845080cf1ee403387a300021df4168804300ce1e8c000877d020e03f2090c1af1201041e03387a300561974178816a80cf00ac102804315e600ac0cd837f03e2019c26782cd0469019e19f869d11821a4c090846c808700ac11987a1008600043d183db020e019c0b687b880cf00ac11987a1008600043d1819b0066019c0e6c3590f3d066e4b7802a80cf019c01585d5146a131c32b8aed12c2)))) (q (q (q (ReplayFast.packedGroup 6 0x16e431684250b8212fc2038355005a026c3c2809117e1026e2e084bf0069008e2dc8425060e008c04d81e90591026e01185b90c5a10942e084bf080e12dc1aa8035146a0cf416089390fe100d617d8676804718c42dc862b084a170425f8023006a06c412981cb078e17b451a82d90aa216442bb40238c6216e431584250046094c01a40238c6216e43158425004600d605c81da804706c419484030c5e16e4316862b084a02e418984c10046017405a829704fa00d4296814501bd00d6317862d0bda00d4212804f01a6043c18b834505b234cc2bb855111261fa201ac425056e02b401a862b0c5a16e4318862f0172076c0f18253060e072c0728329013602d604f80d707ba13aa04dc035056e18ac31884250b7202e40ed8253015a18b431783070396039419485c1052e07bc27584b7009e07ec66682d8806b00d4070824e806b109401a809b016a0c1c20140e18b82037625f8a3481730c1c0d740b5806a02b421285c1097e28d405a80af896e0cfa04dc035015a0adc21280e50d3e0a1c04d88c10a7e1914186830704a213e204dc307049100d605682b7084a101401a80e50d3e0a1c275803b80e20c3c1c94035884a10140a48425056e101405680350c6e00ec2e0809b068613ac04f80e703a60a5a04dc2eb0b8201a625f867680a30c7418d805c806b101421280350077037405c40358b8212fc0e780ad0502109413a8405006a0adc2e084bf015e0ab4297845f0a72026c39480e109d6022c01d800701f228d403482bb00a10ab605780ad0b82191448682ad068714b40fd833e855b0adc02781451b2509d6111817901c9088e2d384590d3e23b20bcc4990052107c0ee40e5816e310c3c240af82f214fc47e4035815a168c01a869f049e14ec2a080b707fa02bc014841f06fd02be05b83fd056e05540574035806a10142d180ad056e10942e080bb01ca18ec29f845f0a72116405780dd072502be05b83fd056e026c07080af016601741df81c10b0903962d182b70c8a0a1c13a890d016e0ff419481fb009e0514289843d01ca0efc13041fb816e0ff415b84bf093203e40f080fb1016167409540bb8b460cfc19d852f028e23f201ac425006a109418382210b4602b415b81af03b6070405d81cb9182092205dc2b7016e078407d878501d2240201ac24f006a101a05aca81057629ca056c2b7084a02d4056851904460c1c11040ad839602b405d80b5056e10942e084bf055a16441a18307044207ec2f6862b09b6076a1a1c5c10b7207ea15fc24f067d0ab63ca82bf102907ee0e78a35067d073e51a824e8397109405d84b7080e0a042dc85310b8212fc51a833b058205ee1158676817702d405682b7050e0b240e5817b068607ec11183c1039e12dc296834101761232111c5a30386076a0e7c2c9056e02b405a817b06f6241c22f869f009e07ec1e08b87093d05ee143869f072211fc0c7817b037e341466d41cb8d3e0bbc1c8847f0a660bb419b40b5816a0b241118425060e02d41648425080a0376275830e816b069405684250b8206bc18383c712ce1462056c0dd016a22bc25f80f90106170451a83190159037605a88af056e10942e084bf0a5a14ec24c881708fa037451a831906220174486802303c618ac19f40dd81f206940d78d43060e07842dc833e816b0adc05a80dd0a7a01b40588c5681bb0adc05a80dd01422034041847b0786040423e83b5115e27c407c414989d605b206ec0dd18ad02d604188af097e015c0bc80b5039603e407981490a5a02b64d6808f0159072e05a8179084a072c29683810291072e15b80b50fee0ab40bc8057015a2f840e781cb0112052429880570a5e0c9c32285b9068d043e0a4810f070312e4275437f88b216841f8430d8b4e0c1c25d89d5061900ee01d802a82d3209c40081690f290de61cf86d2849b20541d085cd0b3a1d9c1ea82670dae15ac2b1800d10a9087e16c888882bf16840af41ed85820cea042c185004f009c22d80310109045664180f705ca0b9c12681ed093600dc1ab8115023107b61aa84bd03da087c02140c5818a0f621bbc3b3077a32e4408437590960c6402e436b86220cf21b3c54910a20d8e0ba805c86bf06141aa854a86bb169c22c805d121a0d74013801907d50d7648685a70032218a1adc90d1785091e2f682d90aa2091a08ac1850fc1040e4f08ae8807b040c01e4039820600e2015c1150055046608c802a822f045c01541ef83de00aa0bac175005506160c2802a86af1394015435589c600aa0b9c173005500c6018802a822304440154183830600aa0bec17d005505fe0bf802a860b0c14015430f861e00aa04ec09d0055027e04f802a806f00dc015410f821e00aa07ac0f5005503ce079802a81ef03dc01543538cf2147a1a8c6790d490d3e33c835e869319e41b143478cf218521a2c67906b50d0633c851c809b1a5c026433f8d1e013219ec69300990cee348804c866f1a5402643278a2a0132192c69d00990c8e1a8804c863f0d4c026431d8692013218dc34700990c661aa804c86230d5c02643098c220132178c33f00990bbe1a2804c85db183c02642db8c12013216cc60b00990b4e346804c85830d3c02642898d3601320cdc5a10335072655981c885072b941d5416f951605ba0f5c2890505050e0a181ea824b355c3b14123824a048a133c4d9064d) (ReplayFast.packedGroup 6 0x1440a82cf050e14d2050c005102a0634201828900a20a2c22f89f9007a10a4213864305a6152a00fc005102a0b3400f40538cae130c279806e809705bc55480c88073195c35d8d4f0e960ad200fc005102a007c02587e900721a7c43e80a110c2137402985d503d22c7c40083390e2a21ac25380f186962302050c0a1000a20541878c2b048502860028815061e00e4038801f0d3e21f4192804b0fd202841c48259105202c62ca85f506f902860028815067201fe119880080a7001440a801f007228d4192403980a601fc14b8c2b00a600e403f8861099e012c3f4801f06a60b5c14b808f000a205417a89ad10020f2c435403980a6001440a80a100720a5a050c04b0fd20014058881480a7012c3f48005102a014c05080b185de30ba050c1af003e0d4c029804b0fd230ac17e82d680ef060c1c4405380961fa400f8005102a014c25d405985de20a2029c005102a014c18788610e76125c4004053800a205426b821707320a2443e404b80b2012c15e88270eea023c6158b5d03222182025c059000a20540258801003e12ec00288150602014c14482f110fa0b9424780f680a7218403285eb042e0d4c4308005102a0c0425780f705ca221c259838507fe139c0294059800a205402588010602007c34f83250cae01640388077014227bc33784bf009d02860028815060206e4030802b806200aa03bc0591855018644380f500b901660028815003e0c9434f887d0096209c3ba88610cae0af426e8091146a17142e9814d079a11d455186bd02ae1b8c06780f100c20422025c01f000a2054025832500b206ec4304059800a205400f804b064a0b540588005102a30ac25d404b803e001440a882713a60c3c0258005102a0c3c32e887d06a608cc0d784bb04f2218452385c1045a044401880510711012e14482b30095007e0028815003e0c0440081e900b227bc0ce405980b202840028815003e0c040f4828700ee168c05880bd85b2191422f80b8816303040894077800a205402c80a1003e0c3c18081e905d602c443082bd10720f04400828d0cba0304413877502d213740488715074601dc33a80bd10d6172c0c081b48163001440a88010cba05642e08c5510c101663f4805904b6007a02cc0a1000a205400f8301100219740f482eb05de01640df88c1015e0a1c4f786708143001440a8039003d01fe002881500730c3c18089d31001007e0028815104e1dd401c80a1003e195c03f83170162200419c87c70fd2017c15e8217030604cc1a6866102e221f41748a6a81630284179801f052200e203fc0a10072001403f8814803f028401c8005102a007c3f482bd016201fe1c5838d00fe03fc400893502d6068207fc9d3033a05cc40f89ee8163001440a8827062e0bc440082f30cba0a344e9819d17420a942ee8742814300e40028815014202c41788051100208044e98183072502c6002881507160e34137846f026a05cc4e982e51001007e177801e814300e400288150cae02c43f480a110021b3c1fa8173030611bc1f640b18072001440a88270eea0194025880101fe21840c8818301ee221a025c8270eea0cb42168661035e0a5c04788610096329c26784130b5a28042ef4039800a205405881210a16001440a8071031e04e40d78163021a10a401c412187160e3413788c08163001440a82b901621fa40608005102a039c02887c7022705a443040e7831e2d82058c005102a0ae4002844d1029028619c84e8800b039c05082f7000a13740fe8775104e039c050800501621fa4071c2bb088e137417b8673030e00bc32d865902ba053c10586d281630d941e382d103c202c406840e1858220a2068c2c1056102861b283c706ca03840f080a10fd202c416882b101c60c440688c6306e9028615d800506ca078406080e101ce209c3ba82f9088e07344008007005e082c3688bbf08c203dc172808d062e0284059888b10d5043e18c82ae81cf001407381ef04fa092a073c365078e039c162812081cf039c1b281e1078e043c400827d015a044c17d80e101da0174018817d005703dc0154113800a0d94073810f100209f41e381af05a22a7414b808f081d043e3f487750b0d039e1b283c701ce200454e8b1f0009039e1b281e1078e039c3f482c111c5039e4138775057608641b280e681db0c7c06f40ad864602b2073ca9d078d038604f83c681bf320c07a82e480df21a403740b980a202e2068c0d102fa210a06bc09f052d034e00785e6817727242e687ed10561de408940b985b20a2419d40af85de0c941c840ad83e20b8a04dc40b0489013e07b81168047003c0278643096e0d04169400f81c2008c12780af001e1164127840101361914056828b103e01441938336815b0a0400785c1097e1164127835b064e0cdc18f817a8137169c007c023001e218441c824f016a21ac05688e709de0afa007c24f001e34cc16c80ba801f1094069840509d60a042d580b9049e008c05a8835097e20cc4d189ad0b82003c4b3898d01362352007c3a7001e093c05a883508c61dac40e81a7057e13bc24088a90d66196c0d186e10cea04a417980ec81a7093c2128023015e101a05cc24f01720e8401640b98b8212fc59e802c816b060419f40ad849e02ea04dc5a30d3e008c21282cd050e00ec32284eb0a7e101418384a88047008c166802305a2)) (q (ReplayFast.packedGroup 6 0x2c17d8373029e0e6a042c0050006009c041c18110e5009e07c8001004e093c02a80830f0e173407889c908821e0c05d82c100da037c076826d010902ee000875d0f0e1e041b8800a8107004c036c2fb09ba3492013c0f9000201b43ae83a5004e020c02a8221035e0b0c13881d70216110437985a708b2317c32280978bda136a041c0010b3217344e48783058207b419e85ed09de136c5468958804f03e4000875d0f0e1e0400582fb09ba0dc466e867700aa11042e08096801700043c3875d0f0206bc01380550b0e08843c18c8301da0614018800b045a11042e080f0804f00043c386170b9a02ec0788783088203b40c2827b004d01b607c80d70596003c194810f00da0172012c32901060b2c012410f864e0daa06bc01305f6137466e81af05a2048402a84c10ed61f742c387f514a609f43764013835e0b440f780d68007001400180130bb203e400cc2fd11b1004e00980030032093c02a8233047203f616082c307b6016e02d80d0809b0c445214019809a206400180050032060407e880b0b4e116424981690a8903f608780f8803303e40268819002600640018811026e169c22c8169019224341ad882505b60bb416c835d060d03260ba8327053501360098003046608e41ed82c103da10241714013800a000c00c878501f2176443d80050006176402680190f0a03943ec80f9021e202c3b38145049e067402a87f10b3204ac1338007097e131c0bb809308d6004c40880a5149e07140e480c902dd004e00381810926004c2a3818501ee1f82026c0f900321e140018005009a02442ec8700809b006400280030f0a03943ec80f9021e20243b38145049e01542ec859904ce08e40ae84bf098e024c1ce83a908e2013440880a5149e07140b78193019317cc12e404d8b32202c0c084930026151c227814b06ee03240678551111e028c07e4013830210fc22d86210bda004c026415d84ce176459e84a306de19bc1d481a70cb622a20a2c005000600643c287d901f2043c40585d9028a0574408416980060d541ab80d314e60b6c31e415d8bb2067452787f109de0cf418b8323063e085402e864d030a116c0ef866e828b06042498145014206743f84145830a0a7a021c3a10b3a176402141278242049a050c181016a028419e40db89ba06f43258894803303e406d8018826f11ec002876710160efc2ce824d1032042c12381c31111036e001824f00aa0934405812709ba0e6200cc0f9000620243b38005026e13740d982fd1016036c24c80291032169c22c807303ba0d6c486801905b60c1c4124137826e049c4054137800a043e2ec87670b3a0e84021ccc903522cf436b82a90ac5003e0df810e800700140018043056e06bc0a28819049e057407281691016169c22c80971a0a0c4c00783270622273409b854a82d3075c07c878501220f144cb83c1102206045c3415d828a206447b800501f2000c02181af056e137410881599016055e1d0868519b904862cc8120829b137409540a98386087a021c0f9000613740028043049e01540a680f90086093c02a80050b3202a4001404381f2000c26e8005028a2064055880b08b2025c260800f050209fc3c28a730122010c4d6854509262042055c4dd074202543c2809108f102562ce84dd0742268c4048767018210ac078847308f20ccc2e385d70ca6025450681ad0d8e065c055414581f2000c26e8005028a05363c2814981220c520a2c59901530b44090400381f20014001824f00aa093440585990b9a03e4404876703de049c3c280bd04ce027426380c30a1204543f8865d051a024c23580a901d5024e2cc85cd07aa024c2b14003800604e615b8133835e07bc094c09d052d000e0028129103223dc001880b0b4e116404b8645001e04ca001c0f9035e07bc09a878510120e8400180f10dae17042e385d70d6a08a411686e103ca00c407687f10cba04e43ec8505018504e61468b1701de0b72001c0f9074216740d781ef026a1e14404876701e2175c33689a31022060436b83a308e6027419e85670006194c0618317032e0a8c28440f18742167459e86d709b203c209ac09f125104ce140827f05da29cc021835f06c6152a094c0f91012001412685cd0b3207bc05e809d018604541e880f91016049c284880b024e1e144048767022a1fc40998129149d04ce25f88090ece20441478181092602d418483668253118c14682310e922c5c054855107be0722093c16d013e0b4414e412189ba1734095407380ae01ca089c499041902f605e867682230e842d740f18742167465a856b0ac62c6400685550d561ba40d540ed83de02b4076805c817b2e54337836f074e196c32e81268143095418f805c803f0b1c19c81f901e2007a03fc2ef058e28244604073864e08f2033c2870b460c9405e401f84f20b1c1c44005800a2054033887d003e07a4180807e803f001440a801f0f2a01cc033c005102a007c3ca82cf01421a7c0338109850e00ea033c005102a007c3ca82cf0142019c4008b1f10c1008e011854e814302840028815003e1e5445787e900ca21ac084809f153a02cc046886101ee133c59a88008213001440a801f0f2a0fcc10b80a1803e1e540508005102a0a2411f880113a603fe14482cf061e05fc1c68393063a207a050c005102a0a2416780ff00a20284145803a81ff) (ReplayFast.packedGroup 6 0x84015811f02a62be44ff802900360f141e485a917c629da015c335024a199a014c02f019a134c0ca40218b22154430e80208013000c0148055000a1744011800700120012014c007000a000c01180fe80130c3c1b48134800f001400380090006008e2ec86388043223c3988023174e1afc333802115f1008e36180ca802b005406a8020800f00140018009000e03e426780c6800f008c02a80090006001401485d901f2133c33b878505d60bcc115800701fa1f62003c4cf0bb220243b38a470086192c405815d0b4e11cc2c8839d06ee087c4238863038212ac02e8007027e0b9a014c00300460154002800901f20b442ec84cf025616342c8859d101619dc168802902a20b6404f82eb04560a5c07b858305ca0b9c0e3831f03ee01742dd82408047001400480030046174417c85fd01f1008e001800910121d9c002859901f20036267815c80130024006800101f100360048003000a00ac02a80f9004617042e385d7001a06bc15b8031008e03943c486f306223002023c4c118d211f40eb4031856e06bc2678156801b06bc02a82211a220034023801303de1e0c116803101d9011e2678ae502c20bec4d7852b174208ea006c4cf15ca0e8466f8a2d132a089c17d800d0daa1792011c0f9009a167413884cf00d21e1c3ae87810b0e17f4523878305f6196c32c80ed0046099c023406980260bec2fe404d81f2133c026878704ce03c468884450cee0dbc3c182fb01da008c023c05f029623a4295402b8012000c00285cd0b3200ac15b8035831203e2015c0350eba1e1c2cc85cd01f2133c18a808f04ce04ac68885fd148e11141b782c30316256c3c182fb0c9a1b1c3c080ed03e600ac0238666806b004c26b85cd0069013607c84cf014d0026001800500120132033c5cd088a16645ca84a306de0044122802f088605940a980d90c5100f622485cd088a16642958b9506de05940a983788013000c00280f9099e019c02a803d02b60db404882f50fe200240d782b7016e0b0406884ad027a055c379880a8013133c0678d5b0012329a01ec0f900aa00f42c682710b2216743ec82d910160ddc2c0403d83de06bc01e82b7025100f607c88f703de06bc02a84cf10121d9c05e8267013a0dbc2e080c3045a08a43ec803103ca03b43f8865d051a0cac034803d08c6293c4d184f101d500f6405828d0cba2024408803d0aa208c423286c70d7a1c843a786e3076e03bc4db860305bd01a607c84cf06de099c06088090ece0f141d08a2d132a0e8c25086d713460a0c2ae86c71022065c39082a717620eec0624067899e00140a485cd0b32202405e404d8f0a03e4267804d00aa018e0d782d100b713040ac404d899e16642e680a6808f052c12f403d85b20f92017c4450a560dbc04d8b94804b1114251856b0aca134c2a9871f0235001e00382e2804707bc076809d0055003e08e80890231002e002859900a9000e001800b058e01fc0578279050e00f402a400b8016000c1928005004601541438067005e01342b7847f0a6a0e4417582ed001e01c419b81810a6e190c2e08025008e018c15e805b0fb9018e002878900b7036c0164047866e13bc002805b008e1c5401640478ffa1974023405b8f0619743c887810f12095c1da89bb05421212011c00b00060c940028023005e13e417e85cd0b3225ec692898b0cb6197432c84df034e06a43f98765115100f600285990016000c192839104b227fc19383370bda0df2017c32504ed008e1928071059a016a005c00500060c94028818f004600bc00585d905fa00f402a845f00d2152a01ec02f0016000c1928005059a018a011c00300a2063c18e89ff000a0c940c082d3009a00bc005806300aa117c11186430046127c4ff89f9085200f2031c5d9005a16640a6400b80060144192804d001500be0018325009a00ba02dc30f071901361668002808f315442e402f863a27fc01d4025864a13e2007c2ed0445002e0f480e68007000c07c8005001600940398441001e060424983d300020be42ec875d0f0e1e04072802f00aa093c22c80690a8900be17c85d900021664023837100da3502007c003004a001407c800b000201cc22082f90bb20e9401782c3001e013402a824f08b2016c2c883c3025607ac25f84dd0192017202dc1c305b2317c1ad404d92f6048432e87830582001c02d402f800201cc17c85d90eba1e1c3c080e501c6099c017849d17da1b4418183f90e46118409186fd16de228c1cd83b900c6254c10781a70285009600580f901060092013c16d013e0a72012c003000a0be401382cb00e6003c194802500aa093c0268179022501361df847d01510096165800f12f6009432e847d01c21fd2013c04d00aa093c168802700e60be400088350fba1dac40e8c6901c6073404f87f504ce001c01786d117da127414b84610e4606945b78953077101ce2ce8110809b0be42ec800104c61664168812102da027c14e804d0fba1dac023893d00db29941908624809b1664088402788b201cc080835b07860b62005c00301f200140138181010a002c0368055049e06bc161804d001e2ff402e844108be055c25f84dd008a152a036c085000603e40028027001601b40f7809d0185002e07c80010eba1e1c0c0878101ca02ec02a8587049e1e0c05080b5067a017c2f682d9062e16442a88577036e))) (q (q (ReplayFast.packedGroup 6 0x195c002880b00121f640eb82c304e21bcc01a867300ae1704175826b045216f41a34009899e000c0028001146a002413385c10b8e059402986c704d61cb42f68170801b133c00080630009002e0d7805a8013133c0018001146a14ac2e0843f06c1001e5fe89cb0276051c1c44001802a0b3400380030cae000430b80050ba200941198a3512f612fc17582fd025a01c43fd809d009d001e01380150006000430b80050ba200941b28657059a002c419878f00120fa43f18671057a0bac17e82f3146a01c43fd84bf0036001c102804b011e013a003c0710b4a0034003400980160b3400180010c2e00142e880250cae002417582fd05e629f403887fb001b0c5c018400b859a000c0008617000a1744005802506ca195c007876b103a1e2400c8a3512f60c3c03884c709b20bcc01780930fea05dc00d83a906b21f7415e800d0095003e16683650006195c0008617001600142e8800905d60bf4038802f07d20e5c51a84c709b234e40bb801b07aa0ea400782bd00962a2c006c0a5014600e40068265034e00aa007c0050006000430b800b00120bac17e82f3059a01c401785d1146a05dc00d86570eba1e0c0078791007600c6018838880770c5c3e3841b0d06017c1fb400f8006195c0074031850a09cc030402f8006195c0008a7d062e0e2412c80b080572a544544027802a000c0008617000a1744012818d059e0b8400482eb05fa0bcc04f87f5028203dc08b88870a760552012c657148e0d4c0164015802a000400180f901f6093200ac02500060ff400a8657000200142e880f901f600643b3880b146a25ec13384bf098e0bac115801b012611c40138029058620c41a58045010e022c08b402987fa0394284804b014a003c40840278006195c002800112f6081c058402585a200540018001000a03e407d81271015006e00080030c2e002c00285f904b9003e24987da8013000c32b800112f60012003c6570d0217b43da400180aa001400187170012000434f82cd0211000607c8007004a001400087670086202a003c0f90006195c00285d9082e001c00185a70052003c161880d0386059c62f810307c2006a007c0250002002401484931022118c0138543000600142ec800701ba169c3b38809078a030432b80e50a12003c51a80a509fa140426c8377090621141dc83310cfa1c840b786c707be154c0f385b68053000c00285d901ba00a400480070eda0112014c009000a17640018657004a001c01484590a8e13bc0078d2d1019003e00080030182001428480e9149e20440cf8423001d00a62d380010006116406082c3146a142425f837718060f9c1f7842103aa19040cd860d09de01142a34027800e0094004800108b2009c014854f0a96124c2778811149e1f64161880d0386059c0a3810307c210741304029800e0094000800901a60d5c1aa815f0c0e29ca013c459008a05d4306835a800f0094001800500021d9c40486570bb215444908967146a07fc0d381a9098e136400388a8804b0014001802500120b3434f82870e2e00ea012c00307fa009407c80030cae00142ec80fb101616740de83a10ad625840d282eb0269009616880030cae00142ec8009004e0bf462a80f88013015400482fd17ee000a011c48710690086048815b09a235b200dc235069d002600d8015061e002400285d90006027466889530b460c3c14382cd06ca1db401082251062229c3b98758804320841598a350ff612fc07b88810306045a00dc01500120c3c01089cf034a000c002878f02fe22bc00d810500ca21740598c6d011a1f1c07989530eda0d22010c09f0f1d005607c80098006195c55c8004800f17ec2db40038042001c0048003000a008c166801500aa04841b2876f0049008e003800900f1008600180230012001400383650ada005400580550b9a011c26b802900420bd469240298b9a0622010c1e900421fec0568cf4802b0a2400a4023800600240038365000a15b4011800b00aa17340c480130f1d00960ad84d713560524033402395e60a24109802880431fec178848a802b06bc13c82cd03d213e41c982f100a2043403a807b02c616ec117400d97d215944c388548013005402a8009091e000a004c00700120164166800506ca000c017828900aa002c2e88021072e062402682bd1a7211143b7800d0892087411b8621007a13fc2698203013200fa010c005000e00bc14480550ba20c3c09a80050006001c166802f0512002c0c481a502fe0c3c0e88389130a0bc43434015800e0b34004828905b2168c14386450172020403e83930526078a006c00d0bb20c2c2228233004600840d381a9004a080c3148443002a012456540158c52110c21a802b15f2065400a402584d22fb40838244804300342ec830b088a262c04c802500420ba43638153046e199a011c5d9088a18842218021035208241348bed0489008625185230049006e45787e2801300140018023000600140038009006201542e8859112a60a540d281a703520c2c00d82cd03120e5c01087fa803700142c88003000e013469c8551002e0af400d404d86ca15b4023c1890f1d00c61448023005f0c3c166802f050a27fc0288173071900be187802987160e4c0c1805080430c1417882c70696260407a806113fe01da00dc055000a16442a885630006001c1b2888f0e62) (ReplayFast.packedGroup 5 0x2e005801701f1002e00580010272002c00081330586000c00b800b000203ec00983fd000a0034133865711ee06bc40481ef0a12006433785c1045208b40f28037002a1fc40088355093500561d6801509622c2a00cc0170016000400180fb002614241fe800504ce195c40484c7002a04543f8401183de08a404e81f1008a013a006c003002e002c00080fb00260ff43b381ef000a166432b824d0b9a25ec133880b146a131c049801108e20bfc282832f0186003401440178016003a00ac041162e0eb40ec842c8023001469c800100061c2c38686eb0d6a154c2e18b190be216dc0088198801f000403c400b801e002c000801507e61e3a00ac00f001600b434f8865002a000c32b800500020af43f1801f0ff60bd44bd40158006003c32b800b000209e4410876f000a03ec01681e9059a1a7c432886d12f6003451a82f509be132c3fd801f03721f8c46088810712017c18b817112a2106c2fc8a6b0d8e04bc6bd400f89ba002c0018001000a28d42e085cd00aa1a7c0d78279059a07a427c810d0725002e00a82b7001e03e400180fb0002001400b805509ba002a00bc015056e03e40908004802b003c00180fb01f2030400080050ada06bc04a880b05560154001875b0009003e07c800301f6000400284dd035e003c15b80e50242055c138805511ee202c51a84590b4e1704320809703b5003e000800301f60ff40d780f909ba001451a81bb0b8217343f8851700aa23dc055822d04521c54405842303e207d440884590b4e067c1a38640801b001400185990b9a195c00085510bea30e40988a988013000400383f301f1001e0008009099e001400380151329001e0018009001a133c32b8055000a000400780070ed620743ee84a103ae0f0452385c70bae01bc27784f70045001e0008213099e169c00c8017114e07a425d81af059a10c404789dd0382021c4d680070fc9005e26780030cae00142a88591148e17042e385d7002e2b940378b51136e17b42ff864114ea10fc37d40198b4e1e040d782cd0c65003e000800f0f1212ec15e80210139003e02a80010426133c00180050b4e003c15e85eb146a099c17585c10b8e2b9400c83a90ac212ec0d7808f13ba08a45458a97138606c40f288a90ca6214a00cc001194e005604784ba801f169c001806505320004109879103d212ec0d782cd0862277400781c1010e001a007c0030cae00043aa8033148d0036004800107e5002626780030cae015400280fb0002202400681af00120f141d08cdf02ae128415b82c30156268c3ec8227102202fc10d871105fd002600081af000603ec47b800d07fa0d443b38809099e)) (q (ReplayFast.packedGroup 2 0x600380f9000207a400580050006003c26b80c313d20bd43fd833911c9001600380f9000e00143c782bd0fc50016007800b09ae000c32b8005000e0004006876f0f1e1f8c0ad8a350a56171c2eb8b8b098a0074474806b175212ea007c00f000e03e2006c00318e60012003c0030cae002c0028439000d) (ReplayFast.packedGroup 0 0x710420004003802d0006002c1a986170011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292862 : (runProg 6 (evenMask 217) (s2292862,get4 s2292862 0) p2292862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h59 h60 h62 h64 h73 h84 h90 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292862 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4059 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1083,(R u101 Z1895 101),Z2829⟩,⟨⟨(R u71 Z369 71),Z4158,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z649 u69 69),(R u90 Z1527 90),Z2401,Z3545⟩,⟨Z797,Z1639,(R (R Z2641 u113 113) u123 123),Z3943⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4085 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1112,(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z493,Z1358,(R (R Z2275 u106 106) u124 124),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u7 Z707 7),Z1558,Z2439,Z3644⟩,⟨(R u1 Z827 1),Z1726,Z2679,Z3964⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4114 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),Z2022,Z2908⟩,⟨Z546,(R u90 Z1421 90),Z2330,Z3359⟩,⟨(R u71 Z746 71),Z1584,Z2477,Z3746⟩,⟨(R u84 Z950 84),(R (R Z1814 u67 67) u97 97),Z2753,Z4003⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4134 u106 106) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1196,Z2059,(R u57 Z3117 57)⟩,⟨Z595,Z1487,Z2351,Z3446⟩,⟨Z774,Z1604,Z2560,Z3901⟩,⟨(R u84 Z1021 84),Z1853,Z2783,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4065,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1094,Z1905,Z2834⟩,⟨(R u73 (R u65 Z418 65) 73),(R u84 Z1227 84),(R Z2218 u105 105),Z3246⟩,⟨(R Z674 u142 142),(R u90 Z1532 90),Z2408,Z3599⟩,⟨Z801,Z1653,(R Z2645 u123 123),Z3948⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4093,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1124,(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z514 u9 9),(R (R Z1366 u59 59) u155 155),(R u37 Z2284 37),Z3317⟩,⟨(R u7 Z716 7),Z1563,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨Z883,Z1732,(R (R Z2694 u114 114) u124 124),Z3969⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4118,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),Z2028,(R u57 Z2923 57)⟩,⟨(R (R Z569 u44 44) u140 140),Z1426,Z2336,Z3384⟩,⟨Z754,Z1589,Z2484,Z3756⟩,⟨(R u84 Z1000 84),Z1822,Z2760,(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4140,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1203 u20 20),(R Z2086 u9 9),(R u62 Z3166 62)⟩,⟨Z599,(R (R Z1499 u89 89) u125 125),(R (R Z2378 u106 106) u126 126),Z3488⟩,⟨Z778,Z1608,(R (R Z2566 u58 58) u178 178),Z3911⟩,⟨Z1032,Z1866,(R (R Z2804 u114 114) u126 126),(R Z4044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1101 u150 150),(R u37 Z1910 37),Z2850⟩,⟨Z453,(R u57 Z1253 57),(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z689,Z1540,Z2414,Z3604⟩,⟨Z806,Z1657,(R u60 Z2649 60),Z3952⟩⟩,⟨⟨⟨Z287,Z4104,Z287,Z287⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),Z2889⟩,⟨(R u73 Z522 73),(R (R Z1390 u89 89) u123 123),(R u37 Z2291 37),Z3322⟩,⟨(R u7 Z725 7),Z1571,Z2464,Z3668⟩,⟨Z917,(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),(R u37 Z2710 37),Z3973⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4122,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2033,(R u57 Z2927 57)⟩,⟨Z579,(R u90 (R u84 Z1434 84) 90),Z2342,Z3390⟩,⟨Z764,Z1594,(R u57 Z2490 57),Z3823⟩,⟨(R u84 Z1008 84),Z1834,Z2766,Z4012⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4146,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,Z2135,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z625 u5 5) u9 9),(R u62 Z1504 62),Z2383,Z3501⟩,⟨Z785,(R (R Z1628 u64 64) u160 160),Z2606,Z3923⟩,⟨Z1051,Z1870,Z2808,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4075,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1108,(R u101 Z1932 101),Z2862⟩,⟨(R u73 Z467 73),Z1341,Z2267,Z3298⟩,⟨Z702,Z1554,Z2430,Z3613⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1677 1) 37),(R u60 Z2658 60),Z3956⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4108 u114 114),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1141 7),(R u101 (R u71 Z1997 71) 101),Z2897⟩,⟨(R u73 Z531 73),Z1400,(R u101 Z2311 101),Z3327⟩,⟨(R u71 Z739 71),Z1580,Z2472,Z3692⟩,⟨(R Z938 u20 20),Z1788,(R u101 Z2729 101),Z3979⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4130,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,Z2054,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z590,(R Z1469 u157 157),(R u62 Z2346 62),Z3424⟩,⟨Z770,Z1600,(R u57 Z2503 57),Z3866⟩,⟨(R u84 Z1017 84),(R (R Z1842 u44 44) u164 164),(R u62 Z2771 62),Z4035⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1219 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u73 Z632 73),(R u62 Z1515 62),Z2389,Z3519⟩,⟨Z791,(R (R Z1632 u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3931⟩,⟨(R (R Z1075 u69 69) u81 81),(R u37 (R Z1888 u5 5) 37),Z2815,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4060,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1087,(R u101 Z1896 101),Z2830⟩,⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z652,Z1528,Z2404,Z3546⟩,⟨Z798,Z1641,(R (R Z2642 u113 113) u123 123),Z3944⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4087,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1120,(R u101 Z1938 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z499,(R (R Z1363 u59 59) u155 155),Z2276,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u7 Z710 7),Z1559,Z2450,Z3645⟩,⟨(R Z833 u145 145),Z1727,(R u84 Z2680 84),Z3965⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4115 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1158 71),Z2025,Z2909⟩,⟨Z547,(R u90 (R u84 Z1422 84) 90),(R u62 Z2332 62),Z3372⟩,⟨(R u71 Z748 71),Z1585,Z2480,Z3750⟩,⟨(R u84 Z952 84),(R (R Z1817 u67 67) u97 97),Z2754,Z4005⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4135 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1197,(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨Z596,(R (R Z1495 u89 89) u125 125),Z2359,Z3449⟩,⟨Z775,Z1605,(R (R Z2562 u58 58) u178 178),Z3905⟩,⟨(R u84 Z1022 84),Z1854,Z2795,(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1098 u150 150),(R u37 Z1906 37),Z2837⟩,⟨(R u73 (R u65 Z424 65) 73),Z1228,(R (R Z2219 u105 105) u123 123),Z3247⟩,⟨(R Z675 u142 142),Z1534,Z2409,Z3601⟩,⟨Z802,Z1654,(R (R Z2646 u113 113) u123 123),Z3949⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4095,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1126,Z1957,Z2886⟩,⟨(R Z515 u9 9),Z1384,(R u37 Z2285 37),Z3318⟩,⟨(R u7 Z720 7),Z1565,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨(R (R Z885 u20 20) u26 26),Z1734,Z2700,Z3970⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4119,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),Z2029,(R u57 Z2924 57)⟩,⟨(R (R Z570 u44 44) u140 140),(R u84 Z1428 84),(R u62 Z2339 62),Z3385⟩,⟨Z758,Z1590,Z2485,Z3757⟩,⟨(R u84 Z1002 84),Z1825,(R u62 Z2762 62),Z4009⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4141 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1205 u20 20),Z2122,(R u62 Z3167 62)⟩,⟨Z609,Z1500,(R (R Z2380 u106 106) u126 126),Z3491⟩,⟨Z779,Z1609,(R (R Z2567 u58 58) u178 178),Z3915⟩,⟨(R Z1046 u5 5),Z1867,(R (R Z2805 u114 114) u126 126),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1102 u150 150),(R u37 Z1911 37),Z2855⟩,⟨Z455,(R u122 (R u90 Z1332 90) 122),Z2254,(R (R Z3260 u123 123) u125 125)⟩,⟨Z696,(R u90 Z1543 90),Z2415,Z3608⟩,⟨Z808,Z1658,Z2650,Z3953⟩⟩,⟨⟨⟨Z288,(R Z4105 u106 106),Z288,Z288⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),Z2893⟩,⟨(R u73 Z523 73),(R (R Z1391 u89 89) u123 123),(R u37 Z2294 37),Z3323⟩,⟨(R Z728 u143 143),Z1572,Z2465,Z3670⟩,⟨Z928,Z1765,(R u37 Z2712 37),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2034,(R u57 Z2928 57)⟩,⟨Z581,(R u84 Z1437 84),(R u62 Z2343 62),Z3413⟩,⟨Z765,Z1595,(R u57 Z2493 57),Z3824⟩,⟨(R u84 Z1012 84),Z1837,(R u62 Z2767 62),Z4013⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4147 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1213 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u73 Z626 73),(R u62 Z1509 62),Z2385,Z3503⟩,⟨Z787,(R (R Z1629 u64 64) u160 160),Z2613,Z3925⟩,⟨Z1053,(R u37 Z1873 37),Z2810,Z4051⟩⟩⟩,⟨⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z1109,(R u101 Z1933 101),Z2863⟩,⟨(R u90 (R u73 Z469 73) 90),Z1342,(R (R Z2270 u106 106) u124 124),Z3299⟩,⟨Z703,Z1555,Z2432,Z3632⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1678 1) 37),Z2659,Z3959⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4109,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1143 7),(R u101 (R u71 Z1999 71) 101),Z2901⟩,⟨(R u73 Z535 73),(R u60 Z1401 60),(R u101 Z2317 101),Z3328⟩,⟨(R u71 Z740 71),Z1581,Z2473,Z3696⟩,⟨(R Z940 u20 20),Z1791,(R u101 Z2736 101),Z4000⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4131,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1184,Z2055,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z591,(R Z1470 u157 157),Z2347,Z3425⟩,⟨Z771,Z1601,Z2547,Z3868⟩,⟨(R u84 Z1018 84),(R (R Z1843 u44 44) u164 164),Z2772,Z4036⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4153 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1220 84),Z2170,Z3226⟩,⟨Z635,(R u62 Z1516 62),Z2392,Z3522⟩,⟨Z794,Z1635,(R (R Z2620 u59 59) u179 179),Z3937⟩,⟨Z1076,(R u101 Z1889 101),Z2817,(R Z4056 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4061,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1089,(R u101 Z1901 101),Z2832⟩,⟨⟨Z386,Z4164,Z386,Z386⟩,(R u84 Z1225 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z655,Z1529,Z2406,Z3550⟩,⟨Z799,Z1642,(R Z2643 u113 113),Z3945⟩⟩,⟨⟨⟨Z185,Z4089,Z185,Z185⟩,Z1121,(R u101 Z1939 101),(R (R Z2883 u64 64) u184 184)⟩,⟨Z503,(R (R Z1364 u59 59) u155 155),(R u37 Z2278 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z713 7),Z1560,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3647⟩,⟨Z864,Z1728,(R u84 Z2683 84),Z3966⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),Z2026,Z2910⟩,⟨Z548,(R u90 Z1423 90),Z2333,Z3380⟩,⟨(R u71 Z749 71),Z1586,Z2482,Z3752⟩,⟨(R (R Z969 u67 67) u81 81),Z1818,(R u62 Z2755 62),Z4006⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4136 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1198,(R u57 Z2070 57),(R u57 Z3123 57)⟩,⟨Z597,(R (R Z1496 u89 89) u125 125),Z2370,Z3469⟩,⟨Z776,Z1606,(R (R Z2563 u58 58) u178 178),Z3907⟩,⟨Z1023,Z1864,(R (R Z2800 u114 114) u126 126),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1099 u150 150),(R u37 Z1907 37),Z2839⟩,⟨(R (R (R u73 Z436 73) u89 89) u105 105),(R u57 Z1248 57),(R (R Z2220 u105 105) u123 123),Z3257⟩,⟨Z687,(R u90 Z1537 90),Z2411,Z3602⟩,⟨Z803,Z1655,Z2647,Z3950⟩⟩,⟨⟨⟨Z247,Z4101,Z247,Z247⟩,Z1128,Z1958,Z2887⟩,⟨(R Z519 u9 9),(R Z1388 u89 89),(R u37 Z2287 37),Z3319⟩,⟨(R u7 Z722 7),Z1566,Z2462,Z3665⟩,⟨(R Z887 u20 20),Z1735,(R u37 Z2703 37),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4120 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),Z2030,(R u57 Z2925 57)⟩,⟨(R (R Z571 u44 44) u140 140),(R u90 (R u84 Z1431 84) 90),Z2340,Z3386⟩,⟨Z759,Z1591,Z2486,Z3816⟩,⟨(R u84 Z1004 84),Z1828,(R u62 Z2764 62),Z4010⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1209 84),Z2124,(R u62 Z3178 62)⟩,⟨(R (R Z620 u5 5) u9 9),Z1502,(R (R Z2381 u106 106) u126 126),Z3495⟩,⟨Z780,Z1614,Z2594,Z3918⟩,⟨(R Z1047 u5 5),Z1868,Z2806,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4073 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1103,(R u37 Z1913 37),Z2858⟩,⟨Z458,(R u122 (R u90 Z1334 90) 122),Z2256,(R Z3262 u123 123)⟩,⟨Z699,(R Z1550 u126 126),Z2418,Z3609⟩,⟨Z809,(R u37 (R u1 Z1666 1) 37),(R u60 Z2652 60),(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z289,Z4106,Z289,Z289⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),Z2894⟩,⟨Z525,(R (R Z1393 u89 89) u123 123),(R Z2299 u173 173),Z3324⟩,⟨(R u71 Z733 71),Z1577,Z2468,Z3689⟩,⟨Z932,Z1773,(R u37 Z2716 37),Z3975⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4124,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z583,Z1447,Z2344,Z3415⟩,⟨Z768,Z1597,(R u57 Z2497 57),Z3825⟩,⟨(R u84 Z1013 84),(R (R Z1839 u44 44) u164 164),(R u62 Z2768 62),Z4016⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4148,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1215 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z628,(R u62 Z1510 62),Z2386,Z3505⟩,⟨Z788,(R (R Z1630 u64 64) u160 160),(R (R Z2615 u59 59) u179 179),(R Z3927 u114 114)⟩,⟨Z1058,(R u37 Z1879 37),Z2811,Z4053⟩⟩⟩,⟨⟨⟨⟨Z156,Z4079,Z156,Z156⟩,Z1110,(R u101 Z1935 101),Z2869⟩,⟨(R u90 (R u73 Z472 73) 90),Z1347,(R (R Z2272 u106 106) u124 124),Z3300⟩,⟨Z704,Z1556,Z2434,Z3633⟩,⟨(R u1 Z823 1),Z1712,(R u60 Z2661 60),Z3961⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4110,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),Z2906⟩,⟨Z538,(R u60 Z1404 60),(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨(R u71 Z742 71),Z1582,Z2474,Z3699⟩,⟨(R Z942 u20 20),Z1799,(R u101 Z2742 101),Z4001⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4132 u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1186,Z2056,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z593,(R Z1472 u157 157),(R u62 Z2348 62),Z3427⟩,⟨Z772,Z1602,Z2548,Z3895⟩,⟨(R u84 Z1019 84),(R (R Z1844 u44 44) u164 164),(R u62 Z2773 62),Z4038⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4154 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1221 84),Z2185,Z3231⟩,⟨(R u73 Z637 73),(R u62 Z1520 62),Z2394,Z3524⟩,⟨Z795,Z1636,Z2626,Z3939⟩,⟨Z1080,(R u101 Z1891 101),Z2821,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1091,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2833⟩,⟨(R u73 (R u65 Z415 65) 73),(R u84 Z1226 84),(R (R Z2217 u105 105) u123 123),Z3245⟩,⟨(R Z673 u142 142),(R u90 Z1531 90),Z2407,Z3551⟩,⟨Z800,Z1652,(R (R Z2644 u113 113) u123 123),Z3946⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4091 u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1123,(R u101 Z1940 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z512,(R (R Z1365 u59 59) u155 155),(R u37 Z2281 37),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u7 Z714 7),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨Z871,Z1729,(R u84 Z2692 84),Z3968⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4117,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1163 71),Z2027,Z2911⟩,⟨Z551,(R u84 Z1425 84),(R u62 Z2335 62),Z3382⟩,⟨(R u71 Z751 71),Z1588,Z2483,Z3754⟩,⟨(R u84 Z997 84),Z1819,(R u62 Z2758 62),Z4007⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4139 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1202,(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨Z598,(R (R Z1498 u89 89) u125 125),(R (R Z2376 u106 106) u126 126),Z3472⟩,⟨Z777,Z1607,(R (R Z2565 u58 58) u178 178),Z3909⟩,⟨Z1030,Z1865,(R (R Z2801 u114 114) u126 126),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4070 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1100 u150 150),(R u37 Z1908 37),Z2841⟩,⟨Z440,(R u57 Z1250 57),(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z688,(R u90 Z1538 90),Z2412,Z3603⟩,⟨Z804,Z1656,Z2648,(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4103,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1129,(R u37 (R u7 Z1962 7) 37),Z2888⟩,⟨(R u73 Z520 73),(R (R Z1389 u89 89) u123 123),(R u37 Z2290 37),Z3321⟩,⟨(R u7 Z723 7),Z1568,Z2463,Z3666⟩,⟨(R u90 (R u84 Z901 84) 90),(R (R (R (R Z1762 u66 66) u97 97) u106 106) u114 114),(R u37 Z2706 37),Z3972⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4121 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),Z2031,(R u57 Z2926 57)⟩,⟨(R (R Z572 u44 44) u140 140),(R u90 Z1432 90),(R u62 Z2341 62),Z3388⟩,⟨Z761,Z1592,Z2487,Z3820⟩,⟨(R u84 Z1006 84),Z1831,Z2765,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4143,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,Z2126,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z621 u5 5) u9 9),Z1503,Z2382,Z3500⟩,⟨Z782,Z1620,Z2600,(R Z3921 u106 106)⟩,⟨(R Z1049 u5 5),Z1869,Z2807,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1106,(R u37 Z1914 37),Z2859⟩,⟨(R (R Z461 u9 9) u26 26),(R u90 (R Z1335 u89 89) 90),Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨Z701,Z1553,Z2420,Z3610⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),(R u60 Z2655 60),Z3955⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),Z2896⟩,⟨Z529,Z1394,(R u101 Z2304 101),Z3325⟩,⟨(R u71 Z736 71),Z1579,Z2470,Z3690⟩,⟨Z935,Z1787,(R Z2722 u181 181),Z3976⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4125,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1177,Z2051,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z587,Z1448,(R u62 Z2345 62),Z3417⟩,⟨Z769,Z1598,(R u57 Z2499 57),Z3854⟩,⟨(R u84 Z1016 84),(R (R Z1840 u44 44) u164 164),(R u62 Z2770 62),Z4034⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4149,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1217,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u73 Z631 73),Z1514,Z2388,Z3506⟩,⟨Z790,(R (R Z1631 u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3929⟩,⟨(R (R Z1072 u69 69) u81 81),(R u37 Z1880 37),Z2813,Z4054⟩⟩⟩,⟨⟨⟨⟨Z159,Z4082,Z159,Z159⟩,Z1111,(R u101 Z1936 101),Z2875⟩,⟨(R u90 Z478 90),Z1353,(R (R Z2273 u106 106) u124 124),Z3310⟩,⟨Z705,Z1557,Z2435,Z3635⟩,⟨(R u1 Z825 1),Z1724,(R u60 Z2664 60),Z3963⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4113,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1148 7),Z2011,Z2907⟩,⟨(R Z544 u67 67),(R u60 Z1413 60),Z2329,Z3352⟩,⟨(R u71 Z745 71),Z1583,Z2476,Z3704⟩,⟨(R u84 Z948 84),(R (R Z1813 u67 67) u97 97),(R (R Z2748 u113 113) u125 125),Z4002⟩⟩,⟨⟨⟨Z334,(R Z4133 u106 106),Z334,Z334⟩,Z1191,Z2057,(R u57 Z3116 57)⟩,⟨Z594,(R Z1473 u157 157),(R u62 Z2349 62),Z3443⟩,⟨Z773,Z1603,Z2553,Z3897⟩,⟨(R u84 Z1020 84),Z1852,Z2776,Z4039⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4157 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u73 Z644 73),(R Z1521 u26 26),Z2398,Z3525⟩,⟨Z796,Z1638,Z2639,Z3941⟩,⟨Z1081,(R u101 Z1892 101),Z2824,Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292862 ok2292862)
