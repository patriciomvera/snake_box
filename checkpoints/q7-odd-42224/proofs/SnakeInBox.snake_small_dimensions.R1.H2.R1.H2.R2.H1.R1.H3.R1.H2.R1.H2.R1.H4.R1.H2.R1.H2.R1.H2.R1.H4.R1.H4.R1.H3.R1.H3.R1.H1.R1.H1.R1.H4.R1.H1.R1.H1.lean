import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2480408 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14228488276) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 5973385241) (lf 16577781943)) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (lf 68723570860061) (lf 1843297) (lf 8658083937)) (node (lf 972865490711117960) (lf 44535120453701) (lf 9076870068535266164902) (lf 3424599)) (node (lf 15369281699) (lf 114912724066449) (lf 9298226494919463764140) (lf 15301927012))) (node (node (node (lf 11074117765) (lf 123157516910646) (lf 11074117765) (lf 11074117765)) (lf 11216124826914795094032) (lf 1008925627905540248) (lf 17114816731)) (node (node (lf 945840594210685075) (lf 16912449615) (lf 945840594210685075) (lf 945840594210685075)) (lf 69823216705591) (lf 9445746397716005191888) (lf 141304359002337)) (node (lf 121508719730829) (lf 128107668906121) (lf 7584161865) (lf 3457383)) (node (lf 100617059377319) (lf 14430134419) (lf 62129856716849) (lf 116558433779736))) (node (node (node (lf 110510650499205) (lf 138550948364346) (lf 110510650499205) (lf 110510650499205)) (lf 1343636) (lf 51132995575837) (lf 141304224522429)) (node (node (lf 117108525670533) (lf 139652339056726) (lf 117108525670533) (lf 117108525670533)) (lf 565315) (lf 8634112179769926238370) (lf 3260687)) (node (lf 14966841503) (lf 1925327) (lf 1080992019110232232) (lf 3416479)) (node (lf 128104984289447) (lf 990910679573217428) (lf 9445818464106941382832) (lf 10469629980))) (node (node (node (lf 774704907479523460) (lf 1695939) (lf 774704907479523460) (lf 774704907479523460)) (lf 532521) (lf 9298154428528259072156) (lf 140204578693311)) (node (lf 7896026205551422750854) (lf 125908377247941) (lf 108203214782563847118798918) (lf 3375433)) (node (lf 11208532131) (lf 8707854109071898083468) (lf 139104396091627) (lf 11275395112)) (node (lf 837765199746654370) (lf 8191327264458147414166) (lf 1859795) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 15436447846) (lf 1597573) (lf 1597573)) (lf 16040468655) (lf 5973286937) (lf 860249)) (node (node (lf 11879456909) (lf 139651399532616) (lf 11879456909) (lf 11879456909)) (lf 16980091067) (lf 106390194929469984315408416) (lf 70927023611969)) (node (lf 120409073885339) (lf 99135754527523827993837576) (lf 7047274597) (lf 3375457)) (node (lf 11342749829) (lf 132505178546321) (lf 140203907735787) (lf 17046757502))) (node (node (node (lf 13221798021) (lf 138550679928886) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 16846135515) (lf 9372081034554964132026)) (node (node (lf 86321931657363) (lf 117661971955796) (lf 86321931657363) (lf 86321931657363)) (lf 140200551866543) (lf 9445746397715736690848) (lf 141304291885280)) (node (lf 8117414157133615939724) (lf 8560262138234951729288) (lf 128108608659657) (lf 3408241)) (node (lf 127005875298467) (lf 48933972369477) (lf 132507192107241) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 647232) (lf 92919001391241) (lf 92919001391241)) (lf 4228309031) (lf 139103053766869) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 13134550210374361710628) (lf 3293463)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 16846266603) (lf 3539325)) (node (lf 792726454291169416) (lf 1761367) (lf 974931) (lf 125354795368476))) (node (node (node (lf 647215) (lf 15033983072) (lf 647215) (lf 647215)) (lf 1531963) (lf 53332690001951) (lf 9445881521099734106334)) (node (lf 84122774184073) (lf 7822338331541218279556) (lf 108203214782563297027211302) (lf 3342667)) (node (lf 15235080355) (lf 909391) (lf 139104127639725) (lf 12483354682)) (node (lf 103915728511147) (lf 9076798001593970114710) (lf 974951) (lf 125355600674856)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 123709622509769) (lf 8389615675)) (node (node (lf 11879587985) (lf 14362992726) (lf 11879587985) (lf 11879587985)) (lf 16980091053) (lf 123710025212065) (lf 70926889525345)) (node (lf 981886983952629915) (lf 119311039013063) (lf 7047274569) (lf 3375461)) (node (lf 15369347237) (lf 1728595) (lf 140203907735727) (lf 100065759117336))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (lf 797232803100295312) (lf 14967070875) (lf 14020102025499227553852)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 860289795624386718) (lf 7181475939) (lf 3318163)) (node (lf 10805829787) (lf 745551) (lf 128108608430249) (lf 3424627)) (node (lf 8486322024707295297670) (lf 12544200349672429731860) (lf 141303419347177) (lf 92369446043676))) (node (node (node (lf 7379382255801213173892) (lf 15033172032) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 104465886920854) (lf 123709890928797) (lf 115457138711704186634747966)) (node (node (lf 100615985504407) (lf 138553766936676) (lf 100615985504407) (lf 100615985504407)) (lf 55531042054213) (lf 128108474179749) (lf 3359031)) (node (lf 123705863954585) (lf 14832771277) (lf 15772442795) (lf 3441023)) (node (lf 1044931881915957384) (lf 103367511432038939215052822) (lf 811091) (lf 139648446742556))) (node (node (node (lf 1433745) (lf 16107724912) (lf 1433745) (lf 1433745)) (lf 138001528627387) (lf 140202833862871) (lf 9445881518900173848766)) (node (lf 119307280507017) (lf 1630279) (lf 131407143526599) (lf 3375445)) (node (lf 55528088969251) (lf 1958095) (lf 139104396091597) (lf 13422878792)) (node (lf 130304812884133) (lf 5973401685) (lf 8523800663) (lf 139649252048936)))) (node (node (node (node (lf 10000343173) (lf 12214460470) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 123709622493337) (lf 16980599019)) (node (node (lf 1543675923) (lf 15302516836) (lf 1543675923) (lf 1543675923)) (lf 69823350956091) (lf 141302345474265) (lf 8657969217)) (node (lf 121506572230805) (lf 119311039013061) (lf 62129454227497) (lf 3506533)) (node (lf 1368103) (lf 14430150867) (lf 8855513644349823500462) (lf 13087473688))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 3959840787) (lf 51133398294557) (lf 141304224768237)) (node (node (lf 10268876933) (lf 125358687682646) (lf 10268876933) (lf 10268876933)) (lf 4362592289) (lf 15369789603) (lf 3547567)) (node (lf 10671579287) (lf 1679555) (lf 132506789159081) (lf 3187075)) (node (lf 97318121824421) (lf 119311307530437) (lf 9445818464107210014928) (lf 10469507100))) (node (node (node (lf 112710479126669) (lf 16912449600) (lf 112710479126669) (lf 112710479126669)) (lf 1107989974220062870) (lf 121510330736797) (lf 141304358985919)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 112713432342661) (lf 1062975421309026468) (lf 3408193)) (node (lf 123705863905425) (lf 13758931085) (lf 68726792478821) (lf 10201653272)) (node (lf 102816082665643) (lf 118211661586583) (lf 2023651) (lf 11274813480))) (node (node (node (lf 1433759) (lf 13893173320) (lf 1433759) (lf 1433759)) (lf 1126004372998013082) (lf 140202699579551) (lf 70927023841393)) (node (lf 7969714099905612644488) (lf 7896134315035445444742) (lf 9076870068535266394310) (lf 3490133)) (node (lf 11342749859) (lf 62128917192721) (lf 139104127590573) (lf 14362001415)) (node (lf 8707655931444491223180) (lf 5973401625) (lf 17114783975) (lf 1597612))))) (node (node (node (node (node (lf 1106053) (lf 14362706006) (lf 1106053) (lf 1106053)) (lf 11879702699) (lf 6510288969) (lf 16577650871)) (node (node (lf 5436088337) (lf 126457259802696) (lf 5436088337) (lf 5436088337)) (lf 68723839311901) (lf 106390194929471084095537232) (lf 8658083905)) (node (lf 1269787) (lf 57729796874311) (lf 9076870067985174806694) (lf 3473751)) (node (lf 11611218085) (lf 132506252353741) (lf 1957999) (lf 15436144742))) (node (node (node (lf 13221601413) (lf 125356540198966) (lf 13221601413) (lf 13221601413)) (lf 97318524526761) (lf 1008925627771322520) (lf 17114816699)) (node (node (lf 1220629) (lf 16913129596) (lf 1220629) (lf 1220629)) (lf 105015911309487) (lf 8302034753247350751392) (lf 141304358904033)) (node (lf 6936696433977169445004) (lf 8560262142083443769540) (lf 7584161833) (lf 3506535)) (node (lf 127005338443943) (lf 14698569875) (lf 111225898279995991999184976) (lf 117657945423896))) (node (node (node (lf 92919001325701) (lf 548928) (lf 92919001325701) (lf 92919001325701)) (lf 12617810068) (lf 68725718556701) (lf 1153060609606910172)) (node (node (lf 14295474325) (lf 125359358771296) (lf 14295474325) (lf 14295474325)) (lf 581699) (lf 1876069) (lf 3293455)) (node (lf 8191210140627843104918) (lf 1794243) (lf 1080992018976014504) (lf 3441021)) (node (lf 128104447402121) (lf 972894631594852500) (lf 9445818463007429755056) (lf 13892812828))) (node (node (node (lf 918820095555379332) (lf 14228676692) (lf 918820095555379332) (lf 918820095555379332)) (lf 532505) (lf 1826911) (lf 140204310388959)) (node (lf 1253401) (lf 117111747289221) (lf 108203214782563847118798886) (lf 3408201)) (node (lf 11476967587) (lf 663631) (lf 132507057873069) (lf 1409159)) (node (lf 1053937981860438178) (lf 9076798002144061571222) (lf 137455464104146) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 16107536496) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 123709622509781) (lf 70376663875672)) (node (node (lf 10805715081) (lf 14227767375) (lf 10805715081) (lf 10805715081)) (lf 103916399599773) (lf 123710025212121) (lf 8658067569)) (node (lf 120407194820755) (lf 99135754527527676485877768) (lf 57731273498697) (lf 3408225)) (node (lf 15369314469) (lf 132506252353681) (lf 132507192090799) (lf 85772107743256))) (node (node (node (lf 7231862348606289805445) (lf 139650191573046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833321) (lf 14832853147) (lf 2072701)) (node (node (lf 10268876947) (lf 123159530176596) (lf 10268876947) (lf 10268876947)) (lf 140200551866527) (lf 9445746396616225063072) (lf 141304291786976)) (node (lf 8117414155484147122316) (lf 8560262142083443769480) (lf 128108608659625) (lf 3457393)) (node (lf 127005875364007) (lf 46734814781461) (lf 141303419363565) (lf 131951596797976))) (node (node (node (lf 110511187435657) (lf 1695808) (lf 110511187435657) (lf 110511187435657)) (lf 93696104730988573316399126) (lf 121510733455517) (lf 1153060608667254972)) (node (node (lf 84022336846697872777953286) (lf 139653010145376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1728707) (lf 13134568226422339960868) (lf 3309861)) (node (lf 53330676293657) (lf 5436448837) (lf 15906726059) (lf 3359103)) (node (lf 1044931881915957412) (lf 103367511432038939215151174) (lf 974899) (lf 126454307012636))) (node (node (node (lf 9961593105864873607174) (lf 15301640259) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 94905178124558541550665770) (lf 69825498701855) (lf 9445881521099734106302)) (node (lf 119307280507029) (lf 8412634141899923931268) (lf 131407277777123) (lf 3178833)) (node (lf 15235113123) (lf 1712335) (lf 139104396091621) (lf 524295)) (node (lf 130303739125925) (lf 1777753) (lf 974935) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 12214337590) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 123709622509721) (lf 8523833451)) (node (node (lf 14027071633) (lf 15033172047) (lf 14027071633) (lf 14027071633)) (lf 16980091037) (lf 123710025179345) (lf 70926889525313)) (node (lf 981886983952621714) (lf 114912455614601) (lf 7047274537) (lf 3391845)) (node (lf 125905692565637) (lf 5839167571) (lf 140203773485287) (lf 102264782405656))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 1080961229026328720) (lf 9224371956933029675162) (lf 14020102025499227422780)) (node (node (lf 14295408787) (lf 138552693194836) (lf 14295408787) (lf 14295408787)) (lf 1144019321196232862) (lf 6778806307) (lf 3326211)) (node (lf 10805829783) (lf 876623) (lf 132506789388489) (lf 3506547)) (node (lf 1384489) (lf 12544182333624451366932) (lf 132507057856721) (lf 11544002588))) (node (node (node (lf 7379454313395251101828) (lf 15301640256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 135252682399910) (lf 139103322218701) (lf 115457138711704186634616894)) (node (node (lf 118208171548823) (lf 139653278580836) (lf 118208171548823) (lf 118208171548823)) (lf 55531042021381) (lf 1062977070778040516) (lf 3309881)) (node (lf 88521223381137) (lf 15906513101) (lf 16846250155) (lf 3473791)) (node (lf 1044931881915941000) (lf 119311441748167) (lf 679987) (lf 11544100904))) (node (node (node (lf 1695889) (lf 16913031292) (lf 1695889) (lf 1695889)) (lf 1126004373065261226) (lf 123710025162911) (lf 9408965512754617893054)) (node (lf 88520954912905) (lf 56630687899719) (lf 131407143526567) (lf 3391829)) (node (lf 55528088969221) (lf 1712209) (lf 139104396091565) (lf 1105999)) (node (lf 130303739076749) (lf 53332287348809) (lf 8523800631) (lf 12215222326)))) (node (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 62126769446959) (lf 119311307448473) (lf 16980599003)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 69823350956087) (lf 123709890961569) (lf 8657838145)) (node (lf 103914386186381) (lf 114912455598217) (lf 7047258185) (lf 3359079)) (node (lf 88858040197222780681601030) (lf 14698586323) (lf 9372026984762365821102) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (lf 12684927125) (lf 68725987057749) (lf 141304224768189)) (node (node (lf 117108257235077) (lf 126458199326806) (lf 117108257235077) (lf 117108257235077)) (lf 4362575921) (lf 15772475619) (lf 3162383)) (node (lf 12819095707) (lf 1794253) (lf 1080992019110461640) (lf 3219847)) (node (lf 92919941079177) (lf 121510599237829) (lf 9445818464107210014896) (lf 10469531676))) (node (node (node (lf 112711552868493) (lf 17046683712) (lf 112711552868493) (lf 112711552868493)) (lf 532535) (lf 139103053717661) (lf 141304358887615)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 125908377215173) (lf 1062977070777794724) (lf 3506497)) (node (lf 1008894837821505680) (lf 15906611405) (lf 68727060930661) (lf 10469212167)) (node (lf 102815948431523) (lf 122609976533143) (lf 2023635) (lf 13087604776))) (node (node (node (lf 1695903) (lf 116561655005256) (lf 1695903) (lf 1695903)) (lf 1548349) (lf 8265145767599913156766) (lf 70927023841377)) (node (lf 972865490711134356) (lf 8486430125394151096454) (lf 9076870068535266394278) (lf 3539285)) (node (lf 125905424130211) (lf 101553901283135817486237712) (lf 130307497500845) (lf 14362402902)) (node (lf 8707709976289488486540) (lf 53332287332425) (lf 17114783959) (lf 13423181896))))) (node (node (node (node (node (lf 1204357) (lf 15033794656) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 53332287234073) (lf 974953)) (node (node (lf 5436219409) (lf 131954818023496) (lf 5436219409) (lf 5436219409)) (lf 12685107373) (lf 106390194929471084095537184) (lf 70927023743073)) (node (lf 87421711769747) (lf 57729796874309) (lf 1908841) (lf 3490135)) (node (lf 95119098552453) (lf 132506252353737) (lf 69826572574823) (lf 16107233392))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 132503030849709) (lf 14967087323) (lf 16846250171)) (node (node (lf 46731190509587) (lf 17046683727) (lf 46731190509587) (lf 46731190509587)) (lf 105015911309471) (lf 9445746397716005191840) (lf 141304224686305)) (node (lf 8117288054694580748428) (lf 7969930299079227113608) (lf 7047028777) (lf 3285391)) (node (lf 127005875314855) (lf 8043744303020015894674) (lf 111225898279995991999184944) (lf 123155503644696))) (node (node (node (lf 110511187370117) (lf 1597504) (lf 110511187370117) (lf 110511187370117)) (lf 12617810068) (lf 123709890978005) (lf 1153060609606910140)) (node (node (lf 14295408773) (lf 126458870415456) (lf 14295408773) (lf 14295408773)) (lf 811075) (lf 13134568226422340206660) (lf 3326223)) (node (lf 1318945) (lf 1925315) (lf 16040960235) (lf 3473789)) (node (lf 97318121808009) (lf 990909030104334484) (lf 1007735) (lf 116558702215196))) (node (node (node (lf 647185) (lf 14362001475) (lf 647185) (lf 647185)) (lf 335897) (lf 69825498701915) (lf 140204310388927)) (node (lf 1677910025) (lf 125908377182341) (lf 108203214755541699262988326) (lf 3490121)) (node (lf 15235063971) (lf 647239) (lf 139104127639781) (lf 12214255623)) (node (lf 1053944579064430763) (lf 9076770979996205891734) (lf 2023543) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 16912842876) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 119311441764553) (lf 2056315)) (node (node (lf 11879456905) (lf 14228774996) (lf 11879456905) (lf 11879456905)) (lf 139100906021037) (lf 123710025212113) (lf 8658067553)) (node (lf 120409073868947) (lf 114912455614661) (lf 7584161895) (lf 3490145)) (node (lf 125905424130181) (lf 8265082710607389065360) (lf 140203907735783) (lf 92369177608216))) (node (node (node (lf 188423) (lf 12482773050) (lf 188423) (lf 188423)) (lf 132503030833297) (lf 14967070931) (lf 70926889492573)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 140200551833775) (lf 1859683) (lf 141304157569248)) (node (lf 8117414157133615890572) (lf 8560262142083443753096) (lf 132506789404873) (lf 3482023)) (node (lf 6715398561535624495238) (lf 51133264076869) (lf 132507192107217) (lf 138548666662936))) (node (node (node (lf 110512261177481) (lf 14227767360) (lf 110512261177481) (lf 110512261177481)) (lf 105015642742935) (lf 123709890928845) (lf 2089087)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (lf 1859779) (lf 130307766132963) (lf 3227943)) (node (lf 88521357631641) (lf 6241787981) (lf 16040943843) (lf 3383707)) (node (lf 8560081976655523119240) (lf 103367511432038939215151126) (lf 1007715) (lf 131951865233436))) (node (node (node (lf 1187975) (lf 15302418532) (lf 1187975) (lf 1187975)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 9445881521099733975230)) (node (lf 88520954929289) (lf 8412670170696942895236) (lf 128108608643271) (lf 3260753)) (node (lf 1017906985415508131) (lf 1695943) (lf 132507057823949) (lf 1105984)) (node (lf 130304812884139) (lf 53332287348821) (lf 974903) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 119311441666201) (lf 8523833403)) (node (node (lf 14027202705) (lf 15034081376) (lf 14027202705) (lf 14027202705)) (lf 1135011022429847708) (lf 141302345490649) (lf 70926889394241)) (node (lf 1286173) (lf 119310502125705) (lf 7584161893) (lf 3424613)) (node (lf 15369281669) (lf 6107603027) (lf 140203773485231) (lf 10201071640))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 3959873587) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 10537345173) (lf 139652204838996) (lf 10537345173) (lf 10537345173)) (lf 4362592317) (lf 15504023779) (lf 3350935)) (node (lf 12819112095) (lf 12175328519692063703106) (lf 132506789388457) (lf 3252619)) (node (lf 2751782949) (lf 12544200349672429617172) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 112709673787525) (lf 15435874368) (lf 112709673787525) (lf 112709673787525)) (lf 135252682399894) (lf 123709890863261) (lf 115457138711704186097745982)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 117111747322053) (lf 1062977070778040484) (lf 3359035)) (node (lf 123705863938201) (lf 14832738501) (lf 9224444023324234498218) (lf 3506559)) (node (lf 1400875) (lf 122610110881991) (lf 13651140118577370775602) (lf 100066832859176))) (node (node (node (lf 1302663) (lf 17047249022) (lf 1302663) (lf 1302663)) (lf 1126004373065261210) (lf 140202833862815) (lf 2105473)) (node (lf 119307280490633) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3424597)) (node (lf 1315073083908046852) (lf 62128917192781) (lf 132507057627309) (lf 1695879)) (node (lf 6936768500368374268044) (lf 6510288983) (lf 7986798679) (lf 12483657786)))) (node (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 62126769446953) (lf 123709622395033) (lf 16980598971)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 69823350956079) (lf 123709890896033) (lf 70926084087873)) (node (lf 121508719730843) (lf 128107668906181) (lf 7047258153) (lf 3408231)) (node (lf 100616656707747) (lf 14295916691) (lf 9372022478413690945710) (lf 10201194520))) (node (node (node (lf 84122371432581) (lf 126456320278586) (lf 84122371432581) (lf 84122371432581)) (lf 1540260) (lf 53332555767837) (lf 139105067180221)) (node (node (lf 14295441557) (lf 131955757547606) (lf 14295441557) (lf 14295441557)) (lf 4362575905) (lf 15504007331) (lf 3211535)) (node (lf 14966579355) (lf 1925325) (lf 1080992019110461608) (lf 3375485)) (node (lf 128104447402149) (lf 121510330671253) (lf 8892402629997261095088) (lf 13087506460))) (node (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (lf 450601) (lf 9298167940976811344076) (lf 141304358756543)) (node (node (lf 6715326495144419672198) (lf 139654083887216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 117111478853765) (lf 1892455) (lf 3522881)) (node (lf 1008894837821472912) (lf 14832738445) (lf 68726792429645) (lf 10470088732)) (node (lf 129204227498147) (lf 135804116066455) (lf 2056419) (lf 109962437656616))) (node (node (node (lf 1695919) (lf 117661166649416) (lf 1695919) (lf 1695919)) (lf 35738222026781) (lf 9371954918371161129118) (lf 70927023841345)) (node (lf 972861642219094152) (lf 8486466157489704943750) (lf 8781695141208057757862) (lf 3359063)) (node (lf 11611185315) (lf 123709085556937) (lf 139104127393965) (lf 15033491552)) (node (lf 8707709976289488437388) (lf 6510288981) (lf 17114783927) (lf 1409103))))) (node (node (node (node (node (lf 1335429) (lf 15302230116) (lf 1335429) (lf 1335429)) (lf 12819243183) (lf 6510288921) (lf 1056857)) (node (node (lf 10805715085) (lf 138551887888456) (lf 10805715085) (lf 10805715085)) (lf 12685107357) (lf 106390194929471083827036192) (lf 70927023743041)) (node (lf 102814874558611) (lf 99135754527527676485877828) (lf 62129454243941) (lf 3318163)) (node (lf 125905692598437) (lf 123709085524113) (lf 132507192090855) (lf 16912539772))) (node (node (node (lf 13221666949) (lf 131953610063926) (lf 13221666949) (lf 13221666949)) (lf 132503030849705) (lf 14832853203) (lf 16846119099)) (node (node (lf 46731190542357) (lf 17047347326) (lf 46731190542357) (lf 46731190542357)) (lf 140200551866551) (lf 9445746397716005126304) (lf 141304291885296)) (node (lf 8117414157133615939732) (lf 8560226109437932765320) (lf 132506789404901) (lf 3375473)) (node (lf 100617059360931) (lf 1744981) (lf 111225898279995991730552880) (lf 125354526933016))) (node (node (node (lf 110512261111941) (lf 13422362688) (lf 110512261111941) (lf 110512261111941)) (lf 1499191) (lf 139103322218715) (lf 1153060609606779068)) (node (node (lf 7822122132367603810436) (lf 131956428636256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1614019) (lf 13134568226422340206628) (lf 3277079)) (node (lf 53328528777241) (lf 1925339) (lf 15906726115) (lf 3506557)) (node (lf 128104984289445) (lf 990910679573102740) (lf 974947) (lf 117658213859356))) (node (node (node (lf 647199) (lf 14362894422) (lf 647199) (lf 647199)) (lf 1405158271735889944) (lf 69825498701911) (lf 140203773386943)) (node (lf 88520954929301) (lf 8412670172896167502018) (lf 108203214782563847118569510) (lf 3195211)) (node (lf 11476983971) (lf 778319) (lf 130307900350637) (lf 12214919222)) (node (lf 1053944579064422562) (lf 9076798002144061472918) (lf 1040503) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 17047060606) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 119311441764505) (lf 8523849851)) (node (node (lf 14026940553) (lf 14362001487) (lf 14026940553) (lf 14026940553)) (lf 12684992669) (lf 141302345490653) (lf 8658067521)) (node (lf 981871590655615122) (lf 110514274869385) (lf 62129454243913) (lf 3514795)) (node (lf 11611185285) (lf 8855378520966094717072) (lf 132507192058031) (lf 11543969816))) (node (node (node (lf 319495) (lf 13087752250) (lf 319495) (lf 319495)) (lf 132503030800529) (lf 16846151899) (lf 14020102025499227553884)) (node (node (lf 10537312403) (lf 126458065109076) (lf 10537312403) (lf 10537312403)) (lf 140200551833759) (lf 6913040483) (lf 3293443)) (node (lf 4228112407) (lf 647245) (lf 132506789404841) (lf 3359091)) (node (lf 8486285992611741450374) (lf 12544200349672429731908) (lf 132507192107185) (lf 139648178307096))) (node (node (node (lf 110512261243017) (lf 14362001472) (lf 110512261243017) (lf 110512261243017)) (lf 135802505322663) (lf 139103322218709) (lf 115457138711704186634747998)) (node (node (lf 118207768879251) (lf 131956697071716) (lf 118207768879251) (lf 118207768879251)) (lf 1613893) (lf 125909316706469) (lf 3309873)) (node (lf 123705863954589) (lf 14027432133) (lf 16846282987) (lf 3408255)) (node (lf 1044928033423917192) (lf 103367511405016791359471638) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 1302673) (lf 15436636262) (lf 1302673) (lf 1302673)) (lf 105016045559979) (lf 140202833862875) (lf 9445881521099197104318)) (node (lf 119307817394327) (lf 8412670172895966150788) (lf 128108608413863) (lf 3342673)) (node (lf 1351717) (lf 1827023) (lf 132507057823917) (lf 1597575)) (node (lf 130304812916909) (lf 48934106603593) (lf 8523800679) (lf 138549740404776)))) (node (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715651750) (lf 123709622493385) (lf 17114833147)) (node (node (lf 7674638256168252833928) (lf 15301640271) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1564735) (lf 123709890961617) (lf 8657969249)) (node (lf 103914654638235) (lf 128106595147913) (lf 62129454227529) (lf 3457381)) (node (lf 8412490009117514285188) (lf 5704933395) (lf 140203773452463) (lf 10201096216))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 3959840803) (lf 68725718605909) (lf 14020102025498287898684)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 4362592305) (lf 15772459235) (lf 3514795)) (node (lf 14966595743) (lf 1695949) (lf 128108474212521) (lf 3449251)) (node (lf 2751782921) (lf 121510599237843) (lf 141303419347121) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 16107044928) (lf 95118293082253) (lf 95118293082253)) (lf 135252212498582) (lf 139103053717709) (lf 115457138711701987074490430)) (node (node (lf 100615985488019) (lf 138553901154406) (lf 100615985488019) (lf 100615985488019)) (lf 125907840344261) (lf 1044961022799544484) (lf 3350935)) (node (lf 123705863938193) (lf 15906480325) (lf 1941613) (lf 10200743943)) (node (lf 96218878664867) (lf 122609976631495) (lf 2056439) (lf 102265856147496))) (node (node (node (lf 1433735) (lf 13422420040) (lf 1433735) (lf 1433735)) (lf 1126003273486385306) (lf 140202699612375) (lf 8658083965)) (node (lf 720660063086346376) (lf 127008023060679) (lf 131407143297191) (lf 3473749)) (node (lf 95119098552483) (lf 62128917192777) (lf 139104127590605) (lf 14228185172)) (node (lf 8707709976289488486564) (lf 5973401673) (lf 7986798647) (lf 1409088)))) (node (node (node (node (lf 10000375941) (lf 117659958689846) (lf 10000375941) (lf 10000375941)) (lf 62126769446929) (lf 1008925627905638600) (lf 17114816747)) (node (node (lf 10403111059) (lf 16107823216) (lf 10403111059) (lf 10403111059)) (lf 69823350956063) (lf 141302345474209) (lf 141304359002353)) (node (lf 121508719763613) (lf 119310502109321) (lf 57731139051561) (lf 3424615)) (node (lf 127004935774371) (lf 14698602707) (lf 1974385) (lf 13892780056))) (node (node (node (lf 92918464454789) (lf 131953878499386) (lf 92918464454789) (lf 92918464454789)) (lf 1540244) (lf 68725987057693) (lf 139105067049149)) (node (node (lf 10537312389) (lf 138552827412566) (lf 10537312389) (lf 10537312389)) (lf 96718788228421268288176160) (lf 15772442787) (lf 3244303)) (node (lf 12819095703) (lf 1794255) (lf 1049465172316979368) (lf 3391869)) (node (lf 97318121824393) (lf 990910679573217476) (lf 9445818464107209818288) (lf 109961632350236))) (node (node (node (lf 112711552966797) (lf 1597519) (lf 112711552966797) (lf 112711552966797)) (lf 450585) (lf 9298167940976811278492) (lf 140204578824383)) (node (node (lf 7895918115861830975622) (lf 139654889193596) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 125907571875973) (lf 61029942616135) (lf 3227975)) (node (lf 2617548835) (lf 15906480269) (lf 132507057873125) (lf 11274616839)) (node (lf 129205167038635) (lf 9076798002144061571270) (lf 2056403) (lf 11274936360))) (node (node (node (lf 927837191354318982) (lf 123158724870216) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723839311931) (lf 9371950412022486253726) (lf 8658083953)) (node (lf 972865490711134344) (lf 1646665) (lf 9076843046387410583718) (lf 3408215)) (node (lf 125905692565667) (lf 132505178579145) (lf 9298240007368016167116) (lf 15301640199)) (node (lf 7449485359) (lf 5973385289) (lf 16577781975) (lf 1695916))))))
set_option maxRecDepth 524288 in
private def p2480408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177c2ee82e109b20f14059893492ef185c453887500c222d44ec8a4f146225da527c61714892936061823e80c3185c42d80610fe309843f84a4b8d720afa510c0cf01410d8610181e480c3185c42d806111121e2443a861d0bae096c131882b0f5e0d840278241015602e400a819d04ae094c0e480d1040e0aca4b8c1a504a5018630b878910ea01844698a210c7608f44b8818b0f5e09943f84a49831608f2523c1910485288630b8a451441290e29384d49443185c43a88a713b2018446985770bba192c1aa84d90322203a030c51b00c1276e1bb848880c3185c03088fd94861fc2472c183101d18fe06c825680c3185c1ff82ff10b6185c3c488750bae098c12d87af105623941b0824100c202e405585e90bd6005446c88c1033e28821b0c6170f1221d447289db0c3a186c2ef85d7047623f40668255014204ec088426b8bda20aa030c61710b60a4431f863d0526130c1d38875114e27643c4861d0bae182c131825b0d321a6c3d7882b11ba232c05c80ab07060bb400a8361033a0184129806f00e20aca0eac1d504d52916148880e9487098442d4a41895e131251fc0d507c9289e04f8a26947b13242e883b294770fec51d497385a225ca51dc2d1076928e62f488d8946f177429b84d4946b035412a4a338a561352518c57d101d28be0ce8252945b0b8426c4a2b83321392514c20b02ce079a513c139022524262ee84b71212190a512c2df09ad288e506818d1445288612d82631441288e0e784d509ae0d5c00e82e8924705444914a2190561ebc50fc0d504ad287625a85ff05ee14a427f4a1b8a56072a50cc6010c0622bc1f888ba9423112450846fd8e9a1bf250bc18d039d285609b809100fd284e17083be94230e6c1e24a0f896a0b6c29484d6941b063417284d6941716242b085b8941311bc3344227844e01fa503c55f096e134a502c0bb0785280e2c681a509f528062ee866a93ff0244104807e93fb035417b83e493f71614233865493f312bc26349f785fa14c417c49f58c1e18c24f9c13d086211f232bc3930799195632b85c50ca927c63a186f58e6e1bd24c7c2db131e1fa24f7c39107c527b616d84d293d7180c12a49e9897213524f3c1830f1d276e14989da93cb062c12049e38a0a182a154c2a9055601fa4f0c4710bf619b24efc4670ca5273613a8277026a27324eec2a704a9276e11f823d015e23f24ecc6190c360d2238dc1d102c2074a373c6e70e35275e0d0807e93ab076c0fb49d3844e07424e8c22b030e074a4e7c41d02aa03fa4e6c20d00fd272e0bd81ce939312d426949c7852205f412149c58af213524e1c17d135d27062b584d4937f08ac2b985c2937b060c11581d2937717f4157825493730d5c1aa8642936f06940e749b58f5a26ce3c789b1830626be148823c935b185c32149ab87e2182a4d4c699134f145430542798c4609e24d2c2f70bfe0f924d1c515134317ac305499f873a0f0a48ac91509c92676308863293371cb43a249998306074a4cbc98f10a5265616d84d69327067412b4991833a07224c7c4af0a1213224c6c6750c15262e00a8989858e0b24194498783ea07dc1af8062930b17a430549838e2e1cb437b4981833a09424bfc20712fb04d403f497b86d60db419547418e521c4e3a087128d9305e411e46b18d621b224bcc32b06520d3c17749778c8a192c30c890c92bb178425c895d078525d61f8897387260eca4b8c23d047e02ac49a496f85ee13fa4b6c0b312b5250e055823e8de7250c379496b8fee08ac42b49698af219124b3c41b015a03f24b2c43d07fa0ed24b1c183100d218e431801492c30e14195495f831622024aec0ad0029256e1ce80a092b321743b888fc8e2b1cdc38a482f905e1da400a49578fba220429a888492ab02f420d80fc92a714dc0c581ce92a3193c4a7c74b0e111cee25f85e28e4f02f411f46e78e9a1c9a35ec06b066a1af439d86e6929b094c12b813f01bd252e22883c09293185c3224947889e0f0236dc6db0e1b1c3c3864945890a1cfe39f89438e821c2a4a0c39907c924fe48c8728927b1d2c393493b816608fa38fc7370e3d24e63df826d887a05242424103820609b23a5c74d0e9524de25a852b09f524d60c08195002924ce0d2825309fe140425d82150b3524c61e6892f8ea21c0639b8700925b0fe443e492b87320f7a397c5d50c661cbc3a6873c925302b41ce83c0924b1dc442e80bd017202ac00a84b909ae249426a4927888618ca492c35705d1248e0ac807e9243144c44146c58e5e175235ac06b0d6a1b1248fc057012d24760b381b08df315bc0c884d48d6f1adc37c491b83fa07ec0b181e68db31b6448cc7410e7d245e1c584a6922b1c44489c74d0e351b463a686d0922300140078196921f059426046dd8e5a1c5a35cc6b90db9243622484570691242e3a086f29213111c2298348920f01bc03882b0920b060c0c8853e9207060c11e490182ae053c03f48ff8a12147444181a50fb923f60bc8189002923ee29781a503a123e60b181e3068b0d1400a48f791ee0fd4201887c91ef22dc1fb887e91eb0fd420387a291e722a41fa88aa91e30b6c1df48ef903e0fd441048ed91c6098c12d8261102a1e4447287d491d723a4466850d119d23a628a850911a9239e4118515104d239611e823f015602e40bc801491c71d9c470c25b0ed9) (q (ReplayFast.packedGroup 6 0x2c3625784e4961705942f14a2180122882584c5730c95296652c83e895fb002457e4b0780221cc257fc0130022002439c47818c8e186c325857d0ad2212c57f80130f012c160be823c960702bc11f437586ea1af2580c3e107c600e41cf83a100260b2a57fc6470c96186430d857d00112bf600880130e492bee17b84f90bc20f7a577c74b0ca1288e00980110ec528860098011105d27de00980110e6527be23189ee8f0f004c3c349338e12118c242492d876a122416783730659247626b84d506ae0ba243ac5f90b2613e2439c59309761552438c25104aa175c300827303b606ba437c895080e1e7a431c863112921b643c8403112921a63bb84070ec5219e47a88b707f21e92431c3f511212186430892d0f3521861fb84090f45217e42e87a5081221fa42ec40708061e6a422c3e107c617fc17d4815896e178a13cc2a704f11fe60258389012d1f6e0568a208f7b0d6c1ab83c48f3300fc04b45018bbe0f0a27ec4fd0bb21402086c10d06851e1e008875c8f0b0b1c1e2478180221ce23bec60112651dee34589a6802b1e1400a47778efa1fe23b8c7870fb51d8e3ac87988ec31d9c3de47398eda1ce23aec77710c51cde3bd87368e6b1e0c39a47338eba1cca398c7810e611cb63c4872c8e571d8439547258ec61c92387c7710e1d1dce1b689f686931dd41a446d78ee61b5a164c03905911dbe10a8a228e0f00dc48e42fd86da0bf217cc36d05f10bee1b682fa85eb1dd438342c386ca0b0c17a43498ede0d22009c013069100260048348802300441a4401590e200523fcc86900291f6e43980148f331e6400a47bd902a005239cc84500291cde43380148e6b21bc00a47338f7a0052398c86d00291cb643a80148e571f6c00a47258ff20052387c85d00291c1e43080148daf217c00a434386860052164c2c900290b2e165801486730ce400a42c7858e0052166c2cd00291ace36b86b280d71c1c03540018e0e0002376c7250dd91b3639a86cc8dbf1cd436f46bb8e721aea35fc7370d7d1c1638787048dcb1c3c37247218e5a1caa361c72d0e41175639985d48d7f1cc42ea406b8d8601aa35dc6bb00d51abe35f806a80031abc00046b38d660002511c65b0a8a16ac2cd430187e60c024c4c00914452576166895c92f326244bc4a7787ea29da484c2cd121127ee34289fa94f714e453d4a0b8d3e282a4fcc50913f127de16489f693a314d44e84953809e254a47fc51b11fd066e017819a819700b4065437b86c60dea17ac03105e92ab61538aee93ff0dc44ff4a1586de2852174c2c705d1014e019805280a300cc028438f86d60e3a1c6c36b0719037e01a80de81c300d407040dd806a037248ec20b123906be01b81ae8b330dc42cc41ad806e06b20d8c037036123ce55688f288fb0dbc23e43a585960e92173c2c705cd0bae16382ea85db0b1c176459b86e2166a487c2cd121d130616684c088ff0dbc23f447b86de11ea17ec2c905f90be616482f88b3b0dc42ce42fb85920bea531c03314c527ce1b789f28e9b0dbc1b5874c95f3161457bc4af09c520c641e851110612bd62e285c915a52bce0248ad095e317fc17b84f894ab0bdc52a46c18d8201aa577c5fd0c4619ca576c03f03912bae53888788e9b128c44a46d58e9a1b524bfc09112fd2ba625c816c95cf1054572ca670a22211a362c74d0d890896116822500fd2b8e0ed8272923f012c48f4ae1859e0eba0eec1dd02d92b7e20e838509452b761f88ac495b70fc420087a295b3180c06d825483f70d6c1ae81fa95af0ffc5384ad58d1619dc46e4ad3946218ca568c9e303a52b3e06a83e0959b01fc565c035006e09423b4c8350ed12b262c4866a958f0d441ad85be958b17a4286860a958702340154ac18a12214a55fc2f710a92af62b784da8603120c18083ca95770ffc1fe887e957315bc0c384da956f164c33543e786de0dac25443e187c2176c1f34ab58c1e18ca559c5ff05ee0f9a558c337067e1182360c7250d8128062c68a0114d509ae2f3826a955f0ff420087a4955b0ff41f888b6955717ac2f6881e923f0e2448f4aa98c1e194a553c18503a50bbe16382ee954b14b42c685c09547045423043ab8ba20eac2644aa1819e0f8a54fc0d507c52a76288860a93af095412980d113ad2a6e06680f69533109c21283de9473179c51c4a978bbe19a2490c9210a4a14443f5492192421f7254ac5fd0cde19b41b8854f04a606942cc4a93855a0abc03f4a91870e12a2547c0d501fd19c602480968cdf19c42eb866e951b1454545c4c71513171c3054a818f522a043cd4a878c66173c1d74a8587260f3a541c53309a5285e0238a169503069450e4a7f896a29aa3b4c76900fd29f630185e294f708bc02681d094f3183c33d865294ef17ac53ac68d0c1529ce0d2804f03a129c6290860a94df03241e74a6d809e0cb2535c5f90b1a13e2534c5f9097a178a533c3eb0c1529961f283e7073e11f2531c08b003203cc0284a6189ca244c39e4a5f8c221ba621f8632866b1ba419a4a5d850a090a52dc399081a0f024bec25704aa08444be4a598bc2140a52bc5d704a52956027832894a710ec1d84a518b9e0ec2527c19904ad29061688a40946327c41d849d9833a25324cdc4c50e2f266c38b49358ab618c2486c3f70c1518e64bb86390c2e229c30c887500c222d448689d90f12) (ReplayFast.packedGroup 6 0x4aa61fc257027e094a61ec14107d130ee307867b0c9d2e3631182a70cd5051e20283770d22051a31ac6350e861bd438a8b8c8dcf1b9c2d14c39873a090461bc17903120b2a39fc43f02921cfa61ac673049a0fa2543c90b12322a1a619c3c307820d541754c31806a00dc12b4147828e10fc39fc4890e7e18da617c1cb180608ca616c1a1055a094a615c0a3183305bc12043978ab60e5c60c4c298a9a178a613c229007e2a9a612c1a504ad04e604f8138831b011c0c681d29757052421e8baa984705e40c4872c98431b2439b455d8ab6157260fc287047d30762218ad293f7187414482749383062c4e0471f8572251238bc35705dd0a861c985f508ce0a842c281991261138e2ad871718310a862c285f109c60a8438f80c90ea2095414b89fa98370f041df80b3058d30662ad84af0a0e131a124c24916212eae5d58484982f17bc57c4c1581ae1d8a609c467087a2f525d3c5ef174d30461478244981f0dc41b78668974f161439e891309c50a86233858509c61c8c38f87050ea22e9c1e6424b846a0a8412544e3895e141c2714c0d866e0dac1b6801d0645302e02781d2981301340e941398272037a05bc0b708360f1a4a3c40b128d301e25d85870a052bbe0d4825689df13bc17d42b78c1e17bc2c289f50aba1cf415b8aee803b00741774c058fc61f9c1f687e49807072c04681ce980310fc4a24bff8c1e1ba24fbc4b5031a05ec16484fe8f871f0c4fb4bfd8de6120a5d4c2f30be20fcc2338ba90b9a174458a4bfb8d2e19fc46541ad835a18040d74bf9841a08440b64b718c4217ec5b84a9786da0dbc1b885fb152e0fa25fbc18104792946528862e97eb0ecc2e884c497e7059c0e44bf181aa180c207894097df100c3054bed87fe182a5f5c51b0c152fa606880fe97cf040409980fc97cb149c4e44be385a225d25c0c52717012f862c384bb15e12f7e0dd832694ff149c53f4bdd8b1a17e433481410cd52f6e1b985c097b3298c1204bd7845616ea38bc71713e92f56329894f0909252e061894a96732ce43284b238ab62c8a5e9cb110b0a2ce2599c4c516660c1a5e8c19902de072a5e7c4b5097206c25e6c90b075d2f2e48c86fe979313945e3c6c30ded2f162e6862e928b25143194bc3803200940e74bc1803a00a40e74bbf842a0aca5d5cbab0e152ef648c89f4813302640654bbb8c5e1cfc2414af98a0e2be25dcc46312552ede05e8240976b0b3c262461386ee121a2d0c35505dd0dd62d083750c261942532c3e114ca050456c493184a6095c14b80c912621952379c6f3075d2ece1c983ca97630e641df47418e8213125d7c0b5047d281625d85e286f30b74502437586f20dd25d6c91309c108262e185b9041216725d5c90b07611b9e37384e097531384391871f0e0a1d441e58ba78b9e0e525d2c43d17470e4c1d883cb12161bfa5d0c4c51307260c1d74b9f8c2e178a5cec18906892e6e25a84fe96a32d444204b998a6a27025cbc41b07852e56408861110511afe35f87428ab309fc2ac4b938316135a0f1c20b03c52e46083827483c7059c0f14227845e089a591cb2309892d4e0c182850479037609980dc95930e141964a3b877e0f0401382ea927f0b6c2e984d68e8b189435182a70bfa2b222e9c5e107851696327893d0b4515764fa893f0b49156613d82830fea1edc11e817d16a608fa1cbc6dd0e8a18c21cac5f108ce193a0b9c631127e168a0b8c3fb087618cc3a187150dea1cf4168851f14762e3c1ca83af0aba15642e985c9072e0eac19a817102e61aca5c2c0a708862e145be4b8f85a2147c5c6c4c50ba20eba21bc4b90df10e561ca8437170618ca4a8c95109052e2e06c83a113492e261d185e2970f24643194b858e861bd41da4b838e861bd41d74b81896a1be25bfc0bf015e1d725bec6110502249a258c4b109891eee2c4861f0cd11d6e3ad87bb0d792dee2968b798c0212f40d484fa96ef1f34147880a96eb102443d4b7386c60d9c241486b896a14a426a477f912e21ac3bf86bc96e30e7c2f14b6f85221f4a5b6c5e70c152dae0c887d296d309943d64b67897213625b2c53305d12d8e4518013001200443b84b6184ca1e823c3c88d0f0d288e30d86190f3e00245114b5f8ad6190a5aec6190c362bfa583cb5b160d2d662b9857d16b12d6e2b5857716b3227c009800900220052583c8cf113215c40098009160d2d5e2f5865696ab1f342b587c88f031e043fb4b53815e02fc4174b5185221fd2511c79f0c32186c5114b4f84c21e525a6c0af017e1d8a5a5c2930f71169e1b183690b4d0d361a6834b07692d2616582cd0bc52d1e1b18367090d2d1614887f69127224c352889c8d8b0da41b3864e82e305c425983ab0d892cfe3f08b3e9687063c1224b418532194a59fc009002600443954b1b85322c6a59ec5850bde193a541c2d715052cee16b852909a52ce649e85a48f0f00243c34b378526191a57fc84b15fd27de00489f696432c841f24b35853a0a7c3574b338e261b8a598c6f70dba1322597c6150532277a596c5450b312cae1298257027e2ca604d80de964f206c009800900221d82592c18f135d2c8e3a085a49643036c23e83de963f08440d74b1d8c2a277a58dc61516212c660c889ae962f277c40f4b158c9e24bc1e54b1385a213224efc5f113bd2c462f785850ca12c3e35786df0585))) (q (ReplayFast.packedGroup 6 0x1f6134860d00e61a4c2ad86310e861c5428a82630f3e01ec1cb837100f90e5e30680730d26180403ec241072e226a03dcc850fc218ac03e807b017202d405580bd15620bd40ce874d04ae09442fe82b28e9b03ac07380d50e9a29dc4484371990a1f841b68371034a020c2818505095a30642634c9d85e60f2a64dc0bf00ba04aa64cc28f175d320e6418890992f0fc44d14a5986da0dbc1b88a58992b0fd43054c8386da0dbc5674c0f873202f41e14bf387220f325acc39d059528d61c98467175527c605c8244872f05bc1cb491585a2156c1d789f10c5d229e37e80c907a1227e15e82b517a921b60c58b9883cf1e7c0e0c263109501ce44f807303ce0dac1b885bd109607043ff41c7819a095a0e0c22b1905059e3018a3480e7079c44f807d00f60d041b58371109601cc45181670d4a16fc130825b04c61f8440d879f0456071c0e0886d048208f405580b905120bd415981e5145e218e2ec816c82cf227c03988a310c6212c282816690db17f46074167912a1a6c12d81670c1517ce144823e82cf206c2f9886e80e721b4425889f112a229c347850503ce01cc19b82610fc214e443c8b590ffe060c120891517da223405e80c50166014403182f50392059c0fc4915830601cc05a80af017e0a3c02882f517e607da453c5e7122a1a8c453486d909621b46414c8d84b6206a645c3c507821344014831d05d521b644f84810d1e14bc29c889b0bd221b25acc22b0ffd2a5e0c18244930f0db41b783eb07f2100464b45f386da0dbc1f585f283cf32140f3491586da0dbc1b885e50bce17a42f685eb114e226c40d88910cde323454b85dd049a140a431c5e50bce303c45345f3959e218a1f3c4af05e6245452041e7913e1ffc19f8b590ba61f840f385f3191215bc44c855707ce16c411581830395183619f834106de0cdc1b886110c1e288455688a687cf322c44d85090bd208ac1b6836b06de0dc42e08c950c1a14e443c89870c621d0c38a89f90c1621b40b783eb07ee10240e483e711221e7c07683e0930f01cc13d8183048a072400c8051016a261a2f9c89f0ffe0cfc5ac85d30fc217cc64c460d8c1a183c64688a6993308ac1b8836b0b8214e443c850519220db41b78c89192a182c1f583f707fe325e448888d0c0624aa64ac68f109517ce3f0889f0ffe15bc33a85b11912060c6488899034a067444d89bd0a12182c2f98241003202cc17a4c918bd217b4648497b809e25ea649c2630f3d324644d81a51035323e16d8322981f185c34f8c0e991b17f46074c8b8a5e020a0f3c1e70ffd21b643c886d1539079e0f381ed03d6076c42582630f3e091405580b905e9322640d825b1095321e3f08c8584c2212a2f9c88d07d60ffc2f9887894b317fc52c41e780fa0d040f381e502c607b411e4c8384c21f82628c8cd18a2230a640cc3f188e01fa63fc28b160931f612e881298f709843f64c798c0206a41294c778fc614744564c758c4a188c2cd4c7384b6208a638c85918df096c4144c6d84b6209a635c26110a931a60b784c698cf1a645624ad595aa182a632c7d90fab096c3ea4c6384c22162516c17f0af628b24efc60f13bd31862b3857b00252c5e58b8820985b156c2654c1f8c8a0d6c3234c0d8b8a18c25d4c39107612d962e083530b752a86284860a93fb0ff430549ed85a20ffc5fa473f8e7e09124a3c51d0c151cfe0c187f28dd7136426a835516c91b7e2af84d48d770e8455046af88860e4c1f78ad28d0b30fc129816d041a0aca314cb49068a0d0c31445f1816a307a2e9c5750ac62d8a1cac9ed05b6106c2e9437586c60dd2150c3ed05410c0634a873e8587180c4fe42018732251a041c36d06e213f2016c43b0cf6183c319873d0e960e541f686fd072617c423383cb0e861bd41d787470e1a0c044ef82010cae04bc1b4802d090a120c04186af0dbe0b0c1a586bb0dd616141bd43758d0a0dd2150c685054124c62f88930856f19e415b403b8bea00ea58ac5f11629157633c855c964317845d4473f85061cfa3adc7c10eb5285e3018b2092fb30c44be4989942e26224fec41513f9138e33c84e293ef14ac4fb49d9801a276252fc28114bd28062fc8a0095db08a45764a418a1629022f9cc0d12f5063629b818c849717cc1254b3b8bfa30b251fc603147d290e25a8a42965f12d459d4a838ada2a0a58dc689165d1a1e3438b1a96af0fc45ab47db87421f6a31fc6030c7d310e3018c4297c314b45f04be58ad62f925bfc0c316fd2d3605a8b4c96b315a45ac4b5b8aca2d6a439c61f10e521d625d887495fb1ffc57e4a21906a2882277c03709dd1dce01c877285fb00e417e42fb80720bea62fc5d70bb2083410a855498bb10745644bc782ce06ba1d9c09b01fd0c26257839305e60fbc16884e5178e0eca01dc3ef05e60e4c257850b05a2132438887190dfa1b9435b83cf06120ecc064803b014603f262dc5d91239316605c8c578312090262ac1df04ed314e16d83c281c301bc02480e101fd3146440850f1171313e2ec84d4989b06943008b9a98970b441d94aed830a2bb25dac5571769285e29b8a16973714ac5cd494d9862253217cc03905f131266018051039d311e0d082a304a52ea61df83c1004e026c166450f8a1e16143428ba8988b12f40cf84fa961b142c58649d9801e2762621c3a101b20fa2620c28b020e) (q (ReplayFast.packedGroup 6 0x2e45a448ff91fe216c4ef8baf149a0a3c3fb4baf90a2213c3a68859109a00b413d8bae93bf23fc428885b0d021f641f58415108e149430548ff8fce1fc43a68cb911fe106c5d7827b04c232cc3f748ff93be06a40d5874d1716180407780b518620fac12085f1177e0334314819511fd2efe05a8bbe9973277c0d5860101de02d406a8415177f095465c80f691ff182c13088ff0fd1277e4ef87e784c21f9a4efc7f10c02094c14b825701aa032461f874d17160fac30582610a0a1fbc3f2846713be1d5438283d105e213f42f88bbe9737211c17c851b1736214a587c365161d1ede3e38b1b0f6d290e1aa8a42997f11f41f44aef8c022bba521cbe50ad60ba40148a42997b01bc09a80f70036014a65cc0b50be20904159801b19711bce2338393005a1f3c44388d1029210f416886f309092c764d7818f02fa08fc055875c925f119c58e892f0cad32ee2338b1b0eaa1c1432b8800997301bc0294cb7834a180412b8c3f01e223ea65ac60f0d5d32ce3f2802d0fc503be0778cb182a61e7a4f9c3a101b202844f98c42995f09040c48c3285b30e8406c82d9014132b60d284bd02f21a12655c6191409321625e8c84966b006c014832693c302cc0628b48923f11c406a841307c6177c1f080390d422cd44f08215123e1ffa654c8fb10ad010620a8040994f115c64fc0090026327a5c5c68f0d36232246dc61f0c42004a2cbc597055a19ca43ac68f0d32236a020c0d505ee0b0c5c58529143a2acc43a839f006e06ac0d48479059601fc0208008994b069412849bb81a226ea55bc61f156d2e463118b9088bb0d5422e419385ca064c26c4089811204925ebc52f17ad328e31084770cd1328606780fc938b061c4e24c9f80221d8a649c0fb0202034c024807e9923054c03f4c8f801200440098730991b112c4ed428d851a1912644c5df04aa19841f148fb844e23ea548c5970ee5247e3ba8a90845b08b40a9891e812b16e404a85ba990f18844ed4c85835213fa641cc310ffe1f824e5c19d13953206038815a87e70fcc1f683fb10f90fce45483f310f5318661887ff04a609540d580d100fd2dd60258b7497bf012c03f4b7582a60402589c5c905a20fec1d7451f8b8e147c5894b6397062ad259ac6170d4219a2590c40116e91dce281877309f52c06297858d09f9164e2c984bb0a052bae2f485eb1175205630f881495c3115c50b41c18382233c28d888484b30a9c12c41c18a4214544404083874e020c0e04acd8c3e16243394ab1834201fa549c62112df276c26b407b80f625ba532c3a10bc5296600880149443002400880130e6d285e008800900261dda4edc2e505c2275e1a489cd8022004c16349878022004c004873492ff12e42f1497d85c215ec26d497b870a248e2c6852d0b7124262968a6a9203188c2f148a38a4a148c442489b8d3e2d7a44cc59100fd225634e89da912312d40c384d6911b163427d487988ae2bfa2fbc5f70bea207a2a9c55302d91ba62e286950dd10bd61cc82f480e701cc640486f80e63182425c07314c9089e0398226801301cc004401180e6004241ac0731601004e0398012903701cc4bf47ff80e62a4a154c07305511f8603989d68f8701cc566422580e608923cfc07312f91df603989088eeb01cc49146ab80e6273228cc0730ef901fe039807e870301cc4804371896a135216cc9f307c5010602082d907020cb21b5c52b06d50dbe1df802707810db636e84c486d712d44fb898918910d06047809503a10bd620688f08403146426341e785b60f1a0e0c8b30f9e11642258b628107116c22484570f8501ee25e85e105ee10344d2892b142e00d42128b2080e701cc1b881e680e701cc03d888d0106225434b83fd0c162b14290889b10f20bd46444083990e01cc04185050a1a148444d887905ea206c12f879f083a25ea041c07b111a01cc041879f08020702041c07b111a01cc041887907fe07063ff860a810701ec4468073083a212c34c825b0c16206c1f88c8280f701ec4518c870eea020c227884b038221e420b825b1036098c3cf804f017a03f41e08241019a30da0e0c07b1146020c41a844f00e60dac1b7852103820fac20483f709461e7c44886ab01ce08020e0c083131a20d2041c073112a1a5c0e0886f01061f8443c4083838221bc03988950d2e020a0e0c36d038222445f88c888383070403988950d2e0fd44d1889906822baa0e0c073112a1a5c1f581c10f3e106c57540838106182a41ac07b114601cc1b5836f089e12841f5841710f21f843ffc69910951f8653880728e9b0a4c5d7408380e6143428a889b01062262366c6cd16691aae039859f06da0dbc1f0839908160fa42fd86aa85eb321c29882f48d970b3c193460d87262b821cbc18913e10dc66438c910bd217ac2f6889b1122206c06a8a588683321c1b6836b0a6e323a19fc68b0c150cde2f381758d1614544fe4083990e14ac041836d06d60b6c5ef8a0e80fb1a2c562407b80f6212a000c0010d9605d203dcc8700f601f441a407b84fe01ec64642f5990a1f840d2808280f70d0419f833700f6288464287e100fb2d4c3ff407b990a1f84039869304d201f444c818b04820bd42f286011136143403d860b130e1e7a17ac62b04d201f444c8c93190a1f840c58241047a02e405a80ab052a0bd40ce84b902da095c0f480e90391) (ReplayFast.packedGroup 6 0x135c1c882610f621fa421e84af0a122f241d84b419682239405180cb16aa29e405a82610fca1fbc66987b096ab137430180d5109630c412b8255163e0bec0d38297054a01fc5ce80ff028a054c53c89ef8d120ff413087ef0f62183c21d828317aa27bc5694b4191ca333426e8b4111e6239405186890e9a09843f28a350f612d0630180d5163e095c0b08a37851208f2472c0cb11ca28da572ca7904c21f5c3f287ef04fe00b251bca3714f309843f14a37860609843f287ef005a277e13d823e91cb17cc065874d060608fc479829110021a243dbc2610fae1ec43f286150532052460943038c06035409bc0fd01f6022c3cf40f981aa180c4a0839905f60f8c1e083c3084a0c3c23e813701f1032e065830317be216c3db88cb07d61a6c4ef804f11ca02ac05c8c23025f04bc39649f398460902472cbdf019623924efc41f129f02f4472c8e5048120c60bb81c9044608a403f47b791b2232c1f5841511121a6c54e46d38cfa32d2358c13519020aca287c50f00290fa662888ce8197032c428868306062f7c1f583e9009e1ac405580b90d9e1ddc097c19d025d1ac606586b117bd1b3e0bc81890eed0fa634188c510fe14441f4841f017a1ac6120818310090fa62078bed1155099e05c877681972f7c1f480cb019a03ac120824f82f2062439c40cb87d21a04181885517be0fac367884f15ca013c06580ab01721ce40ce8179025f278c0e740cb883621341c9804f08ce1a040d983eb048e038c07b8145049e1ee421e84850e121c2c26f86fd12162d5c1d8812f014a099c06586b10da5093e02783eb0be2278c12743e997be0c0c1f480c901aa033407583eb1062106c42088390f6e227c12047b788ce1a241c98b570dfa1c04384875104da182c3e587b70a1229e466c8ce090831d3441c8841113e0914143828f197620da44fc17903121d72420c46716ae1c043a88b1b14f217c44204839848205e40c4873687d31a245ef830307d60fa44f9841b009e20e445788bb08ce182c282889f107a093c58d894f0f95227e23388af0d120fac2f88cd90f96334c46b483997be013c1f4868907d620e42338cd10c16142445c818b1396090441dc0ab01721cda41cc04f08361a241f5860b158a14142848cdb049e20e444f804f146e20ec45888ad12a6062c4e5856b13bd20ee344883b129f253c1364a37809e2d543e489530316272c4efc0370482313c51b89de90770e4c34487b716362eac66f883a90731a245df883916821c22127c0b519aa03dc0a68cb11562093c61e4cdb8d120fac2f88cdb19b2227e44f88b30f8a183c243489f8d120e4c670860f0876227c0164ce18f9e23445d58cdf83163376051824094f329e415a802c99b722f44de880299b30a2411f86c9014602ac05c87330eba335e1c98baa977f22a413687c693e70c0c5ef83e9083e02f4418c241031620c43448a6692bf1a2430548319062220c28d88cc90631444284895e87d32f7c1818603081e10544c98c3104aa0bec4f9883108c60fa46218c3705962b9e05c824090630a5c34483eb106224e64578a9d10f520c634483eb10621f2c0a4843d17aa183c30a88d7177e20f2418c68907d620c43aa870d0c16144449c48318d120fac329861515ce2efc418860a95cf1a2453c8a9d110d27ce05a89f28d9f1a041818ae710a9088636782208f0b0b2c3c24cd58092054c07b4b418e962d02669c283005932460a68c9099a31a244f14ab195962ac41284c3d8566081c0e844df8e121bf43a583cb0caa137c3054b418c2a2d024f9c0d50c0630c412a825701de27cc0ce821101ee010c02482cb187a01fa5efcbdf11f9333e2898cb38d02182a5efc30317be21543ec851310a21a045334983895e0b444c184c897bf1f9c18182610d120fac5ef87e30836333a600c14918012f7e1308689074e2f7c3f78cd1196609fc14187d70be21ec2668c30307d61054667c9210c152f7e130868907d61d343d88149087a2f7c3f28467072612145d5870901461d2c11f8b1b05121f5a5efc2610606180c5b78bde999b02ac05c80bd0eba270c4004bdf81aa095c12a8211035e058411e4bbf851208fc11e80eb04ae05845df4bc7844a07f258fc257163e0952146c61d0519082e1058bc6973b00cc5ef43038c0230c418181a504ae094c61f80d5019a03ac07888fb19961dcc10a859b199a05e45ce4ccd8c02069412b80eb0481332e25e8c570599332616682150ee50c0e1f5830310b61f644288681198f251c42984b50c16141429188570df21fda662c181032a1ce2661c02907892f6e05580b90e710c0e18187e691ff0a4440243038fe21a6c5ed88ff07d60c0c13087ef0fca1ec4660c60f08ce121e0a4828318010c0e34d83eb19820324075823f051209843f287b10fae119c58d8149053224bc3aa87e30e0a1c3420d83d1090e1f74181860a99831a6c30083eb04ae095457781ab052e2efc13087e50f621f5c23381490c2a2f5421e87e30836330a5edc7f10c02035412b81ab15de105420788ff07d61f9c34180d504aa0a5c6608cc50d5209843f787e30fba1ec4307843d02920a0c30586330a0a148439e87490e8e1fb43a586b90e1a194415f84890b0608645ed4cc584aa2efc65c82b2998709545df82b31972330605580b904c21caa65cccbd04812efe6188baf8512187411f89df8156)))) (q (q (ReplayFast.packedGroup 6 0xac215845c8de7201c16887fa8a1f203413f87f489bf06540c0872a87d30a4452340cb85360a644084073986600a41e14033819600cc15083e8806700cc03988b4825f0a5c52540f9862e0bea039c03310b6232c3c4869b07d203e40218049009e222403983fd153903e601983e90196300461188cb07fa216c34d80f9017204ba07cc03307d2032c6008c23119603e41fe885b0d3604045f3815b01222b4207cc3fd10b61a6c3c484df008601240278889153a01ce46c8601034a01cc12b8cad01f1137e05a8c0113e50fa601988fc861f180c06a830307c6028c5d440f9819a1cb2019c0cb01f200cc150c3f318022392019c03310a21a0407c876d019621341fe82a10c02267c0d2884f187e119c1c9860b12622e6c429804f134632a2150c03310a221341fe80f910aa0a8402788470d022a72150c03310a21a0407c80cb18020a843018c59109e1ce40ce8179039e141464a42a1819603e4600803310aa214442683fd0d021db428782fd109e2a744238bdf1096304c1508856806703e406583e90066010c02483f3061e18044cf81a50fc2095c61f8073019a01fc6568cc887e7013c0218033017a09040bc818b16b230ca187c0f907d20124065830f0bb60fcc05580cd014203ec11f8131022e056a1f9c603009e010c26f88390d122d5c1f9883d10fe22bc39a81790d92090413d8809016a26c4379483d87e62a8445d44df8c061764027818b0e36090405180b509be2314463868311e62b1226fc68907e6137c233895f115e335c3e544df87e630f2187c0f907d20124065830f015603343cf80fa861f032c07c83e9009e0bec1878b5509be20e646288c30d0621e226fc04f0092010c019883907e61a2449c83f30d121f8414b84df0e6a06744c98073019224bc41e44df8726119c1f9868909be2a741f6870f18a21efc420899296af2d5c466483980861cdc4c980e910712d5602780430066062c120823d01d2301412b82cd038624721f4c0f90196300447283e90c0206946188c3f11f62d542988519136e05e40c482c896ab18040d28c3f11f630044fb899f11ca2d5445b88c3118e1a0c47989a296ab18040d28c3f11f6267c17c85190a0a30045df88e5817a03f41208c59006a05e461b82c707850fa606580f918020fa45aa85d90c06316447287770d9e067436481c902da07a440248e585fa31645fd85370a0a1a2464a88e497f73004194897912a6272c16f8037058d2d561f480cb01f23004618850f05fa212c5ef8b55118e23145fd850d11e6182a5aac8e507ea1a245aa4c13958a233a5efc84b0a722f7c4bc818903a5239634488bb10f222e2287c0d506060c3c4c988e487d303e41f486030a1e180c34483f31826257c4418a7111a9257e3448a9d110a14344af4c51814602d45d587be987b22ec56288bc9827180c1f986890bb21c6c60988cd17d6220a609c3f30d122d5c43fc50912bd1c6e0c58535048202e448e43e985f6032c18783e90a1f231443f868311e62a72133c99304cd0fa606580f905f60c3c6188c010d120fcc38d850f07d2304c2338aa1115e220c46a839305a20ddc5fe843d08761f2c3a688d6982722ec2848bbe8a1f062c120823d0172143c602c19d145e12e43428bc984de05b238dc3f30d1230045e48bdf03a61c6c0c4818b0e6a2a843984c018156033407e4bdf844e08bc068879f17d12f262828bbe908303244204bbf87e6257a5abc3f3153a2202287c7370e1e143c39a4b5591d6182a4b3c96701760b224fbc1a50c0214ac4fb89b69263069430089370b0624c25a0c04f05b614dc1944ae5806603f251ac8cd0a6e0ca44e582df0e6927be29c83cc90f323cc550484b809e14dc4e5832b06520b7c4c580cd01fe024c3cf43ed87da09b21e6c38906550c3e06a884a81f30e5407c80cb079a1f6442a8681133e213c4f7884d017a090443c885907ea29dc4a3852510a60c3c423487993de213405e824107ea1a043008879073a251c662885290f332ac1e0844910f127be34083fd198d267e30080d50606212c577898f8156239605c82c8879b1a2407c80cb079a028c13087eb015602d405c80bd11ca1ec43f187e5180a28d2472c60101aa212c57782c8879b1a2407c80cb04c21fac18187e508ce0fd41e687ef0c1e08fc13d8c010f620a3c3e943cd86061f94233860118621a242f9874d0fae09043d8861505322c6c0a4875517aa1c1421a843d0fc60f1c1e0802907220e7416383cd01922bba358c285101903e607c83958fce214207cc39501f21a043ec8513017a27f4426439581f21f640658303109e0fd4667430f832a060416d899f0e7103e618780bd0d620c3c34484dd0196239407c823f04f609843eb87e50fde2c6c1fa874f153a24643ee89f50c16155c2828509072a1fa2472c6b1061e1a2426e80cb01f21d34120816f04c21f5c3f287b10c2a0a6458d846707ea05245ea874f153a10d438987dd078e0b3c4c746b1861e02f435847b785b614cc19146b181960c0c34485f304c21f943f7846707ea183c11f85f104f630043d8430f91ca2d041878ae514f2032c06a8603014602d412a829713de052413087b0861f2d04472830f11e629e4344874d0f6d0c3e53c84dd01960354301884b05f60bc405183fd0e9a02ac05c825704aa0b240cc8169034e058435882b301fe050418b830f07c6) (q (ReplayFast.packedGroup 6 0x1e6c29c8aa10f4e062c11e824101462b4c221878b050e0a3c5a6819d097211ac0e5816d0abe0d823e1cadb15390ae630780cb0a1a2c443a789190c162b6c3018c310c1e18ac326820f056e18cc2ad84430f1e1e9c3c5829f05710c2628583088abb1614283855c87671d9c0d1819f0eea0ecc3b046418946190425447b38fae0a1c3d847a58316137a3cbc39307e20ec23abc60112e1032e14c80cb0de61ad42328b508de71e3c3d689b10d1309843c640cb85360a6434486ef0de6032c14287f28de70a6414b86f30fea09843eb8183048202ac56580b9105e06744c080d101d220c2379c60f056a0a5c0358285050e1ecc22186330e861bd413087d302ce200c1c983f115a60ebc30580a3059e141412086b10316033440386f3194a23a420e804f15911bbe3c982850f1d1a2634486b5847a250c13086b18d62060c0bc81890e491ac63e9818f02fa1caa344c2990f261e3c1308b530f1901ae035864d0066156613187a488d706044f4446585121ac21a6c2630f5901ae326806a85730a3c11e823f160600940be8628853f0a140c8823c841f0a0c3c5855913be083c3c7429d8ade170a110c3a101b20f8a035c9f1006601ac14b829b05320a7c14e82b9056a098c344879d0eae1eb43c88793087600b45578261156a1e8c3c687430e8e180c56c86f50e1a09541298c470f86182c24480d9034a02044a287a90d6a090428685110dde028c1a6837a80d7098c01987ad0f1e10ec557826104421e34232846b030601ac0a4878b051e08f2035c78d0876183c3c787570f2e1e743448b530f2609fc55a873d0e921d1c3a586b90e1a194403582be841f31fc5a641fb83f60d74563820f123527c613189f0948706240bc801493e730fc11381c893e300cc4e0c26113661e324a2c17903121d8a16cc60305b115f62be8afe925b2d7c5218be491df12dc26a48e5880e2abc3d04845816a304241ecbe7044d1dde0ca82448da3096c42d41458d92250c61189f10e5900ce0a2885b0066096c41546cf815602e439645f1817625721b8c6cf048905160a288510066096c4104305815609020adc9430eed051641e815b060a1db405e8c3915c209ec1b88859108a213c2f883c1086a119c307867b017a0fd44a281450da117c605e841b108e09040c588530a3629da1b8c83d16aa0c160ad883d00660c14422825b017a1d9c414881f11de0dc461c846708360f0421a822086e31a24414881f102e183c23384870f6a277c2f880cb162e1d3c54e8919104a27d453b85570a0a146c411818b06e1211605e840f07320f0c1e0892d06aa08fc08f845f084a21144aa4613817a0fcc472839d12710c160ad883d0066184c12d830492ab0fcc47248458016211249cc241031632ba496c0bd0da30fcc0804305817a1a244cf8939019620440a486150da2207c4778b1708ce0c143aa8bd5009e2554382843501922fcc1e046d18da221e60278955019e2392368c0bd07320f0421a899f1022185449c814901961d9c344881708062f54231884512be091414887f28c27056c41e840f083600cc1f5825b060b1a2440f8817133e119c49c881102922c6c3aa8a9d0e1a20943098827060a2fac41143058a5e27020adc03302b6092e5ab881c82b70c1413d89f3107a00cc340892d10261db442c83fd087600b455a884f0e7a1d0c36886f50c16141443c8415009e2afc0cc824b0f7229b40e9815b014602ac05c896513160b3c0cf816910aa135c5604a6d84763284127424b850e02d441680fd0192092a43cc8470a361484288885310ae21e442a492d87fa09ec6378b9b14da096c027868108762ad43a3870d0e861bd40168767103e182c110850508c621144af81d3039e08145d487b5029224b4051815b82022f9c048815a975302d45ba8be700fd2e6e13d8c6f005a29b420a8b5984b6207a536c25b0d02205c305851b0a4214444118827104a21e625a871a860b27cc41e803315c22d64182473f8306200a182c25b0d021d9c40988290c1e10ec1fe873f0f6a0524141848710f22ffc23187430e8e211437a870d12be182c24482450a0a0dcc05183b5059e0c14536881696b32d645cd825b15c12e6e21e83eb0d02204c414814910f20a0c20a8bff102e1d0c3a386f50e1a182c244851b060a208c4b2818b170f028c1224b5996b21ee405a824503061fda5acc25b0f6a1cfe05a873e96af096c4264abf809e14144a981cf10a6231c2848abe938312d44e041ff87220f7a035c48903fe01aa4f9c83d13e62d565a28ae18d92250c1cb873895a3062412249f384b627ca525c187189d211605583a1019e03f4027884493e700cc41e89d593621fca4cfc2890d9217cc62c80ab0ec124e63da893905262c0c4afc17903121d8249cc7b5052608f238fc2730e3e09da3eac45d0fa9121623383f5090924be497800f175d230e4e188c3135d22561fd8894926302e400a492f8c3a0a245d7823d02ca058c2f1827304ee0e7c38fc13b021d0dd605c8b42857b034c1f04107820e315400842218c1e1a2411082b50e3d0886307868915522f543a782bd170d021622e87d880d702140358375044123f605580b90e55232e0be89d4918f25e401483289187063c39a487f88922b8243cc6891052330440f484180460baa41ec0331073319422ec26118f90db637b85cd06d9048e02e812d0246) (ReplayFast.packedGroup 6 0x183462e82f7059e2d641c983f10b7a1ed42c58c6f0d4a0ecc0c4895f0e2e02ac41e85c28767013c20e852f03a6073c1138be701720eca2c5c60f0b1516f60aa80b5020108ce3ea88e300d62b5c369841d0a62013c119818b096a254c26b81a305be1dd41d9810084672b5c369859f074e1f5403588230b7a31bc1198773992e2d62119c04f0a62107417b8a55065625e4463838701722f040e9824503460a4411945bd8b3e239c41187d515ae1b4c298806b083a16f42ad873d05761d2c2c18aa90c16118c1f88b590d5f17fc57d45bd8c1e1f0c3f9882f0f690aee307865116721d3c15d8bbc8627250c35840e1841e032c18985bd01c20f7612d8824856f0bf430642058a72013c20e8205039d03861b086d301c2096c15b420583a60814113877501a603fa15bc04f104e14e44de87f281c3238c03583a70b3e1abc369841d009e0adc4a9818b0a6e074c102877503622ea407f800f17ee12e423584d706ae07bc11980e1070e0cac1ee83d907b6178c251863d0852118215bc2b718de096c4ea46d384b6205a357c3ff15890ade3078b110e9e246415b87c3123516f610784df84b61e42189c20f0fa90c3e02781a50a620744300877316f20b341298bc3040e1b4a151c913149e2c32107c20f019601ac32683a7061e0c4c15183ef09be18040d28c3104a6095c61f80cd117e1dcc10a82b300fe012447d859b18ea0d1c1d285e289bf01ac1f7888305fa22ec20e804f07e230043068a3511d2182a151c0cb041e0c3c189806b0c9a0a8c13087dd0fd6180425a8c310b7a02e405587b30e56137c63c81a917922fda2dec6010da609040d581c70f490a8e10782a304c20f3e3f783cf16de08fa27dc9e309f50f3e05c80ab0e56270c3e942a38196083c187831300d6183c13089710fba1fac30086af18621f941c983f1106a1b4c0d5825304ae0a8c103821501921f5c13f877b0fda0e1429685bd09fa155c178863117960f3a41ac0a3016a1ec41418c1c8da710743ba80fb020203445ce431380d60bfc130883506260fbc0c58a4905f2090413d80a3016a313445d87cb0da6235c304c9b110110c4e17f806b0c9a1fac30086af06261fbc32087b3048218243d247b3896a180405c80ab09be1cac0d486848627183c25a860105fe193417c87e50626090411f87a5019a095c12a8cbd03560acc13487b30f861cf43a5865117da160c28284f88627028c05a83130f6120d617f806b106a0fbc17c89250efa2332492c601034a30c412b80cd117e13fc2828bec917f177425e8c59169120d613087e90efb146c5f646af882603541818aef11f91826066825704aa32f40d582b28b17110c5c187c286270a0c357430f841e01ac1d384dd061e0d84130860906260fbc0c58c5905fa09042c5841d009e14dc5fd458b90fa2b7441a431389ba19343ee87ef06260bf43f283f10b162b143f6458b883a1a942b583850a661df410486f90656170c2dc804b0b1608c2320c289146e250c3d2460980d619041f786088ee305e43b843ef8826180c06a830307de264c4c7460989ba01ac17e860913621fec20e804f0c1a23ac4d588028c13234430488be8c8301ac130864d0fba1fbc4b883130c121f92189c74d083a180c06a83031862095412b80b9015624bc108872b0eea0acc0b080ff08e608f449383130c81182628489aa87df104c30180d5060628fc6188993017202ac165430f841e032c03583ef061e06cc1b086090316316412080ab106a1074027853712a6272c01b898a906b130c4ab89248c13183c26e806b0c121f0c41a841d009e30044b0860d05fa180c06a83031326273c05c873292c31f3452180b516ee091241ac7bf105e1fea304c4dd0e7a1d2c55484630c12182c282850911d622041c2841d009e0cac600803905fa180c06a830312c20f8a304c3eb07e218240278c01106a180c06a830307c630c44b0c99301720b2a41ac2fd117a183629c89608c130bec567887c861f032c10783ef0c1e137403589e9106a141413089210c121fb420e89b5070a107439e87430e961bd45548463061e10d42218adf02aa1ec2187c30f05fa1f943068322906b032c10789e907de183c0358bed04c21fb43ee841d106a26d63e187b102aa02d412080fb019a1e9241ac7dd0a66107439e89130e962aa4305846307e226d43f284ad0c06035435d830315061e9405c84d50abe20d24f4c9710a1225c4307806b17da27a43e182610fa61f743d8841d02aa02d442280fb019a1ac24f4c4af00d61cf4489874b1552118c13089b58fba182c20e83f10fca180c06a8acf04ae0bc4515497184c21fa2493c413159d0fbe3078b110e9e24643e183ef056e246c0c5824118b202d4055850d0e662fb40ce89530f7d0ade283855b056d246e3e48807105f060c42247c38506249a1f7c2610fa632643d842b78c1e0adc15d8bd285730e4c1f78c9c841f09843c689b504c21e34065820f0f5218040d28c31187e0ae43d5852f044e279c0e542b98c02069412b80c90c1e19342cf8ad70f3614c428c82f105ee1e8c56d8a850e021d444d186510f4e160c49b420f84c21e3415c87ab00d6083c3018c3106c21e6c29c87c30c0630fc31f8227128a072a3e1c5390822180c315864d033a06843c789bd16a6011c026862900fe11cc110436187fe2a72107c20f0c1e1e8c56d83930f86))) (q (ReplayFast.packedGroup 6 0x116c2288a4d051e1fdc5c58a6e820f293408e84510bfa030c06b895b020e0364217831c8feb18443fa4a6f87d6182c2f48aeb081e157e13187a888431ab42a68668863b112c228855e8243236c5854107855e030c005839d0ffe0f141e18107024203644ad811d16050486061823f08a2030c08e895b019a1082083c0c3073a0f1422c844b002217f430f85e30a9a114422d83c3001e002c002831d081a11ec33486ad07122c0c1478121020e065c120455f8ce619b422d84590abe1ab2536ca5d0fb209943ca4a5d84c61a22502c68f0c15277603a80d7058d1e1622589dc8703187c502431d82ba030c11f8241051e047c661819682bb030c2fe823f167630c41208293022e047c6488381187206240bc83c1078a1e144ad80d701b20574210809101160c7416a81d1049a0694217877908662b3400844338c4210ca3bcc6ad152910be23d842f068e1de252cc5fd024a04b4513828f04aa095c61887ff02c2065c0dc81bb012d29560c5853503a5293e0b08252879b14cc1e64a4982b200ca51bc67f0802269a51ac3c3191a0f02477c56711dd28b62ad88ac945714e40c382db15790a8e60182a30395051e2ad81468adb276c2b64a1f834a2c0250cc17b039527f62ee8a92913728bc392486f8c2e226a1bdc4b916e221ba095c21b06f5021e0958087024d27d60c189f5186d27ee113822b13eb002c001800d0e4917361cf847707c5080631785cd040127ce217847e937b096c3da49ab859e141419345078bfa1ffc283420f8ae2083a498cb5b160e1584467490d826a0ac22afc5890eed15561538252896f157c25b85e30aaa0e9400781e0913f1ac411e48999362203a432c6a108f51de626085e28eef0d243bb442d801e05a42f1842d07491dde00889aa8d8b0d9c30642bb911e0aea35ec61f0c42002446d8a588c1b0d945d9888e8a0f1a8c336866b08ea2262083c227020d0fbe05f8b42861f02fc3bb42bb90ca1de435e42b58d8a183c4504107809a025a02fcc4100be041a0f1c00300ba063c5e340c183c6202a035c5350b7500e607082610fc600e43e287a1105e200201cc0e10f4203040358261007208163f189b1100100e645680391165032e29c80ca80730a0c3f18205007222c2102c7e304b620741f788a90bce1a0c017855b0a2a1dec4578a1905760fdc4b98c310b0621ec066830e8073179c341825b103a0fbc454829b10f6107429c804f1802183444f803904090a6e28d890c83c7060c14889c3128624c4122410d8016000c3b140c181c20a5c060829b103a1e8414c810d106d03862f380e0821b2b2c3a682890be627ec28389430d9202e408681e301a2043a060c0c100d7179c326803300d61e82065c04f1379030614d82970bce1a0c13080cb056a1e843f188ad103a22cc0b38757115222bc01788b1018221ec1fb8a9c93af0b6c29b818b09ae24fc2ec85dd097227821b7c36f077e0b544eb49f18bc212f44ea49ef8c1e24d24f4c2911611260659489808adb15b426949dd88b22cfa4eac36f1835252e0618c391295147e0b786dd0a3d1b7e25b86de8be30b6c29b89950be224fa15bc029058d081620e804f0c1a26dc10282fc8183107402781670eae0ada058c0b101821d8a33ec04f008630ca017c67d0bde00ba4e7c0c501661d8a4e2c0b9032a09024dcc5110a1222023b8c1890ee1154605085db0f3d05ae2a8816b0981078e30e828904e627ec0f1823d047e1b245658025013a0d120f1c9b103c609424dac18314b926ae004801316911f0e2f387c28db710f40a482bf0db622524c7cb9d06491b3629586cc86270a4418989ae930705ec602497b8a16260a493c3f7124d25ce3008c2487cf17d41f349718bfa320a47cc53111f10d461a883530c9513ee2f584fa92c304fc65c48bf8bb222fa4abcc3113e524f634689fc925f19fc56249278bea2a72243c695090d24963008cac87cf142c1f3491f8cf62ffa418c00d1061246e3008c60920317f448f48fb8bfa322247cc41514a90c262fa8308857317d415c403180622c3a1bcc41b06f123a602689ee91970a1446541078516041a374c2830dd1165e2fe859691cf1a8c4bd48e58bfa2402448c52b1121238e1478c9a919b12e451642218c060882441c48111c921fe227887e90e317ec65142598bfa0962420c5fd13b920f62fc8ab68b2717e42c948358c0232122e9c5730ba520961ac8840838314144758a7303811b3625a89c48b0b148c3c6455d80920722283c74d0c3a0a244fd823f04e6250c5658a370172058c1a1810f00f2034443888f889c700d406d807e8547088c03f428d88022b1210fc603143d066e2b9828c82bf0e4c4b9815f0de105ce2ab85b882bf0bcc37e8a6f054500be28385850ab6183c4fa84e30aba05cc39e821f04360d8c489874b15f21944017815f0536066a162c88f07260d941b4836716290b0616082c50989169e362893d0b4d041e08386250021066e366819a8f87098c07047b393720bba082c539044e1c6c0d081ca81af035c08280a08e3714e41138c0900fd16f60ce81ca8b172f0c62442338ab60b4431887430dea1c545fa40e18d060382107c4530c850386065820f01c2137c12d82328767163c03f42338faa238c03583a7046631b42c5818b096a0ecc38d458b8faa08cc636852f11c601ac1d388230efa1b4c20e804f070a) (q (ReplayFast.packedGroup 6 0x1162070c2790f52033405588d902a6231442a89e50a3e176c070841918a604b2070c0e1115d09e646c885504f21f0c457427990aa09e40a6824082a7215424081530c9a179c019855e82a7215446c842102a518162fe851f11862022210c60908b1054e42a855f10aa10843e5815308b1108642a82610fd610840c1880888430c1442a869b11ae0524141843f04c21fac4b8806f009210845738734884317f4517822d024a0a5c1538219057e1b6421041898312090413cc0bd0abd062602c818b030605e40c4873512760e7414a884111ca027c0b582788abb0a44404451f801e033458f428790aa098c14387a888b309843f541e3816a078c0bc81890e690a1e11e8943061e0a1a219c715020d0c3e62c81790e6905360a68808850f31ac3f5422d833a15744b841e3819a33544b84153905e20220a6c18f02fa1cd2091c68b1269041e2ad85170989040e0a6885308b205344298785016a048c3ac884d09022164416845d0866041c1208181032a1ce406681030c0a14942898033108e215448d8153009603da081c43b0d1a1844317873d0daa24f453b85e50b96213c12a83a1020505363c280b5024621643ac884d08760ff4346851d029a20b4308862f127a1d0c22e85eb0dea1c544278b8f06061054423414d90b21d64426843b07fa048c346851d15121e1405a8287029a18bc3a1871518d209120a6c5c5128d048e09187f68207028414b8102824721643ac884d0366048c187885314da10ec1fe868d128e2c4c37b851f1089048e42c81230ab60c3c429412390ae211c3bb85570eb212043c2822d02461174147876d0bfa1ffc4a18845149e1ce2091c0b5051e01140c781e3029a048a3c2c1b314d91dde24081b310b6179c0198a6c8eb306cc53684810eee213c2f5875900651de62fc83808eef030c207830308b91d6602c845c8e77013c29881ce86b312d451940fd809e103c30180d517e2264c4b380fc8047008c1ac82ee819f0e8406783e480f701ec3d446bd816624e206ec61f185219aa04dc0e701360372312c583175917c616e82d51399162e2f88537168228340bd82c88a0314043fb457d8fee1556131878e8a33098c3d743498692004c0048011058e0b2c1df430f8fee0a3c18745018ad215f222cc287061f0c3c22c44cf811a0c9a22dcb3117c511665818bf70e71112e4cd862e88670644422412d848203ec07e819502b2014a03dc07b077619343ac83eb14da096c3c8894b025a180421989e518ae090461c8c33030625140bc83c107860b5408d8445193e0a5425d86250bc510ce0d28757139e08ec25e8bc9124910be63f878e876f07940b6407b876e0eec3268a6d04b614c43c88757034a25cc09f807b1652279c12043b392e61d5c09f81a50a62146427e8a7b076504b6364812c876f217c3cd86830bce182c536825b0a361e443d389e503160eda03dc60100f50eee07087a0877317f42aa43b78a5606942c543198892329a137c621141104b64e7823e82370e741f5811b089e275202ec28f03c601744718131025908362fe825314f61ffa0b1c873107a058c0f0c26f041a0782175c52f05b317e4446429d8cee2162149c02501661ce40be87f6832f113c1df415d92261d2c60b8b1103320a5c129413988de111c48b4125833a20c2090c5350539047e2fe852f1405046e1f582d910cd03be2978a6a811317e40444097806a2b92044c4ff0a0616342a1408383462a42039c82104b6214202cc0c30bfa01cc11f824118620a1c149828f01120f141e385df07320e741cd8c3907d6025c52781610ffe095c4a680f1083202dc07782f900b2020c3bb4097818609042fe8c3100e602241e2839d012e0f1c61c839b047e0a3c14381970036008453680ef81de047c07b4097832a0492044c5fd1862030c12080730112060426782b7073a0eda044c0c3048200a411f828f052617f4618807305d60b540908197056e2cec0ae8c3901ae0f04645807f081a106c18f8417063202240d281b9085e025c08d895b086609340088acd0ef1022612b81d102720222090c2d50bfa30c40618241001e293c0b08121055e1ffc12b839907722dd406f42eb81860904014823f051e0a1c2fe8c3100e62094175833b069e29640ae8197149e0ab46488a6c876f0f1440a8c870bc504960c082ca823f289c09241078a1e1fda039c5fd08b2112c03985df0eee0edc1ce8399149a047c147845108b6030c1208c31187217f461881071692006c0808a6c820f17f46188a4f02c21ffc4a68b7505f223dc041c59312422bac406860b0d1e1a344284073949a0a3c22c844b08a2116c2fe80c30fee2e2c039881500221ddc0048013146a0b240418c4d04c21e12041c73514de14144fe85130f4901ce06185fd08961164041831d0fea140400780110c3e090408383bb00e5140618e85010d7a1cec3bb47f58186315c490837914d91af639a85090e61140630f88db0012323c2848734863b14141c080110eee00240098c8f0bba0b2428a8a6b0d79020e22880c30bfa112c22c8a4d051e1fdc08a831d070200443bb8083142e00241a48013058e140453b8a2104c6103c3b1431d81860c74039824088431fd4319407381860f0c526811d051e1164225845108b617f40908073005230c44ee82c7032e00444ad8b3b0c3e036403f85e305fa10bc4748420863b) (ReplayFast.packedGroup 6 0x12bc285831089c31bf448983cb072b174418842b5914219dc15a414b880e052c34d8b4686e308ac3fe431186ca0da4270430d87d60caa0adc311061a0f0a093c2db0836173a019c033072901ce114822300fd00ce2ac882102b601cc09388050c5621440198b8b030625c41148af284cf19dc30541278ab201cc1b883eb18020a84479860301aa099c1814087810e1a44093492d819a210245bc04912e120862f485eb0bda22dc410892581aa1db2491c5391815248631085e2923714cc4ca42eb897a067c175491782f2090248ac1a902d9243e29b8a24921301240e9490596e2276a480c4b9059901b6036826905b123fe075825682b7056c42847e785ee033a0adc15b0fcd23262fe84dc9157103c18143f3896e19a20adc8c90ab223fc0ad437187d60fcc0278abb1155056e364894302b60dc243fc40d0a7915662ac885082b702e40ad436f90fe0dba2c5c41b0b1523e625e88f78a06178a07ec0fd00ea2fc2154c5fd1719081e25b852b012b19ac33485bb012a050415482070ffe0ac2475c0d100fd078e05e81e291d3250c00a471f801e076c63f871e91cf0e441e245f1873214b42f14003800617c2472c00319210ece00183b2841b000c106411b8006046a15bc003056d162e001858a8547000c15148e38006275a45dc00311751c6e001871a91c3000c4ea410580060412448c003112123660018ba891af000c61c486b800621aa425c0031095219e001886691ab000c64948c580062782314c0030c510b1e00182c6859b000c166434380060d0a434c00313150b2e00182ca8673000c19c481b8006206a3ffc0030ffd0aa600182a88fc3000c3f04225800608923b0c00313fd1aae0018a148d23000c35545cf8006257203fc00300fd147e51688b0884310341ef434980061d842fe8b48868b000c131876306720d0c1a2864d0bce00cc2108481083221fc1a4444b8c0628fc06a8413197d065e0018763058e0b2c1f5840110d2065c3ae400d88761a4428b82d10ab600342e785d1089503863458ad68017002c07044dd89ba147a0b5c4dd02d503be07780e08107020c070431d863a03821acc35901c11de63bc80e081130224070473b8e7603821d9c3b301c1047e08f80e082c7058c07042eb85d603821c0c38101c10b6616c80e09187137459648bf943e038245dc9f101c11abe35780e0915f311407044fb89f60382448c8bf01c11d5e3ab80e0911b313407046cd8d9a0382439c92d01c121ae65b80e081f3137407c48679996038242fc9f701c1215657780e0908b2494070483d92360382020c04101c120d649b80e0902b2f5c070480989ba28e23facca501c1165e2cb80e08fd720f407047cb939203823d9c92301c11ea647380e08b27164c0704789921203823c1c89101c11dde41a80e08eeb23e4070476d92e603823b4cc7901c1082e26e820a8ecf2acc070436b86d60382161c2c301c11d6660380e08e8b2e04070420989ba082239acaf101c11c1e50080e08db32f840704609936e0382302cbdd01c1180653f80e08bff2cbc07045f990d603822cecb7b01c116665bc80e08b1f21cc070458d89ba24822c3caa501c1157e53480e08abb283c07045419436038229fca1d01c114f64d280e0835706ac07041a38346038227bc4f701c1067e0cf80e0835306a407042f785ee038229dc58f01c114c62c380e089e313c407044bd897a03820d2c1a501c114be2fc80e08a5b17fc070452b8a5e0382294c52b01c1149e29880e08a0f137429f45038c02038227fc52901c113f629680e089f3137438341af89ba06ba27ac4dd0b3106c626e81b089e7140c07044ed89fa0382275c4ff01c1130627c80e08977137447544b78b1a038225ac4ed01c1116627a80e087f713ac070436d89e6038217ec4dd121d0bee26e84c084df12ec0704269896a038212cc4dd05f9043626e859c812f137429e407789ba14ea03ac4dd05f501b629380e0806f13742a0403589ba2412006c2d107f61a4421d891506da0eba005c5f90b1a09ba001c8e10ece01dc0018269001617f403a82b31595002e618876680071d9c01b803504ae1d9c01a803700ea01b403b876904b21e2400680030016179439c80970066043204bc00d08b2025c086c2630219025e20c80bd012d11660068003001610863e1875c84031d1c38c820087bb10ec4ce430f8c062a7a143c17b1321089e20a8a8e841f067450c41e38732103c1e041898d3e26b20a9c18b09b5038642a80e107b905362018a748273110c3cb412d881e02f418140e190aa04b413187a901c217f40a988c50f060534350861703c60bf40c4869911aa083c283838b00e201bc0ac8139130e1d142b085890f76282c4d686450b7e122c1488227011a040425b853f01721ecc19241e381aa104c23883e112020bea0c4c85504c61ea40708153118a1e0c0c48b3b12e21dd402481e304f302ac54d41e390aa04b445782630f5203840c48c5912e222ec1f88aeb061e1cd40ce89e31805062642a82630f520384302814d90aa098c3d480e10bfa062405a824103c6147c0a64189850e0624142880883130a1c14a885508b2215413187a901c225c462c818300de012418281250e6904b60708855025a09840c487ea825b03840a988c5089e1a8430b855d0c8d038642a826311b2054c46288550f52038401c84190542))))) (q (q (q (ReplayFast.packedGroup 6 0xc8a188c4af06210dbe1998331065e01a403380650bce17ac2b088a4851312dc4388936836f06dc20c895c84db1a3c42441b79316212207ec00b11420da41b283630ab6173a041c4a501261282005c84901fa020c005889d112609b422781b7129622942fd84710f7509b607e800b112622744f487fc836f03f4229890e8017002c07e80830b3e06dc45286170bf61a84238866d0cd2085446189670c89079e4a987de836f212407e80830f86222c205898a81fb212434d81530106002c1998331065e01a4033806506ce0da41b285e9036e096c13188190f3a180c07e80d50e9a087c4c98c5911161d6c0cc86d70f8609b41d080610e12178c48984ad09d106de1f583fd0511054e3ef80e584c22122041c00b06660cc4197806900ce01940db888b0106141428985110a1a14243ef8877113a1dfc16d856b02a5020e07288490d36223c1fa800b09c21c241318b470f3a052404141b790920d941b3800b111e17d407283f517661bf4384869b04c60fb4041879c81cb223c0728849001617d41b3836503ce222c131839307e21e741e587030d86319c44e81b710ee0e141ca8893083a1284019844702a211220f3c98b08322082072c0e5114a079c24a88490f860a264c5888a83cf0394452888f10921a0c0f383bf1295079e341800b06ce0da4144894b1066113c14c86550e9e249c389887706de105c32185570abe079c1e38897059e12bc28484c4877f002c3f3892710ed039623784750d42223c07288770892139c1df44e18bea0d9c1b284e089cf1a841f8897311150efe3508617001617d41b38365072a1c7439187130e0a2ecc1e5888b0722174420b844f11e2190c1df8bb5112d112600585050a26143428487df113a24c44fd83d1870a170a1cac00b06660cc4197806900ce01941b483650622139c25781990efe212413082630fbe254c3ce40e588ea002c44785f50a220fdc07287030d8606dc44e830b8c161a6442440e586c6002c288888f07ee0d941ca86e1060e0b3c18585f506ce0f4422480e50f3906de1b1800b0a220fdc1b283950dc20c2c2fa833306620cbc034806700ca0da4188855909ce12b43bf886d036e1f7a224c00b111e17d41b383650f522ecc1c8888b017a11221cac5f506ce1bf448983950f51158623882ba889328441e1847b0831002e4b385a7114a185c1998331065e01a40338065001617ac2f682bb1092206411e82630f3a08fc06a8025015621541a4400b8b4e229430b800b10ee190449a8c1f0c8a191c2278449126e158436649358b4e229400588770d3e1a84366c8051139190632085a7114a002c43b888b0d9a1a7c56b889c8d9b0ccc0328069065e0cc4033800b10ee1904445877d0efe169c45286170d9a1912320c5a7114a185c005887706ca0d8c33a8c1f0c8a191c2ab84350c82222c1ff8935112e146c168830716661b8c2e88bcc926b002c43b85a7114a185c33a8c1f0c8a191c32086cd90e6159444e88051269190622784490d2e24dc2b0889c8b4f19042d3800b10ee146c2f388491296182c12d826104c60fac40c87df05421e72320c6831091185612e87de8b4f0ccc0328069065e0cc4033877f1092002c43b85e70d06264444e85210d9a169c30a883304c2098c320879c8d9b087436687de93231d143fe400b909226440058527133709843ef49919092140c4c3400b9092002c175888b129a262e131879d04c2096c3ef82a11031157e05e882085d71f0c424400b8016262a041c74d0f81002e42489911116098c3ce88a50c2e002c1998331065e01a4033806506ce028c05580b501721d6c36b84bd0abe0e444cd888f074a0fc41a38bab04c2096c350893513861f7c40c823b010606741758c2e9337212417b8777130d26464ae80bd1317259c11f498784b620624aec95d0f3925ce3f3896785221ff24aec2631091253620d8820926b191c60f890f888e24da3f3c36f089e191a36dc90f0dad057e2fa815e8a2f17bc54e42338a2e08ca100c55b04011a7634e86da8adb0cec2b647a98bea3272356c4150fcd19e633c89ee86df105c1b746a98a6a2ae2240c4810d51107e240841e88471204211445f8902117a254c4810d590e36240838c88fb120423e447b890211ea019c4a90065128e2518032894f129c01944a5894a00ca250c4a1006512ae255803282b30564019414f829e00ca0a8c151006511b62368032888f111c019449f893e00ca222c4450065126e24d80328817102c0194413882600ca208c4110065107620e80328927124c019449d893a00ca24bc49700650e2e1c58032870f0e1c0194385870a00ca248c49100651236246803288e711cc019447588ea00ca237c46f006511c62388032891f123c0194383870600ca226c44d0065115622a803288a7114c019437d86fa00ca351c6a300651146228803282ab0554019415782ae00ca245c48b0065125624a8032893312640194419883200ca227c44f00651a9635280328d431a840194417882e00ca005c935006619d43418699114a22743d4800b0ac215c449b45ff8aee17fa4a5c7c311151b3636687fc926f004c00880090dad24d634d884886df177c30c861b06dd23ce29682f709d521460518ba29043098c3ce480588061a5c53846e7823e2062348c43b0d1a2dca2d2c36706d20d8c30786790b49173e25786e68ab3) (q (ReplayFast.packedGroup 6 0x13241d585c7075e18b43be4041808209a4001884904c609843ce87df18b214a40c5891c8083257402088190c2a01b40208819029603f60c5830480db010440c825d03cd01060058041111e17ac1b283670006222c1f88bb30e021d4415a88a5114203f4036889d0d160bac42440fd834a054a020c0fd0bce17b402040fd8006222c27f82f70a7e09a439a821301fa0b0c1fe800b11421a44384874b0a5a1ab415a814b00832294020881885871054239807f173a0e1c195414b84d209743ef87a5033e1b6a07ec41505ee14b400588a10006222c1b383630ece0f7c069839100fe2e74194832b059e0e1c21d83fd0d1a2ff2070c33306620cbc034806700ca0384161877e81c3000c44580e107fa0654351889d066601940348067065e0cc41f882bb08e221241ff8877029610043ce83eb0cea145407e82f704b62b3c40c42c38006222c070884907fe21dc3fe82c30a6e266a161c00311160384200879d138a0ccc032806900ce0cbc1988003111603841f882bb032a17ec1f584010f3a0ff423886bb0dae0dec23541959092000c4a588a481c30b0c424867501c221dc16a8195113a261c175c2630f3a0ccc0328069065e0cc403389a70efe09843ef8ac5034a254a16ac2c301c221dc00588a10006222c34887090dfa1d2c36282b5114a17ec42484a904c6096c130879d10321f7c0b380d5082a2cec157865d07c608844fa871a8587038443b867500162284001888b0b8a17240a5843b0d221c2c485891914a618cc05189de829717a4199806500d2019c19783310bd60aec17b85ed103210441b78acf12b903861998331065e01a4033806501c2052c2f285e90bd617b41b782bb10322124131879d0826035435d830310aa06de05c86d6829703840ca814b11390656001888b0d460bac452414b8a420c2a070c67500162284001888b06660cc4197806900ce019434887090e9603943ef814b17da1df415a80e10a221dfc452889d04d2047c0adc9871091052e07287df0006222c00588a10d221c2c485843b06660cc4197806900ce01941b383630b8a17a45898bbb0efe155c134818b0a521352001c1b7001622841998331065e01a4033806506ce000c2e285e70bd217ac2f688a5057620641cc80590eb6056c43b82c30f3a101c0a5415b801622841b384030297121c4244003801622840db868d032a225c0018877016f100c5f54003816e065444b800b114206dc346814b111e0fd416a82dd02b6244c18884bd04de1b5c00182f512b9056e0db814b111e0fd405b85e100162284346836706c61c240ad848285eb06dc1b38365083602b4494843508562dcc4ad88a70e110b560db814b111e0fd405b85e10bba17640ca88970892142425e88c50ab20f0a0a5c0b70bc217742ec8195112e10340a583c3092a112446285090979052e05b8195112e002c45081b70d1a052c3ce8407134e2274550840d05aa22ea0a5c2cf081a02dc2f084ad032a225c00588a1036e1a3405e887907821f7c28e814b113a0bd416a414b801622842ad8741079502de0ca8897001622840db868d06660cc4197806900ce019405b814b113a156c28a89a7100a169407e83f510ee229415d852f16e20e641c08002829706dc1998331065e01a4033806502960fac20183f5080e21dc15d879d063a21e43ef431d866601940348067065e0cc40db814b07ea0aec1cc80b7080621dc203879d07d60b3c0ca88970a3a02f41e082d5095e0bd6188871d0e26306426442d58a5a0bdc36c8a990005052e05b8195112e002c45081b70d1a0d9c1b484490a0a147428d85090fbe21dc16a814b02b62dcc384874b1876229429789210639056e0db800b114210d421f87c1018615641e0414b85ba176c1ce839b0596000c29888ae816f065444b81b70296227405b88770806146c224414b832a225c00588a1036e1a3424a89a6816f125417a879d016e106c0a588a5032a225c00588a1036e1a345b9870912260c444a384fd0f121f7c027832d017a235c0ad42f5832a225c00588a1036e1a3420389a7113a0bd4284844885eb06dc0a588a5032a225c203800b11421a344a387df04be1b9a0a5c195112e002c45081b70d1a0d9c1b48c3b0eaa1d4c38686c30e420f2c44e831105ea1e740a5884885eb002c45081b70d1a0ccc198832f00d2019c032841b016e2dcc1fa82bb07320bd2188c50906210bd627e88f30e6a0bdc29e82130652034c5ce40b7836e002c4508435087e02dc3e04195801622840db868d07da125422484e110ee0bd445284e110ee141427380c5032a24fc2acc94d10910bd60db800b11420d9c1b4836506c6183c4a88435087e0bd43e0888f0186239c58a44e789c221dc28284e70a1a144c44e87df140e062c48d89fd0bb212e4274c8c50481139e29782690f9615740c086d701660e743de87790bc6188449b44e18a0a1444292826917261f7a24ac1b706660cc4197806900ce01941f583f5080e0aec607879c8893002c4508a75036d0fb600588a1036e1a3416d887708061124452860b05b621dc2908511113a0fb417c8600889306dc16d887708060b3c00588a10d1a0d9c1b4836506c6183c61d89510eaa10fc37287c1060e030c29289e50fbd0fb61cc877904d224121e5c00b11420da41b1855b0a2a168a1dfc5c1037e13b21cac385082e11b417b86d90006) (ReplayFast.packedGroup 6 0x39202fcc7f05162dfc043805f07de1d72043c6270212021a144c44708a6026a136c261109908c6218847c83cf1b7c4b741c58736111447841b7873214b417b842109fa0e520d7c52f07e505c62268445164d00960b8802503221fda0b8c02504c2062c5b54003800605c20cac003066905ce00186c082b705840d74153870612aa077c88d034a18fc17c40e5834a20d2070c5210fb9009607083e90c72009407740e1804a26bc40080e50bba03842bb84d905ae18e43e187d9108e2e641ac83ff125e215a072c639004a03842bb85dd09b213541a782d706aa0392077c8010f861fda072c1b3004e028c2f386170c36186430e85d70bbe17741308265047a26bc31d8b4b109a211c3ca845d07fe02ac16386850352069c2778037021a16fc118806f1492112c4f9884f094e119c1798ba481c3186c30c85dd0022004c00482c701c1009630d86190bba276c01280e189b218f411e40258c32186c4ed85df004a038422b83c5030202cc19c40e18c32186c07040258c3618642ef80250012115c1e240e183222bf204dcaff0022004c004834480d31e5c4ba843d059e1074032c387064900a605a8a6d016a00a42be80af017e019439c406784be204a032c28f0d91017629a8436805302d4014857c808301343cd4029816a098c05f80af0ec60a3c582401d84c61fda005c18b12c5000e1b1836700ca019c034832f06620ccc00588a10006222c00e85e9005210ec1fe868d05aa120c28285090a261c2c3bf87df121624640c580ef059e136c2ab824101462942014c849001600742f4836506ce000c4458029111e0fc45d987010ea20ad4452833300ca01a4197833100ce1c0c36183110efe0964450868f04c60984305879d0fbe096c288881910ee17f420e884a805300a423881948053212400e8003111617a4014887707fe14440058a05114100a60ad8411044203943ef895d0c0603541818993036d007600588a10082225c014801d113a1a2c1e5855b0e52246402e89a7181a09ec11e405d8006222c1998331065e01a4033806507d60fc420083ff05761e7443b82f700ba2b3c0ad406d8136090202ec33300ca01a4033832f0662000c44583f105760ff40208897003a227428a800b1142156c1b784710b4a229200ec04101c2000c445833306620cbc034806700ca01741f583f107fa0ffc15d887705ee13f41c28153065600741aa8357094212ac2dc85c308e61d8202ec041112e000c445800b06ca0d8c03688770a360b4418386e10e96017445285e7056901761b18041112e01b443b851b0006222c1688365060e1b8437e81c50a5a017401480ef070612dc0b941c58006222c1b3888f0bd618320b9c0e108e221c43dd893680db017401480e10006222c00588a106ce0da41bf83850d2203bc38482cf0dfa1d2c17586c518761b6414488a480bb010444b80031116002c450805d038a05cc0368877058614743ef826d114a19dc30782b5058a1d540f3870d0d2109b607083710b0d01b60b9804100da225a0b9c1c500ba010444b80e10006222c1b283630b8e179c17588a510ee12dc28d82d102e62cca0e2c0290082225c070800311160d941b1850509fa21dc168830701de1b8c485806d0b8e17242f3836f16660ebc4528557086a12dc25385bf103619ba036c00b1142000c445826d0ef90176014804101c2002c450800311160ccc198832f00d2019c032836506c60b3c077806d0a0a13f443b82e705da0c1c1aa8357004e1b8437187fd0dfa1d2c485805d0eb6110c1d783b50b92029c36282b50f3a229420981b988e21282077c00b1142000c445843b0d1a1a44385890b150e0ed413d8b8680db0b3c02080e1000601b4173801d037203bc2e081c5083a25720e2c0e10016000c445836706ca0cac17b888f0bd60e4c5d986ff0e02242c3a883af056a10d445284a1095611bc40d87eb126d03be001888b0016228425b854501dd06e607080031116002c45085b90f6614c4077c8a5126e19dc30782c508da0e7c29682f708220f7a036c041112e0384001888b001622841aa83570b72170c25b853b114a19dc30785e7058a1df443b841105e900a6020889701c2000c445800b11420d9c1b4816f00da21dc0dc889d01de13f401482ef0e2e0d541a787b30b72170c452853b0cee183c2f3864f0eaa1c3418582c50d22251c17b84110fbe0714463430b81c2000c44583eb07fa0bd625586ab094106e600588a10006222c34583cb0ab614543948713123230b42638a8d075a2f12077c041112e05bc036887701c2000c445800b1142054c17582c30a3a1f7c0dc837f070a1a4438486fd0e961b1415a81830a5a0bdc36c88a501de16042ee82068373010444b816f00da21dc0a982eb058614743ef84fd01c2000c445800b06ce0bd430687010ea20ad44528587037227ec16c85dd0c090bd6020889702de01b443b815305d60b0c28e87df09fa038417b8775064e1e741df825f096e0ecc40c42eb89fa03841998331065e01a403380650bce17ac2f688a50576206425b82f70db221c438389370ffe0dfc2678b6482a713f4001888b06660cc4197806900ce01941f883fd02a60aea16ac00b14ea2282161c00b114209b430541e785ee1044191415385ee10440a5c385064501b600588a10006222c1b2836307fe146c16883070dc6242c3898a3d0996))) (q (ReplayFast.packedGroup 6 0x33402480ad12b60da412a8ab10bb2042c0f3436980920da409d81cb034201fa1b7c7c310f50da6066804313f606fc61f813b0bb6316c05680a0840706740bd8ae9041e080c4fd822b01a2094415286df03c90d9e1c58076804300843cc436587ea1a5c4d1436387d632cc20c43578a2217a45f64353809e107407f43518bd217ac0d2821f11790cf64468299010e1db43ab82f900920854271433582b2054403f4333873a0b2a030c263074e01840128038866305641c38032865f12f40cf88f2865b0e1425543298832113c494432381c61c9c14f803881631e4c3c5842f0161040e08187b885eb09743ec402d85ea096c12e825f0fb21e54570827b005a2d1442c42f584b609743ec82f504b62134059824103060c7612d87f685eb096c12e825f109a1e54176c0bd058b1ac412042a987060ba206bc0d70fe109ae34680b6841314dc4ca40d781ae216a0cac5090ed9035e06b8518828b062c36f40d781ae0aa444440d785da051420a88c1083a0c8c1f580d71346234a0a2c2c5032a140c0a24195929e22d417a88c107e2065413582090c150bd61628603028908260278c59129e035c33a831d064614e418883850e2e0bbc19e8208858b253c45a82c507e223041548889009e09ac17a8144858b0aa444480d711a60b1420e841511820c8c4d182ec858b09ac0ca860b058a0c72191c69b10b50c7646e869910b50c4629c838506590bd611380d514921e7a176c8dd058b032c4074195809e141406b88d30a12145446e80a504d606540cf86cf17ce04040e8ca4900fd065606b88d30a2a23742848505009e1cec0e88c2313f602ac5f340a58346274a00bc3ff0a360b4426289ed099612c42e884b3002e02941d786b3087211040ca42a990b609ac06b88d30a36253c45a8bed0d1e226446f426b8bd217ac13581a5043e230206bc18b01ae2edc45a40d781fa062c1d380d7028a271439684b91396013c48e41458da220aa06bc1450a0a14d42948537101222241ff8a4515aa237a054c0cd0152335406b807e85331db4066885e829714e40a5415782ae01fa139c51104e50a1e23781ae84e711c4087c69b17dd027e1fb86810a2d017e400809f11660a4402f85570c8a25dc012810e813f027c426424b832217e204fc09f00be155c125851f03220d6453c424b813e092c0a68a7884db100c243414d83060694295822b0395027e04f890314f1027e04f88b1051e17a4347824b0c56017c2ab826104c61f8c3d080cb10f61444136814d0f42032c1c1838b12e222d401c86a9138a0ba2136c22b0f42048401c82c51169027e2f4824b00be155c2cf82f50a3e0644130826304821f8c3d080b901561d740ce8ae916ce087c4a981e9115221ec174828707ee0d541a780f514c629d4255406b8522252202fc05f106e09cc4598611109a09fc34786310e7a1d2c035868f1162096c40e805f106e098413187e30f42060c1548ac50d0e0fac45a8971045201241168c0115ce1d72035c05f106e09cc4598611109a1a3c13f86310e7a1d2c04f826d0fc608ac176826304b61e8440e80cb10f60b1445a85e70532194401c858300d50b16115831112e217a4288860b080605641624311896e2052154c5030306069461f80730546150429388ad10f60aa41fb8b211152087c3d042f58a46145428687e3115a060c1ac4273813e0a4432280250c32186c456878706a209cc2828c770a2a26fc45842738522027c32289770c96186430d878708a61a042f38273056b220c305409f813e22cc4d887e3056a2d8216ac4c713f212b447b42b5916609ce1488b1c813f017c41b809f0ade15ec2b388b10f0e2d5c40e884d04e629e40c8884d13ca240c0f781d3041e00643ae826301561e82139c68b0c2209fc318873d0e96133413087e30a6e14a443d868718ce0fdc45a8b711151027e04f884c837309943f1415d8c06057204fc09f04e622b416a833d06b60d4c458851504b6207415483eb05ea22a415a888303710ad61f585fd043e0c0c06a8167042202ac05c88fb0eba0ad40d484f50cd10bd61f583f914ee09843d084ab0fc605644b842d584e622c4349862b04ea22b43c385450c3e096c40e85fd0cd219ac0a087ff05520fac15a88a908f617ac1fc829b0f4221ec1768159070e118425542b587d611c4441821f060602ac05c875d033a29e2154c25b103a1a4c56282611346098c3f188a9124a1e8213ac33b068e15fa139c84d16ae207408788b5115a29e434782d5030608ac13187a1056a032c29585a910f617a4438829b1151043e04e884c80bf213402f810e83bf09b43f1405f80be188c0ef866d0bfa213414288ec83bf0a9c12541d984c61e8209ec2250b7d017e09e805f0552092a09ec84d021f22d414f809c813f22d404ec2630071017e33382850c4609d45718663109a017c0c7875d013e0c4202fc2850c4609d4218827303be1e1c09e81d900fe016c571809d021e1d7402f8b7f05ea0d54561409d850a188c13a809d04890c4612a830b84b6207217ac28500be2e441ad875d031e07f2176c26104c61f8c41787a085d7140c0e342e784d2062c29489531312247216bc38506550b562ba85630f0d0b161c583eb006612ac238846f115211841fc83f700b61e843fc887a858714e41e842bb8bf611c433642b58bfa074c0248c8281cb27ec2e040878a06) (q (ReplayFast.packedGroup 6 0x1ec1dd89c10f5a07843d38a5d036602c401741e194ba0eec12d8791001619340f0890313ca175c4c189ce83c30fac4f288e301ba07844e740b184fe0a0c00580b1136a1e4a1c3c291001507860f0886086ff08f4149823e86f715bc0054329870a0ca21b8c573001504f609e800a8313115c0c4436b8a6a292a0c3c537030e302a0c8c19100150d9e21280328497092c005417f82fe002a164c01300120044164436384c61e9a1a4c6f900150d1e25e82cc8687098c3d14339804a25a2197c3390686117a194c33500650c86012887281df03bc0d2836a863f10cc3a1431d8ffe094a16ec40b12550b5e51789cf12710aa63f2878d17e21f8a103c7a108161e8a04ac52f096e02520abc52f040d053e0a78156844f0e1415442038af2002a0d6c4bd0352140c2ce81ac832b05ec0ca41e18c0625fa0e2c2dd018a0f0a09dc4170389002e005831d0fe503ce5ce8226805304cc03f401d83322bdc0d2400b8fee15543fb801d101a03cc3fd8029100202f4120813b00160c8209dc801017a22ac40185eb0d1e0a6a00ec0f30ff600a440087f7003a185c012880f100e179c28d832104c61e3c1b182a0803b00a4400801d065203761cc839d0bb627d412080bd13b2231200ec7f70052200407987fb01ba203c00e85030c06200c2aa80bd064209040bc813a803b1fdc014880101e6037440787fb0bc600743c780bd0642078412080a902ca04ee04f813a81bb17f42f180dd0aaa0786190889102c7069417540dd8bfa098c3c780bd0642058c4dd824103661ac406e81c6839f149c197419589720822079c7f7005220042aa841b05420c82014c7f70afa073c0f087c3101e26ec1a382ad173a00a40ca81e50d360c7c101872501560c146008163082a201c488880301e60692101cc590641079620e8130832b00a42be87f7074e080c3e1880f13760d1c1568b9d0ffe17f410f81c7032a19d434d841d066a0e1c08082d7095602e411d83a508a61c941238afc832b1fdc3e1880f0bfa15f40e389bb03c20ca410f88030366254c35881e4805315f43fb82030f86203c4dd8347055a2e7415381e1101a0a54347802911b2239420e841501ee200c12685eb0c1609840ca85050fa6041461743478fee1f0c407857d0bfa0ca412a80cd18b2226a0f2c1e5100d0c7e0ce8320840715f435a87f6832b09843e986b10152002c066819514ed07962f589a3128e202c08287d283c30ff418f41cf8fee0c843fd857d074e1fdc0d980a907920be43e1880f06922cec4b8862b18b201241b3846506e20c14392819d039e080c0f0880b00ee1a64574834703c90dc6358823b1802033420f833501ed0d9e4a1889e86931fdc406868f0afa02a42f5880f12e201245f6829b0a0a14440058608868f203c05485eb07fe2a740d2859286531fdc190c2610fa50c7e2be87f707d60fc41ff880301521fec0b3821f001e04c218ac14911290b665d38678848f12fc2a985e281bb0e7402c85fd0c2e17cc2f182fd068e1534088896d049a036406e88650ce5050629c8140846f0fac1fa836e83c312f42c983b6830308ac4914001846e00020b1c6170bfa08fc1488241048e062c4e2818106922324066826904aa04dc47b8a6503c20e741d182d902c6163c35080110bfe107a0b1c2d9135a058c00885ff083e114a16cc5770aca004216bc46f088e129a0efc2d9096e13f40d6c2f909e504ee20c8329089e0adc1e3413588260c0a098c24d042201fc5ce8368801f034403c8131001e04ec09a8240801f04c40078135817a1f0c0ef400f826a04c400780d101c609044b080f701f6011420d87c3007206043ae413b84a209540ad8502826326ec3f8400f9376034403780e3000a02ac09880f701f6014c18f83150642106c007825509ba04ec05085e109821fc401c84d30f861dbc02f400f801e01e42ed81ad014204ec128413180de04c42a84231870e0d9a114c68305350506027841d05ad03ce2f58aa0819f1a545c183dc815308a4067821f034a10541f58371015217a434d810b0c15033e114860301aa264c11880f3147e033c16540f3846208a40a0860301aa0c0c079899318020b22118c22901720c0a0a0c2310452035407f804f0092087c0d081a5028201fa1b8c2310452180c06a8413043e06840d2836f0f3e01fc1a98141828201d4567436f80920da60ac80fe8463059c11440a98452180c06a89930eda095c4f58bdb03420c0c20a80750152316439c40a98606104c06a83a101520284621813b086208c4117c841022108a6114850506d222f42958539100621f42f4836f045e0dec427869b06e10dee0bb820286e308bc4b88c590092056413c873686df2fb430588a907d60a821b4c80306d2069411785fd038e22dc4b88c3f15da049439b43698b3e08a41b4822f00ee013c4dd81251076060c1204229845e25c40248803045226621b4c22f0bfa0da40ce88b7187e20c4401436998b203f439b422f909e2304071822f007202f439f8240845f213c4f280bd0f8622a205dc0bb0ff6060c18240bb817622244ac8c590e1e08b44b882290ff502ee42387c310f608bc38780bb18ad08be42387c310f602f448b4203845a08bc4b841cf833a05e40e741e780862a9a085c5050a1a144428488851102042c4e887fa8217042c0c387fa8217012402182030e1e25c4444884706de) (ReplayFast.packedGroup 6 0x2ac11d8014825f215c10087cd0182052434d883f04fa062c11288b104c610f43e187ab11ba03f412d88270bfa27940548c590146005600a8797045a28bc37d8219025d089642b818b048202f410e40c190ae030413187ab040f0e5c10340c1844a22c442b87c311ba08bc42b826301821eaa117c85704c61eac1008875052a060c12d882701520d444dd83f10c1625c403985051211089642b82250439077625f81dc844b215c20c82a118d9080610087ab04c6215a10ec2630f55015e02b800a841b034c1a942078d9223a2100c82f001507d60fa800a83c320c40054185830a002a0eac2c7078506de40980a90fb106be19c800a8337089400541278bc20de40934197853e002a0c7ca47001506260cd800a82af1a044a3406b936629b202ac00b02ae047c4bb87af00d60a442b480550c8d055e35087af023f00bc3ca411b89be1e5206fc7111226139430582f1061902560d2852718050156223805480b315d4005405588a6327a015c5e50bce17a42f580df0f5e1e8c01587ab096e01543d6869f10e21e5404a879b00b21e841cc8381193e15c40c44095896e1a7c438861709fa1b6404a8571193d01662f387af0c2e1a7c2f485eb0f46063c08d83a70b8e0bfc19087a705a20164589411b886a10f459b878a80b31bdc36e84c504c2155c0ab878c80ab1e542f4802b0f56179c3d78055023e1a2202ac05900561eac2f587a30bce1ebc2f485c50bba12f43ca818f1106015423184870f162d3453681a5032d015602c87a10bd2179c3d785eb0f4600ac3d585dd031e10ec441879504d21e9c25b85c90bca0154556879304fe033c1688a6d041a1e6a02cc02b0f5617ac3d185e70f5e17a408d85dd00b2063e3518471035d01662f485eb0f4600ac3d5862b0bce1ebc02c811b097a273c0c7879b0f161e542e285e504da0984231878d00aa065e31f8866831f0e6443f81b714b6103406c81c5065d046e2f387af0bd200ac3d5811f14d900ae3ca802b0de5021e4d8800a8057063c53685e70f5e17a42f587a30056046c3d085f10cbe0a9c3c9879504fe0a5c2e285cb034a021c31f87a7128a048c120873d139e1b540ea816c8237179c3d782a70f261e5413f87ff02361e6c2f587a30bd2171c2e282610f1a069431f81970a521e9c09182d1063d063e2f48757007f2d3c3c6402b82361e6c2f587a30bce1ebc06f85e90b8e17942ee85e104d21e9c0158055007e1e5434c818f0eae19cc15d878d0b0613c4350821d07be1eb410382d11645063e2f48795031e1db4344418f8bce1ebc3ff85e50bd217ac3d1802b00aa03640c784b5032e29b20c7c5e9097a17ac3d180d90ec6179c3d787ff0bca00ac02a87950d3200fc13485e10bba046c2e283df07d6081c0c783fb0d12065e4a28c02831f1ffc15387950f4e1e6c2cf84ed0cd2150c3508c5715da1eb4051850f046501562f085dd08b20db461a403f8bd61e8c2f485e70f5e17740158597031e138c3ca80550236179434484bd0ec617842ee894518ae300c46284b508460f7a015c5e9097a09a42ee811b0f36167c2f587a30bce1ebc2f2847100561e5402a8763031e0f6c129831d052e199c2768543128a00fc62b81c9047a2d34462821904f61e2c34e87a0831f179412b40558bd618fc3d1402b8bd2179c3d785eb0f4611dc23c84710bc2046c2f2845900560d1c06c83e508460164059822f12b500ae2f481a50f1a17ac3d185e70f5e11e40d5807f04de11dc64f811b0f3611c41bb86970806118c13487a70bc201540c780c505c600ac00d8240831f17a408d879b080609a43d380df0b9217143d0818f0f5a2c94005402b818a0f14015843508ae05bc24187ad0e1a08020c7c6970876156c31787430dea1c545298c2b1515046e2f387af0bd61e8c2f485e5023629b20b5c18f0015046e17b81a5039e149c18e83410c7e300c59a876281bf17ac3d185e901be1eac28a85850a422a043d340df8bd61e8c2f387af0bd212dc06f82f70f36146c29287a7010e1e3206fc5e70f5e17a430088bf0f4e14743c6407b8a0a29d2017c02f077619340058a6d04b61e440c18b530482031405989cf108a067449787ab0456072c0e4853900a201c403782b304a228bc30180de805f01ec1f583bb0c9a00bc22b844f0632288c47a840307321e6c0e2825b0f22180c2f184bf139e046c0cb402f94ba00bc3d583eb077605ac47a840307321e6c470817904b61e44301819d187e04120b5c07b005e05ac3d5417b9386002a0b5c6a5016327a4005407b8d121eb401787ab00f60fac1dd864d01621e9c12d879102d6052c1cc86030786273c4c186c882d714d41f582db05ca0b843cd886100ea100c301892b128211b406c8c9f0ec605ec36f40b189be00bc3d5800b04560eec058816b10c102c601787ab001608ac1dd80b102d714e40c18241039606744e740b18c060eec1cc802f0f5602c4005822b0aae01ec26183eb0c9a01d44a081e1104a060c48182d7048207e4142824d139e05ac34241e187d601ec3cd84030c060eec03a8941125611b4005860307760e640c182d707862ec412689cf089a091c64f40b180f61424257860f005e1eac1f586830776179c05886310e7a1d0c12d874b0e2a1e4426384c502de0b3c12089cf033a052c3018253187e0a5c082865300ea2ee20a5c3eb10c2096447a814a805f)))) (q (q (ReplayFast.packedGroup 6 0x1a7c49885c281130f5c2f14037959e28fc23183911755009e3ea8a6d001e0014018803d01721cac05e87e30f86035c02980b50162028c00d85e9004e1fa43d284b901121f742c6891d05e600dc04581390f2e1fbc21a886e81170fc437886fd150a182c064869b06d102261e4825907e20f3463383b6804f00141e4825914da00f405e87e307e21f54007803101721cac3e180d700a6028c00d85e90986142402287dd12f2025c1c48325004e0bbc30586750d3605640a940538bfa01fc0d3831c808b0fc406b85fd02bd00f600287d514da0b14018c00f1192137405580cd01ae176c07d87c3047e02843f18117078210ac0de8110803700142f487d514da003c1318031007a1f7400d807507922b3c15487c304e6035a00dca6d0062006c57387e5000a29b43ea800f006200f42c687dd003606642f4872b00a605a4045808f0482028c05e80e90fc61f0c18480d70fd217f448e8255006e011408786a300650116330842c807b01145ce81a70e55006e0b0801b0e5500c63ea8a6d006217f406b87c305da1f8a018c7d514da095c12980e907ba00f402280310e560594120403d800a1fa42848a6d0faa095c0768253043e1f942f487dd0a0e0fdc11480d7063a023c046860b18ce19d41db85c10cce1a6c01940318faa29b40078045173a1cac3588bf8800b1f54536800f0a0600f40028031173a06ac1758253068e1cac10a8599062e13ca018c005007a0bfc3ea850314da30041a3872b10aa06a406480d504a61f9414b85eb0112028c05e80b50fc602c41f883930f86035c41e81df077202041db87d70d3209f427d865b0cce0cc40a4843d17561e5c23486f10df61bf435c8a85057e086c01840898faa29b460082c4800b29b400280e6807b1f54536800f007a060c600808901cf02e416240898a060d1c39588550352035407382530fca0be41ee85eb09e6022410a81d083071f54281810104f203fc05e80b9068e1cac06a87e30ed206a417c87c309e6035c044865f0f4a2fdc574897f03da0e945b3833b05d100f6536803d00a6006c573403d8faa140c536800f00e200f404683db026e0c0c06682f9068e1cac0d4877704a613cc1ee80890a860acc2d4818287bb1e9412043db815603a41e8c8550e550a1e14380d6873b1e04229844716ba1404322415582aa02c2056c2db0b1602b41ce8b96879710540d7c52d035d0f1622880b086ef0cd408080fb009223aa0c4c1a703ae2ba206bc0d710b501860c4806086e30a044ce436193b20a22058c7b901621f1413182610f1604bc3d84289817a098c4e741af8a4e013c0e786ad10d105ee05c8043020102c63dc82610f621f0c3e880b104c61e2c4de852f034a25c40e3806f00920494147873281631ee412d80b082af08ac16140b181621f3c04387b90f6a02c43e787c30fa2098c3c588c904de05ec1bb40b181620ff43dc868f04c61e2c2f487c30fa2098412d87b10f6a319c30589bb0f9a1424085810503161f22058c7b9137a02c412c87c70f72098c3c587c30fa217f40ab841d035e142428987c910961ec20d7c7b907e21a3c4c241578f720fc434785e9153a1efa058c7b90d1e17a405883610f7d02c63dc82630f160f244de80a9001e059c0f2821e8137085419a406186e202c41c38645035e25dc30c83c500be018404d828910a6179c1fe8156878f0e1c0bd81fb97b608fa04dc371070e19141e2805f00c2186430d897701621f6404d822b03f50f161b883870c8a186430d89770162115c04d43758a1612bc1848bd106e90efe054881e8777098c3cd420b858e135a0adc20b02b607e21dbc0150fd90de60098378876714d436f4027877a009c2d042d58a06037447c82d5118a30621d6c5090a2a053410e43ab837a20b21d1c3fd128d0e860c8820309b10e7e1c3823e872f06f411e4395832203043f4438f818a05ac121438182d605f4199437980220024131876286ef05ac399436386c6214a1bac2d108b50dae0be82b680170dac0054187830e002a0f3c1e7001506060c0800a83f707ec005436d9632002a0c9c19300150c8e191800a829b0534005435186ea002a02ec05d00150d0638f800a80e701cc00543398f06002a197cb0500150c863a2800a863f20540054125824a002a0eec1dd00150486090800a86332a5c00543139206002a151c2a300150c36477800a85cb1aa400542e39456002a065c0cb00150b5e189800a85773264005429f92fa002a14ac5d300150a46571800a851f2bb4005428b919a002a142cc27001509fe21b800a84df26bc005426d938e002a126c9d10015075e0eb800a83d307a400542238446002a0f6c1ed001507be0f7800a83e707cc00541eb83d6002a0edc1db001507e60fc800a80b7016c005423b8af6002a0fbc1f7001507f60fe800a8467158c00541f183e2002a01ac035001505de0bb800a82fb05f4005422b8456002a117c28b00150896147800a843b215c63d801584020052103c38f006508065a9800a837b0a1400541839196002a00ac857002a0874097c0bd01bf0904060c1830015005609788cf10ae08043e680c102921a6c41f827d1162098c21e87c30f56237412d8207104e17f4054897106a231641e48049002a09040b78a43016e03340e388850eda03dc0cc81bd04b212ec257809301be1b2c264401584c61eac05485fd0146) (q (ReplayFast.packedGroup 6 0x8443ac404b8096076c1a0810904ed086e0a38afe843302fc0578738841f118c04b82b9109d056e0ad8252840b08cc09e412980b22bfa08ac11508bd031e08a80c680c7045403140b1825202c20efc4550161015e02b80b08233046405840bf817e02c2057c0af016102d605a80b082130424058411d823a02c20ecc64d0901074632682b2839f1934353410d8c9a04320e3c64d0b350716326847e81af19a406b41af8cda035a0d1c66f01ad062623a80d6830b165406b41838556035a0c0c2ad01ad05fe15780d682ef164406b41758b12035a0b9c4b701ad059633280d682c3199c06b415f854e035a0a9c65901ad053e29780d6828f188406b41458c3e035a09dc5fb01ad04b62fe80d68257188c06b41278c2e035a077c33d01dd00a628180288243107419441178bce28da088c17f0311042e085858c821f107419841038a6a0512075c22b024103760628c568187177c06e40ad84c6019a046c409011900161308004814b002c426402d90260bd4426827b010200b412f879481030894058402d8cee179c2218ab50efa1cf4423874b009e00b4427841501020ff40ba8a7510ae141428480a50a5a073c3568bdb049e2f9c38d4081882a19dc0658857015a149c0e78775035e2f6c5e081a3010102b6307824905b100b602786770bce00b41c983f1083a2d8c3bd82cf0622215a045c37f0bae0a4c05e80c3016603143ca873900ce27640ce80eb187e236c081808b0516211c056885281d7175c2ee819d145e09c434240ad8f2a1014058851b04f6185c42c814704be29d442b88130bd20532045c5d70732102c06d810f12721af407580c50e72022c46d80ac821f071406f81038bae177414980b30e7206745178bf900fe01340f040eb88160e6406d837f0bae177449c86bd0526031439c819d145e091c5fc827101d60acc03f844d08e2196404140ad815a1e5412f881311c61af44f280c506fe260c39c40ad815a184a076c1b308ba04b453640eb8bbe2bfc2148a3a80a721644278853108e0e4c4dc83f105a20bcc029830705361b8c3168bcc815b049c05640e9829e02c2073c46f01ad036e30180db08e60f8a03bc68f0d321a6c4688061119d00e635080d680170c2c53c81d90016035c01c8c5901d603f43ae404b845e02c201cca79115a098c3d0800b01ae00e4074804b043a039c18585e9015203ac3ae818503020a6c43d404b915a098c3d0803901d206cc00580d70b3e096c40e80eb0eba017c16b80b9095225c40258077050903ae2fe8177033a08b461f807281d30c2c074821d0016035c05480cd12e208dc63340e98a1217a400580d701ce096c40e80a9019a25c411b860a81cf1a6c3478061116500e613187a10016035c185852f034a25c40e3806f00920a3c092875c8017193401c862b00be1a9c07480390c56193402f86a70b3e1204073800a807322cc1308204801718ac02f864d0d4e098412d82630fc62074017803918b208ac29a820f01fa002c31440e986f60272073c1bd043a017c35180d704c60c8c01740cf8d46035a050c13b082e0b6c1c285330f6e281c164856d0bc2022a04cc6bf0c61025e23880d68097107402581590201024e06a885481230dac1c083c2811b098c423408b889a284a044c34d10b100a61298255035600a2040c33508262352034c09d10a50186352806080a712bc28582d1166500f61dd8846806f0d0c427403182061f62013c0c30161006e3ec800594da0014007c2bb0161001600283eb0faa29b4131800f00360f24209841501aa0aa421e87dd0f86035c42087d704fa009c3f482d10062172406783ce80631a6c05b4027801e0014536801b082a1f5413183c905521f0c06b802708261a6c1f589850061006e536801b0fc602f4120839500361f8c536800508321a6c20d87dd0fca17ac05b401b94da006c34783ce80371f0c06b87e50bd6003c00283eb14da006c20e80270c1500c626189c500620e541204031815603ac1e840278fba146c2c685210fd218041db401b8faa1f0c06b85fd074e1f940028a6d083e006c26e80270a0a142428687e9076e271413f872a804f17ac5338004803710f40a487c301ae0e4c2f5800f000a0fac3ea8a6d107a012c00d848906e6009c3a1860b107a012c2828777064e23f4018892d0fae0dc41e740318a0a1ddc15b8240804f1bd41d789ab0c15006e025843d072617ac385890b00d20ebc30580a3059e1414193838901260edc13c836507ba1fa2007c00507d61f54536826304b61d7c178800f0fca096417c85eb0a060bfc20e841b0d3605243f187c3087a035c41e8081004e1f5c00d87ef05ae29b2013c2f110820ee406484f7150a2ab437e893280370a0c21e8393029218445be80cf15a6121c39e87490e8e11a437e86b90e1a2a1424480c901320d2c12a86c7052e1bb40b9812b057d003e00283eb0faa29b420784130c06087c20a816707a60f543f1869b029210f43ee807509de0a5c3e184f708b2035c55687d704fa2e7c3f78b7d0e921d1c35c870d057e0c542448219076e0dcc2e0865911ed00163ea8a6d001e00142f48031003600f405180bd016a02e43f180b10e561f0c06b85fd00a601c401387e5043e059c06a8169054e23ec07f85cd0fae0cd404880930d3610f41fe803701120f8c1c883b10dea1d0c1b8860b158a1fbc2828509076e) (ReplayFast.packedGroup 6 0xc4c1208289033a014415181e910c630fa005c07700160d8c03488cf18e60014065814d06ae2202055c0a9000901a663980ab017201a40bf8363001600142cf80a900e617ac1f881c1067d02e61b180ab0016059c45c83f100fa1d5c00240ab91a20e1c0688363017202ac197873081a30e7c46840b58bd617b40548828813f104c0c482bc80bf02d412240438086027400283870d9224ec1448ad10689010e02180048093009c040823e808702741a68c710086012405e8241015210644438771013e058a028c1790b7901261a6841b008731c41508004807b007401985bf084a07140b0402f84c600ba01ac5c70b92017c1688ba08043025c09d80d68027025c09d82dc80232c841ff879a8013111420c80bd0012004c00882cb03a900761ad806103b6007401a85a90b5615142d785ad0182072c0e982130216008419a803d016a03d41b38aa2807b00d42d485af03b601841ad85450182072c10981d3003a16ac2d6803d0216012403f8335004209140408aa3084a10a4213803301a203c40b981d7036205940b485e2807b042c0e98923060a010c5db80e4806b08cc028801d03b601840a080c1006a16dc0678923023500d60a081db00c20d6c11980c101f6248c028801d006a046c0d184250079046e1ad85ef004202943e188470a22047207dc22b03b500d60ed822b00690396480891c806b0394030835b03b608cc060814100a200742ab892301f614142d98535006a066410881b10bd231c4010801302360294212842901ae00cc09d83eb0c161a3c429884707ce213a07dc0510282076c030835b04660304491807501ca00742e081cb03a60dcc246838b092e0844021807f036204fc0b4801301f60f8422280a30bee029448e805304b61b4c40f8375104500d607281410466014400e81db06b616cc29c8035039200f4212803301ea0902072c1410466014400e81db06b6018424880e5066a14142da85390a6a00d42f480210236068c1088bd90391050600e810a8237029404e811d108d042e056811a81cb054424e80e480a308cc02840d1815a047c2f383eb083210740528069013a050c5f5884680a3076c295835b01a2033c0b6828700a20024008834681a3076c1bd806106b608ac295801d0282072c0cf80ad004201a404e879510b200b45ed824480431114010817080a3033c0b68287029e014201ecb270043096c57f401d83b6050400e822b037d00761bd81db0bd206ec0308021011205041ad8557086a0d8c284814b02aa10a4222822b014a03442c185a90b56072c0d0801d021a1c740968713035e29040bf81050079034605280d103860274085414b895e14242f480610112155c2a485450a8e070c30380d10c1e18bc3a18715098a046416780a50296030c53e40d1819e03420e1c98d04ce03420ddc02106b610940dd41bf8a5606940e541bb846605561bc8afe828303040ed411982861f0c305810b88021e52010c1db02160304010410b82aa0a840ed402182aa00840ed835b086a02940a680a907e217ac1e4806104b2050408580bb05e60474067818102320ddc231885082ab00840ed80a90bd60d6c030848b0932106420e80a510d6042c05d80c1023204760a18bec823302a42ab812d030205fc03f89fb009229540e981c90b52066406b83e7028e051464740d1825a035a010c1db01520f2421a80d113f61d5c12c81410176046408e849b092e126420c80a500421f8403f8ab1025a068406680f10f86093c0e44021815202941c983f70eae155c0248a5504f200840e981c90b5206640d183e700d100860b7802102f225ec398411d8232076c06889fb023a0cd403f838b009219c401985b103e6074a08ec1db02321d5c05483c904b2050405d83f7021617ac03081a114ae047422280a50c1619d40a1812d035d050e3e1829c823b076c0d0811901a227ec08e81550b5616c40a14155806616cc2d68143839607ac10b411d83b60d6c030815505422a8a08cc1db0eae02a41e48259028202ec1fb810b0bd60d6c21280f784660a545028afe81a3076c05485eb086a01e40a880d104a21fd41a980bb05e60fdc0df83c5014a03dc0a1846309162e8c051837681ef047408c80f7037609120dfc0d102a20d6c03081bf091610640e88142837f076c06887f504a2054403c835b00c20ddc5f481c3037e08dc0a1848f045d08de21580bd154508be03c848d031217042a2810c845b0fac114c5e704cd076e0028a6d06b61f6422e837b0466214c57f851d084a10a42138445014a076c114860b0bce17a406782868453018442c86750cee04b414381af0bc6035c0c082fd05f616b419a824102d223fc019422584d223da0edc3eb07e20c3c42741d78066050c20c811d03a310ac551416d829e17740a3814500a30b242604007800e215c33f88470a4202f43ca808d16d9001e14980bd045605b40ce8007040207241298c3f00a201c40e8416d845606741498007017a1764301816d03b6075c0e4805100de07444c040ed90ae018442c40d990a61a2c30589a3158a17b44278813073203b43ec876d01ba036439c824f11f2022c120410790a6156c345851b001a0ffc168860b13462b142e385c90bda213c08388130e321c5435b874318963034051827b026a0914536824f034a18fa058c0570161042609e838507160e0c17c807f15fe))) (q (q (ReplayFast.packedGroup 6 0x57c0de829103f5005e13287ee801304b41b08240800300741318001003a00a400480170f2204b406080c300d2090400f8289033a28bc4c989d9187e025c009840b09c607840268a63011e03e4019815311f100260008419005202f446b867d078204040048335093e12440a281850346035c40d821118be1c9c0f881c8802f096c00e4001805200040308015003a0294131805500161a6402280290002007413180550072049c00b825b133e008c0104017801600a400e80a50002098c02a8061002a005c1f88aab1351005e1c3835112863082000c01d014a098c014800b0076000407d868f021600ac00b8015018201bc00f871b0efa0eea00bc001003a0294131800b005200ec085859f018201bc00f807300fe005c04080e900ae0c640fe81f5017e02bc13a854b0ec6327c02581df022602c200bc26301f600ac2ad85150d1e0a0c22189a70c6e0fac008873d0e86013404a89130e2a072425784c503320b3c27282f100c900060058029003a00ec00083c9015231ba000c03b079202a404b813b08261aec052868f006a033c00a85150ab601dc14184430c6e1d0c37a87150582096c3b2895f002e205c00085e900a500061e480a9012e04ec20986bb00ee0a0c347855b088618dc3a1825b0dea1c5428a82c10eca005c40b895f0366182c02984af13f2131416983a9007a20445ca80990472000201ec3c90152025c09d84130d76257c1cb40358d1e0f240548413012e029402c8015045601b403b84430da6146c1ff877d0bd200d42ab803c80db0e1407282c280b31a3c05285150ab601641ff8077088600d43be4059812e04ec20986bb079202a412d895f102e025c08780590276104c1e480a90046177c0a3814507c62c9c036837d006500ee052803b0cea033c00a8079192e0d0a03cc773008b325c054403b814a098c01d80fb0686027c13184de8077029403c80a9014e036c00a803b110e03040a68cdd0089036e0548699192d029e054809f87e217ac347809b875a182a03cc07918e100ee115841d070a00ec161407995561a3c3be8079002a032c36940798a2a05845ac40778182017e040805e80df05fc56c401f825a007a010c0610072049c09d80970826026c01081af08a608544868907040d018e28a816080b3025c09d812b004203c40d74053812e013c20e852707960bdc35781d302f6027c3b040238276025c01081af042a2434158813f06a5007600e88590072052a00ec029003a03045db810b01ba090406180230166022c009840b01b629f439c8073068e014407c812480470374120812d13b202cc39c401f834201da00ec02900160164060802310ae25ac0678053021604b400f8847070a055c082801d031205fc12a8133094d007e0a684af075a04b405287950802029c06780c108860bfc168804500ea0ed442786f7012e05041cb82410dba310c06384c50032007c2ab8957145207e2029c02310ae033c014896b0016029402c80c1088618ac0d98923108e146c16883ff00b60e5c570882d04f6184431a8557007a12bc03a806305e60f241c98053075e0dcc37886250b7d018e0d9805b109e06dc09d8097082608d412080a3076a1adc0ff85d480b717ac2f681b68047002c01480a500b206cc083855b0a2a1a2c0b08847109e03243ca80a9036e17b43058079009e104404b813b018218ac00581d30392018c293823100e201bc0ac836f0ce206c4251802300b605a44c78aa307b2051c2f140c98d1614542ad8443014e100430585c50b9228c43174083909e06cc05481b7021e17b4305806300f301cc0a8820c80c7013c060844303a6072429384f9095e018c13d83ab0c6e184411a87430e5e1c541d484c480c70d440fb806303e9016601480c1010209143648218807b05cc18f40298052006a004c44d001100a613080288077007414a80e7094100a6005851d08ba29b4096803b109e00a401c80cf10b2215c0b0803d014900a622e812d14da00a401ec419017a090409b80cd012100a622e8a6d007600a41e388588077025c20981308053002c28e811d014a110c427816110ae0fc41c985eb0c5629b422e803b0052107442382d1075e1bc437e8913007a016425782f312f606d42724059825a05cc08480d70466016410d403d8312039c249820f02e604f402c80f68053215c42785eb001600f425084a501060dcc1c2833500a600a201ec18901ce00f44238385025203d419a403d88c6213c1f883930bd604b416883af0de21bf4107865702e603240d68bdb026d00ee28e80a50886213c0b0885707e20e4c22e8a6d03b600ec20e848b108e04240228c2b12f500ee28e80a5109e058442b862b007a042403c803b108d01e61c28079024205dc09e403b808a30ac01d4109825a05cc06b81a3028e05fc084403d825a0624073848d0922066c551813d007a0d740bb815b02e505861f885eb067d052e1c3839c828305140ba802081a30a04416407980f20342098c21f0606059c5678bdb02fe06a40988074813700e409380970042129404d81ae82531074196411d801e29b208dc5eb109d03ee02a87ac81eb05dc10281290279012e095804a81e308540c1807e81cb007425040d18312048201ec03d0955002e005885280c70d7c03140b981b6041203bc18104a500a60c0802880170014060800b048202f41b140698182) (ReplayFast.packedGroup 6 0x28400040d7867a000206ac3b3000103461d08000819b044400040cb84060002064c191000102fe1b680008177064c00040b9832e000205bc0ef000102d64bf80008163065400040ab830e0002012c0250001029e1048000813f040c000409d81fa000204dc24b0001026614c8000812b0b9c000405d80ba0002048c9c50001023e2948000810b0d64000408384d2000203fc4ff000101e629f800080ef03ac000406d831e0002035cb670001019e172800080cb0b8c000406388d6000202dc9db00010166375800080af06340004055849a0002029c9530001014626b8000809b14cc000404b85be0002024c23b0001011e1708000808b1344000404389aa0002020c4d9000100f626d8000807312e4000403386920002015c37b000100a629a8000804f14dc00040238642000200fc0ad003e008c41c401f823e1e5400f86888047000405e82690a5228340c580fd122e082a00fc0010322053c1348529141a0ce414f830d02aa051c1cd8b8912fe0b1a005c00103221572000c023003e0004013804304c60a0c0a4843f023e247c3a3870d006602ac000809d004e007c021843f0292002c141891f0e8e1c34019825b103e0e642f3826b102e098c08f80290c5602f40f18b9706aa045421587db12aa1f52011c02b00460292015c039007a007c000800b017a0f1c097802b003622ac28e884f07ea08a201ec0391026097405e80df0fb100e601180390f4200f404381b8807b008c01c801f11061e8408580010bce002c45982650fc60eb41334039821600e442c808714d900e600f8001023e101c2f3800b14da030412080dd016629d43bd87390a0a25ac02840278002009c31580430063021c1e38a6c804f00c401180a5004e04bc00240318072009e01180a5003e00c406080270102090a01cc02f000100ce00f80010d021212015c00100862162014c41b081e21f2011c01f0002002c1d380230bce1a041fe89470051008e0118001074e007c00583370055008e00f80010cf6002c2f383a2803f00cc052801f001e1e14011402d82d602fc1214023803e00042f3800b006602743ec8077023e100401180ed0cee026c08540238002007c019809d0fb201dc08f81170015007e00085e70066027400580a50072007c1e381430046002c01684af00660294000809d0072007c22e83c710b2110c0a1851d0bce104c09a80d5043e2f6c0cc81a7066a1df407f8847173a00f4239803b159e2ad41788a60805b00cc0528001013a00e400f845d078e050c00585e7001a008e42783f1128d007e01c8033014a00042f3809d00161f6400f83b701da19dc011401f807200cc052800b000202742cf867f0a2a2d5400f81cf0c1e110c083855b00c6211c31780a9109e020c39e802d08c61d2c1a88b3d079500f60b3821f054a079201cc033014a000408f809d001600e408b80ec807300cc0528001023e179c04e800b0c5600e43ec810b075a046201cc033014a000433b84010bce251c0054033800200e433b8033001614742f38a67006600f4020843504c202f400080390cee00cc22e823f048209ec0b7838101222ad41e180cd0e860b3c09b8715132e140a020c0bd12520244120403d8f0a00ca01cc001008621641c38033036608fc05e8a6c8067006c0978001023e00cc00585e70cfe145401c860f0ab6080401e81230ef6098c085873d0e860fe438a884f018209040ae808b05a900f6024803b8506034201cc00100860082019c033000a1f64019c12f0216000408f8263076e00cc000803b007a047c42783f9029a00e4000403d882e0e6406080b88077042c1db8033029a000408f808d007319dc2f38aa1001500d614487388067000402180ec805700041db809d0fb2000404e802b023e1a042f3800b04be204c1d682b48057000434085e70046002a014c001013a1f64010c08710b1007e5aa8858801b04d410f81a917b5000e131806a800300040438002800300841318003001a1eb40978003001a1eb405a802100021a6c005801f002a032c05b8886803f0294000800d0f5a000c01083fd016a1a6c4d3800a801b008400180010016003400f8015005600a4085879b0a7201a2015c12f021600ac135401f802a0294060822b003e00a4085879b025a041429c817f00a2074c12a8047182900a606580bb0da5007e12d80c1087608ac34a877d0bd22c4c0df86f50f221d0c3748076801b008400086950006002c28a800d02160304015801f056a0904004828900de067403f81e104d60102006c0c100ee00345db80a4801b096c28a855b14ee0efc05483fd001a0c0463386d306e60bdc0278527082a0caa010c0030002002c42c8021005200540198509029a019a014c8590016000400180210052101c28a80d8805300040058003014a00a401983ad015900ce00a84070d1a02b44c2814c8053002c0648081062500863ca8021025e0292010c1b300b621643468021002a008e065877d108d00861fe81b300b61a344d34003804200143ca83c7000600860718a6c80070014001800100161f6442c87950a3a1a3404280bd1156213c1fa89a0800720e40028002803b059c037818101e5000e09680a50002002c01887d910b21e54001801d1059000e28e83fd0d1a210c3b5861116fa0a043a1860b00061bd42e485eb108e294c42780a301aa105409b401d8256)) (q (ReplayFast.packedGroup 5 0xfac008822100ae031a009c00b14da030411e8081001e000c04482630dde1a3c00a8009014a2df43a186f50886037c0518017076900260058a6d0182042c0078007003e002403a8012802b002c00780030112098c53680c1047a1bbc04080df01461a3c52f87430dea0054052888312ca005e03e82cf00ce1eaa00ac00b001e000c0448a6d021617a400f806910ba01ea007c0070f2a003c53680ad025a005c0528401001614342f48087067e2162007c795000e215c53680ad025a037c00b800f019e015403380770032089a007ca6d0f2a02b4003812d002e029442b8015001e101c060823d04de019c1d58859059e1a345c2401781be030c01a808b0169001e08f826314da002c00b88570cfe047c003828d0149001e056801f01be001c01a401794da005c017859f004603b408f80a5004a19dc2008067059e2e1405c882c804b167c00a800f80660204007402394da008c0438088804729b431581d90182027c005859f002a00ac033822b00ee16ec1a7810d004601c40e6831b0719005e017800b002e018442c8677023e02840468517108d005e08f802d0052009400b4029805200961c38024805b29b4315802983b2002c2cf8015005601dc03380c10456019402380d50b760e34038810c8047008c0054011811a00443d04025804a24ec1c780da8047084c086401f818202c400f85d90bba13a200fc0c1014d003e01f8039005a0b32006c0c900560134031803d00820b1a005c0bf0052003c02d804b0036318c028800b014a02440258023019202e410e801f04820c1401d868b014600341ff83f10e1e024c43e400d80160294221806d0096006c130860b001a046a036c3fd15ea24f2028c07f0122020c064809b060a08f402881ed122a0b1a007c00f00b700a45368503034a02cc06f80791655012e06b804f013101261ff82288083012c0b5803c807f02bc03640299072042c047808301820144014800b012a02740cf82c703ce07bc11e402981820212005c0290015009606580bb004a0342014c0c90106032c05d8041004b032c01283871276192416383bd04d900560148014803f228c1db88a301c1002e00f803f001602cc0648bb716d21fba01fc03f008b02f40648240807f011402d8083007e05f40d480488167140c05b404983ba012202dc083028e0e6c47b403f806a037c071803e806b031401a404980b605540248040808b008c00580b301ae02f404888ab0036090417c88a302fa0ccc06c80dd008a08b41e140b381c6047a01ac0b30069038e00582650a0602dc00d40dd8a06020c27584c10356153c0e34001979e000206dc9010001036611280008143) (ReplayFast.packedGroup 4 0x1180c90172014c01e8007043a004c0008005107220b401f80310e722164066868b00220cfc3088371008a00a400f873d009a213c423874b0076000c14b8034800303241378007043a000434c8009009e00a401940098002096c003821d0026008c638833f07d600a4016801f00a21b4c025801900e6009402080168003001c10e80130192008c0108039067e00a400f804f108e009c017804b044607bc0008042800f032401e8053004600ac00e800f001a001441c8847007e0904018801f0e72036c0518859019a01ac01b80110012011402682cf000e033c00a84a70de21bf4005400f801e006a00ec04700ba019c01f82c6801301240044003803a000a029c05f000501461df800280170024107800a809f02a4001404d866a000a025c0ab0005001e0038226808f02740014045927a0022020c151000500fe0488002807b0c14001403b82ce000a01ccae1000500de0038058806b2c440054033958a002a017c053000500b61fe800880530fc4004402581a6000a011c5e90015007e1ff80088033013c001401781fe000a00ac3b50011004e286800a8023110c004400f8a26002a004c0a5000f0114001ca6d0216037c051800f000e000c044868f018208f413186ef0102005400480a516fa1d0c37a8139006e025c03780730026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480408 : (runProg 6 (evenMask 217) (s2480408,get4 s2480408 0) p2480408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h22 h28 h58 h60 h89 h90 h96 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480408 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4008 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1149 7),(R u60 Z2239 60),(R u121 Z3040 121)⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,Z1510,Z2435,(R u60 Z3270 60)⟩,⟨(R Z598 u92 92),Z1819,Z2645,Z3719⟩,⟨(R u90 Z899 90),Z2050,Z2804,Z3928⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1205 u22 22),(R Z2274 u124 124),(R u121 Z3143 121)⟩,⟨⟨(R Z436 u89 89),Z4128,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1566,Z2482,Z3293⟩,⟨Z698,Z1864,(R u60 Z2664 60),Z3789⟩,⟨Z948,(R u121 Z2106 121),Z2869,Z3951⟩⟩,⟨⟨⟨Z180,Z4063,Z180,Z180⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2347,Z3200⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3386⟩,⟨(R u71 Z751 71),(R u101 Z1896 101),(R Z2698 u124 124),Z3875⟩,⟨Z1003,(R Z2166 u122 122),Z2910,Z3969⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4084,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u60 (R u28 Z1412 28) 60),Z2380,Z3253⟩,⟨Z545,Z1755,Z2615,Z3652⟩,⟨(R u65 Z840 65),Z1957,Z2781,Z3900⟩,⟨(R Z1070 u69 69),Z2218,(R u121 Z2942 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1165 71),(R u60 Z2243 60),(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u71 Z363 71),Z4113,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u90 Z1533 90),Z2461,Z3274⟩,⟨Z635,Z1842,(R u60 Z2649 60),Z3758⟩,⟨(R u90 Z904 90),Z2056,Z2834,Z3938⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,(R u101 Z2310 101),Z3155⟩,⟨⟨Z467,Z4132,Z467,Z467⟩,Z1594,Z2486,(R (R Z3313 u96 96) u124 124)⟩,⟨Z702,Z1868,Z2676,Z3827⟩,⟨Z958,Z2119,Z2886,Z3955⟩⟩,⟨⟨⟨Z184,(R Z4068 u96 96),Z184,Z184⟩,(R u28 Z1346 28),Z2361,(R Z3209 u122 122)⟩,⟨⟨Z493,Z4151,Z493,Z493⟩,(R u101 (R u65 Z1698 65) 101),(R Z2565 u58 58),Z3428⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),(R u101 Z2734 101),Z3879⟩,⟨(R Z1017 u92 92),Z2170,(R u57 Z2921 57),Z3974⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4090,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1447,Z2389,Z3258⟩,⟨Z574,Z1760,Z2620,Z3670⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1974 7) 37),Z2788,Z3908⟩,⟨Z1104,Z2222,(R u60 (R u57 Z3001 57) 60),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1172 71),Z2254,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z368 71),Z4117,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1544 90),Z2465,Z3278⟩,⟨(R Z649 u69 69),Z1849,(R u60 Z2655 60),Z3775⟩,⟨(R u90 Z908 90),Z2064,Z2841,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4053,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1229 u96 96),(R u101 Z2317 101),(R Z3180 u58 58)⟩,⟨⟨Z473,Z4136,Z473,Z473⟩,(R Z1600 u96 96),(R u57 Z2493 57),Z3326⟩,⟨(R u71 Z733 71),(R u37 Z1879 37),Z2683,Z3837⟩,⟨Z969,(R Z2140 u58 58),Z2896,Z3960⟩⟩,⟨⟨⟨Z189,(R Z4072 u96 96),Z189,Z189⟩,(R (R Z1388 u89 89) u92 92),Z2368,Z3233⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,Z1726,Z2583,Z3572⟩,⟨Z791,(R u101 Z1933 101),(R u101 Z2745 101),Z3883⟩,⟨(R Z1021 u92 92),Z2195,(R u57 Z2926 57),Z3979⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4096,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1477,Z2414,Z3262⟩,⟨Z581,Z1765,Z2632,Z3707⟩,⟨Z868,(R u101 (R u71 Z2000 71) 101),Z2793,Z3916⟩,⟨Z1120,(R u60 Z2226 60),(R u57 Z3011 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4039,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,Z2262,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z389 1),Z4121,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1557,Z2473,(R u60 Z3282 60)⟩,⟨Z685,Z1855,Z2660,Z3782⟩,⟨Z917,(R u121 Z2093 121),Z2855,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1254 57),Z2336,Z3186⟩,⟨⟨(R u90 Z480 90),Z4141,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u28 Z1612 28),(R u121 Z2523 121),Z3339⟩,⟨(R u71 Z742 71),(R u101 Z1890 101),Z2692,Z3866⟩,⟨Z997,Z2145,Z2906,(R Z3965 u96 96)⟩⟩,⟨⟨⟨Z288,(R Z4077 u96 96),Z288,Z288⟩,(R Z1393 u89 89),Z2373,Z3241⟩,⟨⟨Z535,Z4161,Z535,Z535⟩,Z1751,(R Z2592 u122 122),Z3615⟩,⟨Z802,(R u101 Z1938 101),Z2758,Z3896⟩,⟨Z1051,Z2211,(R u121 Z2936 121),(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4104,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1499 u89 89),Z2427,Z3266⟩,⟨Z594,Z1813,Z2641,Z3713⟩,⟨(R u90 Z892 90),Z2031,Z2797,Z3923⟩,⟨Z1125,(R u60 Z2233 60),(R u121 Z3036 121),(R Z4004 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4009 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1158 71),(R u60 Z2240 60),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z343 7),Z4109,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1516,Z2456,(R u60 Z3271 60)⟩,⟨Z599,Z1824,Z2646,Z3721⟩,⟨(R u90 Z901 90),Z2051,Z2806,Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1209,(R Z2275 u124 124),(R u121 Z3144 121)⟩,⟨⟨Z440,Z4129,Z440,Z440⟩,Z1590,Z2483,Z3298⟩,⟨Z699,Z1865,(R u60 Z2665 60),Z3791⟩,⟨Z950,(R u121 Z2109 121),Z2880,Z3952⟩⟩,⟨⟨⟨Z181,(R Z4065 u96 96),Z181,Z181⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2348,(R Z3205 u122 122)⟩,⟨⟨(R u90 Z485 90),Z4147,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3388⟩,⟨Z754,(R u101 Z1898 101),(R Z2699 u124 124),Z3876⟩,⟨Z1006,(R Z2167 u122 122),Z2911,Z3970⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4086,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u60 (R u28 Z1413 28) 60),Z2382,Z3254⟩,⟨Z546,Z1756,Z2616,Z3653⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),Z2783,(R Z3902 u22 22)⟩,⟨(R Z1072 u69 69),Z2219,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4013 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1167 71),Z2250,(R (R u60 (R Z3073 u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1534,Z2462,(R u60 Z3275 60)⟩,⟨Z638,Z1843,Z2650,Z3759⟩,⟨(R u90 Z905 90),Z2057,Z2836,Z3939⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,Z1221,(R u101 Z2311 101),Z3158⟩,⟨⟨(R u90 Z469 90),Z4133,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1595,Z2487,(R (R Z3315 u96 96) u124 124)⟩,⟨Z703,Z1869,Z2677,Z3829⟩,⟨Z961,Z2126,Z2887,Z3956⟩⟩,⟨⟨⟨Z185,(R Z4069 u96 96),Z185,Z185⟩,Z1367,Z2362,(R Z3210 u122 122)⟩,⟨⟨Z514,Z4152,Z514,Z514⟩,(R u101 (R u65 Z1703 65) 101),(R Z2567 u58 58),Z3495⟩,⟨Z777,(R u37 Z1906 37),(R u101 Z2736 101),Z3880⟩,⟨(R Z1018 u92 92),Z2191,(R u57 Z2922 57),Z3975⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4091,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1469,Z2392,Z3259⟩,⟨Z576,Z1761,Z2621,Z3689⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1988 71) 101),Z2790,(R Z3909 u96 96)⟩,⟨Z1109,Z2223,(R u60 (R u57 Z3002 57) 60),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4035 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1174 71),Z2256,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z369 71),Z4118,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u90 Z1545 90),Z2466,Z3279⟩,⟨(R Z651 u69 69),Z1851,(R u60 Z2656 60),Z3776⟩,⟨Z909,(R u57 Z2067 57),Z2843,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1232 u96 96),Z2325,(R Z3181 u58 58)⟩,⟨⟨(R u90 Z476 90),Z4138,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1603 u96 96),(R u57 Z2497 57),Z3327⟩,⟨(R u71 Z736 71),(R u37 Z1880 37),Z2685,Z3840⟩,⟨Z970,(R Z2141 u58 58),Z2897,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z190,(R Z4073 u96 96),Z190,Z190⟩,(R (R Z1389 u89 89) u92 92),Z2369,Z3234⟩,⟨⟨Z526,Z4157,Z526,Z526⟩,Z1732,(R Z2588 u122 122),Z3586⟩,⟨Z795,(R u101 Z1934 101),(R u101 Z2746 101),Z3884⟩,⟨(R Z1022 u92 92),Z2198,(R u57 Z2928 57),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4100,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1495 u89 89),Z2415,Z3263⟩,⟨Z583,Z1773,Z2633,Z3708⟩,⟨Z880,Z2011,Z2794,Z3919⟩,⟨Z1121,Z2228,(R u57 Z3012 57),(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1191,Z2264,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1560,Z2474,(R u60 Z3283 60)⟩,⟨Z686,Z1857,(R u60 Z2661 60),Z3784⟩,⟨Z938,(R u121 Z2096 121),Z2856,Z3948⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,(R u90 Z1331 90),Z2341,Z3188⟩,⟨⟨Z481,Z4142,Z481,Z481⟩,(R u28 Z1617 28),(R u121 Z2525 121),Z3382⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),(R Z2694 u124 124),Z3868⟩,⟨Z999,Z2154,Z2907,Z3966⟩⟩,⟨⟨⟨Z289,(R Z4078 u96 96),Z289,Z289⟩,(R u60 (R u28 Z1401 28) 60),Z2374,Z3246⟩,⟨⟨Z538,Z4163,Z538,Z538⟩,Z1752,(R Z2593 u122 122),Z3618⟩,⟨(R Z808 u96 96),(R u101 Z1939 101),Z2764,Z3897⟩,⟨Z1054,Z2214,(R u121 Z2937 121),Z3986⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4105,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1500,Z2430,Z3267⟩,⟨(R Z595 u92 92),Z1814,Z2642,Z3715⟩,⟨Z894,Z2034,Z2798,Z3924⟩,⟨Z1126,Z2234,(R u121 Z3037 121),(R Z4005 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1161 71),Z2241,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u7 Z344 7),Z4110,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u90 Z1531 90),Z2458,Z3272⟩,⟨Z626,Z1830,Z2647,Z3722⟩,⟨Z902,Z2054,Z2811,Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1212,(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨Z447,Z4130,Z447,Z447⟩,Z1591,Z2484,Z3304⟩,⟨Z700,Z1866,(R u60 Z2667 60),Z3823⟩,⟨Z952,Z2112,Z2881,Z3953⟩⟩,⟨⟨⟨Z182,(R Z4066 u96 96),Z182,Z182⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2356,(R Z3206 u122 122)⟩,⟨⟨(R u90 Z486 90),Z4148,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2562 u58 58),Z3390⟩,⟨Z758,(R u101 Z1899 101),(R u101 Z2729 101),Z3877⟩,⟨Z1008,(R Z2168 u122 122),(R u57 Z2919 57),Z3971⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4087,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u60 (R u28 Z1414 28) 60),Z2385,Z3255⟩,⟨(R u28 Z554 28),Z1758,Z2618,Z3658⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1971 7) 37),Z2784,Z3905⟩,⟨(R Z1073 u69 69),Z2220,Z2999,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4015 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1169 71),Z2251,Z3105⟩,⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1535,Z2463,(R u60 Z3276 60)⟩,⟨Z644,Z1845,(R u60 Z2652 60),Z3762⟩,⟨Z906,Z2059,Z2837,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4050 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1224,(R u101 Z2313 101),Z3172⟩,⟨⟨Z470,Z4134,Z470,Z470⟩,Z1597,Z2488,(R (R Z3316 u96 96) u124 124)⟩,⟨Z704,Z1870,Z2679,Z3830⟩,⟨Z964,Z2128,Z2888,Z3958⟩⟩,⟨⟨⟨Z186,(R Z4070 u96 96),Z186,Z186⟩,Z1384,Z2366,Z3211⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R u101 (R u65 Z1704 65) 101),Z2568,Z3501⟩,⟨Z785,(R u37 Z1907 37),(R u101 Z2738 101),Z3881⟩,⟨Z1019,Z2193,(R u57 Z2923 57),Z3976⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4092,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1470,Z2409,Z3260⟩,⟨Z577,Z1762,Z2623,Z3692⟩,⟨(R Z859 u89 89),(R u101 (R u71 Z1997 71) 101),Z2791,(R Z3910 u96 96)⟩,⟨Z1111,Z2224,(R u60 (R u57 Z3003 57) 60),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1175 71),Z2258,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z370 71),Z4119,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1550 u96 96),Z2467,Z3280⟩,⟨Z652,Z1853,(R u60 Z2658 60),Z3778⟩,⟨(R u90 Z910 90),(R u57 Z2070 57),Z2847,(R Z3945 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1248 57),Z2329,(R Z3183 u58 58)⟩,⟨⟨(R u90 Z478 90),Z4139,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u28 Z1607 28),(R u121 Z2516 121),Z3328⟩,⟨(R u71 Z739 71),(R u37 (R Z1888 u5 5) 37),Z2686,Z3854⟩,⟨(R u28 Z972 28),(R Z2143 u58 58),Z2898,Z3963⟩⟩,⟨⟨⟨Z286,(R Z4074 u96 96),Z286,Z286⟩,(R (R Z1390 u89 89) u92 92),Z2370,Z3235⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,Z1749,(R Z2589 u122 122),Z3589⟩,⟨Z797,(R u101 Z1936 101),Z2748,Z3885⟩,⟨Z1023,Z2201,(R (R u57 Z2929 57) u58 58),Z3982⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4102,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1496 u89 89),Z2418,Z3264⟩,⟨Z587,Z1788,Z2636,Z3710⟩,⟨(R (R Z885 u22 22) u26 26),Z2025,Z2795,Z3920⟩,⟨Z1123,(R u60 Z2229 60),(R u57 Z3013 57),(R Z4001 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1200,Z2267,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1562,Z2476,Z3284⟩,⟨Z688,Z1858,(R u60 Z2662 60),Z3786⟩,⟨Z945,(R u121 Z2100 121),Z2858,Z3949⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2342,Z3193⟩,⟨⟨(R u90 Z482 90),Z4143,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u28 Z1618 28),(R u121 Z2529 121),Z3384⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),(R Z2695 u124 124),Z3873⟩,⟨Z1000,Z2161,Z2908,Z3967⟩⟩,⟨⟨⟨Z290,Z4080,Z290,Z290⟩,(R u60 (R u28 Z1403 28) 60),Z2376,Z3247⟩,⟨⟨Z540,Z4164,Z540,Z540⟩,Z1753,Z2594,Z3619⟩,⟨(R Z809 u96 96),(R u101 Z1940 101),Z2770,Z3898⟩,⟨Z1056,Z2216,(R u121 Z2939 121),Z3987⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4106,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1503,Z2432,Z3268⟩,⟨(R Z596 u92 92),Z1817,Z2643,Z3716⟩,⟨(R u90 Z895 90),Z2048,Z2799,Z3926⟩,⟨Z1128,(R u60 Z2235 60),(R u121 Z3038 121),(R Z4006 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4011 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1163 71),(R u60 Z2242 60),(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨(R u71 Z362 71),Z4112,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 Z1532 90),Z2460,Z3273⟩,⟨Z631,Z1839,Z2648,Z3756⟩,⟨Z903,Z2055,Z2833,Z3936⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1215,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨Z453,Z4131,Z453,Z453⟩,Z1592,Z2485,(R (R Z3312 u96 96) u124 124)⟩,⟨Z701,Z1867,Z2674,Z3826⟩,⟨Z954,Z2117,Z2884,Z3954⟩⟩,⟨⟨⟨Z183,(R Z4067 u96 96),Z183,Z183⟩,Z1341,Z2358,(R Z3207 u122 122)⟩,⟨⟨Z488,Z4149,Z488,Z488⟩,(R u101 (R u65 Z1692 65) 101),(R Z2563 u58 58),Z3427⟩,⟨Z771,(R u101 Z1901 101),(R u101 Z2732 101),Z3878⟩,⟨Z1009,(R Z2169 u122 122),(R u57 Z2920 57),Z3972⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4088,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 (R Z1415 u26 26) 28),Z2388,Z3257⟩,⟨Z573,Z1759,Z2619,Z3663⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),Z2786,Z3906⟩,⟨(R Z1075 u69 69),Z2221,(R u60 (R u57 Z3000 57) 60),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4016 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1171 71),Z2253,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1543 90),Z2464,(R u60 Z3277 60)⟩,⟨(R Z647 u69 69),Z1848,Z2653,Z3763⟩,⟨(R u90 Z907 90),Z2060,Z2839,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1227,(R u101 Z2316 101),(R Z3179 u58 58)⟩,⟨⟨(R u90 Z472 90),Z4135,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1598,(R u57 Z2490 57),Z3325⟩,⟨(R u7 Z722 7),(R u37 Z1873 37),Z2680,Z3833⟩,⟨Z966,(R Z2138 u58 58),Z2889,Z3959⟩⟩,⟨⟨⟨Z187,(R Z4071 u96 96),Z187,Z187⟩,Z1385,Z2367,Z3232⟩,⟨⟨Z523,Z4154,Z523,Z523⟩,Z1712,Z2577,Z3550⟩,⟨Z788,(R u101 Z1932 101),(R u101 Z2740 101),Z3882⟩,⟨(R Z1020 u92 92),Z2194,(R u57 Z2924 57),Z3978⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4094,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1475,Z2411,Z3261⟩,⟨Z579,Z1763,Z2630,Z3696⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),Z2792,Z3914⟩,⟨Z1117,Z2225,(R u57 Z3010 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1177,Z2260,(R u121 Z3132 121)⟩,⟨⟨Z386,Z4120,Z386,Z386⟩,Z1553,Z2472,(R u60 Z3281 60)⟩,⟨Z681,Z1854,Z2659,Z3780⟩,⟨Z913,(R u57 Z2074 57),Z2850,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1253 57),Z2335,(R Z3184 u58 58)⟩,⟨⟨Z479,Z4140,Z479,Z479⟩,(R u28 Z1611 28),(R u121 Z2519 121),Z3337⟩,⟨(R u71 Z740 71),(R u101 Z1889 101),Z2689,Z3861⟩,⟨(R u28 Z978 28),Z2144,Z2900,Z3964⟩⟩,⟨⟨⟨Z287,(R Z4075 u96 96),Z287,Z287⟩,(R (R Z1391 u89 89) u92 92),Z2372,Z3236⟩,⟨⟨Z531,Z4160,Z531,Z531⟩,Z1750,(R Z2591 u122 122),Z3613⟩,⟨Z799,(R u101 Z1937 101),Z2753,Z3895⟩,⟨Z1050,Z2207,(R u121 Z2935 121),Z3983⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4103,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1498 u89 89),Z2420,(R u60 Z3265 60)⟩,⟨(R Z593 u92 92),Z1799,Z2639,Z3712⟩,⟨Z891,Z2028,Z2796,Z3922⟩,⟨Z1124,(R u60 Z2231 60),(R u57 Z3014 57),(R (R Z4002 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1202,(R Z2270 u124 124),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z424 65),Z4125,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1563,Z2477,Z3292⟩,⟨Z694,Z1859,Z2663,Z3787⟩,⟨Z947,(R u121 Z2102 121),Z2859,Z3950⟩⟩,⟨⟨⟨Z179,Z4061,Z179,Z179⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2345,Z3194⟩,⟨⟨(R u90 Z483 90),Z4145,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1630,(R u121 Z2532 121),Z3385⟩,⟨(R u71 Z748 71),(R u101 Z1895 101),(R Z2697 u124 124),Z3874⟩,⟨Z1002,(R Z2164 u122 122),Z2909,Z3968⟩⟩,⟨⟨⟨Z293,Z4083,Z293,Z293⟩,(R u60 (R u28 Z1404 28) 60),Z2379,Z3252⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,Z1754,Z2600,Z3645⟩,⟨(R u1 Z814 1),(R u101 Z1941 101),Z2780,Z3899⟩,⟨Z1058,Z2217,(R u121 Z2940 121),Z3988⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4107,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1504,Z2434,(R u60 Z3269 60)⟩,⟨(R Z597 u92 92),Z1818,Z2644,Z3718⟩,⟨Z897,Z2049,Z2800,Z3927⟩,⟨(R u7 Z1139 7),(R u60 Z2237 60),(R u121 Z3039 121),(R Z4007 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480408 ok2480408)
