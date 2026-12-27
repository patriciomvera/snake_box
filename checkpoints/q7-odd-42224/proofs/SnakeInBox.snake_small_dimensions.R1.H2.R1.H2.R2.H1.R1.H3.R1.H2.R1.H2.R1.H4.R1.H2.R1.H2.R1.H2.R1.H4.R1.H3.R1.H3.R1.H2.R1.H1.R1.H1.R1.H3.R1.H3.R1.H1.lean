import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2485851 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102265856147496) (lf 286725) (lf 286725)) (lf 3154468903) (lf 6510288981) (lf 140203706269886)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642742935) (lf 69825498701855) (lf 3227943)) (node (node (lf 1286299) (lf 123159664394326) (lf 1286299) (lf 1286299)) (lf 140200551833775) (lf 7047258153) (lf 3408215)) (node (lf 15302230178) (lf 14027432133) (lf 132507192090855) (lf 12214255623))) (node (node (node (lf 1368199) (lf 100067101294636) (lf 1368199) (lf 1368199)) (lf 35737416622125) (lf 1794139) (lf 3293443)) (node (node (lf 17044108140563) (lf 125357211287616) (lf 17044108140563) (lf 17044108140563)) (lf 1116994424628641944) (lf 1843297) (lf 3375413)) (node (node (lf 10671579287) (lf 138553766936676) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 7449976939) (lf 3375461)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 1085498367919587536) (lf 16107044871))) (node (node (node (lf 92369178402950) (lf 548916) (lf 92369178402950) (lf 92369178402950)) (lf 106114751766697) (lf 68725987057741) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 2031683) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980123805) (lf 6913040483) (lf 3309887)) (node (lf 53328528744465) (lf 963883583311200390) (lf 62129722662957) (lf 3309935)) (node (lf 32438747504683) (lf 6107619411) (lf 2089191) (lf 13087473688))) (node (node (node (lf 927837191354318982) (lf 13087719478) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405331) (lf 123709890928797) (lf 3490073)) (node (node (lf 17044376608787) (lf 16107044943) (lf 17044376608787) (lf 17044376608787)) (lf 69823216705583) (lf 129757943210180) (lf 3293515)) (node (lf 123705863905425) (lf 1695949) (lf 139104396091597) (lf 3473789)) (node (lf 59926672416811) (lf 48934106488855) (lf 2072701) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 11274936360) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 123709622509781) (lf 8523751521)) (node (node (lf 10109185075051814371347) (lf 126456320278586) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 106115288719529) (lf 105784551419033653416149022) (lf 3457321)) (node (node (lf 1302559) (lf 16644751446) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 128108608659625) (lf 3539287)) (node (lf 56627600613411) (lf 15906480325) (lf 140203907735727) (lf 12886007872))) (node (node (node (lf 1140924421) (lf 116559775957036) (lf 1140924421) (lf 1140924421)) (lf 26941055115281) (lf 14967087323) (lf 3449251)) (node (node (lf 47830836387863) (lf 138551351017536) (lf 47830836387863) (lf 47830836387863)) (lf 11585104749883086422042) (lf 123710025212121) (lf 3506485)) (node (node (lf 14966841503) (lf 138553901154406) (lf 14966841503) (lf 14966841503)) (lf 6778691653) (lf 109412288176133265261609002) (lf 3506533)) (node (lf 57727649128487) (lf 7584096337) (lf 1085497268139327664) (lf 16912449543))) (node (node (node (lf 24740957888517) (lf 14227767348) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833297) (lf 51132995575837) (lf 3457297)) (node (node (lf 1261056275853262856) (lf 17046683715) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 138551351410844) (lf 6913024035) (lf 3547567)) (node (lf 87046201075363972919787536) (lf 7047159877) (lf 68726792429613) (lf 3391859)) (node (lf 58827831877675) (lf 12544200349672429731908) (lf 1892535) (lf 117657945423896))) (node (node (node (lf 2214731785) (lf 117659958689846) (lf 2214731785) (lf 2214731785)) (lf 20669964338) (lf 139103053717709) (lf 3244315)) (node (node (lf 10404368998033204142098) (lf 16912449615) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 96114251527134608588390430) (lf 13208337187768711561254) (lf 3539277)) (node (lf 8264866511433774596240) (lf 1925327) (lf 139104127590573) (lf 3408255)) (node (lf 1351139265060642858) (lf 12617996333166656897046) (lf 16980484317) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 12819226795) (lf 136903762043033) (lf 8389533761)) (node (node (lf 10537345171) (lf 139650460008506) (lf 10537345171) (lf 10537345171)) (lf 136901614297257) (lf 123710025195679) (lf 3244331)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (lf 12953575585) (lf 136905372803301) (lf 3244383)) (node (lf 56628540137507) (lf 647239) (lf 1974385) (lf 14362001415))) (node (node (node (lf 22541666230281) (lf 126455380754476) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 68725987057755) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104466155389082) (lf 123709890961617) (lf 3424567)) (node (node (lf 35736342749209) (lf 139654083887216) (lf 35736342749209) (lf 35736342749209)) (lf 55530505150469) (lf 1941613) (lf 3424615)) (node (lf 1333122667058085896) (lf 101553901350691461298487312) (lf 811091) (lf 85772107743256))) (node (node (node (lf 112161730035853) (lf 15435874356) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607889) (lf 105181121531399715726917660) (lf 3522835)) (node (node (lf 10268893321) (lf 14362001487) (lf 10268893321) (lf 10268893321)) (lf 35738356211759) (lf 13134568226422340206660) (lf 3375433)) (node (lf 123705863954585) (lf 12101532535098593296452) (lf 132507057873125) (lf 3252619)) (node (lf 129204361732267) (lf 1531274456747122756) (lf 136904768684216) (lf 131951596797976))) (node (node (node (lf 5436088337) (lf 131953610063926) (lf 5436088337) (lf 5436088337)) (lf 2523189) (lf 9298167940976811344028) (lf 3490077)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117051) (lf 62129454243941) (lf 3342675)) (node (lf 1368227) (lf 5436448837) (lf 1957999) (lf 3539327)) (node (lf 1450157) (lf 999917878962077846) (lf 8523735103) (lf 126454307012636)))) (node (node (node (node (lf 319495) (lf 16644374568) (lf 319495) (lf 319495)) (lf 16040583343) (lf 136904298930329) (lf 3227907)) (node (node (lf 10470228114) (lf 13893107776) (lf 10470228114) (lf 10470228114)) (lf 136902151184537) (lf 8265145767599913156766) (lf 3457325)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 680003) (lf 1117024664621465828) (lf 3514795)) (node (lf 88859811120685952352403462) (lf 1695943) (lf 132507192107241) (lf 15301640199))) (node (node (node (lf 79790579942186610048679940) (lf 139649520484396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849709) (lf 68725718605853) (lf 3227913)) (node (node (lf 100615985504407) (lf 15302418532) (lf 100615985504407) (lf 100615985504407)) (lf 16980074669) (lf 1013431976714764448) (lf 3359035)) (node (lf 53328528777241) (lf 116561924366530) (lf 59930565189677) (lf 3441003)) (node (lf 11342766217) (lf 1080978823360118928) (lf 2089209) (lf 100065759117336))) (node (node (node (lf 1433745) (lf 17046683700) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 139103053766869) (lf 3326231)) (node (node (lf 14563877001) (lf 15301640271) (lf 14563877001) (lf 14563877001)) (lf 69823350956063) (lf 1603340847951945796) (lf 3539273)) (node (lf 106113677893777) (lf 12101532535098593296392) (lf 139104127639725) (lf 3375485)) (node (lf 837765199746654370) (lf 14832804037) (lf 8389615675) (lf 92369446043676))) (node (node (node (lf 14026940553) (lf 105565599039546) (lf 14026940553) (lf 14026940553)) (lf 1396149973036711974) (lf 53332690034775) (lf 3277089)) (node (node (lf 1279072873855819802) (lf 131955623329876) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 140200686117039) (lf 62129454243881) (lf 3473749)) (node (lf 15369314467) (lf 7315628109) (lf 69826438324327) (lf 11274616839)) (node (lf 3288719403) (lf 48934106603545) (lf 14093884496544365527102) (lf 139648446742556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105564391079976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 53332287332377) (lf 8523849841)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 12819292327) (lf 69825364451415) (lf 3326247)) (node (node (lf 1319069) (lf 125358687682646) (lf 1319069) (lf 1319069)) (lf 140200551833759) (lf 7584161833) (lf 3424599)) (node (lf 15302230184) (lf 14832771277) (lf 140203907735787) (lf 12214919222))) (node (node (node (lf 1630343) (lf 102266124582956) (lf 1630343) (lf 1630343)) (lf 62125695688749) (lf 6376104027) (lf 3326211)) (node (node (lf 30238247673875) (lf 126456722931776) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 53332690051105) (lf 3391797)) (node (node (lf 12819095707) (lf 139653278580836) (lf 12819095707) (lf 12819095707)) (lf 5704884293) (lf 7315742763) (lf 3391845)) (node (lf 8486285992611741450374) (lf 7583965261) (lf 1085498367919587504) (lf 16107233392))) (node (node (node (lf 15944059559941) (lf 1597492) (lf 15944059559941) (lf 15944059559941)) (lf 132503030833321) (lf 53332555702301) (lf 3260687)) (node (node (lf 7896026205551422750854) (lf 2031811) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16979959965) (lf 7181475939) (lf 3350935)) (node (lf 53330676293657) (lf 1035941177349128326) (lf 68727060930605) (lf 3342703)) (node (lf 58827026571307) (lf 5839151123) (lf 2089175) (lf 10201194520))) (node (node (node (lf 1187857) (lf 12214460470) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 139103322218701) (lf 3522841)) (node (node (lf 32437673631771) (lf 16107823216) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672815) (lf 1892455) (lf 3342667)) (node (lf 123708011454617) (lf 1794253) (lf 139104396091565) (lf 3539325)) (node (lf 59926403964941) (lf 52232641470487) (lf 8389615709) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 13892911144) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 136903762043093) (lf 8523751489)) (node (node (lf 1237139) (lf 131953878499386) (lf 1237139) (lf 1237139)) (lf 106115288719513) (lf 105785658228184424664121374) (lf 3506473)) (node (node (lf 2214846487) (lf 138552827412566) (lf 2214846487) (lf 2214846487)) (lf 4362592289) (lf 136905372803303) (lf 3359067)) (node (lf 30239724216359) (lf 15906611405) (lf 9372026984762366017742) (lf 1597575))) (node (node (node (lf 22541666164741) (lf 117659287601196) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672361) (lf 122060556427418) (lf 3457285)) (node (node (lf 47832447000599) (lf 139650862661696) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124557991190806554) (lf 123710025212113) (lf 3522869)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 5704818693) (lf 16040960235) (lf 3539301)) (node (lf 57727112241161) (lf 6510223377) (lf 1007715) (lf 16912539772))) (node (node (node (lf 42333143932933) (lf 14362001460) (lf 42333143932933) (lf 42333143932933)) (lf 106114751733905) (lf 68725718556701) (lf 3490065)) (node (node (lf 10330573015638421454856) (lf 17047249022) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1564735) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 106113677910173) (lf 5973254153) (lf 59930162339885) (lf 3473779)) (node (lf 58827831894059) (lf 1531274456747122770) (lf 1761463) (lf 123155503644696))) (node (node (node (lf 3288473609) (lf 123157516910646) (lf 3288473609) (lf 3288473609)) (lf 20669964338) (lf 139103053717661) (lf 3277083)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405495) (lf 13208364209916567142438) (lf 3178833)) (node (lf 1335331) (lf 1925339) (lf 139104127393965) (lf 3441023)) (node (lf 1351139264859291660) (lf 12617969311018801217558) (lf 16980476124) (lf 117658213859356)))) (node (node (node (node (lf 1170973287317045253) (lf 125355600674856) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 16040452267) (lf 136904298930389) (lf 8389402689)) (node (node (lf 14295441555) (lf 12885450816) (lf 14295441555) (lf 14295441555)) (lf 136901614297241) (lf 140202833862871) (lf 3309867)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 869299194036617376) (lf 132506789388457) (lf 3277151)) (node (lf 56628540203047) (lf 778319) (lf 7584211053) (lf 14362402902))) (node (node (node (lf 1677860873) (lf 131952938975276) (lf 1677860873) (lf 1677860873)) (lf 62125695639569) (lf 53332555816989) (lf 3522821)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953542829) (lf 123709890961569) (lf 3473719)) (node (node (lf 53328528793625) (lf 16913465468) (lf 53328528793625) (lf 53328528793625)) (lf 55531042021381) (lf 62129722712165) (lf 3457383)) (node (lf 10920940892388331929608) (lf 132506252353741) (lf 811059) (lf 92369177608216))) (node (node (node (lf 9961593105864873607174) (lf 16107044916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7084346957107568115856) (lf 123709890978005) (lf 3211543)) (node (node (lf 119307817394327) (lf 14362992726) (lf 119307817394327) (lf 119307817394327)) (lf 35738356211743) (lf 1603340847951945826) (lf 3408201)) (node (lf 123708011454623) (lf 12101460473105837752328) (lf 139104396091627) (lf 3449251)) (node (lf 129204227498147) (lf 121510599237829) (lf 8523849851) (lf 16644243480))) (node (node (node (lf 82209907429036952849055752) (lf 16644489270) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1499191) (lf 9298154428528259072156) (lf 3359007)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 106115691372719) (lf 7047274597) (lf 3375445)) (node (lf 1400995) (lf 7315529805) (lf 62129856929895) (lf 10200743943)) (node (lf 1417357) (lf 1777753) (lf 8523604031) (lf 131951865233436)))) (node (node (node (node (lf 581639) (lf 138549740404776) (lf 581639) (lf 581639)) (lf 8781505959783715651750) (lf 1117015867454570708) (lf 3252619)) (node (node (lf 14228357266) (lf 116561118134336) (lf 14228357266) (lf 14228357266)) (lf 136901614182553) (lf 9371954918371161129118) (lf 3457327)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 811075) (lf 1080992019110461608) (lf 3195235)) (node (lf 100616656707747) (lf 1827023) (lf 132507192107217) (lf 15301927012))) (node (node (node (lf 92919001391241) (lf 12214255668) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783081) (lf 53332555767885) (lf 3195149)) (node (node (lf 118209782161559) (lf 15435874371) (lf 118209782161559) (lf 118209782161559)) (lf 16980074653) (lf 1013431976714698912) (lf 3391803)) (node (lf 53328528777233) (lf 125358017388738) (lf 68726792478765) (lf 3309933)) (node (lf 11879653513) (lf 5839167571) (lf 2040039) (lf 102264782405656))) (node (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 3557187603) (lf 139103053766813) (lf 3375385)) (node (node (lf 119307817394313) (lf 15302516836) (lf 119307817394313) (lf 119307817394313)) (lf 34638576148527) (lf 130307766132933) (lf 3195211)) (node (lf 123705863938193) (lf 12101532535098593280008) (lf 139104396091621) (lf 3391869)) (node (lf 1053937981860438178) (lf 120960776315076) (lf 8523833403) (lf 94568469331996))) (node (node (node (lf 11879587985) (lf 12482797626) (lf 11879587985) (lf 11879587985)) (lf 1396149973036711958) (lf 69825498701915) (lf 3359011)) (node (node (lf 1279072873654468620) (lf 16644735060) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 140200686117023) (lf 7047274537) (lf 3490133)) (node (lf 15369347235) (lf 6241755149) (lf 69826438291503) (lf 11275395112)) (node (lf 3288719399) (lf 6510288983) (lf 17114718399) (lf 94569274638376))))) (node (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 5973385241) (lf 8523849825)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 12819292311) (lf 52232909938719) (lf 3375401)) (node (node (lf 1286285) (lf 126458199326806) (lf 1286285) (lf 1286285)) (lf 7084410014100092207262) (lf 132506789404901) (lf 3473751)) (node (lf 1368103) (lf 15906513101) (lf 140203907735783) (lf 12482723847))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 6241869851) (lf 3350935)) (node (node (lf 47830433718291) (lf 131954281152576) (lf 47830433718291) (lf 47830433718291)) (lf 11585104751532957909034) (lf 53332689952801) (lf 3424565)) (node (node (lf 12819095703) (lf 131956831289446) (lf 12819095703) (lf 12819095703)) (lf 6778626117) (lf 8255299691) (lf 3424613)) (node (lf 8486322024707295297670) (lf 62128917192781) (lf 1085498367919390896) (lf 2031623))) (node (node (node (lf 24740152582149) (lf 647220) (lf 24740152582149) (lf 24740152582149)) (lf 106114751766673) (lf 68725987057693) (lf 3293455)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 105565599924380) (lf 6778806307) (lf 3408193)) (node (lf 87046200935750735069642768) (lf 4765294601) (lf 62129722466349) (lf 3482023)) (node (lf 32438613270563) (lf 102157552558725185994768402) (lf 2089143) (lf 13892780056))) (node (node (node (lf 1140957193) (lf 13893025846) (lf 1140957193) (lf 1140957193)) (lf 3959840787) (lf 123709890863261) (lf 3162395)) (node (node (lf 32437539397651) (lf 2031695) (lf 32437539397651) (lf 32437539397651)) (lf 69823216672799) (lf 13208364209916567371846) (lf 3440973)) (node (lf 123708011454609) (lf 1925325) (lf 132507057627309) (lf 3359103)) (node (lf 59926672416781) (lf 47834326425623) (lf 8389501021) (lf 10469531676)))) (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 136904298930391) (lf 8523620417)) (node (node (lf 1269907) (lf 16644522042) (lf 1269907) (lf 1269907)) (lf 136902151184567) (lf 123710025195735) (lf 3522857)) (node (node (lf 4228128799) (lf 139652339056726) (lf 4228128799) (lf 4228128799)) (lf 4362477601) (lf 132506789404841) (lf 3277149)) (node (lf 56628003282983) (lf 14832738445) (lf 8855513644349823500462) (lf 1695879))) (node (node (node (lf 1677795333) (lf 123156845821996) (lf 1677795333) (lf 1677795333)) (lf 62125695672337) (lf 1810525) (lf 3482023)) (node (node (lf 47832446984211) (lf 14227767363) (lf 47832446984211) (lf 47832446984211)) (lf 12819325099) (lf 123710025179345) (lf 3359031)) (node (node (lf 18144022470681) (lf 16644964464) (lf 18144022470681) (lf 18144022470681)) (lf 6778560517) (lf 16040943787) (lf 3359079)) (node (lf 1333091880732508168) (lf 7583965201) (lf 1007699) (lf 17046683655))) (node (node (node (lf 42334217805837) (lf 15033172020) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607913) (lf 68725718491165) (lf 3358995)) (node (node (lf 1261056276323049480) (lf 14227767375) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 35738356244535) (lf 1876069) (lf 3211591)) (node (lf 123705863954589) (lf 7046995977) (lf 68726792233005) (lf 3506547)) (node (lf 10994736874783114616866) (lf 1531272257522516036) (lf 16712016089) (lf 125354526933016))) (node (node (node (lf 5435957257) (lf 125356540198966) (lf 5435957257) (lf 5435957257)) (lf 20669964338) (lf 139103053652125) (lf 3326235)) (node (node (lf 120407194820755) (lf 17046683727) (lf 120407194820755) (lf 120407194820755)) (lf 106115691405487) (lf 1071984270166769830) (lf 3227987)) (node (lf 2886000675) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 3473791)) (node (lf 1351139265060642828) (lf 12617996333166656798742) (lf 2089087) (lf 123155772080156)))) (node (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 12819226791) (lf 123709622493337) (lf 7584096321)) (node (node (lf 14295474323) (lf 13087801408) (lf 14295474323) (lf 14295474323)) (lf 106115288604825) (lf 123710025162911) (lf 3326251)) (node (node (lf 6375858207) (lf 16644833376) (lf 6375858207) (lf 6375858207)) (lf 565315) (lf 136904835899561) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 909391) (lf 62129856946257) (lf 15033171975))) (node (node (node (lf 2751602697) (lf 16644407340) (lf 2751602697) (lf 2751602697)) (lf 91882494582086001678942224) (lf 68725718605909) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953542813) (lf 123709622460577) (lf 3506487)) (node (node (lf 18143888220177) (lf 17047683198) (lf 18143888220177) (lf 18143888220177)) (lf 97926681115943859833552900) (lf 62129722712109) (lf 3506535)) (node (lf 1333122667527872520) (lf 132506252353681) (lf 679987) (lf 94568200896536))) (node (node (node (lf 1187975) (lf 2031668) (lf 1187975) (lf 1187975)) (lf 8855234388183685070992) (lf 139103322218715) (lf 3227927)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956087) (lf 1603338648727339076) (lf 3457353)) (node (lf 106113677893785) (lf 12101532530699875680264) (lf 132507057873069) (lf 3187075)) (node (lf 129205167038635) (lf 14832836821) (lf 8389615723) (lf 138548666662936))) (node (node (node (lf 10805715081) (lf 138550679928886) (lf 10805715081) (lf 10805715081)) (lf 34638307680279) (lf 9298167940976408625308) (lf 3440927)) (node (node (lf 51129505521677) (lf 125358553464916) (lf 51129505521677) (lf 51129505521677)) (lf 106115691372703) (lf 57731273498665) (lf 3391829)) (node (lf 11476983971) (lf 6241755205) (lf 69826572574823) (lf 10201653272)) (node (lf 1941677) (lf 53332287348821) (lf 69827243663423) (lf 16644276252)))) (node (node (node (node (lf 1122439) (lf 139649252048936) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 1008925627905638552) (lf 3260675)) (node (node (lf 14228357272) (lf 117660629778496) (lf 14228357272) (lf 14228357272)) (lf 864792845495894168) (lf 9371954918370892693662) (lf 3178801)) (node (node (lf 12819112095) (lf 131956697071716) (lf 12819112095) (lf 12819112095)) (lf 1614019) (lf 1117020816129425576) (lf 3228003)) (node (lf 100617059377319) (lf 1958095) (lf 132507192107185) (lf 15435874311))) (node (node (node (lf 83572548509830) (lf 12482723892) (lf 83572548509830) (lf 83572548509830)) (lf 132503030849705) (lf 68725987057749) (lf 3162383)) (node (node (lf 100615985488019) (lf 16107044931) (lf 100615985488019) (lf 100615985488019)) (lf 12953428125) (lf 1013431976446263456) (lf 3440955)) (node (lf 53330676293661) (lf 6912925767) (lf 68727060930661) (lf 3211631)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 2040023) (lf 105563317338136))) (node (node (node (lf 1433735) (lf 105565330604086) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 123709890928845) (lf 3408153)) (node (node (lf 7969822190145161576584) (lf 15435874383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576148511) (lf 15906709733) (lf 3244363)) (node (lf 123708011454621) (lf 745549) (lf 132507057823949) (lf 3416479)) (node (lf 1053944578930204834) (lf 1761367) (lf 8255266875) (lf 10469408796))) (node (node (node (lf 14027071633) (lf 12482895930) (lf 14027071633) (lf 14027071633)) (lf 1396146124410372118) (lf 69825498701911) (lf 3391779)) (node (node (lf 1279072873855819788) (lf 138552693194836) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 140200551866543) (lf 7584161893) (lf 3539285)) (node (lf 15369347241) (lf 7315496973) (lf 110620845065368920025317422) (lf 425991)) (node (lf 4228259887) (lf 53332287348761) (lf 17114587327) (lf 11274715176))))) (node (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 91277957943850287122169894) (lf 6510288921) (lf 8523849793)) (node (node (lf 5570224147) (lf 125356808634426) (lf 5570224147) (lf 5570224147)) (lf 855785096552431766) (lf 69825364418591) (lf 3408169)) (node (node (lf 1810589) (lf 131955757547606) (lf 1810589) (lf 1810589)) (lf 9371806279240076607646) (lf 136904835916005) (lf 3490135)) (node (lf 30239321546787) (lf 14832738501) (lf 132507192058031) (lf 12885426183))) (node (node (node (lf 22541129293829) (lf 11543371820) (lf 22541129293829) (lf 22541129293829)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 3416479)) (node (node (lf 30238650343447) (lf 16644571200) (lf 30238650343447) (lf 30238650343447)) (lf 11585104751532957909018) (lf 106389051217826615441096736) (lf 3473717)) (node (node (lf 14966579351) (lf 16644882534) (lf 14966579351) (lf 14966579351)) (lf 5167947781) (lf 7449960491) (lf 3457381)) (node (lf 1384489) (lf 53331750395921) (lf 1085498367650955440) (lf 2031751))) (node (node (node (lf 24740957921293) (lf 1695796) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607917) (lf 68725718556749) (lf 3326223)) (node (node (lf 1261056276323049494) (lf 16913031292) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 138550948757660) (lf 7181492323) (lf 3440961)) (node (lf 87046201075363972919820304) (lf 7047012361) (lf 68726792429645) (lf 3359091)) (node (lf 58826892337187) (lf 1744981) (lf 1892567) (lf 116558433779736))) (node (node (node (lf 3288473613) (lf 116560447045686) (lf 3288473613) (lf 3288473613)) (lf 20669964338) (lf 139103322218653) (lf 3195163)) (node (node (lf 50031738724379) (lf 2031823) (lf 50031738724379) (lf 50031738724379)) (lf 96114251527134608856825886) (lf 13208364209916567371814) (lf 3457357)) (node (lf 7084274890716363292816) (lf 1794255) (lf 139104127590605) (lf 3383707)) (node (lf 1351106279510458380) (lf 12617996333166656897094) (lf 1711436586065690716) (lf 10469629980)))) (node (node (node (node (lf 106663500726406) (lf 117659019165736) (lf 106663500726406) (lf 106663500726406)) (lf 11745452199) (lf 123709622509721) (lf 8389533793)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 101717107875993) (lf 140202833862875) (lf 3195179)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (lf 1441187619047604256) (lf 136904835915945) (lf 3211615)) (node (lf 56628540153895) (lf 663631) (lf 9372022478413690945710) (lf 14228185172))) (node (node (node (lf 2751537157) (lf 125355869110316) (lf 2751537157) (lf 2751537157)) (lf 35737416572945) (lf 53332555817045) (lf 3490053)) (node (node (lf 47832447049751) (lf 14228676692) (lf 47832447049751) (lf 47832447049751)) (lf 12819325083) (lf 123710025113761) (lf 3408183)) (node (node (lf 53328528793629) (lf 138554572243056) (lf 53328528793629) (lf 53328528793629)) (lf 46734412128261) (lf 130857723322538) (lf 3408231)) (node (lf 1333122667527872550) (lf 62128917192721) (lf 1007667) (lf 17046757502))) (node (node (node (lf 9887797121270329483268) (lf 15301640244) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030800529) (lf 105180088500219139439820828) (lf 3391763)) (node (node (lf 10805780631) (lf 14228774996) (lf 10805780631) (lf 10805780631)) (lf 69823350956091) (lf 59930430971973) (lf 3342663)) (node (lf 106113677910169) (lf 7047159817) (lf 110016382146554406048989228) (lf 3539315)) (node (lf 10994736881380318601250) (lf 1531274456545771588) (lf 16712016057) (lf 126454038577176))) (node (node (node (lf 3288604689) (lf 126456051843126) (lf 3288604689) (lf 3288604689)) (lf 20669964338) (lf 8265136760400524181660) (lf 3440925)) (node (node (lf 120409073901723) (lf 17047347326) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405471) (lf 1908841) (lf 3277139)) (node (lf 10699552943005631823907) (lf 1679437) (lf 9298226494919463764140) (lf 3506559)) (node (lf 1417387) (lf 12617996332616565440534) (lf 8523735135) (lf 125354795368476)))) (node (node (node (node (lf 188423) (lf 131952670539816) (lf 188423) (lf 188423)) (lf 16040452263) (lf 136903762026649) (lf 3195139)) (node (node (lf 14295474329) (lf 12885549120) (lf 14295474329) (lf 14295474329)) (lf 136902151184553) (lf 140202833862815) (lf 3440941)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 581699) (lf 136905372803241) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 7584210993) (lf 15033491552))) (node (node (node (lf 2751668233) (lf 138550008840236) (lf 2751668233) (lf 2751668233)) (lf 91882494649641645491191824) (lf 51133398294557) (lf 3383707)) (node (node (lf 100615582834835) (lf 15301640259) (lf 100615582834835) (lf 100615582834835)) (lf 16980123835) (lf 1013431976714764496) (lf 3522871)) (node (node (lf 35736342732825) (lf 139654889193596) (lf 35736342732825) (lf 35736342732825)) (lf 125908377247941) (lf 68726792478821) (lf 3539303)) (node (lf 11879653543) (lf 1008921229322190992) (lf 1666398938913718322) (lf 10200973336))) (node (node (node (lf 1302673) (lf 16912449588) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 123709890977949) (lf 3277079)) (node (node (lf 12416458905) (lf 15034081376) (lf 12416458905) (lf 12416458905)) (lf 69823350956079) (lf 1603340847750594628) (lf 3490121)) (node (lf 123705863938201) (lf 12101532535097922191368) (lf 139104127639781) (lf 3219847)) (node (lf 129205167055019) (lf 14564368581) (lf 8389615707) (lf 139648178307096))) (node (node (node (lf 11879456905) (lf 139650191573046) (lf 11879456905) (lf 11879456905)) (lf 34638307581975) (lf 1826911) (lf 3178785)) (node (node (lf 1279039888305635340) (lf 126458065109076) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 140200686117047) (lf 7584161895) (lf 3424597)) (node (lf 11611218083) (lf 7315497029) (lf 62129856897071) (lf 10469212167)) (node (lf 1433647) (lf 5973401685) (lf 69826438225983) (lf 138548935098396)))) (node (node (node (node (lf 1237127) (lf 11543150636) (lf 1237127) (lf 1237127)) (lf 26941189365801) (lf 1117012018962530456) (lf 3285391)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 1116998273120780440) (lf 9371950412022486253726) (lf 3309873)) (node (node (lf 14966595743) (lf 16644866148) (lf 14966595743) (lf 14966595743)) (lf 1630403) (lf 1925227) (lf 3260771)) (node (lf 127005338443943) (lf 1712209) (lf 132506789224625) (lf 15436144742))) (node (node (node (lf 92368641532038) (lf 12885426228) (lf 92368641532038) (lf 92368641532038)) (lf 132504104607919) (lf 53332555767837) (lf 3211535)) (node (node (lf 6715326495144419672198) (lf 16107724912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16980123821) (lf 1013430876934635680) (lf 3277119)) (node (lf 35736342700049) (lf 98531217821735768159698950) (lf 62129722662989) (lf 3285391)) (node (lf 1400875) (lf 5704933395) (lf 2039991) (lf 10201096216))) (node (node (node (lf 1433759) (lf 12214362166) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 139103322218709) (lf 3473689)) (node (node (lf 1269787) (lf 15436734566) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 15906676933) (lf 3260747)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 132507057823917) (lf 3441021)) (node (lf 1417261) (lf 48934106587159) (lf 8255135803) (lf 100066027552796))) (node (node (node (lf 14027202705) (lf 13893058618) (lf 14027202705) (lf 14027202705)) (lf 1396149973036613654) (lf 53332690001951) (lf 3211559)) (node (node (lf 10805813403) (lf 139652204838996) (lf 10805813403) (lf 10805813403)) (lf 140200551866527) (lf 62129454227497) (lf 3359063)) (node (lf 11544101026) (lf 100344827939109294114897932) (lf 110621361578709332567638062) (lf 1105972)) (node (lf 7449485359) (lf 5973401625) (lf 140203773386943) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p2485851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe542be448987261222245c39309150cd618a83348073005401c433f80360cfa1d8c38f076102d600b80b48167005c0594339863a0ce201fc01d007d00f600e803c876f0e5c1db40c1803e0302061c01f018502fe00f80be834700840d1449b873a16320d0c0210341069601081a487370e6c24d433b863a0cea24fc39d0b1512761cd849e89330e6c24c43418736127218fc31f0681163e1ce858e86870c7c1a14041803a01020edc21303b5261e00f8986950313042734a7f85ee0c4a53ec3bb01560fa2321c64300a51d1e05588828c2f185c001473d854e1a8435cc7670d71082e03d820a8cd3134c2d9826c84931d9c3a34239849208e4030461981d2000c30c86688db70d7c2be86db0eae1cf253dc5890b4929e61c1838b0b49121e2438483131529de029863d0eaa19da53ac05900ae0c1a539c39b072e12f2355c6c90d562552538c18f0aea13aa537c2df126129b6002809a8d7f09ac4aa825710b50896112823305cf0b9c35f80528c871cfc3214a6b84ae280a534c885112211f4441424580ae0594159824494cf03cc2394a6584ae287a531c18f14c309b434481ae94bf294c1c680508d471d743514a5d87760f2a52dc2f505e6018252cc6c90d56254a52bc2cb14050c0e15a87de8477092c11d430186020c0c0304a5587060ee61cb83b894a700ec0404a518d921aac138494786ca251a527c39d072e169a526c3bb07d528de3148a3688eb0ad4442447188ea0d8c2384a37946e09ba525c24d0625076e29681da88f30f0423c83e68d971d443654a498156032231cc7510c71291e2b085ea934f0a244d34a458a2e1742371c6e306bd288e1dd8a229487130427a89fb144a134a520c97d04d528fe14b85d0947b095c13e4a3b88b210aa51cc3ab06b128de2d785b3146b179c39384d294670eec1fb8329079a26a42684a3189ee0cac51784e909ca06442b9894a945f131c264894a944710f41e549a1814e028c4ae46f58652288a351c6a30dea09b42da83ca8d13268434447538bce1d4c1e54a0d815609ea3b0c33d09d11c9e3b087268cc7101c50646358c6a198a516c4e50b26134a31fc63f00a5099e133897d019928ae19e84c109c928a616583128c5b18b43444a2789aa26a41e646dd8dba0d7a4bdc97b0de928963918686944713042684a2186521b7a50fc9c10795128e25180c6943b0ca427e84d8943713542d883cc943310fc509c4011425285e2018a0c942b0ca44cf4a1386520f42506c1391419284619083d0941f1014506c0370199282e1948a09935625524e4c9c912a9281e15f8838940b09342d446df93820f32352c70d0c3f0d7c30f86de8cc31c6433046298d4a1a9c314862d0ebe1c9c2f385ab09a5280e0c78278940313bc26c424580b209144ffc307062527f600b801904f927ee27a818f035d27e60c784fb03611bfe3b386fe93ef057c125829506251afe321873f0d7d27d62a985a093e709ac3b2c7650ece1a8211ec23d00c127c62a884e093df094411f806093db16b41e549eb84f609e40568193032225724f4c3bb07d1279e1ab806d06a1279620289e384d616d41e649e18bb60a924efc5ab0b5e26b24eec217041a06f23a9c75f0def1d4c37b49db85be09ea338c215037918c636d835e85ff18c433842fd85fa0bfc03049d984b227024ebc8a10ab6229231bc6370d720a9a177c2d511210bb617682ee93ab170c48449d38c2624ca0f3c1010561073e0f381ed0a46073a4e8c2f905f601824e7c4c109a927360b881bc939709c44e4c97907991bee37d8631138f1aa413849c5847a06f24e1c0970fe927064bc826e937f13544dec7270c5a1a9c13846c58d8a09c24ddc42d0bd526e61c483870bd5189e12b8626936f10642e849b58ab617aa4d9c009030126c6166830e8ec31d143b049af82c6106406e49a393461c9a4d6c26d1357256426a42ef85de01824d4c7270e8a1be24d3c19d134d066e0cd82868417082c08e8060934f0bcc14349a584b2189a4d1c26f134318b435346998e8a1a6211dc23b00c11c8e3ae8722933f0eec1e6499d8896179a333c7570ccd266e35287530d2d26164c2830e8d8b24f4362468f8eae1a3a457c8af001d266614d8295114d265e3c788cf00c11c963a98724932b0eec1e7499382c612fa4c8c24d0b45263e12681bc931b031c356c6ad0ece196a4c5c05306be18fc3ab86da8e5b0fa437f86370cb6031a342c72d0c6e1a140d747318ea61cc235bc6350d6d26263b38764930f048404780be930b189c36246b18ed61d4c35849838ed61c0e3a987028247048c215498184d625fe31a86aa92fb1a8c4bdc75d0cb925e64b286a88e8f1d1c2db4977849a053c18946cf89ce16cc13e46478d9e189602986250c8d25d619083cc92e7095c4b8c18f04f225be356863712db1a84134496b84b2179c4b4c26b12cf250c3af49658c621bea3adc75d0eb5258e39089618ece1cb24afc7670d59257600180530c2e1d5c31f461b8006186630d861892b7134c4acc6a712af1d1439346278c4e1a8c134495584b209a24a9c25704d525463ae86f4929f015c02c8304929b1304269494b80060d7c30c87510db9252622f85ea928f0dac239494584ae09a44a1c6290d49250626f83da927f0ed412785a6927b1d74351423580a608d431e87550d3924ee443888106520f2249cc5b304f1) (q (ReplayFast.packedGroup 6 0x1a2c33086d712ca1b9c01b8a0f0256230c50bc5bd1215230e20283bb067a2b7c1ac83e7085a230a345c9e31242141c494868b006e16fc4fc887493c713bc202832910ae1eae4f185b30b621b7a28dc4e30a351c5e12b8a608cbf13bc2858511125224842608329080a278c42b44a7894e16fc43a44a7922e13bc25389210a0e144428a8929125e197c40d44a7922e04e421f85cd094e285c40d44a788061eac28b850f125e0d0c1d48a130dfa1bdc31a8717018e129c04f80ab08ee0fc4485465f831e00dc331865b0cba197c4b089510c5a06cc2cb84e70b6228c257fc18f140613ac57ec6e50d652bee19d83da95f311741d984be95ef14e45504af587820f0c4a542ab838a0aaa242c3eb07da0f0c30d86dd090a18ba579c0a9014a2572578c22b0a82290a12fc25f04c2185a577c18f03652bb627d833d06ae0c842704aeb84d22ba6353862d13f12b9e01b89f895cb15242694ae3905a2b8615e87ec933f0fe44cf4adf87f2297256ec0e3025a03e256dc75f0e4a136256cc2dd05b618ba213c0e7084d2b5e1df83cc83ff07fc36d4ad58986134255fc25d014e2afa569c5b109d12b4636e84c50c351a3e347863e8e77207c15e87dc8d3f1a7c11b454f8a9e0d7c39d46a58cce03a2227c6a5089d2b3e08782a68557044408782aa93fb27f43c04acd898a134a565ca931556262a564c03301992b1e37f83ea958b09e43ab827a958704fc3174ac1840609f255fc2dd04f52af6475800d00161c6238fc8cf0e3d210e55b8842957708a40da4ab9806204d40664ab78ab6159c55ac8e3001a002c0074843923a236c2b0800d10852ace3f9855b0fdd2ac6115823110492abe17282e30c7d2ab6553825d10bd1c361e583750799114630f870d08a12aae18c8315079911ee0988113018d10be1de84230795109e1de842f08f6109a554ca77028d2a9e18c831b04912a8e4058aa2954b1db437284e49547003400586c292df0ca44b745338a662a8626184d2953f0ef421783ca93c71354395872912fe25944f14a9d927a09c254dc5bf10411e5e44c8796953309c44be8a0e952f16e42df8876952b14040da4a93802e00540644a91806e140c138868903692a3e37286a6951b0b5c16c862e950b130427a84d2942f10fc5428a1695170d5c26a8a898e461b4a543c72b09a92a1632e895114251f0642387c095072194006800b0e0d29f637f865a9463100c21f83ca943b05c40d0498393060f9a4b7c4c11359232e19484d4918f10bc21d86e2918711dc1cf84ba917f063c27a88b8894702ac1dd84030d421aa437f866112ca128a45cc4c109d1128e4d784a3079522d615f8834890311ec240898a916300c40a080cc915f00dc28181b482df0714264816e912b08a402381ec90c30cac315484380161ba2403c3bf07951f06006800b0ddd1e5e006800b0de11e4e31681b48f1f150450e43a5874a262a001c0030f1b1a4c0e6478b85be09742c6875704f11c7e006871e8eaf062c3ab477b8e2612223a6c2db0e991d9e006800b0e151d760e0895c8eaf061c4d046ad81921ab42c6475586560f423a8c6b50dce0faa323c3910c8e0cfa3a7c4ef035d18f62dd85bd1209095602b82548757011c1d5863c8e9b09740c582788e972024402895c8e93095c4b787388e8b24f4357473f87e2171c1a1473984ae09ea399c25704f11c7e005871c801f1e8c007471b8f2e1c6a38cc7ab0e311c563ba87148e171e9c38547078f061c1a378c7890de11bbe3bf86ee8e3b1e3c45746ed8f261bb2374c79b0dd11b263d786c88d871dec361436d8f1a0db218fc399063d0d0e1cc8342867f0e4418b833e86db1e2c1b6400d801a0db2005c00b06d9003e45f800e8e3722d40074719918e003a38ac7c1001d1c2e461800e8e0f218400746f1912a003a377c843001d1bb6458800e8dd322e400746c99196003a361c807001d0c7618e800e8c471b0c31146958d861a52341c6c30d0519b6361866c8cb31b0c32c435f8e2a0d7a029c71500a5000e38a80028cf71cfc33d461d8e7e1872265c75109950f163a883c48d031d4434046558ea2195233ac7570ce918c63ab86308c2f1d5c30b463b8eae18ea319c7550c6519963aa866481131b2404440138d92004a346c6c90d1919f63ae867c8c971d7432546418eba190235dc75d0d7518f638c863c8c431c6431046e78e321c1a36bc7190dad19363a2864c840f1d1410340738e8a01ca315c7450c551b963a287328dab1d1436a44278ece109a0b7c76702dd19263b386488c8b1d9c32245b78e9616da370c74d0b6d1a6e3a785b68cfb1d242db45298e7214a2265c71d099519ee38f84ca8ceb1c6c26544278e16109a1e2c6ed078919ce37883c48ca31bbc1e2437f8dca0dfa327c6e906fd1936373837e86bf1b841af42078d36081a0b7c67b02dd192e33e816e822f19d408b46498ce6045a044c6510111191632680888c83193c04440738c9201ca31ec64b00e5014e32280528c6718f4029462f8c82014a009c633002518ae31580128c4318bc00940038c42000a30ec61d0005188e3118002945f0c8c5184225846208924d0c01713411b6e1ca86da93b70c6c51749af87f229f24bbc29512ed163612e89da8b170a644d74199803206620cac019032902c600b80b0832f00640cb43c586320f12265c31b099515fe1ca857e8afb) (ReplayFast.packedGroup 6 0x200600883348be32b4c1f342ef8be22004177888f16962de45a582ef111e220c3038878960708740de4b018486168a441c83d169617c440082ef111e220c1268b3c91072c0401285f110022c0c0de818511052c0e177888f169617c440085171679220e2df885b04ae2d2c5a982ef111e17444a986a112be09f40558883081a2d42580cb0116052df6095831296032c045a985bf10b620f459fc3f916e52c0659f8881110a104c5804b7b81561d22580c5f110020bbc44785b911222c045bcc607052e21e2387c70f09152dde32d80c896eb062c0c3895c96e702ac3c24b7187020cea5b7c2470abe13842d4838106712db619083da96d713ac4c0c9810e6d2da619583cc96cf02ac1ff833d16ca0fac2da85b104fa2bf42744b658e121c1435b86e504fa16cc2744b63865210145878b5c8d1b1a3439b425f84be18fa5b0c27d16bf16d41f54b5d81562d6e19e8a4c8d1b1a340d84b5984be09f25abc125060d2d4e3dd85f1100216e45a94a8989a22a241a84b5584ae27025a9c29b11222d4c580c2ef111e180c58085d096a72244177888f08322d463028884969f1cbc4a883c896330c8421683da8be32c0c2f88b18969b29643954b4b8b7222425a4c32b0646276a5a3c5110ba117c62dc8891067a13ec2df885b031e20f412b826b0d42257c4b08a030be213aa59fc2ef111e16e459f4b458dca1be25a1c13716712d063918668967f181444849cf865213cc4e74b3d8c06222a4a6c32907990b66278894c85af0b5c16c898a967706142754b39819a2cde54e865c966b13dc19e8358945715d45154b338c4e1a1a598c65f07d92cbe4c0869a931b263439c40bf811602fa596c33909c12cae06e808b018508c611881ae96530eec1f346d186a213944b086d0894b0f9c1d7c5b109c90e961d783a485df129443c82ef110a16e43068890964f16c426b4b258d5219840634b238e4213044b084e4964314442708381041b16a42d0820d0b1d2c7e2da8ac492e3095c16a8970935726ac4a94b0f89e613045874a419482031a58ec33d09c92c56138897d92fa198a587c70114d31c8c26a44a58b7a129417788850b7e216c2dc85bb112229a44448b0f1002145c58a4b0f894a0bbc4428b0f110e144458ac60911152c3e0c785bd1106129427782ef110a130419e83fb09d21cdc39a897f0dce0f9c2da82691079284e21f826d12f2284a574c25704da2b1e01b8ae8894b129458c47858192189c32e44a58b7e216c41e82570f0a0bbc4428ac705320a5c3dd8801031e00dc5818407067a02ac13e86b30d6a1b5433086e706b2032c25283ec958f16fc42d883d05de22142dc85d10b7a220c534833d05821f841f98ac70f76105c4408b05887e27fa563c257015609ac58e83ec93ff0eec1e5893b07cd1e162dd88890f0a221c2df82ef09ee13ec44588010ab609344da82970b520e0c2dc83b700b2015c03e89fe92772544380478589e62c621c4c4a312a50bbe56388870b760bbc279888885df16ec44485b911222b1c4438389110216f444183bb05de1e1443d887d07ee2c5419485310bd60afc21688231276152c5874ac785de16ec15f8889107a208c56384ef0a2214544458801045616fc5824ac7958e16f4441838911020fdc2dd8889067a20f41dd85bf0ba2216c20c82570f7602ac13583eb163b1b9c3544ac7871222041778299052e0a343dd8801107a216c13886a90cc2101401b80c901562c0a457c22b115d0e26177883d158e0a5c40085bf10b60e243dd82570b7616f44448883031e2c2605582710e8a09f2563c4130b7e216c22f883d04ae17442f583db0a620c8426d826b110e1a9c4ab8a008713117c2098163053212fc2e885eb07b60e1426d833a85df21e41c485bd11060bbc44084130ba216e42df85bb1122216c44482d5158d0bbe1778b188f57140419487aa85df16f444182ef0a6221e45848b1589e62c52563cac70f7602ac3a4883c963726a41e4438987122c662dd888887130bbc1c488810b7a220c277853110f22c54584c8870ab62c244454b178d1222ba58ac4c114650e26177841308be0f6c26d838906752c4e22f83da85df0bbc4a488808f5710143d54b11823e1272587c6f912ae1b5437989610dfe130419e84d107ce13944f385210af6121a580c517111525ee4bd80c6958f0a6c40089731079232e12486a085df17ac1e38b01110e10b417785bd11060eec56388cb07760f1c1fb893a961316e43058890919713bc37c89570b76222426088ca958f16f444185d10b7e16ec1f9841910b622243dd893b01560cf456386f285df21e441e82710d42257c58487bb05360a4c400885b04ae0bba586c329079e2c2e2d884d4961320f413886a912ca2b7c581c5bd11052c064a48881160620040be8b010589278e05589e296070f1c581888b0a222c1e51884e085df16ec44485b905de280a581c879107a16ec5818888960b298c42d4b0389f216e42df85bd1122216c441857504ae0b5457fc33d15fd298e12b8a629603119c2f54a3193720ce236fc139018d197e3738734849f004436f423d849e08f2253c4ef0cbe24bc253881b0a1e145449489210b2a285a4f2c02d12b9278e16a87489187095c16a827a8b2b0ca42608405067a28cc4cf86f30df2258436a84e50b2a0d42345c93d12a22792253c4a709de278c49085071252))) (q (ReplayFast.packedGroup 6 0x24ac47687ad11920cf41fb8b65124605e43648083144624dc4db8919160e159c2ad855712622f1421082690d421aa44b086d7145e06ca511c5b900ca1f5c5a285bd121a23fc1fb829b10b22a5c4a986a912ca288c4db8918944716e403288ff0b7a288c4864b658b72019447f83290b7624ac27984c110b226ac54b4b458b72019447f85bd121a16ec4958515144e248a584c4c107760cf41fb832909d228b65a283cc944f0fdc1dd84c109e60ca4513472184921c82448ca451261079e4b088b880cb16e42dd892b152e079c40e818f0b7a24340328b088c4f189c3574065812e01920f3c891152e16e42de890d00ca025c3eb80ab012a2164364825704da05cc35081e712be2de2448c5b9112216e40328a2d012a1b22516ca9704ba16e403280970fae16f4486816b02ee20e4516885915a709a43a28a0c945b16e45168923152e09742dd892b0b7a243403282db10b213cc19e84c111da1eb4464809704de1f5c35086a90d4e02ac1ff86ff0cc2255c0648bc3179a00cc29c854b090928b603285b9012a05e436440d78a2a28fa032c5b90b762a5c2de890d0ff2035c42c806512322d94569892b04e21a8435486a712c219844ab88ef0fae105c5e388ab147e13bc28a8923067a13045164bc78b722a5c2de890d0ff2035c48c885900ca2d9430a8ad296cb0a6c13887d70d5219844774ad39262145c48c82710d52198447787d7140f105c2e848ef81560ff436f41b3875213dc1a840658b7221645e585b900ca24dc54b85bb125616f44868859103a23bc0c7873303660b3417782b91072089c3b0c18f04e21a76353862d0d3906ce12b818f04fa02ac3eb88ab0532174450384ef031e095c0d989230a2224c43a7c22b14c106ce277818f09821d82032c5b9152e16ec49585bd121a216440e88ef031e095c3fc80d7123223b43d684450c2622ac0328bc70d421a9c4a1895f0c5a1d7c399827d01561f5c14c80af03661d3c17385d90bce183c2a485d112621444491474f831e087c34ec4fb035d06ce54b85b910b220742dd892b031e2f1c350895f00ca035c48c8613115616f448688ef10720acc0d9874d112108de13e8b650d660fac3728ad2836722ac12b88ed0f5a1a84353895f0c5a09f405780ab0c661f5c34e82990c1e174411b874e80cb16e43fc80d71232216440e86131156111454b85bb125616f448688ef031e095c09d8bc70d421aa4353895f05fe18b413e80ab0fae0a6407e806700ca06cc27785d0978f16e442c8953152d23be20b83550fad164e39385e681af16e406b885886ab063c5e440d7978e002447780990b721fe454b825702d6104c2dc85bd121a16ec49588ed0f5a23245e983db0642164c14d829901ae207445584bf073e09c427d818f067a1a84354895f0dae280c13e835502220b44056895d806a00bc4ae45938b7216ec49585bd121a0cf454b8257082623b43d688c90ba213bc288851509b624c440e8949031e24dc2c9826b0872113435086a712be25843168a0304fa13ac08885770ae6262c11981ae97a716e42dd892b0b7a243419e8a97082610b422f893717a617442c9c25709de144428a8931103a063c13586a1128625843af84eb09d216ac2c985e697a72a5c12b85b90b7624ac14d8299103a22ac0bd818f09f620e41138a6091df23bc5e34bd180ae00ec06180dc91df104c2dc85bb1256248c27985bd121a0cf42608a9704ae09ac35086a712c2255c272857111dd2f3e229845d001923be4778b4b09a62d44229845d0a6224dc006852f0a92074c41c4bcd865a13525e3c5b90ff216f448685bb125623b43d688c9152e1b240418bc71246216412b84f301261f5c0558b6714820ffc1358193032204d409686a90c5e198430d802d01911d8612b82690d4225843b04bc7978e16e436485b90b7624ac54b881d031e16f44868093161321643eb825716112f2e54e86ae979313ec5b34bc7882616e43fc85bd121a2a5c28a8a3f11562f1c14d88590fae095c055813714830ffc5204bc78a2a104c2e84bc591de003400586c89787130427984d297830fec5dfc5cb12110ebe27b833d0dfe25841d783ea977b02543fa45c98b92249a047c5cb011d2eee45a8932863f008c18f4bb98a820b6245cc4f311712ede37f83e6976b13cc260876097670c94196894a976313cc2608a88927f168c2d3838500fa0eda10bc24d042e06f401e8059127e0ed42c7852b0b51085e1268217096a0ed41898215034a00f44e64baf92c613925d6c25d098206440e284e90c97192c3974bab87d62ea637386e08a5315cc0e48528974f0eec2258752974b1b9c3944ba384b22e7e2a08b9e97430cf40558b3109c92e7e4d182d882432b4c1f5408f811e04825cec2b705dd2e6e0be890e97330ad4177493b880611f4511893b13d1232e4aa82591195085e2d485a7042e14ac2c74b978c8619ac4c580e90bba0a9a090c12101812e5601680cc83971b740e5862e972700fc06e4b9188962b7a5c7c8110f56243a5c6c919122e2e2e30189129713184c30a892e970f10fc52e4b85936a10b450f473d84b2176439e82689707239c2ab85670ecd2e0647385610aa61d9a5bfc08d08552236177888c96f30b2c39c4ad189862b425a9c28f017203725a8c45f16970f6c19089be967b1a0431748838ac625220acc50509c1052e0ac814b00c1) (q (ReplayFast.packedGroup 6 0x65262bc60d114d3156049870a963713041948b1b09a9313e62785bf114d313e6278c538b7e2452628c60510ad2c3e1948b0e989f1834626c5bf1269312e3fa84170fd1195e484841711e107f610781fc8163195c058468f8d1e0732624c47d16511e4600b801b149a1e42623c387188b0ce40ac4c438c0a22a24e5c3291395310630488a4987f181c48b4c3d8c16244a61dc1df02fd30a60068c2891c700644714c3992a621ca61bc603125915162a2804d03d930d60af814f00c130ce19489aa986318143ea4b018a1a2c02617c8350aca15541a14c2d8aba15441a1445b88b61fd2236c46d067130ae0bc870a984b0a6c6124c2980161c52613c07f0b45309620885d0984710041fd88f09843182c4384c1f8c1a21aa048c0910e1530763068914938710f447d84451385306e30387d498330ca44d64c178c1a1f2a60ac60b120d304e045870a98231844496445b88b611b41a14c0f88d2301a606c6a712ae135a605c00b001a1bb2604c44b143d301e005800d0e35301619b836d0016003418e4c0387e22422600c60f12652ffe30988a697fb1bd44d48bf497f723cc23387e897f304440654bf78d5225945fac40512992fce43a82bf10412fb622f88de979f0ffc4824bbd8a0213cc40a423b89b617aa0d0c1a1047529ce0d08bce829706840a5423d834208f2005c1a1001500360d0800c94b7068452d420b8342082a180c1a106010bf60d082fc93a306844e84239834208e24f7c1a113dd0bb60d082ec80c306840304a258c0a24ca510c405144123ae303893291cf1164234834291bf0f6c4dc833a91b7183442e48d78c0e21d2469c60510e9233e03c807f037922665de870a90ff1824496486591e21eac48148478256031a405c60b125d1f1651284d48adb182c49643979266245c206890a86cf19ac074436191f61fd4235893283cf249c28b89248343239c03281e70342182c44c41a186c22fdc03281e706ce202c47585bb11be01940f387c50342236c30488d70b2a252446743698e462ee20d0c1a1101623ac28a8a3f0bd6138416083d301390d86539887f101623ac03281e70b220da41b082bf0ada16fc2de886511a60b7c4238bed03420a5c28a806503ce26dc1cb41b3867a06ca539ca731017239c405806497db2dec3e2480b8c06079a0d0c1a110152cf619e83e683430684473408f811e0a1a471cb3d03310e7615a888c834301941ce889903ce06843e2836786ce0e5e30488d6834316fc43285bb072d05d60ba81a08d3b0adc446439d83ce182c032439791be0d545fb436788321a720f3c8e311ce0e741cb83670b42142c46f851710162fcc46d85bd11a60cf45fa818f17da079c3504bf78b7a234a5fac5bf10c92fce1b388e3072e0e7447385110b412fbe0c7827e978b09745e24bed92a6211a539c2b711d5293e10e81b486cf0d9c473469d82c629ca1b3c36711c60e5c1ce8a4f11b614442dd88df0b7e21940c7884704ae169c134821d0d39293e1b381f5149d2fae39186f4949f13340d3818286cf238c40583670486239c28b8a4e86cf202c473836711c6145c0db8a4e8733095c16a827886cf238c1b4836106ce23ac2b78bed17d50d9e471839911be0d9c1b488430a62211c5f7886512a62fc6353895717852fbe2df88e6873314341cc4beb97d622625f6c513049a293a5f5c60700ca239a5f4ca8512b225525f3c9a315092f9612b8b9e97c704440634be186aa22725efcb5507992f7648f892d0a7a24ca5edc95310dd2f664928bd792e221c25eac25714192f4e44f88a5179718244554bc98a06140448e4bc7806a28e25e2c2df04f12ece22c846915052e8630b867f03310e162d383850b451d0602987408c6f037c31b4b79853226da5bac54912d52d961ec84e092d717644b540b58c86195c05a4b5d92460b544364a778aba154455e414594ee051258fc4f5163d2c863d58920963f130412b818f130213a257ac95310e92bce21f83bb07ea287a575c41905362912075c0eb08552ade22c85ea952f1574590439987320e742764a2f862a28ba015c25715d5005600a802a94570c545d94a2387fe2e821d2c38f0749284600c8b7491930c6458f47ad802e2bca243c393090d12061c984808ecf0c6457a459589ee16521d5c13b07551d2e3bc874a89e313c451545df87ee2d72155c2630555109e2ef842682df098c0b746f589e61bd2323c01b0c8d05662ad81588a4b155c55b434391ce1d9a011c02306850f8610882190a5d097e4da855b085a284427041fd82ea068a032c5b900ca23fc2de890d03fa2a5c2dd892b10b2093e1fc825704da1a8437f8b5c846313e4118402b806200ac12f4233941a089635b869a83fb16e4511881d0b7624ac27d82250b2216e42dd892b152e288c40e818f00ca23fc42c82570b7a24341dd88ed0f5a232411982690d421a9c4af89610c5a280c13e81b103fa02bc056806b0c5e18943a185250992131c30d857f09d60f84127452592c2092427385250afd08ce2dc85bb12562a5c511881d031e1c5c42c42258b7224c4511881d10b2019447f85bd121a16ec4958a9707ee13e40c78257067a08dc05680af11da1eb4464826d09f2063c35086a712be25843168a0309d206bc0d88225099208cc017861b15b12d1604580dc94472d142dc87d70536019447f8859152e095c2de890d0b76) (ReplayFast.packedGroup 6 0x16f40a28aeb1186306c46b82d50c0e2dec48548d78b7e235a4bdc8c3028a19ac28a8c470b7a25e4653897b05aa2dec60a497b8b7e30824bcc29b136d230e27181450cd617b41e38ca5193e1a466498a97067119de30188528cd7051462385ed0cd616ec48d860b123a2bac2df87cd0b7a21b45ae89030156177c38486b70e72213a335c66b0b7e16f433b8691118610144e588688d23311c0a285bf0d22230e31e879387ee254c4bc8a148cef311c0a286770b7a16fc575866b098213cc1948793080a1a2c39787010da626ac3c8832909e6130442f8869067a28cc64684e513ce0d442bc857b06e6121a3c9c32909e613044d587b88cef19ac33b87928f3b24144f1886e8f27319c31e46918f7221bc14d850f136d19de2de8a27182919ae623866b028a329457585bf0b7a1edc41d884b080a02ac33b87dd05760bbc2c68c950d5d19de202813712f62852335c80b0c0e311c0a28857142e2bac3ea85bf13c621d2332ca510e6d17d607486650ced131612b8a20861b04c46434145988e0f1c64e8145195a0c321ccc5bd101d05160a285bf0ffe204c2dd881509822ef419489ab0ff90c360a282338c16205a0a2cc47193a17d40a283c7080a1eac01b8399195a1314177825904ce04dc3f782c3028a311c64e85f5006e10143d58399078e32b426282ef04b2099c09b830d0bb60b3c4aa86a10d720a9415386a70c5a04fc09888d90f3220bc3c981ad038207140e484fb1586190c2de8681099619ac432819914d208ca262c2bb16861fba1ccc5bb0c1632844924145988e32741e38bd90bea32b42df85bb094232bc3ce88dd1176246c43785010652254c4ef82d504ae26ac35086a90d4e250c2d884c50986257c35c89650c5a255c36388c3073213640c581450d2220c20a2c329044e2a542a5830f006a042c0a28ca9131532be4b884fb137e21b2656c5110ab6138419c8463148d320e2dd87ce8beb2f6464e83c70bea2c1e288855b160d17d664e85bb10a232ac42784fb031e0ca42608c83103e0ae417785f5178932ae2df883a9907130411387c513f52f6665285bb0b7e182c5ec469185720bbc15282a7039a043c04286910caa186c05983f7190532a621b83ce994f182c3e84ca58c16214a651c5bb06aa24a2650c4fb0f2700dc1388a990d4e0c343c94aed8d521b5c5764c9f8c0e215a64ec6071036215c2df887505aa16ec4b98928952f0d9454b49bf89820ca44df49cb8776272a64dc35510d924e649c84e8958704c45614c99854a065e0b6819689cf16c42734a878b4e16a42a9858e802701240168013150d202e303880a992f0fdc50a4c9592a22852518ca311925083649384ef09e613dc48f892d0ab6324c19c836507660832649c5130ab61382648ca27101d323e27d8818862f0c5c18d84e4991b0eec1fb8b3c9913289c4344b0989e62c22046c08d0561197e1fb833d149a197c275434b86960f3a643c13f0c7d311e2f68309078e311a05ac0170169315e5268a7d0191313e1138a948427084c2c74c4787123106306884c970b080c273438988da2e1444f87bd113631042df885d0712310e2de889c9883315c44f4b85983a11b430687cb170a0b5461fc5bf10d52f4e4da8c4702b11b1611386c5061d2e162df886b16072dec56bc5bd120129a61de83bf01d122b61dd82488ce70aec3fa43798b6a253218cc319062a0f34456437586ea0de2236c46d00ca19ca4e0c9c115ad08c60c782308e8700d45084673926a11b6236889f187e1d0c236889f07ca19cc20b8a688e8711b444f83e50e8619cc534c29b148a30f246dc18516051d0e236884d08da19cc44f8c4f0c16244c435825711e6104448083bb07e609ac5c286a9121e259450a4673922a11b6306846d07ca315c20b88da8c47188c339457d8c1221c2236c46d0c1a310a236c46d0c1a226a236c7430c1a0f9462b857d07e6104444e883f08fa11b43f18b05067a275e2dd88a288db095c15d88790bb62f4c1dd85910a2e16ec451833d18921c0433e84c11142275c4da846d09c1236e14d8a4517a51d0e30683e518ae0a6c5228c4086670ccc136897907a115f662788da87cb15f41f2889f1022313c43582d50b7624444b9884c8beb29a4357457d922a0f963068c430c1a20fc62b85bb0c1a313c42e8c8918ae15f43a18257113a200c451818f190e254c58f86a112be17d41f2827c990f228430488a513ae14445b289b48e87200c42e85bb190d17c61fd84fb067a17c22fac4f50982258412485f5150115f62de8c56874f23142e98aa6874b0e942be86db0e860e9c3124c8b88b23012644cc4f18ae183442e889b19120b7c43c8605115220fc12b85bd113a0aec57987e294b3296439b4c898c1a313c62b85bb114620fc401897310b9321e4b988a2990b0eec1df80b299070ccc5ef49a5934a1aba640c5bb10a12a060c78a8098ff063c5e24c7d92a62122607c459181d31ee0c78bb498f3005c00c827e98ef13ec493437986f2136263ac6a112a531ce13c827b015a2842638c329105d31be0c586da98db0b54167885a98d717644654c698a2e08f40de4c6787760fdc4e54b31976a0fec19e8b3098cb18243f94c638d422552630c6091065317e26084f515c928b61dd8329145a13c262ec5150a2e243c27889128b6f13c437285b698b7182447c4c598c12214a0cac6170cfe)))) (q (q (ReplayFast.packedGroup 6 0x4c409f86b90cc218b43fa82a5054e03241618085106a07240e081c5061a02d457386670cea29a4124420d85aa183448a82d50c0e18cc11986c5106a15a416187f5026e2524106888d05aa215412c823312120ffc3398267006e2062362c20d0c0e18cc16a830903be0b14233856c8ce70b5442a820d111a18cc119890907fe181c47d860b0776255449686a9192625944ba420d85aa307416a88550bda181c319823312120ffc15c82bb106a1fd409b86730c1624b42ad89b5129210b447d8bd307761a8c3628927143e206419e85b3041a28b2339c2d50466181c319890907fe182c2f9892d0ab626d44a4842d11f62f4c47589fe8c670b5460e860705aa08cc484891f10aa18cc446867311f6176c167860b125a220c484891f10aa223412c88e50f4a20d44aa86a112be1ae450682a510e607240e285c912aa1a9c4ab84c109e62f0c4658bcd0a961d9a339c3bb17ee2552319c2d5123e2154484863311f6181c11982d507fe0aec3fa813704e21aa4353866112ae031c0558873129214c45e18a328c6718cc119446b968619ca16ac5bd13c60b54303823313962b4c3478b870b7e310460d860d10d602ac4da8c1708d61fb260dc60d12012b4e4e589e30c0e104c4a0c45f128225224e5c2d50c0e08cc4e58c1b111a16fc306884d04b22404569886a98371a3c2df82bb18821834480886b18361fb260fcafd09e1272e4f189cb0c0d306e0558c1693c716f44f14c17826e26324f1c145109208cc47889e316bd305611d83da981f09745064bd98fd61f7c1aa87f0970f183461e42d58c0e0b545c3814516be16fc60f845f136a30825ebc55b136a17441e984e0970f0b540a2860d16be272c61f4b5f8b7e219a5aec8111397104c5f648eb867a249a375c54d0a761b8a303c60711d518ce1ff89ca876318cc37583b096a316f443a881b160b328c4854ac3920221ac1aa8910951b131c2724a818156257c37f8a808c0f181c64f82330b7e21d416a87490156285a540cb5f141926fe1ed8095063926ee57c8afa890b1bfc242468f880e0ffc480442381e602621a5c42307820f9a119c2330fa60d2c2f6830908da1a3c22f89bb0adb26d42b649bb8d1e08cc1a585ed06121f4c236841517d919962ba84f709c90d2e119860712661994305892d146208cc42a860b125a181c49982710d42257c3328819069626ec4398a6b17a6249a4ddc2330c1624b430389330cca156c4dd8233177e08cc42a88fb04e21aa44b2897187760fdc1e5434b8466215447d860b125a181c49982710d4e18b435489650cca23943d288c1059e223415c883517a626d4113892718ee10b40da81af005e00d40c48a8d0c360efc1a588068c3b096444640b18c3a02c246ec59b0bd519961198665124e23742e3890891bb08cc42a88fb0cca17244398793123d22ee3c989088d1f08cc475466b992e2422332c233123e181c499866b10e617b411988550fa623ec27184c10cca0c24236820d186519ae119891f046623ec2e58a2712111996119885511f6206427a89be846717b41848a8115a219ac119829b0a2a1742119c66b0cca2a0411983090bda11b434785bb0c0e24a4405c45f13691a3e2dd860b124908ce54086650cd61a3c2f6830908da202c22f85bf136a08cc3058bd690172a04332866b0d1e181c40d85bf12e221d2347c5ed061211b4303885708be26d4652466b8cca0c242f68a8115a211b4303866b17da2482335ca810cca17b4184846d15a219ac5f685ed061211b4575880a8cd72a04332866b0c0e2b0c2df868f0b762052347c3090bda2b4430585ed061211b445d888d18da176c12c89550d42257c35c89fd054e0a942dd892910de117c3998739010a043c280818712aa1a844af874d0b762374353862d04b22a9c5a584c30e8606d4113822f0d1d1d0e0178742917717b4184846d160a16ec49488dd117621bc15d85bd05aa095c4a989490fe2241435086a70a62158c4af869910621ce444a8227015e07b40248c72960b2fb44974ac38c0e2a04332866b0bda0c242368ad1098216fc582881b15861ffa582c309098217b42368ad109ea2d4427a84c112e62c125a8c2d5160b2d4443a466b861217b4568846d0c0e2fb442b4665861217b4540866b08da05143328607160a23f24bcc51512f12c166568b048ccb051418485ed0b7e219c23688f516ba203457585bb0b7a23e447b88f10cca13c25aec2d5028a254c350895f14d62c6e2dd88f6960b182c47c466b8cd62122568c41908d92a0630387d51502305c0a287c708be26d46534a818c0e1f5454087b70f9a320c60b84c1028a1f1c2df87b91587117c1ed85eb064214c46068952955b14c44de8a84950305143e38413182d08962608225140529de5c085ea946716fc2e4401b803600642744a2d8e5e1c0427285ef165128862a384d0942b03cc04e487b90f6176c55649eb84ba176c64c8bc4865f0cbc1e849df911a27064aa88548a6b13cc58d45298a6a14a24dbc3f5170d26ae1fa8c4892f731e44f54013865a004a1d2c3950749235e1fb8a2c86370c6c56845dd87ea2c12294c5dd0a51230e12d89c08f3b13d4540469188be303a107c55b14ed05d6107817488f711ec2178aca8cd721540a2c691028a19ac28a8c470b7a25e42df8c83190216ec3ce46918cd605142f683c709c625ec3488c4712f6) (q (ReplayFast.packedGroup 6 0xeda552caa50bf12ebe14c85bb082e16e42de85bf147e2914448890709de14540f3887111c21e845f6891d11be130419e88531226024c234845904ae0fec23e800f156a2d960b5851f15a726b41378325065a1a843b38bb6816709f413c811101652b06159888c817f033c05f4a8d96f6203a1b6c36d001a002c18e83da91d70c2c47546078616181c4864a6192ca0f423e2c4c1065214043e289f888ff1764124411788fe038c1f68703022d1a3627d868d17692796263857e92bb0cf427d818f04ae09a435086a712be25843168a0304fa13a44fc82e505c602b4264895c93af130427a8baf150915ce04a857293770b7c3a448ab939611b216ac5bf107e16ec45185b910ba0b5444f88ab08da16f43de889d0d1e254c19e80ab0d421bfc1f2494192a61a9c4ab862d0a02130458f89f9068a135216ac09511360b54450883f0b7a22743c985bf10b90b5616a8797812a226a235c6ff07fe02ac16bca810be60fb216ac8a50b7a22742508787112e0f1c1dd83f705aa2bac2df883f0f7a027442e80ab01e6095c59f895306f22dec01986a108d6257c5608aa885ab200c45285bd113a0fdc1dd83c70a221e1c44b8893107e16fc42e85bb04ae228c19e84fb031e08dc05789cb00ca32b445482d70ba62cb44a98a610abe154435086a9104a1e5c1248965043e08a421084c705a921e623b8b28901700dc2038b388ae70e244554099801202621f2c47d07d907c64d98098830315cc5464137826e09a2081c0b511fe11443eb4095914e01940f8818103e20254401883f02061ef41388be30d41040e2f681031142025420b894107c907c6452809517c2040c4508093012e1bc44e5817b08da202c1644141867a2c7a081c095100620fc2dd85bf1146217458f833d1885025604a81790206050445385171396104c45288ab17da060630188a88283227c0a0818108d9050604a80090282229a0c0c5ed13c9040e453809502ee05e4004883f04e21a9c4ab81810132040c0838879113e104c0f84879812a0604004814083e32094450889f1376275c45241818536281a04ac6f1012a229c0c088a9059205f40f881f5114221e45fc88a490f320fc13886a112c2145c2d185bb0b7a15c44518ad311390606453883f04e21a844af86f101261ef40c082b910f2096460d85bf10ba0b7c5068c428303229c0c0851516ca229460e85eb09be0f6c2098bca983b117c5e54b658ab62d942f549e580ca229a0a0cc1b0f7a20fc378816b0b7e21744a986a10d52257c37f86611886095c3c3889711260ff423e80ab17aa0fa413e80c70192080c17283c30282279260dc5b91155305e302806493af2ee44eb4bf98c0601925e5c5b91796227a5fbcbb917e3258c2784be380ca16ec2df85bd1146217444e80ab0d9d2f8640187bd0b7616fc2de88a317c221725c3c36306d615ba4d4c9a9192d1b3e4b0895f0aea13e40c786ce8e83140457240c182360302089c1130e7104360868bf8864f00b4193835a8aff0e543a0857e817f046c05f455d8aba16a25a1c6ab0e6d1296384873709492cde291816d0402000a592cb2512a52bf64de8bb895a713042798b1c94fb2cdc4774a6984ee22e2518c0ab14810c2e2e2830a945b102c46f430b93960c2a4c2c5bd16f623c23c8c54917850c2e4c2830b0f2126162f680651309286e055825714812616439885504ae261452089d493c72fc413449cb8bda01924d0c4c114450de61bc8952930b02ac4ea4975815626324a4c345149923ae62688768c0f16f449a4451816a114430348478c6a211a396c72d1209232e5aa8a18917f1bec5c8488381fa0df42f3485b84ae096442d4843980e154c48945258a4a210c2a9891c860b047418244518b8a16cc22847918f222752432cc3910a911462e1845112121e4642a8b7b10e51cb64288b7b10dd1b16089848a8ceb280c57e88be8ce726e42b384e08ccf1714439465d877a0f2a319c18902dd183621f80f88c17019449a4451816a1144303c9350b6702d403244518b8a11422d6c3f907ba1e4453e8a9288d70454235456d821a2f8a23dc6ab111911ae08681110e59114605a830b00ca215443989d50717254c1fc837981562c9211ec23d0a2e16a218dc3bb0e590c3e432880e861b0e4459488d085af16ec54b42d58e1a262a131c263038a2782167c31b09a908ce19583568443144c2d1420d871611ca0fcc0050e2904fe13c827b032606444d041378b66135a098c06701f902d616a8c1d02620b5430380b508be15b2098c2d50c0e02d41068c1d08122fb205ac23305aa215447287a50c0e17b418488fb0712182c202892d016a2064098888d059e176c12c89550d421aa435389430d7225944ab86c7054e0a9409f883505861fd409b80e304ce0c3c01981f9046904fe44684a111f6101447288c10bc2077c0e482c501e604fc48f8c9306420f341e88339077a0dbc228413f880a0ca45fa83d10b620ef426b854b08a104c616a80b51032181c42a88fb0c1624b447287a5118208cc15c82bb106a1fd40988a31123d04c609b84050c160ca45a182710d1600cc35486a70cba1da44b2895717ea0f441bc8a1b0b5a16c41de844909e6135c29c82d7130a08840ff847b0bf102d616a8855046623ec202820d07ba23943d28607006e1eac235888d059e176c12c895504ce1a8435486a7026e) (ReplayFast.packedGroup 6 0x1e2600380050f5d1e0e3c186c88eeb02d418586c88e3b16f43d345958b661bc20fcc007000a1c743d3801d003e1dd43c4858b147e07e4287851503ce16543cd4775800e001438e87a7003a007c2288775053603740ab809a90a3055404d483187fe2dca010c007000a00843d7c7830de202d43d748158b761e9a010c7a70a2e008400e8297131d1fc614b8a448f0716e43d3477f8aa21682396c24d0a2616a232ec4350cb918f612b877e87031e0c2df87a684771f4440b890706aa21c20f3c927047620c40f389110e5a24fc451816308320afc15e89290fe20e0431e842d089612fc47b8b7107b518f61c0891b10a224fc451823b1062079c488872d0566222412c8b7909de0a640b1863d0b22091c18982cb07b20ca44aa89ad0d5216c44b283ce8c7b0e0448d893f114608ec41882bf12520acc4448851124a0f3629e896a870324fc451823b1062079c488872d08320afc4948299168e2d5a11dc1e712221cb449f88a310a208ec48d892708322de4277838111ee16fc437825704de1a9c4ab8bed125215243148b1914010e06493823b12360e0464b863c8703249c42886fd12fe29ca11dc23b120a16f4493423b870223dc493872d03ce244420a893f1146058c14c8b790b722d1c49589250c0624a422f8b13047612fa1c0c93f11461cb40f3891107022de44934381870224942888926870313bc49383f7077621440f389110e5a24fc4518163083225e42df881510de08ac12b89530d421aa435386ff12ca18b450f83cd036a10b41a28879097108ee1c0823b067525e639681e712f224423e7c2190b1d1e7e22586a28e5b249c3e78851137224a457c88150f3e228c39687f116ba23dc22586fb16352d7614b81e71222104c5228b5780ca180c492472d8f9e1e7c45182b511121f3c2df85bd10de1cb40324b1b95be18f257cc8510f9e00dc2df886f12a61aa433085bd15f12c5e58b895495f31f3c4828bcf149126e63e789b90f3e228a572c0ab137526e603287cf0b7a16fc43782b711121cb616f872c8cc7276464b421780d20d62069cc3501a6269a0f3c92703ce2494304806483cf249c42889b903ce205410b888904b22b943f882690d522594330893f114616443318a190f9e0f642dc85bf12560b7c4374aa593b2286210bc93f11460ad449f88a30fe20adc1598929106226e42a4844510a2079c5de8a3683cf249c2c881e7127e085c45149b9927e228c4dc8aa50fe12b9649f88a3154b0b044948605125616e44934a738b7e2f6a4f9c259055126e648d893f114626e440a8513124e085e14b82170ba126e642889f311ee249c2df886f137218f24f9c927127e228c2888a070f9e04e44f94a078532281a4f9c80b10a126e612b8af293531bec50c499b814e04b40634993805218aa4c1c9a90f1d24fe2d989268f3f02d4185892a842f16443cf80650b7216fc05a82d5049a085c488893f130600ec06d831305da18145db892904322a1c2c78365076d260e2c880b505aa093401e805900f218145438928927f09344e681bd034a277410a893f0625085e5bc8216912314f427e84d08ebb04e459c467d85aa229a33ac2590bb609222f7c22b04de266c0f643df87be317a2c9caa50bf216c44c143ef8bb60a9c4f080e301ca1d721ecc89113e609141ec88f50b7614445bc85b900ca23cc54b8b2d0ab60f821ecc849101a16fc43383d90a1625cc47b43d984ae0a642e8841111e20f6458d43e18c0a23f21ecc33d0ce9091614c84170b7216f42df85bb0ba201942778511012609143ff886f10d220ec383886d02d613041ec88750ba61814435816315f20cec1ed842d14e60fbc1f0882087df1d041efc5490b250f662dd886f10da130419e88630f022fb446f886b17660fec23e851f056e216c56942458532105c2df85d10a2201942dd85b907b20f6c21683df10a2254c350894312be1d7c39c809f048a0afc0c1424592360a644948baf0ba6162c2f3803f0a92091441843df8532105c2de85bb00ca174428885bf07b20f6c04984ef0b72264c26083df10961bbc3fe833d18f61cbc39a87230dce0fbc5e5885702c629cc572881f07c309141238555007e0c4c2c582b307c22d5a1f7c16b108a1df422f846908b2213400683fb0a3e0f9423c80ad145613521efc4c104ae0f7c5e5846908b225cc3bc8809101e2d7455186c3067a0fec23e8b6487bf2fb422e845307be250440d43df8ba6095c26089730ef22024402880f15461b0c19e851f02d60f7c33e87010e5e26b42728325065a1d9c2f783ee8cfb1c8c33e8bcd1441264e4098973109d0f6619d83d913720e044c98baf17962484302890e97972f2c40d894110ad2f2e5e5860510992f2e4b9860510212ebe488860512511ad623e86b30d6a1b9437385f093e716fc2dd892510e2205c4b98852912327cc5d78417053216e444885bb0b7a16fc2e884ef0a2e14540f38871125e22f447087a1120e247442980930ba6003c0b583df0e9128861e183c10ece28ac51043df84ae130419e80af015a254c35086a90d4e257c4b082490dae255c27283df07822f342bc897b1456279a5d7cbaf11f1258e4b18bc2975f2bac47985b911fa181447f49f385322ebc5af88f904e616e4126851715d623fc2de88f311e211f415b88810bb62edc12e8571109227cc2fc4bb7870a24fc2d3831314ea))) (q (q (ReplayFast.packedGroup 6 0x1fb40a2886f110a176438d889f01b2077c459879518a621ac12e82df122a145c14b85d112020fcc4798c090896254c1df83330d42250c4af86b90ebe1ccc1528b37133924065038b030f9523560a285e1171921be06c871b0566227a428c0d90e360af444f48438d72257c12e8279054a06140df821a8e371c6c3e5830908da20c62dc891481b30364426475b8eb62544225801c88ff097423f420984122872390c4c10e422f0a416c6ab0e11036606c87a398a621aa3b0c6870e46317a23ac29502aa0c4a1c4c1d700b9036641680d90c4e24540a283891022254c35389570ec211d4288850b18be243a3b0c389102220c444f846d044e1d842e04475828a20c412b8299140e174447983f3082224041dd8c090fda0ad444282df0f450e264188517184a240414d85d1082e23cc1dd83f304ae051450f844b0fda145c14d85d1082e16e4032838905be11d2418c2cb0f9620c428888430e36227c14b824d0ba216f418983f3120204ac1bc484392a61a9c31688110f9600dc4fc85ba9063095c0a2890f0a9209a43538957178616ea3d3c9150c061e8a313c62712291e8e2dc89188c4f01945c5814481b324542d9882d04ae189c13486a712ae051444f80d9121e15245e1879b8b76245206cc257122a03644088a030b75036648a82570e6606140a285e10a2a0a5c2dc8b8d0ba209342de81bd1202283406c87ca8f1302e45c9478387e6104452e89008e3702d41858918828b051442646918a1a09342a985810b450fbe13183ee8d1f06841894689934613620a2c145122917be18083128b270a2c53f4507845606ba1b4c0b9050d05161b488f30a0e0514032423192a61a24118450786d2245c03288f30a0e243c44f85bb09e6130419482b714120bba283c89f0d3a23cc28388f30b7a24042dd8259085a1e5446a826f07ee0eec2ed82590d421aa437f824912ca32341e4880709062d22283c89f0f2a22cc15b82ef04b217ac4da82bf058214c4489882d0fda164c2838515102208ac2f7826f009a011c35086a70dfe1a640f485bd0382072448084871919164e15b82ef0bd6155c2b38c07136a244c2ed82590b7e21ac16f8b030f960a642de85bb0ba2240419e857509ee0fcc2c984770856037c15389450d790da648b8065016a227c1b486910e361cfc3e582bf105a0adc17782590f2a22cc46a85bf0b7616f416089b510d6240434787ed12260b7c055833d09ee2f544ba82370d5a1abc09a8191005a1aec1f7473f882e3054503471b86d21a4438d871d882e237a38dc0b5113e0adc17787cb0b7a24044aa86a112be16fc43580ab0b190da61b485eb0aae243c1b2836b108602d444f82bf105a28b42dd8bf712011c664b9848585be1a721b4c0b5113e0afc41682c10fda1e5445988d50b7e16ec2de886b120212143e58417140e0a641b4895d10210da605a889f0e32291462e8369121d1216480833d10d6095c28f80b5113e1e5445988d5124e1a3c0558811148204d438c890f09e61304136874916ce004c4d686a105c6064419284848e33155c28a84e107a628fa1b4c91306d21cba37ac22b15211bc614b829b114a1f4405a830b12611bb619e8a4d174a1bd213ac3c704e90b862ed82e10af6164a374c03314711b262df887084eb23e42de89070b7e21c405587d10c7a09d413b8a070b76145448e8bb51302214a090c6ff12c20482361c24b14a518f649683d90fa1034e23484591569001600280d2847b001411e45af800a26fa2cac00518d1162e0028c34834300140d0414b800a052a18ec00506390e06002873e8603001452d420b800a082a17ec00506010bb600282fc847300144e841f9800a08e20f3c00513dd018600282ec80bb0014030405b88ee17e202ac58905f21802010c44b000e09bc354894312ca1d7c00ec9ed0bcd001e2d785b50ea50016003800503ce1c6c00e87830041007e30486c8803b001c00287a710de001c002801f001e007438e86ed0f4e1b0c1c080b50de2162c38a8a070b76144419e86e9163e1bba00fc007000a079c3cd871a803b0014003858b0e2a1e9c00e829903ce22aa00ec789003e001c002858b003a1c5200fc63d070100760028851000e00140f3871b00aa017402d899708021bbc02a805d00b6265c00380050f4e007400f80dd08221bb41dd81e70e36287c536843d03f1162e00280070f461e9a0fcc2c10e31079e3d38007000a07e420c871500aa017402d8413132e103437683810dde093c0f341f98f4e001c00285950b1600843d38007000a28fc38e85150dda07e44e58bed0d92180c38c481586aa16ea3e7c22b14c5162e00380050f4e007c00e87890b161c543d1c6c3006e0e0437785bd10621bb2010c0210f45079e40a81e689c7138c3e7421389c6084a493c4e3158524962718bd89237138c543491197a6079a482c4e318ed23de62281e69147138c5de48899602079a0fec4e303f905660ac81e690f3138c54b419f833e079a2c3c58703cd16062c081e68a0f141c0f345c18b82079a2e3c5c703cd143628681e68a1314240f3450f8a1e079a28ec4e30a39068e27181a28937138c24d41a589c60692276c4ed03cd127e271849e8b0b16140f3458f89c6163a28cc4e30a31008e27180228a0b14140f3450b8a16079a2ddc5bb03cd21be2dc86c88f5f16f424e479b800e00143c1c6090f05) (ReplayFast.packedGroup 6 0xc4c2e8883100ba036c4ee8385076e169a422c84d0f8e2124422880d0b7e2ba44334845859621242dc88ff049a145c18985d102562d7c1f987c705be220415b88fd06f22112428c9590f2121363e38849130a2d7a422c84511e117be1da84910bdd2116302838e90630e442e8478980ae1e223bfc07901b112e60b2815309711c5e07280f88b9f16043bf45698d961b72251c45d08a62a0a148c2910f2d0a4e30d862e852320fc2e7856905aa0a443de8999052616ec401885d09f2063c5588716852320fc2de889d0b9e15a441283f905aa1bd4401829110ba254c5aa8b3f01561a844cf86ff12910e2e12c826b0d42257c55f84a3141a0e2c59f82db104f01a43c145cf812a226c13886a912ca173c2f5842d0b7a138444e8321132920461b28b2c90131dcc3df87b907df1fb43e4414382860fba3f6c14312b91f9e0a18a208f97050c47146eb82861baa3e1c14312950ec60a183b0859f050c167413f828604fa3a1c1430e8508d60a18234802b050c00a41cb8286072a3d6c14314551e9e0a188c68f47050c5cb479f828628423cec14311911d9e0a1876685cf050c173479b82861eb23c5c14315b11e0e0a18aa88ee3050c562475782862aba3a3c1431315153e0a1854e889f050c227473782862b2a1afc14306bd187e0a1861e8c63050c31846e382861b8a312c1430c49190e0a186428c7f050c31f40538286014a374c1430ead1b760a186dc8c5f050c31746df82861e2a36cc14313b51b460a18a2e8d87050c4bd465b876612a20bfc00902fd121e55583bb0e1a121a313c9530e8a31fa058c017021e02c2303cbc504fa1d1c3dd425580be09522b9c15300b9133e17d84670c0112fe1d9845d095508e61da8238897b12b403e84aa89770e4c2ad88de8287050c422411f895612a408f8165097301740f385870b4d12de0a18ad2825f0b7c4f54117825e045a0cac019032912d620386e889670a3453f44b182be1b0a250c39317f5106e250841a82d312840b4446f894211ba20ec4a108390ede25083b6873712841cd4499894212621a0c4a1068111c6250847081b312f406c44af89760362256c4b901b112ae25b80d8895312fc06c416182c203620b2c16501b105360a680d882a3054406c415382a60362246c48d01b1115e22b80d888ab115406c445388a6036224bc4b301b1058e0b180d88813102406c440f881e036224ac4ad01b1124e25880d8892312d406c43b5876a0362247c4af01b111b625580d888d7125406c4467892e0362232c49101b1118e24780d888c3124c06c43b38766036222ec45d01b1117e23280d88833118c06c441588c203620abc15701b1056e0ad80d88827119c06c440d895203621cac41501b10e4e22f80d88723106406c438f881a0362199c41301b105760ae80d8861b16044fa4143828623920a2ca510db1050e2dd88e502860e3c1998809028a236428a8391061a225a1c8c5b311c90c365bc8392828b050c472814511c2180c2dc88ec828b23941c7833310120a6c0a18517061a225c0a285d0861b2bac06c8517184a281c611830d11990cce0a18395072211ac47680b5112e11b446c833313ae1cdc2a4897f104e2554560446d91ca0e3c23588ed016a225c14c81430c0a03643018419168e2382235c5b911c9051620c81448817254c547879c871f0e3c0a188e5072703642dc860511d90e3e3e1838f028623941c9839107e6103420988d1119a1144646889713fe1c24225897f0fce25541ce438f91ca0e3c2df88630b7a1f0c1c9839511a2102c51f851509de268446c440b8f8623441aa8808871f23942d98896828723940a1838f0f860ffc235438f91ca11b4205806516f20e3a205c8e911ca11b40a183f30816202428a85bd17da23441fb88cc881713bc1c8839511ca16fc205446d8286239406c83fb08d716f4468438f816a225a186c39507220e3c26084f306521b420a1c8e5028623341c985bd061a1c244bf846a86671304279833288d723942df846c8817218c12b818f16d5050e472806511d2133c06c88e5072217b4304814311c215cc20b840b0f8623442df8863058202ac23587e70cb61b7a2b9c8e50b7e218c3f88809031e0adc2de887d11a21ad45e244cf91ca0e4c1ca841300ca02d444b82b70b7e21f443185db05be17e43b886b714d6202451f851517d911b64a9886286670e441ca84e4828b184c06c41438ae602d406c846d0fae02d4303840702860de405a88ea81b31e6c06c8ad7122903661ee81451226133c48a851101b20ccc4088065016a16fc44f8927140e1f2a267c84d121e0ccc40889410f4505163d3814481b3189c48a80d9099e1fb445544e78982282a06cc4cf11e603640ef87cb08a220c2267c84d11e61e0c3e5891509ce101426744e7866614445c744cf90a2133c47981450f3e1cbc3c187cb122a0364228889f048e0ccc408886f0b7e157c43585a304ae063c2b884e7181121be4798333171d214647987830f962454228889f066603642858b6f171d133e479814508961e0c3e58451113e03642778b6f121e09c401086a9099e29823c1c14518a621ac4a986a912ca112c1998811122a1e0c4e5846d0532174428585111282243a418cae3113d1fb657080d88f2b0ca41e785b111210cce41883328e37112c19483bf93b20f42199c0d91736213446a891910a2)) (q (ReplayFast.packedGroup 6 0x46c53f814b0139046e49a8105126621540ce8605051221ac189830105d62324446891f018309640604105878e0b0404e408f81aa15cc1894081903202f432084d50b92020447d8855011e0c043e9811b05960bdc175888d020a04a448f817d106a018c42a8259126a1e94460826f0d421aa416086b90fea050c024832b005a1882094c92d10aa2e8c45a410585d6223412c8301051204a4082411b90aa0bac446825905ee0c044998945020b247c060c4c109e63062047c2890fa60a1c04f85cb12120fe404782bf12660af43fa8b910de61bfc5ad408f8512172c48483bb0fa60fe4047885501820414216800f0795030614485c5126a24cc2e98287013e1f4c2e589091276023c189883512661f4c48483f90182057400487f5058e2e9c1c682b10a62150c48f81db044224b2082c5cb0b8a0a2414388550626046c06082b70bd604144da8656820b22340048835125a2e8c48f84b30aae10ac0ee849f0682086c431408b92de247a040c8190c8202f42e484d50fa6022c0408289050e172c38540d582ca0c4a040c93310aa0a243d288c105960c0417b82eb00c624d44468081020a0b043fa82bf106a035448f81298a26156c46785a881ab096426084f304de004c43e86a081030bac446825905ee24d42ed830105960a240b2839305820afc41a80d5037a02044968ba3123e137444f4081876a12a40408409025103561c9893500f212a425783f3081211dc484889f0a62026449689b513c6247a04cc33d0aea17e43b7876d0dce1b944a583e6811720643208289017a172426a808b106a026417a830105ee0bcc49a8683122e059406a84af0952102424e836b0b1e25224a5c5b10cc925260fa81f9186d0356467817d01a91a0e17b893507aa181417b830105ea114c0b289350c0624b41da80d90b96127204cc289011620d414382bd0132304a045c683123e022c18082f7128b24d43028603125a232628983b50a57169c2d4852b09c5022e1448683123e0a1c0458c2a8d072efc1ee868311920bdc48bc6051269232614482870e170c4c04580c08d0717141ee8549099a077c2f089350c0624b432b82f506020bac18883b5058e105427984af11922e1c24e465785120a1c18989b30181164e189815d058d0e361fc8549174d06de23b80d8817b13543e98593103206dc40c85c9071a06841208835049a24b414480bd0cae2ee439582b712fe277a1c6c38d049a30dc49946579856247a320c4d50b2b1f4c2c9c8a7016a0c2c49a451996862ed226ac819000a106e20d88a68967159c2ab800a885f118c22a84ae883702d41c6c5c51269066e0b0819a86d31a0c371428f8e1a10bc140c6310e1d096e2e585c5000a227405a890c83730ed4254410585ee246206ac3b50a3103463fc80cf8c0a1fda05cc2f506d102de192854b1511007e494892c801f1bf44bf89550d3900162e58a3304e6069c082809f016e02e40d080cf07e6001400788c10f4a242419e88551856247c26084f3050223ec1ca870b02d605dc41a8593126a11f41f28b310e021c1439186d50dca134c3c88bcd122e139429c89330af61d9c16082b7032a312c446825b01ca1902007c105019e035400280b9034202dc1478391096606e40688179003e003a068c28f020a02e4067800501aa06e451981a109660e4420b83f3013e03440f9838d05030cf45878a4c837306842ca8281062503460678005020a02e40d084b3072228cc32b890d12060ca426084f309aa1ca44b28a190fd60b044a440cf820a034406781b883e7248c304891c81a3034408241b9820a0a144a2419b8952041c52f4105851e269c2c581b901ba269c2c5828f020a0a1c0db8312820b16fc484819b072a23ec1dd85c5126a1e9446083f314660b2c18082eb00c62234082892d11ae247c0be817910aa20d404882590fea09bc35086a90d7225945b48142820b0c0412589a70b160a3c2f78a5303e60414094419b8b7e0a3c2e28935083618241ea8c55012e024c496819b05ea0bac302834101e224cc51d8a7683730a3c0dc803b06020a1a4a4c605121523fe3028920871b316c47f412980a20e340944945851e0c4c5a981a0927f315447d492b926221644918b9f107124a649a89278c0624ca48cc92d0c1224d248bc37706e60d4248ac16102a20172164c1df0591244e1ca83b90955243e20f84ac82530d8c1d984af02521272480c4b9095d23de50e84ec91e70ad43ee48ed856e20fa475c1c903821d1a474c163062508be1178aee904f031c41380c88ef7187c3bd48e58c3e1c4a471c937099a238619988aa840709dc10189530d5219844cd80c9164a01a417348d989da23562e3831e91a318a44a948cd81020172464c5a90b4a14342b8833d16462f0a463c19f138922ce4aa888c91570e4c46f489f872617aa44bc673072623da013c0270369224616f825d00062782162c1df0589056e0ad805c817b0bd405e8286910b115420c871e82a7054c23580d8910310642f5487d8d72050a437c0e501ce1f0a0fcc1f90b4921ae0a9886382ca0172426c3b501b10f861f08299051a0a5c3e38867101a16ec56383e1051a31f44334845934a2f521f0c5bb0b7223fc2c8884507b20b2c2df886705be22044268313056e0f840b1484d908a16fc433884d101a13ec424821d14c521362c883d90596093428b89f712ee) (ReplayFast.packedGroup 6 0x121c42786030b91121e39a87b70b72216405a883f0c82121c42483330b7e20ec06b87fd06aa195e2de884a890f16e442c86570e6a1edc32086b1071e212c24385ab8ffa0d5465544878c821ac41c7884b067a1cd43db840509ee16e442c85750efa16fc41d85df01561c0438287030cbe254436a86e50ed6064c3ed8665030220f42d5817905be1bbc2fc80830906121c36889e68d6316e442c80b5107e035c2dc8859016a20fc2df883b0aea1ff43678477056e20f42ed82df18fe1ac42fc46cf8b72216439a87b70b7e20ec3fe8355109600dc202802307e2027c3678b768e6b13dc2dc88590aea02d441f864105321cec1c881630b7a17442df884b0a2a20ec19e87fd031e050c301873510ae1b9c39f88490cbe323404f847701ba1dfc5c9473f87261cfa320c5b90c811e7e17287570f3e2d623fdc5b910b202d441f870112a21f6c42b8b9111e51f6e2dc8859016a23b2237c2c108dd1f1656080f68f6b091c07b47618ec2313a3b7c0370f891db62348a468b9317242d9883e8e770e4433b45c98b920ccc424838f10960eec1f98857129a1be44ab878f0ad1172642b82b7099a0afc2df883b107a09742c885bb0b9216e4495470b87fe29222e4c5910b9119de2df86768dc30acc07b412780ae053c0938b928cef20ec38580650b7602d441f87f10ffa19dc42b84850dc119de42780b5107e16f44258c7b0e5e1c8c62f86770e1f03dc16f8ac08e17214c03285c9816a20fc2de85bb0b92195a370c84f016a20fc2de884b0b761b842e4c84b109e214c62c85c909e222ac3978beb109119de2de85bb00ca212c33b86e18b22289c1ec46838a820ae615c80f6802b1c2431a86b7031e09f45f782e305ca0054064448787f2121a32bc60310ad19063048858857b0af407b46218fea1f7412c8bf90fee1fbc3fa85bb057e2e7c07b45c98a8215a615f80f6866b0acc15f888e862b0c542b483348b6f186c057862e8ae714e42a5863089bb08145c244d5946621ca0adc5db054e098c437414d829a056a259cc27076d127e4bf8b4087eb0fd4160889a87eb0b0404a43c9880e1f4a1c6c07d10e509ee169827a86b71a04317434b88120a262468381130e10aa143c37706e60d6a141c05510d612ba112c4690bd5088620483da828713e453840f7906a03dc41b8c170285046e0c78a3c81ef046c40f8835153603dc112414b92fa254a07bc835029603dc53e814283b72d5456f4143906a16fc41080650b7a20ac0a18837023603dc15b882305be2dec40f414383b620d40a1814b8b7a20aa0a1c833106a046c0a187fb052e145c0a585bb106a1744199882901ee177c54d414b906a145c08d82970ba20ccc41480f70e121c044bf895117221f6c15a882312aa1cea0a1c83501ee0a1c40a88208237046c41a412987fe0cf41a583eb167a18c4054870e81ef20d4032828701ee20d40a581290f6a050c2f680b5104a088463081050b75088641482830b7a20ac1fa88210ff608842dd42878b7e20d2141c43f044b0b043ed40f7906a2a6c3da88350296089441985bb02861fec14180b501ee2092112c2250507019441a42258f6a20d41c881291052050c3fd80b5104a0a640b185bf0b7a17442dd8821105613bc2ba818f067a197c27581b7813e1cd45c980dd0dce01e40db8c8c833b133428d414b906a052c5fc8836829720d43da814b106e06741c8412189f60cf40c783bb07921bcc37c86ff12c2048436a847909d202b41a883570992131c1d0802f0f8508861dd882f18e22d3c63d419d833a20d20a5c835153620cc41a812910521ed40a187fb023616ec0c782990b7a17444158511161220ba094c7b5106a052c09488330b76144441788350b7e20840a187fb1282207a07bc299056e03dc41141dd88b2237a094c7b503b620dc0ee8825103e185409441e388b20f6a094c14b02861fec44f84dd0251077641a81430ff616e441c881f0c120e4c44f873f0251076e41a85b90c0620e20a5c835140e046e08d8064828720d40ed8143106a052c28a882f0a2e20cc05a882518c2077441481e30c0620da10dc21d1451078e002882109820adc2de8823105609742ed83bb0b6d07761c88603115620da0a5c143106a0a6c0a581dd0b7220e405a85d1184a2a6c41284171056318415b833d10520eec0828823135620bc12e85db0dce130437041dd906a0a6c0a58837033b16e40ce41db8b7220e20cec6051071052e4188834825304a40a1c5bb106904a6556882e823702d441240f78b7216f4415825d034e164441c80b50bb60b7c41283d9048a0eec07b8837020a089441741058ab6144443c8b2c81ef164416f80b5104a0f641dd85db04ba089441785110ba218141c840bd810e02ac1e240478092011c040c25d028501f62e2881909aa172405e86410102041447d819d05121f4c49a812901ee144c141808f00fa28944da891b08d20eda03ec289011e144c49a8a25062601f448d40f7926a21540c282890f4a230448f811b12660b0415f82b70fea20d444685db12aa1a840b789550d4e255c35482ff0d421ae412c84c109e62f0c00989ad0a720ddc43782a9054e078c1658b7d01ed046e49a819d0512181408d4129903202f4320808112320674144811b8506023a082c105023624b4494811b020a24cc0ce82f7125a0a24189860f10d5046e1e3819d0512))))) (q (q (q (ReplayFast.packedGroup 6 0x229434d892f01de1f442de8907136e0e4406b869c8d371a6c49646fb8b6624b234ec817125a229434d82710b761a844af85bf00ca21c463f87ba8d37112c4b8869a81df1bec49680ef136e1a6e2de890681df24b434d838f120e1a7412c85bb00ca16fc19e887105be03ba34dc5bf01ae16ec4388ae9102d045649685ed048e152449782b7111a0b043f986ab0a6224b42f682470a9224bc15b888d0bb609642dd85bd0b7e130448388710d360eec16f837b0c7a29f444f4113822a044a0bbc17701ed19661de8c850cb21b8a3ddc7bb125d1fee2ad889e8f8f162c189469f80a61a7a3ddc2b711151ede0c284ec8e9f1d3c3b340b7874202da3a7c001096d0f9e5d483e68da31d9c0c4851882d3016402f81688a0f0974124430d816a1ef211ec48d095907c63e981f10b661ef20f8c23d071e0ccc3e487c7056e1edc3dd81f10bd610b44ec897083e30c343e682b70f761edc11e83330f8e0e3c3e483f303e21f442b385571852108428385bf0f71141e63185bb067a0eec3b986ff12c20fac05686d11391056e2f9815a861b15a411e8333071e1f240f887d113061f1a11ec5bf0f7207c43e882b7057e1edc3dd885b01ee08f42dc85d10fae16ec2de84ef05be15d43e48ba30f9a035c57f87b2847b0afc07b87b70b7e1ee40f887d1052e1ecc2dd818f09f22ccc28341f18ec61f5c05a87bd047a0afc4da82c103e108f63e987fb0e9e154c3b187d7016a1ef415b87bb0f6e0c343fe87b3047a145c126805f12351ff64aa86a112be16fc3dc82df14d50c36285830c8ff71d8c3eb80b50f7a124c3e987f1056e16ec3d985bf0f761ee431387b68ecb144c596476393961f4a3a8c0650fa51d3e22a841918511b6e25483b315f5157e2af80f68d2b25fc13884868cf3248428a881a8b3b16ec237c5c712110f8e3d38a9f065e1cda1c3c42d12e10526321867902910d461ac880106a10df64da815919162442106c0d90952054c24681e7056a08342d4437b87c223e2123c931016a0b520e7c923016a22820dfc5b305a9007e0c785bb003d06ae3b285f8803f007c0d4c501123d03be1dd80ab141a0fe43a840418ba615242f3401f8e9e11bc2f0801f08de0e1c0c7874f126a02d445381a9030e062c0c28019034e1fec0d5888d0dc2223449a85d3016a229c27781df039e03bc02088fb10aa095c13489430ebe091a020c45306c6171c18f82b509da01442c3859d0b3621ac25484af072a119402088cc81df215412b82690d4e250c34c875f03d2179c0df842d06ee0ed403085c705620c7c07784ed0b0e01721bbc4b90b5212bc23281e6848f267415a87f4839f223449a85d30842133446086eb0a76153434a86dd0996215412b82690d421a9c1248699039e24d405a88a70b8e242415a876700921fd20d5c1ab0ec625fc4e041ab8e9e24d416f825d0ff6164423785d3070e10840c784cd118206ac0d484ef030e062c00c87fd12be1ae42c6837b10aa25544f082a70d4e021412385e70a46153c448837706fa18aa123c9890ba602d445380f70abe091c2d185710bf211dc06f842d08550dee4af858d0d720b7c12e85910ba6108426688c113c20a9c42a81c9021e2554353869907c615340f6837b0bcd0f8e4c486dd0db6187c26585f90e2619d41f184888ffb1a844e047fb8e9e24d4302846f870e0dac1b184ef12661df44da855b11ce2cb21c3c4ef031e06143fd874f126a0e1c30283870e9e24d405a88a709de24cc281892d136a19cc23743878e9e24d40c787fd0a0602d445384ef125a30b44088343076616a40f384b911f613841908387095e12a423583f312120eec5ef88548ffb13bc0c781850ff7140c49687dd985a138460287db8b022362161c2c301ed1dfe28188f882f705ec07b477d8a0624b2048c0910fe91d3e0c785c08e7f16f403280b511391cee2df8b508ddf21d42de8b048d0b04e4405848688eb08ac0a1818f0d090ce612686ef0faa0f1c39a847d0bda0a5c2df833d191a1c0439189cf124221e42ee83390b921fdc4f885a709c611d239ac5170e07182449746ef878e11f414b85bf10ea0f7406289af083a1c1406b87f10ba21b94490892f09e2143a367cb4517a11ade0c782570d630afc3a780f6866b0cd407b467782fa03da32bc5710c83169c1c285c9876e233c02c8079034b27340d24529806e1ffa10bc4c70a5101c603882168b57097416f89e0890f16ec32b85c90f6e121c42986410a2e16aa2e4c5b910b21724427873b0b7a19dc20b86b08c83172442785b910b202d441f86410f6e1cec2de8a070d63212c4248665867a2c3c4d54641890e214c2dc8859016a20fc2df883b0b92213c32085bd10960d543fe87f106662d8c42446418cae121c42985b910b202d441f85bf1076172442784c109e611f41aa80ab14461ff45988571052e09340c285a7070a233c1db45c98b72216405a883f0b7e20ec2e4864107e616ec2de884b067a19943db80ab07ca1c2431a86b70b1a223415a88ef0fb919962e485b910b2121c42980b5107e144450385bb020a3142320c5b910b202d441f848710a616fc41d85110c8117262dc8859016a20fc24388530b7e20ec28885c90c831fc42e885bd0ffa0a6442588150f6d17262dc88590b7e20ec1c8838f06661edc4258849015616ec2ef87090ff61adc2c6883c890f16ec32085b910b2) (q (ReplayFast.packedGroup 6 0x16f42dd80d108b20f4c29285bf0b9a138438a416b90261dd45eb40db80ca036c0b5820f042616442d982d507c216f40b4880f0b76228c19e827b056e0fd444687d907fa0cf423e82e10bb61de440284c10ad2121c12c80b707ce004c4aa83c307821a84354897f0a321ae437f86d7094a06541f284b50af20aac3a3427b87fa02ac1f287090c6a0b0447787d882d316442d982d50b7603442dc8517049a16fc160876d0b9214ac0b4891a842716442d982d50b7613042de816b01b6019440d890b0a2e09342df847d10ea13cc32b8a22841f05ac06d85bb0b2216cc16a85bd078e034420e87f10b7e1ffc5b1880e82d7036c03285910b660b5406887d50f6616ec3f885bf0b7a1ee43e4847d07e6130406885690ee60adc44684870bb60974279833d12aa0f9c5d680b712fe20443a740db80ca034406d85bb0b7a121c2df8808828325fc084c953090d036e24380650b2216cc16a85bb01b6048458a8108824316442d982bd05a904262c885b305aa15a43fb40db898216f43d58501006e101c0d3873b07ea2c543bb87eb08fa0cf405b8a8b065a2e7419e84c104b2176c5f383e70a721b42068c591037e050428885b90b220a64503837b0b7616fc2e8810507e60e440328879165a154406d80d103ce04240b5881b10ea285c3d488c5157a13ec0c7847d067a108464687050daa1b945e384eb0af615e431287470f4e0c8c090416b8282144414c86f10ba10556531848681a3050414c8511140e16e42dd8879165a01942e88391020a16fc2de80d1076e016402b86c906820c1c15a82af08e210ac302820e81a316e40a08511053216ec2e8839110f2281c59685510ac60194082859106f614ac2d3812b02aa138c10980d1058e0ac406f860d0cde1bdc4db8605142d036e12685c90a56169c2c580db13b905060a08517053605ac13985b90b22019405a82d50fe209341c8827b0d9216ec2c5824d034a14ac01d83b706ca138c1c2427b82821fc41c8824d0a2e0a6c0b5827304f60c4c06d88c713ba190213dc1410fe20e441268517053605ac13982190c8216ea122c0af04f5050612284110b72202c2438245082205ac60b8a17103605042dd44738a920082122c66502d611cc122806505be2e72239c16b0cca16ec2de84110b7216441bd84731246204c481818f067a1ad42dc892308fa17745e28b990fdd11ce2c8866506f616f42dd816b090e250464844118b2206fc1c8816b04e616e414c81630ba2142c20888e9059609142cf83b514ea036425482b5056e10a44a3847309c629e22cfc2990722174420888e90596058c0b58b93013e1d2424343d9807e2d120b5c59102d60e4433282990fe21744277850b082223a416583d90b3e1c1c243459f82d60e44332829902c61fc42e8841111d2167c2dc83b501b212a421487ae8e0f0c04030886d10b625ba2cfc057024a2e4a208c16303ce167c09380d882d716ec2c8816b0cca16fc43687ff0fe2105c2088c8906f519962c881be82d7164403280b505aa05ac17785bf056e234a0b5c1a700ca16fc2de85db10da1e0443484c111460cf41fd847d0cca219c243809304b226b4137870707ce0c94196897f02d61d9c408c5790949202e47f8922863b144418e4801865a2f34545872b005e25fc4a987fe8f8f06440c487fe844b2adc112800c8f0b099444f452189f62c7200dc4c109ea006c19e8bb509ca062429087668eeb144428b88128e2b240c64d87cc863b0c742af84e0834b06940de44c587761312364c2990f8d1a6e54687b28b2702ac01b83fd0f0914ae29583128ad7091c40b400d801a15aa0e9c1d30a5d15ae005856a83f321d40fc87d48adf24943d8456b8eea1c520fcc3551215077e0ef85928337077c0cd40f783f203da12ac1df04a905fe0ef817e8acb222407b456396de03da0e8c1d101ed01460ef805083ab075407b41d383a603da2acc55901ed15560ef856e8483090407b425383be094a0ecc1df03b1139e2b580f68307077c0c142c783be0b1a15fc55501ed0ace2b280f684cb158c07b41f583ea03da0f7c1ef01ed090e12180f6806300c455d4247818224b20bec40f095903be5138a32818303042dc824681830c2413280c10fa220043f986fb10a5030642980ef01822472077c26501de139a060c0c1111a0994273840506520adc497844b07a21bf437c897f12ae254c159887101ee1e4451940c184ca139c20280c101ee05f448e8329077e0afc49743bf88960efa060c4e704ca0304497844b16ea2474077c69b0b7e2d5443840c184ca139c07780c10b75139e13283090f421fcc13a82b5111a16fc438838b120e0e3c27340c18182247213acc17058224ba132c06504ca22341bd88530b7e16ec43882b7056624bc07b860512a60ccc35380d712ae1e4448e426584ea1b22044c26501ca0f0c044870907d509d61bd827510a626ec03248018fa2001443882b5111a200431e85b914dd200615a888d058224bc42987d109ce1bc660b839089cf1bc406b85d1123a13bc273850e8ffb0e443ddc0d914aa12b237dc8a50df621c434ec69d16aa1a6c50c891c8df716fc496469d925a16fc49682990722174427788710d3a247434d80d70b7616f43798817120e01944af86ff12c2063c646833d14d617dc275469d8b761304194829907221744438825709de26b234dc92d0df6) (ReplayFast.packedGroup 6 0xffc19e851f0dfe19842a3818d031220043b381088217121c2dd84c106662d2a084c3eb15721e6a081c0d10b721644085816902120b540e780b511c6040a084c1bd000e0a3408485bd10d104260df85bb002a2b9c343893d021106fe0de816b073106f62dd816b000e121c1468169002a03442dc83dd024206f40df87ff01560adc0efc9bb111906fe0688007051a05ac2dd816907ba048408583dd000e121c146801501a213ec01b871507fe0cf426087ab15160f84190833307260f6a0dec87706aa20720cac6250dd505a62dd816b02d2121a0b5c0070b220a5c0df41698216005400385b90b2205a414682d5039e02d440e80370ec105a62de80d1000e0a7400a810b02d60f8419985b900ca00842e9842d08a611740b483df0e2905a640984f302d105ae13886a712ae05ac4e7881282d7317c38a410b800e03442c885bd0b660b5414682970b7605ac090810b090d05ae288855b136a1fec20c8b2c824307e440d410b800e16442d982d5052e0a342de80150b72042c3ff881d101e0ffc19e895301561a8437f82d68217001c14683090b7a00542c884fb006e00ac434878107fe0cf4012837b04e22a6462b86a90d4e042c36b89650c5a01c45c881b101b706343c14025802a001c14685110b7a21a41ff8037066609c419e84fb0d522bb436b855106ae128c5b6401581a2001c2c885b90fae02d416a82970f66121c14687b90f7e1dcc2dd85bd07dd001e2de800701a200543d987c90f7e1dcc03285bb0b7e1ee43f68486802b034400387c90b7616442d982d5000e034400a80650c0a1fc4199837b077600943d8824d090e057418982cb056a223409083f30a2e16e419e852b073e0ecc24a849301b61f345968551185210ac06f873c81b70ca42a48bb0804b16442d982d5000e005406880650c0a1fc4199837b049a145c2e9848708960fcc604875304ae14c406d87b8800f019400a86050b2216cc16a80d1000e0f842de83330b7616fc2e88511004a1c543ba40258b2216cc16a800707c216e42de83330ba21444010845d08a610b427787f10b7e16ec032801501a213040b48025090e1b84446896b0a8e05ac4aa89ad18d62504350832d10d2258400d416b8ffe1c3c34d41698982174c2a483df00821ffc5518779101e1d643af851f07fe0cf405586ff12c21c9445c83ed07d613443e3848307861eb2010c3db06760d8c1d984bf162212a2003c015000e008424381418a920ca409b8bf50b6a16c46068268826f152437e86f912fe255c09b4021800e0ca42c885b305aa00842e8838f080a005409084870dc2223433183bf0fd5001e01083c70b2216cc16a80070ac605a2003c5910b660b5401085d1071e05ac3cc8903090e001c0a0416b890e05ac2dd84fb0b7e00842e8838f000e06543ff880f16aa2cfc1a6899e832b16442d982d50b7e16e42dd887900420f1c59685510ba2005403285d30bc206520b5c5910b660b5401085d1071e0f1c00a80650ba617842dc8487000e05a42df85bb10f22cb4298855102d6065612681950fbe2a0c15a815d08ae223442d81df0a56255416584950d4218dc21541958b2216cc16a824d004217441c78065002a178406885b912a6095c350895f0dfe177c3f582b50c0e077c0c28a75007a06f20b5c16b12a61a8437f85df15d2203a0b5c4050f0221a43ef852915060eec19e82b50d7e315c2108753111a1aa4052844718d61b5c11986d882d3121c00385910b660b5401085d1071e1e6448181418fde0ad4446838b020b16fc4364007804217441c78015000e22fc4814007802a112c20283c700ca174c2dc85bb10f22cb4298899d000e25a2010c405002a16cc27785110a2e142c08288130f3222dc01b8141090e2ce413886a90d4e19844b2862d019219740d880310216063431287830dd600820a0c5170a2204144098037116e13bc202801500ca16442d982d50f6a009409084870dc21fbc446844b18121a8c135826712d60ef436986a102560a1c2a786b90626148c16589e0820b142c28b84ef080a00542c885b305aa0ca424387ab020a048437087d9077e2232082c4c1065215244d685b517f9036e2f785a8804b16442d982d50dc2187424340158b2216cc16a80d101b61fc42e8850b002a206c2de85bf03f100562c885b305aa036c2e8850b0fe20094266801501a207c42df85bd11560dec4e7872912ca325c407876f10d1036e01280150b2216cc16a833306f616ec4e780c78d2a1caa012c0150b2216cc16a80d10b7216ec01285110b7e16f42e8833306f604143ea88751216177c0a08708804b16ec00a80d1004a16fc2de8714804b16442d982d50b7603443e688130eea1fc412685bf0b7a0fcc199886d12060dec05585df067a1c2462b8635004a031c0de81a50256085418940158b2216cc16a80d100ca036c0b4837b002a2c1c3e6840305821fbc09c85bf0b7a21b448180ab08fa0c6a00ac5910b660b540b4837b00ca16ec06887d5118a100c2df85bd10ea242c055847d067227a400a881a82d316442d982d501b616ec03280d10b7216f40b487d51242242c28885bf07fa21d443c80ab03f20cf440d83e5049a172438488470a5505a62de80db0b7603440b4816b032a17442df85110e29065606d816902d616442d982d5058203440ca85eb0ab62acc34287cc832b036c0b4816b0b22))) (q (q (ReplayFast.packedGroup 6 0x25fc28d800515e9016e02d8ad1072200fc30580b5000e121c02f86fb04ea0342092cc17125d017e02d83910c12182a02dc03f0c1602d4003805f00b615ac12388a5090e0a640b185d10b761bec2df85bd09de040c4388907024a063c1fb833d024e127411b8429013e12a406e80791725016e14d805a828700ec367412582c60a642de85bf000e1ff406c805700f22caa03bc39d01a1017e60b805b807e001c305814300be016c2df857d0c12001c243869d036d016e02f860b016a016a02fc1430c1602d402f88930f0e073c41f82910b7616f42e8889d0a2a16fc40187ed10b9017e0a1803f000e182c0b185bf0b7a16ec02f8247056e035c446886d1206176c16f83f7013211dc3fe8a7513ed017e14c8163000e15a40aa805f01862d1403b83d880bf017c0928255011d05560b18b9301ba01de02c8077011e0adc53a4143807e182c05a8007125e22a449082990b7613dc2ba829d02c616f42df85d101ae242c43a81430cf100fe01f848680b7182433e403f83e6105c02d81a702aa001c062860b051a0a6401f82ab0ba216fc27785bb0afa1adc13d42ab83e6105c02d81a702aa0a3401f829d800e1c0c305427b816a001c452863d090a24ba0f9c1550c1623f402d85bb000e1dfc05a889b0b7a23c447c833d0b7e219c23a856880b7055430580b5000e15ac02d88fd113620342de82990b7623c430483911062035c47a84f10e5e1c8c13d856880b7182c05a8095090e001c2b5805b0ad20adc44681f3082e001c2b5860b0c1200fa0f9c4170b76001c06b88ab174607ca02dc2990c16055420b80070ad6206c00285bb10ea15d414e83350bb60b7c2de8a07121619e439a84f10126058c3988bd10ed6016c3fe429d8b76001c2b585bd140e242c5fb86788537180c305428d8c160a1e05a809482ab182c60b860302a900fe14c85bd0b7e058c0038093007e03740618057024e1ff201fc03f00ae01e425480d908a612720aac0b5000e03142b588f9114a18f42df8299140e058c16588710b7613bc189821d02a909ee00388f901ae143c5dc88f4847b16bc06842338dea15a2109c2bd01a106ce29e81b2841f115411e41f9856a034204bc09701a106fe15d80d0837b105406841b7858203420d9c44b146d05ae1fd81b282d308ac2a2415d858603420a5c15d01a103b63ea890b181e223a068c7f5000e1fcc2dc87f90c1216e43fc80b50fc616ec07687f70296001c3f980d10fd2128419982b707b61744177889f0ad2136c2438ba30fdd03460a585b90ff202d43f185bd0fd6001c3f985bb0aea03443ec84f902d20e440b185bf0fbe050e0c7833d0cbe06dc0a141698f6203b43fb85b90ff202d43f180d10fb2001c3f98569056e08ac2438b1705dd052e0b48299029505a62dc87b101a21f643fc80b50fc60a3424387df15d216ea068c14b0b7603443f780070fe618843f086e10a8201942de87eb12c613c2068c0d1029716cc3f140d1890e14543bb8309052e16e43fc80d105de17442df85bd0fbe1fac0a5839106661ec41c587e88297001c63240ed8b721fe400386030fe5034605a87e3000e1fcc15b86030fed033e0768465085500962c0899080430ecc2ae401d8812114c57d40078b72164400382d5002b02d43054007802a001c06885b9051a0a5c2438021004a16f4067801d0fae164c486401d802a1814012801d078e0c241fa80d1000e0a3401086ef0fa9033e3dc88770582181439d40258042001c14680d10b7a00942b785ba804b0344003828d0042121c00a8025162a1ee2012c5bd090e095c18f8021002a03442dc814b0fae1dcc3df87c902d611f415b826d111a1fb435085db05be257c28589890bf21ccc2b887b6803b16e401281690ff2007400a82b7019d05a615a801d911a16e40688007002a0a3424380210b220dec012810302d200743d887f90eee1f94135840305be1a84354874912be1ae433089650146029c3a68bc511622a7c3d186e908760cba00ec2c1057a2554350895f13fa00740b5cc310fad00764aa86a10d72257c3a689430ebe1aa44b2866108062afc45883190c4a007449b86df0b5607241f1401d953e10f4375801c82d321dc3ef82c111a5040e12b830310b500960688a148043001c2438297051a005406885b9103a1ecc3ff84070042206c15b82c1111a1f6416f813912ea0e62010c007052e00542dc8605103900560b48103090e16ec00a8ae90042199408185bb004a121a081c0210a22040c33287b50abe16a41cf8487000e0a340b585bb0b7a05ec00a85b9103a1ffc407825701560ffc19e84e1063a0c8404182690d421aa44af8a810dae28f417182e506a61f1c01680330e9505a633280210a22040c2b1410b88962d541e8410985be2232010c5bd002a121c2c8866500420dec003828d02d60c3c0848813098a1ffa084c015090e19942c8802106f61eac00a8487000e1994146802102d60c3c40a886c8043001c332828d02d603442dd85bd0042228c38a8812804303440038665051a05ac2dd81030ad216f40908487066600542dc8109103a204c3ff8779101e174c260825707fe0cf45b380ab0f8e2eac1e083c30042114c22e8aa30a3e1eb44d6410981a2001c332828d02d616ec08185690b7a04842438015006e1c54260810b085a10542b7894104e21e0442f886909461a8435486290d1a) (ReplayFast.packedGroup 6 0x5642ad837d066e160425985ce82af10fc0db414d913e159c2ab8074826f11ac02e4123852e1a3a063c8a7013a304203dc2a5054e073407380c680ab01ec4aa4043800e21cc12b809d0f6a0ed4006893300aa182c2e987a51182123c18986e1057a223406882df02461f4c14a881912a61a84353895f0d721ce4399874d13c20a9c0878085030e1d0c00180e7065a18ac021804b0e8d048e4398b7b1212255423586a11086017202ac09d000e003449984cf02460ecc1da805d00aa118c1a185c50b8221cc0a082bf03a214ba091c09d099e079c2d384ef0b4a14c400385c50b8221cc260895b12a5027600381f30c16170c00381f30c16199c09b809d000e048c1a183b312120034499814105662964279833d0982001c63d84e5103215c412185a4828321444a94137800e07cc02d4123800e003449981f31212048c439860b0b06170409b819112a62a3c5da413789e6130412b851f000e1e944a986a10d4e255c3c88bcd0fce0afc124852f0bb207544464123800e106a075c5c50c1502760038363099a01b447d8453013a0e5457d409d800e1652036c06d013902ee246817c813b1bcc3508007001a24cc4aa8c97111a242404e87d30282114437088a6813b1234003840f070202ec61c406d800e0ca4006893312be01b43e9809d085a115c21480d101d6048c30581f30dc222341df83f307ee24241c0809f017616344394123800e170c48487930ccd03ae2a48271026e1a9c1e78957164d0276003806d0fa6027444680eb02c607e4003800d1266048c2468c671211048e25683f308e61b82075c007001a24cc0f9860b08c6170c48483bb07ee1714075887301a2112c532409d800e003449985d904b202740f9860b0b82170c26088ad1211027612c826b000e01b43e981630139046622385470bcd02763548965000e0274256848d0cd50276207866a80db0ca4003800d1266050422887ab080a229c03e88730216084a007c5870b450036036800d001e027207fc8f10156219a036c2c101fd003e007840f00da1154003800d136a247c11b890911f6325c37e811908f50476232812282330adc07f400f800e01b422a89b501fe00340b1820f123e08dc48488fb001e325a006c06d08aa26d4006839503b9003608c80ff00da0adc44f853108aa001c4da800d0c1607c448f8237111a24244aa86a712ae2f0c0038ae509a904660368455136a0d8c2048afa81ff001c00681f30c15022e0e281c90f8501b6006860b000e07cc003806d09de2e04045824d0b520ecc1a18691113e13cc080891e8117001c0368819011606a403684ef112e26d2045c007120901b616080d100da154c11b889f000e23ec07f807d103221cc3488257011604062a983650ec903fe0798553113e069c2b4817f013501ee35086b90b5501b6003806d068501d61c9839506d90036003807b001a118c5c0400d81fe0034141823900e903fe2f4807b83b2001c080800d01fe058c00381d9085e055c006807b01fe001c4da828308ce079c02e85a50b5216142ff89f70a3903fe0ec800701fe04061d985eb08aa0d0a07fc00d000e227c0ec807b10d610bc0ab8007050612a4230841e80f708fc53d400d801a01b620c8a46801b076400680070685003600684550bd5003600680071702118c22a84bb095623ec1cf827507ee01ea006c1d9000e0034231806d0ac20d0a036c00d081a17aa006c3f3000e01b41cf8493001a0e5447d807b936a170400385eb04ea14c419e891f098213cc1948a8880eb2374300400d800e229c2e1806d076607640068493076a1244003890f113e1e1451d859b0c020bb408082c480db076403685c30c0217142c4827b00ea017403d8497122a0464523842b001901ee1f981d900f501d61f985c30b8a076403a807b895e10bc21684190726095438f8a830776047203ac3f300da170c30085890b8a1704003812b092e245403d80750bd61d8c2cc829f034a206407f8355121103fe41d8529167101b613d806d03b2001c07f845103e20584257842f02ad047653287c081ff01b40ec80ff072a058444284ae81ff076400380ff044a23ea07fc06d00b20764003856104ca0034217814d058a23ec1578a3a80db0764003806d11f60e4c44f8395095e158408e816701fe0fd451d800c80db0764003806d08aa055e20c834280db1704003827b08a207c417e82ed07e626d4257820b060a055c2fd85a503ee034413a85a70a6213bc48f833d0776001c2c884c106521bb429a8a8b1512005c224806d10e602bc1d8427b800e229a0ecc5c5000e21cc0038553113e23ec13a83f7077617ac2168a65046d05ce0b981d884eb001c4ea425588aa10646054237890e21520f9c0b5114d073e301819d90320656003856a82ab079c474405f8bb21af43af82a5054e179c0e080e701c6065202dc5c10c1500fe003805f00b6091c26681830c1600fc02f8007016a229424386fb0425017e02f85ba818f0d7c349405f890e182c01f805b00be031c4468ba30ad202d42de88d71139031e02f805b0d06031c16c405f8c161824305805b016a001c1c8829b11520a642e8805f033a16ea02fc60b007e016c24380b5053622a402f82990dc2223412c83910ba213bc4b7850e80bf182c301805e824f055c068405f8b76182c05a88a905320e442e8805b090e13340038bb90e56)) (q (ReplayFast.packedGroup 6 0x3c20f1c2bf0ac9027604e80651031027619a809d073a082c1d2409d846e078c04e810483c70cd408284ff07560f0411b83cf07ae060c44f8531072a0ae42ac84e7111a01d412c81e306421a221ebc0eb10e90f3e11b823100b50f0619a81050c2208dc04ec09d05050eae15d83aa877f04140be8b0c8757083411b810504e21aa44b28c9700ca24221d2c1f10fa90e7e19a839f0743082c0f8439f866a082c3ea839d84160e6e3088224873326f43c7438b80ca24ca1bfc10502fa13f42b5419b872a066a082c91f020a0dfa061c2f701850dfe032891e82a30a2c4744105820a24840038603123903c6256815101e1041648f81050b662282082c399123e0304082837f10da1824075437f909e0adc4438259020a0e2c3e681b70272247c2de8a31120504161c587cd123e16ec42785bd1206238447a824f020904a6224804d06461c341d186f706fd02261ff833d011209641dd84f704d6287c35086a9086e1124094867512ca1b64195899e8733204c2b4891f000e2474115838b0f9a213c15b8b17110d0e3e0c7805a871700fc48f438588aa058c05d40d981b212a215ec2bd095d06ee0b1803b05da06ec18941ff874207fa1c0c92d09fa247a1bec01902ed036602080d90b4a10a417d82bc86a70a2c05c8154855701042d1419b91d2006403083b5033501b64a187250cd10146474801900a201841da84b0808308dc020800d000e24cc036829f123e14c42168a3709e6016a020c00d000e24cc036829f123e0aac2168237042a010426a406d800e0d4c48f806d046d0dee075887286ef0aec4844373815e0a021b7c6af0e5e24e21a9c007001a24cc298842d053e114c47d823704e21aa44a189650ebe25c42f389090ba60aea036c00708a601b447d433b8b22101411242f184320bf40d2803b05db0bc4176805c808324cc48f80410e4e1e4216bc163001a0c041da80d90852041c533839502c60b5c18082f5076a036419cc5cb05f5037e06f805a859f1eac112400f847e003a06fc0df046d0a7601a8229075507fe2a58443009a0c9432640df869e0cec00680070b2223043d2891f056e15a40db888d04b20b3c277817d1032135434888e7053a17ac298826f08420b7c2ed86a10d4e1ae44c486990b560a9c02382630392070406f80e501c607b43d68a3b08ee17e40ff83a50886193214ec0070d220adc44682df049a09642ed8569036e1e94460800d053a0d0c2d1836f0ae209bc35086a70d7226242d582a7008e098c2fc81c903820394073886f09021eb44c942cf869e001c48f84d5056e223412c8569036e001c3d288c1001a00a613782df0bb61a8435486a70d72255c2d582a704c62bdc0e080e501c6039c3d684d90a960784167833900520eaa1a7c00d06fa156c28286730b0207621a0c50d14090cee11b800711f6001c488891f001a26a40db43398c7e1d1c2b98ad4866f10240f48380866b0b54453432f867a0ffc1ab431d92be1bfc5b042d585aa1e5a18dc4eb063311dc2b882f885ab0b5401f87bc85ab16fc42e85bb05aa01942ba873f107e0fe40558953075e1a82187c2e3056904a619e86ff12c2060409442c985821692079c0f305910b1607982c4813703cc04d405181e60142078c0f301e1034620980d08617117c068430788ae0342083c10701a10c162f68306860717b41cd42fd8bda163a17dc5ed09390be6300860a85ef119c30542f185f6182a176c2f90c150b86178860a85af0bdc30542c78bfa182a161c5890c150b062c1860a857f161430542bd8bfe182a15dc5c30c150a3e555828e856b2a4c41340a588a20e2a044c0a50111083e12e820e822b150408a40b1810a02c211dc24704750ace2b4820c855f10143aa42ab800e30ba14fc007185902e614580b8832f08040cb429d800e2e0214dc37b041900fe2dc803e8183001c060420d841a226a148c5570a5d0a3627c88730f9e08da117c035045d0a0e032892c84f7113444142758f4a001c3d0425588c6182a121c20b03e208e630a82258fa6001c3e8421d9182001c45e404981f203f4024886e842b254c4b38040803303cc1634015802a24142e04017802e006451e8780841f0b3413c420d8b6623ea105c0b50616182a104c37106e613620fbc5d904b22a9a0f4c4610c15076625985a0835b24b402b860b076a03dc2d4851d0b0905662c3821509d900560be801509f616ea00ac90509aa007c00a88a70c1608dc0ac80d1056a059c4464159846e056400f88fb0efa005445387a51182241430584ef02ce254c44686a10d521a9c4a182b70dc2257c4b2862d0ebe24cc51e87330c0a174c225811105c626744b885310a76153448481d903d206b410e82290b461d1c2c08421068507a601b834f0cb20f2a0ecc4ef0766008425c821d041a06b41f9834d07a107565c881f8839b11644da41a984e208da0b3c9530e8a2f120acc15909f6059a0acc60b02fa056400a84ef034e1644003867d120a06a430281d111aa07320e8c4e10b0e16044358c0508a60ddc1da805d08ca0f5c25641cd8b4613b4519820882eb05d429741a982fa001c298890502b2182c519859d10e6007c26f88730ba608dc4a986a11286257c3af8a3d0bce02ac302842d0fa60e541ed417f83da07a402688ea82fb2f2400381a882b313ec0ac81678a0616ec496415989de001c4828933001a) (ReplayFast.packedGroup 6 0x9062ec8a348473305c3e94235802601d43e28043154a0412060c0c103ea078a107c1db0f660a5c3e942058716004c2b4807483ff004c109807483e324cc003892e8027004c02d41db852a0a6440c4125842e1cc40c0404984ba1e2c09f401380ea010c0828237002613d402481db03e22bf409241db83b6049457885bf182e21d20edc933034b15245f380f384b201da024c013046e03cc03a8043020a06940ed8afd000e08dc27a84c10fa2087413a827102721a8435486a705fe255c57b84d30a62152c15b85eb111a10b4319804883b713d43d287d304e21a84353895f0c5a255c0188af71772076c07580f083b725cc205811b040a04442bf4013820a08dc00981d315fa06520e9c23703a60e32009c23701e601d40218105034a004c0ed856a802708dc2608591000e0874112838d079213cc009813904ae09b43ae89ad164a1a84019834512be2584534813e830708dc4a9838c81e7010c08280f3030601946004183846e060c092c0070249060e49981830f2103ce08280f300ea01940ff8af106f507fe11b8275056e22341bd825912e6102c0158be7040a0b7401a85390afd03ce02180f30c1e07fc01f893283ff01d411b80f3020a076e15b8ba3111903ce082823700ea010c0ce81950ad613cc1c681db01e607c6499854903d3111451b40f3820a08dc021825700ea09340ed8a1311f62d345e1853101a617ac1bb83dd07aa03ca0edc1b703a7050449941a5836e01d20c1c72b12fe050e4a9837a81e700140af814280eb01d419a40d38bd611a447383b70591030633881a480eb010c105823900ea041402180d3030603cc30a823701820834162805b048e069c01f838d12a61a9c4ab86a112c21bfc3d284c109e62f0c5e681ff15ee14c42f588e705820aec2978909055a0fec5da82f9032211dc3b38b3c8183069c0e9838d0c2a03020e9c8cb046d060e19a8043041608e4082823701a6060c04b81a7000e0e344a986a712ae08344e7805a83070cd406981a7030615aa09ec13d087e254c35086a91286257c17f86c7041e183407e89b10326038c033823483071854021416585761262069c18300eb01d40b28335048601d410680430c2a034c55b85eb08d20a0c00381a186860b040e98c5481a709942ac892d01a61c720b2c043020a08dc4d4815d00e903c6439800710e101d6021807513a60cd203ac043000e2e2416a404380ea010c0788105056e22342b4800d02ca091a078c0eb01e1059611b8ba300b502764468909046e21cc04e88fa8233242411b887303b623ea083c819125a1bd411b40f180860194078800d020a2064496887304561504521805a81e3010c2b480748087010c1c5404f82ca0e540a1404381e201d402181a7020a01941c687a5046e041c08c888d057624245bd82db12a61a844af8abf0d4e255c35482ff0cc21bfc38582bf006600b431f86430c761c4c245835d0872039c5ba804f01f504660d3838d12a61a844af82570f4a0c2415182bb121202ac5bd81e904f9041e021807500ca08dc163821281e3041c02181a7020a01d4032838d0fa60a540b18313048209340788246820f010c0d3810500ea0684032838d05960b84176888d020e04640f88908832f0a9415381c1032e038c1ad41f1908a08da08cc88d034e01941c681f1111a09742ec88c1046e00643a4895301de1a844a188fb12be1ae43af8279054a267408c825a83e307c411b425b82da080429b807a83e3018c0f88409037a12f20f8c25d0bb21e9446088fb080a0ca44aa87490d16230c35086a91286029c35786b912ca1d7c13c82a50cba046410087a2820f01d4170888d05da059402181a7020a019403e87d3052a041c48481f102860e5447d82f704b608da17bc1050776069c1c6807505c2223412e85d904261524390805a820f041403a80430342019417682e1111a1764207839b097a091c5ee842d020e179c3af86f70e4a1e541be893e858f04140d3838d0282016a0f4c3ff040506860f48105008606840328909034e0e3423b823712a61a8435486a70dfe19844ab82bf81560ffc38583e907da0d1c1a28b0a8343068402141f182ca0fcc0a187d3052e07c20a1c2950285096e0a1839507221c6c47d41f182ca0fcc0a18750834301d417b82c70246058c3a841238342048c18982950fa506ce22e865a835b1d341c7806b84e6005c39981af03620b74035404380860194499837b046e04142a481b281df027c05583371211010e032837b00ca24cc11b88190f4a01d4184810504e6254c35086a712be258431680ef0a6214f429b8bdd008613040c7897309ea046c4fd84dd03620444035c06b0d3d010e03a87b5020a0afc2d281ad05da010c17c40ef903203bc11b41b3903203be08289530d4e255c542805a818f13fc0d940a5820a05f41948688813b16b40524075866a02740d380c700ea0e3401f83a080eb027406380ef066a00341238075020a03c611b8be500b501d644f815d05721564273824300ea09540788a3a818f031c1cf40ef813a096c19a820d020a0aec22881f101de08dc01f88bb10e5031e01f80c70209096e082809d066a0aec12d439b82c22132063c933018e08da12dc25b041a11441cd83a484b708341d580ef81de096a1d5c23707560304308890b0f2621d21d5c0c712650e76384849f0e0103c61c983950126)))) (q (q (ReplayFast.packedGroup 6 0x250c3af89570d520bfc35086b912be09d410e80130ba60c2400080f104ae061c076888d05be2afc34f813500ce09ec07e807b0bca2a82087c0a5021300045dd848700022eec003810f0b7e0424109410f8ad224ba084c3a5003a05f4000801317e6254c12b86a10d4e25fc4af86b912ae005c076888d10f6041429980130bb6000416f858d178a16ac3a680a3030e000c03d853f06620dd4104804b0c9d041e13e827f04c21e7a081c0ad0b6d038605a8334803b00741438012803b0074070803f0002004c079c569124d03b600086e081c3004c05a801d000203cc19a80e10ad20004370888d0026041449988750b760b7c2de890b183e03b2079c0a5003903862df807c803b007407981cf0025018e474830105ae06e200ec013003a06540f9401d832a00740008062803b15ac0798195071a08dc3e98275043a041c286800100261b844a98103111a1a8448482df12be102439980e1030a00743ed8342820f08dc3e983c70206041427984c104ae004c2e9800104261b844a9888d0d421a9c63582df12be1ae44ab87490e660a9c5e680a30322039c31141038002004c370810916f503ce2b58195001a24ca070c45d0766047a05ec2b311f902de2b4833480ef070c0e382928003004c03b8603000101de11b8077002602d419a8001020a02dc15b888d174616ea05bc077020a004c00085410b7616f416c8bf1121501de05b8013016a0cd405e893300ee06dc1c980e1034e1e9446080010b2208dc08383a502c60e5425681dd056e11dc44680f310e60a2c3c4833881e70414000854100260306060895281c302f449980010b220e043d288c1002602d419a81050a820e3411b807704ae0e4c0db80e10fa609a41ce86a90d4e19844ab84d909a60c842d8822112120ffc055870b068a0faa070c393016a0cd412b8163072a0adc256888d08ee09bc060c2df0bb61a8435386b913121a6402385f90b2e07b205ec237000204141cc88fa816f0004052c603002502862b6830e80ef004c304800080db11341928adb0bcd00ee17d84ae8053176c283401b811616aa000c2370002006c2dd810f0329006e00980010ba604142a48237007609d410e8029021e006c11281a90d421a9c4a1895f0c5a1a644ab875f112a179c21c844d02fa00dc5668af709b206c454a87ad0dba087c3408747033204b41728113014e0384324401b802602d433e8237007600040148043021e174c13a821d020a058c51980f104ae006c47d839502fa004c2e981050a92254c468806d0d421a9c2168439089a1a5c3b5895f12ae12b444a8af708ee18c43ab873318de17e2014c92d002600042e981050a92178401d823704ea087405a867d033a0e3412b801b11f601dc014822503061a8435486a70c0a085437f86610d32255c2168439089a02942d880a109a502962868013014a047c36d83b310d6067c00787db0aa902961f9840912122dec05585f307d1028612b824909ae0d341a4899b1672032409a80f5017a18bc0f581c30db900a608282370076000400985d3071a095c00d88fb016a19f44968029033901de08280010bc2074a014c24d0bc20a54021819a803715244b4899c8003041411b80130002001c0ca811504e21a9c4ab8a850b7500060f88237020a09d400980b50cfa24b400680df056e130444685db04b200a427a807701e2172c5e0890908fa0cf405b83e7014214e425b8001038a0624325801a81432fa408240778c4e004a014c1f1002602d433e82b7111a004c1c680b50cfa24b411b8259020a037c006803b04ea087427980288077041411b821d002602d433e803b018215240508007007e08942df80f112a61a84353895f0c5a255c1bf803109b20cb436f80768143029411b80c1020a00ec13a821d002602d433e88fb0086052c0be8097044a040c13981a501e6152451b80370d1209a419683250d421a9c3168957006206c454a874115ee2b3410f85b1089e1f2c5d0842501421912081c225006e069c11b8549043a03c408182a112a61a2435086a7065a257c3168031152a086c3b840a5846e030401d8013016a19f4082854900ee0964052410f820a26f462f40c1802602d433e81b703e101d614d88fa807708dc00980b50cfa06541c6803b03e201dc00982df04ae041413482150282015439e86a1084a07044af86b9025e163433f8085021e1a92021c605002500ee00980b5036e19f2009c237007607fc1028043020a01d40098b150c1e065403e8195043a24b40ce80f110ca1a8435489430cc20bfc3af88ef0f8a04e422280f90bb21c5c4b580e704f614c429b81e30c3e130423f8aa50ca100ee01d8105040a004c03a8043046e030411284ff0a7a07a410940c1846e07fc060810509fe081429e81e90085030601f80eb10e608dc00980750f8a05f403a801312a61a9c31686a112be0c240d6403b840a010c0ff8237047208d403a82050026010c082803b002601d43e28043040a11141e6810480c705dc62a403b841e06542b5819d071a01f43da86e1111a00ec0af858b029e0c4416182f900c613bc28680c10a6216941db836302c9030626085d9088a28d2031c1f50b4500ee370888d04ae1ed413a821d088a0c4c16582ed00c600ec06084ef0a1a130412085370a8e25b426085d90d72258423f82a7054a039407380e303961d1c1e281931769) (q (ReplayFast.packedGroup 6 0xa9c29180e501ce009c03d80030646012c017862a804f017c2a681e1004e022a007c92d02fa05940408001001e0c2c0af400f83e60204496816502fa003c2e9887300d20c7c47b85710b020d0c1d9890108ee06ac4a940d990e60b7c12b85d3000223ec46087d312aa1d245bd86a10d52029c051895f0d72198436b89650e9a2f14153801f080a283c32e80d9067e191c3668ab90d490366202806300e21b7a05dc60300aa08dc00088fb03e621cc040892d02ca05f405d89530d52259406c8343076600840f381f9089625c4484840f02a503660b2858102ea1f6a034c86b081e01a205dc92d046e21cc12b81f3000223ec06c81f9077a0cec6044055846e03c4301888d06c6000447d892d02ca03d402a844b01da25aa02ac08103e6058c439888d05be108400088fb060e02ec48483bb0426254c35080550e7a257c23f81c50392163408980af015a0d9a07ac87305be1f4c5bd846e81e3180c1b1823710e6174c00088fb03e624b40b281f912a6250c3af899d01db14c40af40d9925a08dc0f988731032095c2e9800111f623043d287d312a61b840fc86a10d52250c225895f0cc225943af899d0a76153419d8631055e302455c87570f39009649986030049030623b8b7e804b07cc060816d010224b41268021068605f401240c1810207cc496816d049a008400080c10082057a060c87303e6030444682df046e0204496824d02da069c2e38909063e2dec3e9820f11d2056408e8304818308dc4998081125a010c0b68873000223ec06087d312a61aa44b285c703aa2422060c05103f102de078888080a30a54126802100a1018e19580628103020402d401d8b56098c0e4801c810302dc512805a803b043c36e4001810200fc519805b010200740768393072a08dc000892d01b221cc46087a503e6227c0b181b7056e14c4256888d08ee0302076c05b016e007206fc0cf0299036602e8080803b007402d40cf84aa114c25640b580ae02d200eca33003902d61da825101b1007600e885f1082095c1d38c74810316ec0404067982e019a04ac0b5036d02065198080810708cc49640819182016c041809510e61e940f987d3019e0e4c44f81b7025e0adc11b834b111a242416f80ab07fe2f544ba86ad0d5e04d401686bb0101033e04180b783e6037c43f40b58ad62c544294095816a15a404a40a1816e091a049c5b305a9007600e80e081070074186820b01290076499801d186d01760988c54803b01743028165072a058c00e80770b8e0c7c61d817102f613b422981950b3612a203bc09302f1017602e893280d3059408f84ad076a04da02ec19b046e174c3d288730fa6254c35486a71286198434c875f0c0624b4050860500ba14c4076817d0082179c1108421089a24245bd83ff0e160de421182e305ca01a401680f501061d1c03b81ea80bb05944a986a70c5a067c0b2800f018e26441a081790b020ed40a7805d08a6033a050c87312a61a9c31686a90cc21a844af8257061218140de81a501da088448480ab07fe028450641a582ca06740cfc819032a005401b8a4f0b4506760828898833724cc61b89330c0a0072000c34f000104060808000829b05340004199839a00020cac1d1000106261488000830b1cb40004021804200020bec29f0001004e009835082f71f7400040d781ae00020bccc2b000105de009831482db142400041658a0a00020afcb2d0001053e60280008283097c000413182f60002097cb83000104564da80008227004c33d410f8026132a084c557000104160bc800081e3159c00040ed89be0002063c4e1000102f62af8000816f144c00040a58ab60002036c5150001010e33b8000803b0004282855f0f6a07442d14013899a000600980e10002010c2b48013003a019e30481f080c700bc1ab404380860076000801d00c602f4031801d11f6004c301829a80c7018c01f8001002602d419a86e10002004c05a8335042600044468067046e004c05a833511661aa4353896512ae15a4499844b077d019e4608001046e004c05a8335071a15a44998213020a254c22586a112d61ae429b854700d9018e00980b5066a00041098013016a0cd400086e1020a22340318067046e031c1674067911a018c00980b5066a00041d28569164208da031c10500c6112c11b895512d61a8429e85370a8e1ae40fb819500da0e32031c013020a02d419a83a5046e2554354896500ce018a036c2590026176c00082df02ce16ac100810880cf000400980b5016d018e40d8933052e129c2e88c97072d007600980e10002084c033803f02c60e540008bbb014a24b43da81b3003a0a2c031401d820a00740008067007e2eec1ca823702c6029407889530d421ae44af82570026174c460817d00da03b42168a370a6e1b8444682df00aa2f143a6810982da01ea076c9530d42262435c895f04ae004c2e98001095a11dc370888d05be01545e2874d0bf205b4293807a80db151c0364067846e00041098105003a05f400981090ba60c24000810f043a09d4112803704e21a8435486a70d720bfc3168957036a06c40fd806704e61b8444680ed089a10e408984c1178606245e6853710de0d7c3c689f2822710e422681050bca134c56684c306d20662076cadd0d3e04d40984067803a04140be8109021e089401b82710d4e18b40da81b103f6) (ReplayFast.packedGroup 6 0x1d2435086a91286242404f80a701461ae44c486d7042e0a9c13185f901ce11dc244877b07e21c441d183f3064e186a005c0010fa6002c40c803710e600ac11b400b800208dc43982570fa623040088023034e002c095814b12a6180c35086a9143615ac4af89610cc22424009801d11f60cec0858c09019a2e5459280250b620d341a2813f04ee13a200ec409017e0fc2009c48d091e05f40c2400b8c0600040d385d30bc208dc43982570fa623043d2856b0026254c35086a91286257c33089650ebe0074484800b11f60cec085899d0cba266c012832b0646010c09f853b05c61cda005c1a70ad60284021800b0031007600086ff067a02ac1ff8b7b0e160c741f5899b004a0b8c016819107860a4a005c0110812002c03083b5030a0104254400b80020044204824d0042008c005804108a60aac0c2834308da14b41f889870561002e20484a9095a108c1da828908d602341c4800a8027069c2b585d3046e21cc12b87d311821e9400883090426004c47d833b12a61a8435486a712be1ae44b286990cba07e444682df0b1a00a455f82a704c6028c074801d0c3219b4022806f0dd607b2009c013121202ac0fc81de809300041d788f0807300041d7890a806b0e5406f403182c6028414a82471496093401840338bc20c240558b7b147a0064151820280630bb41da81850b4e010415e4027870a0532012c1351591007e00680a100a1004e20481bd020a08f2008c0010022009c00f8569004a03ac1464011804e06dc11b8025056e223412c8031006a2bcc00082b7111a15a427b833d024a06dc12c83a90026271c00082b7111a15a427b833d024a0fec1c681b7018a0ea446087a505fe1b5c3738b3502d611e40088177009a00cc09d80fc8067000401c86390f1600cc31786c3044607042bb8193040e1aca009c001067a0fec460843308861b743658145002500d600f8376806702bc08b4031804a08dc3e983c9004e15a40db81390dea0adc4468029800208dc1c682570fa623043d28183164a099c35080a3006600b44af8049027e186c13b816e804f3004012c01f01d6000411b801f004e0adc446856910e600a43e980251032323c000825911821e944a9802b0d4200bc4af863300a6046c05683768053009c4968115085a007c052823700522064050824d0b460b0447382bb0231009e000801f06121e944608933046e24b401380eb10e6012c12b8819191e063c018844500be254c0158a630d421aa44a1802f006a087c4af82ff0ebe046c501811105ce18bc2ec816f0c36179c07281e501f5017e000801f046e24b401380eb009620646478873031e0c2402f86a10d4e257c31686e1111a1d3403540538c2e194c029405f803e050c11b40538002257c52b8001031e257c37f8961016617c419e831a806300040758873031e095c46087a5042607e44a9802b14c622343508943005e00d42ec816f12be1ae43af811b14061e2c30d89c3010a179c0f082a8804f08dc3e9802700fa2c5400087d3004e01f401b890504e608dc1e4893311821e9400f8309042607e4446895504b2176435086a90d4e250c35c86610c5a1d7c01881b5043e017c31280530d820ba415281c903c2179c22084310dc5017e099810d159e032a013c2370fa60f2400f8873004e04e41bc8376804f000443987d3046e009c00f87d303f2067402ac2bb0139012e00082950142093402586410586162a025c001052a028412683130c820b04178401f8c12000400f8401046e23043d28a250ad206dc0ab82b7111a09642ed804b00aa001403e8c8f12aa1a8435486b912c2109c3198965100e0f441e58323065616c4045861b13e60a7415280e309ba18ba02ac001056e223443980250c4e2062025c237111a096449684010fa62c5413588190d5202844b28140804b0a54025401f91f60004512801f004a00142e5823712122f046478609067a11f44968115056e15a4473888d00aa15c435584a480b7000437f8961167a16c4290405580021db40528005031207f405c81e70b4a0edc02c8172804b289400f82730fa608dc014838c803f0004512801f046e0154012887280ab01dc47d404b8002091c05080a5022a09342d483830b91007e512801f046e1f4c40c8029962a06da00fca25005208dc3e988fb10e604e43048001080e008c12380a1014a045412681990eda0adc00f85a9111a0f4c1db82df00ae26344ba8303013e300a014c1b71449009e5748818804b1c6440c401f814a031a000c5bb000100762fa8146801f07bc29740038d8a2932000ca3300b621cc46087a5010200040f98003001a15a40db892d016e08dc12b800f025e0d0c15b815f0a3e2234277816d05be176c40c822b04d21ac435086a7030e1ae43168699054e06d40b4802f10dd003e04081f3000615a40db8237000223ec4398257001e003449688c1084211541c282b70bd62424446853107760fdc094896d05be1ae400e802880370b7c1fb83bb12a61d2435086a9015a1ae44b28b690035003e3e98081000607cc006892d036e15a443988c10f4a08dc12b89530d421a9c35c862d115e0adc44682df0bb6059c0238197026a00cc1d6822d00e5000e4998237004a015405d888d0c06206406c887305be095c2e9800111f623043d2800f0896254c0b3896b0d421a9c4a1818b030e007c35c862d0b56))) (q (q (ReplayFast.packedGroup 6 0x2011c4470021008621a8010803f0eec008401d87ee004200dc18f0001006619e8000802f13dc0004011801e0014106400f802e0014070800f0021005e0028013114e24cc3088005002603841bd8001002600646478819002e08da00cc00b002601da00bc0050002004c07082bb12120cf445387a512a6063c35086a7127a0dbc4b0862d05a20b4c27584e9045e2792008c0b70016003c1c9800d029a00d412a81611225003e0028013114e18540028013002224cc07083c7125a0454052819906c2239c23482c10a5e0764050800f058a0ab40eb82f90576126402b825301a5003e0028013002224cc070892d022a239c05282c1001d004e0028092802300145ff400b800a00242d985948013001419a400781c200160028065000a00fc0048007002600142df80010036001c0028487001600242ba8011003206dc37a8017101a1ffc3bc8805080a254c12b86a10d521a9c4af86b90cc2009415b82ef05be04fc023802d10c1005e000801b000a121c0058009000e15d40088019036e13dc06b85bd07e609c4350895f12c2005c18b801d003e21a415b808905dd007e00080070aea006c00280090016004400c85bd01ae0fcc24381b704e21a8400e86a90cc2009427b8961062e257c00b86a70d321bfc05b806d02be0424298829704ae266c2ef8c0b056e108417780230c0e05fc01e88da803b03fc024401b8002001c0028487001600242ba8011003206dc37a80b706660e4c44f82b701ae042417787ff06da176c16f834b101e108c1ff80c10131006600284870dea0014243881b0b7e035c2de887507e60e5c055803918e9004e30183a4801700040028043001500463018006801716fc2b480070c0616f409040078002001400385bf0b7a08ea004c609000a001c3e8809500ce001600280eb0012001411b88c1002221cc12b800b0032006c00988fb003a242400f8933056e22344b68001067a0fdc27b812507761bfc5268c8d015e276414740038776095c4a98a1f0d4210dc22486ff11ca000a00fc00107ee0eec19e854308961d6c094875313fe1c042ea85d706e6293200ec0050575004e000801b003213dc2c8887302c60aec1ca80131032076c0dd804f01ba2d1406187ba8037002c43982570ad224cc02e88fb057624241dd83f718110066000800b10e623043d28031125a2064647800d031e24cc00d807505760064484895314c600ac19e86a10452087c017895f12c2046c27484c90205006e22589530d5225944b88376803302f40b18395019e06cc0d0400b800223040db8933001613dc1098543012e23ec15d8909067a0eec1fb81f9111a17640928753086a111c30f8713105a000e0018b2880271f3c000400b800221cc46087a5061200c440c8c8f031e084c4a98a6300561a84114821f005e257c08d8a6b02220b9c15d816f02062422004c00501d600043e98005046e21cc00582370fa621cc00480050022000415d890907fe0cf407789530e921a8416586ff075e0c641f6400b91f6093c1bb4009802624b43e988730012002c11b8011001a24cc4a986a112be00143d282bb12120ffc019400b8fa600140fc8055000200140fc888d046e004443987d306120aec077890906aa0ffc0c187490d520b7416d86610569002600088730fa60014021881906aa0dda002c001046e23043d280110016006c03e8905000a16442ba80f3124e06dc15b888d04b2002447d85cb12aa242435086a912860cf41dd83f70d721b5c4b2821700b6018c386815a801302dc1458163072a0e4c25483b900f2016403f80dd050a023a002c0010016006c14580050022058c11b892d001a007400f801905d605441a98155047e068c3c48009072a026a00fc0010b9600340b180bd0f6a054417982f506020ed405a80f7072a0bf41b2836b14ce00ea00ec001125a172c484833d001a24cc2e9807d120a09cc06288c1012e084c0fc88fb111a0fdc12c89550d421aa435c86ff12c218cc36b8c8d149a018c05882a7059617dc59d83528037000411b8873003e13dc07987cf00020044005816310e608dc00e801f01e6180c49980b70aea164440c81db056e22342ed82df004223ec00d802307721eec23b85f90ed2009c2548951070e2422013c2b7016e058c06283850686054c0918305043208440c440238496008c06a401b80020b7c2ed88c10f4a0fcc20789090132120c00d402380b2015c182401b8776095c50f84490035008605b8163072a009c1c9804f077212a200fc001002208dc005801d10e6095c06288c10f4a0c24496800d1266174c010801f1032323c0c78a6312a600ac114821f0d421aa44a187ed005e257c17f875f020e29ac172862f0292189432a827b0166021404380f9049210e426386e2804321cc02188190f8a189c000401d803a20640828090803b000443989530d42257c0fc8c7f1119002e11b80110fa6002c03e801d12660034041401d8c06002c009c001046e004c3e9801100fa00dc48287a50b96242419e83ff04e22ce435486a7025a04d436b862d065e0d640d88371031a0ec2009c7d3046e0044000807d006e24143d283090b96242419e83ff167209c435486a70cc21b5c31680c900e206c405480da801700043e982370022008c439800b126600342b481b7125a0adc446800105be176c27b857504ae23043d2827116f6) (ReplayFast.packedGroup 3 0x89c353862d002a06ba006c0070022004c496800d046e21cc12b800f00560dda007c92d022a003c22d400180120044009892d001a21cc3d2823702ba0ae4138888d0d420b34000895f005900460098011126621cc009823704ae00dc484801f003a00a40048007003e08dc12b80131182008c01085e300721abc3808245005e0a040128b2e80732a7411b4037800e0aea01ac0351031004600989330c260022001c00300210006008813d0001003e00781008017049c0054005800a0b1201ac231000100ce24d800080630604000402f80023234008402d94d60002015caf3002100a650f8010804f00144a74025898e)) (q (ReplayFast.packedGroup 2 0x440008591001202dc0068003000a002c06885eb025e042412a84af07720164013803305f1000e003801306ee001c0008013002e08dc4398011001206fc13886a112c2230400e80190062000a004c0090c2a0002006c009000208dc0098873008600d2000c009046e004c43982570002003440c801b04d2) (ReplayFast.packedGroup 0 0x1c07580070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485851 : (runProg 6 (evenMask 217) (s2485851,get4 s2485851 0) p2485851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h36 h58 h60 h64 h74 h82 h94 h100 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2485851 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3983,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1141 7),(R u36 Z2234 36),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,Z1384,Z2392,Z3501⟩,⟨⟨(R u94 (R u74 Z684 74) 94),Z4140,(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,Z1597,(R u36 Z2663 36),Z3718⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1932 101),Z2833,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1184,Z2276,Z3325⟩,⟨⟨Z494,Z4073,Z494,Z494⟩,(R Z1444 u90 90),Z2435,Z3563⟩,⟨⟨(R u71 Z742 71),Z4156,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1712,(R u37 Z2703 37),Z3775⟩,⟨Z964,(R u36 Z2022 36),(R Z2906 u128 128),Z3931⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4020 u90 90),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1219,Z2343,Z3385⟩,⟨⟨Z541,(R Z4097 u60 60),Z541,Z541⟩,(R u94 Z1542 94),(R u57 Z2490 57),Z3611⟩,⟨Z776,(R Z1813 u100 100),Z2766,Z3824⟩,⟨Z1025,(R u57 Z2076 57),(R u123 (R u121 Z3036 121) 123),Z3947⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4037,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1251 57),Z2368,Z3437⟩,⟨⟨Z600,Z4124,Z600,Z600⟩,Z1568,(R (R Z2588 u113 113) u122 122),Z3668⟩,⟨Z802,(R u101 Z1889 101),Z2793,Z3877⟩,⟨Z1080,Z2179,Z3158,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1161 71),Z2250,(R u64 Z3272 64)⟩,⟨⟨(R Z410 u10 10),Z4060,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1425,Z2404,Z3512⟩,⟨⟨Z705,(R Z4144 u60 60),Z705,Z705⟩,Z1606,Z2677,Z3724⟩,⟨Z921,(R u101 Z1937 101),Z2841,Z3910⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4008,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1194,(R u101 Z2304 101),Z3333⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,(R Z1472 u30 30),Z2462,Z3569⟩,⟨⟨(R u71 Z751 71),Z4160,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u36 Z1726 36),Z2722,Z3782⟩,⟨Z977,(R u36 Z2028 36),(R Z2911 u128 128),Z3935⟩⟩,⟨⟨⟨Z264,(R Z4025 u90 90),Z264,Z264⟩,Z1224,Z2347,Z3395⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4101,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,(R u94 (R Z1552 u90 90) 94),(R u57 Z2503 57),Z3620⟩,⟨Z783,(R u36 Z1832 36),Z2771,Z3835⟩,⟨Z1032,(R Z2138 u58 58),(R u123 (R u121 Z3040 121) 123),Z3952⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2372,Z3445⟩,⟨⟨(R Z621 u5 5),Z4128,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1578,(R Z2618 u59 59),Z3679⟩,⟨Z806,(R u101 Z1896 101),Z2797,Z3882⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z2193 u59 59),(R u94 Z3204 94),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1169 71),Z2259,(R u64 Z3279 64)⟩,⟨⟨(R u74 Z467 74),Z4064,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1429,Z2412,Z3521⟩,⟨⟨(R u7 Z722 7),Z4148,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1635 94),Z2684,Z3753⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),Z2859,Z3923⟩⟩,⟨⟨⟨Z158,Z4012,Z158,Z158⟩,Z1200,Z2332,Z3337⟩,⟨⟨Z514,Z4088,Z514,Z514⟩,(R (R Z1499 u89 89) u125 125),Z2472,Z3575⟩,⟨⟨Z764,Z4164,Z764,Z764⟩,Z1731,Z2753,Z3787⟩,⟨(R (R Z994 u18 18) u28 28),Z2035,(R u57 Z2926 57),Z3939⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4029 u90 90),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1228,Z2353,Z3410⟩,⟨⟨(R u74 Z574 74),Z4116,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1558,(R Z2562 u58 58),Z3652⟩,⟨Z791,(R u36 Z1839 36),Z2780,Z3854⟩,⟨Z1053,(R (R Z2143 u10 10) u58 58),(R (R Z3104 u122 122) u128 128),Z3956⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4046,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2378,Z3456⟩,⟨⟨(R Z646 u69 69),Z4132,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1583,Z2648,Z3706⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1906 37),Z2806,Z3886⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2218 u105 105),(R u64 Z3220 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),Z2268,Z3321⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4069,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,Z1439,Z2430,Z3531⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2694 u100 100),Z3763⟩,⟨Z943,(R u101 (R u71 Z1997 71) 101),Z2886,Z3927⟩⟩,⟨⟨⟨Z162,Z4016,Z162,Z162⟩,Z1212,Z2339,Z3353⟩,⟨⟨Z525,Z4092,Z525,Z525⟩,(R u94 Z1535 94),(R Z2484 u128 128),Z3589⟩,⟨Z771,(R (R Z1760 u66 66) u100 100),Z2760,Z3805⟩,⟨(R u82 Z999 82),(R Z2060 u100 100),(R u123 (R u121 Z3026 121) 123),Z3943⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4033 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),Z2361,Z3430⟩,⟨⟨(R u74 Z587 74),Z4120,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1563,(R (R Z2567 u18 18) u58 58),Z3660⟩,⟨Z798,(R u36 Z1843 36),Z2788,Z3873⟩,⟨(R Z1070 u69 69),(R u74 Z2161 74),(R u57 Z3112 57),Z3960⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4050,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1363 u28 28) u59 59),Z2383,Z3472⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z4136,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1588,Z2654,Z3712⟩,⟨(R u82 Z894 82),(R u37 Z1913 37),Z2817,Z3899⟩,⟨(R u7 Z1132 7),Z2227,(R Z3237 u59 59),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1146 7),Z2236,(R u64 Z3266 64)⟩,⟨⟨Z387,Z4057,Z387,Z387⟩,(R u123 Z1385 123),Z2394,Z3506⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z4141,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,Z1598,(R u36 Z2666 36),Z3719⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1933 101),Z2834,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1186,(R u37 Z2278 37),Z3327⟩,⟨⟨Z496,Z4074,Z496,Z496⟩,Z1447,Z2439,Z3564⟩,⟨⟨(R u71 Z745 71),Z4157,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u36 Z1723 36),(R u37 Z2710 37),Z3776⟩,⟨Z966,(R u36 Z2023 36),(R Z2907 u128 128),Z3932⟩⟩,⟨⟨⟨Z258,(R Z4021 u90 90),Z258,Z258⟩,Z1221,Z2344,Z3386⟩,⟨⟨Z545,(R Z4098 u60 60),Z545,Z545⟩,(R u94 Z1546 94),(R u57 Z2493 57),Z3613⟩,⟨Z777,(R Z1814 u100 100),Z2768,Z3825⟩,⟨Z1027,(R u57 Z2080 57),(R u123 (R u121 Z3037 121) 123),Z3949⟩⟩,⟨⟨⟨Z334,Z4039,Z334,Z334⟩,(R u57 Z1253 57),Z2369,Z3439⟩,⟨⟨Z602,Z4125,Z602,Z602⟩,Z1571,Z2594,Z3670⟩,⟨Z803,(R u101 Z1891 101),Z2794,Z3879⟩,⟨Z1086,Z2183,(R u64 Z3161 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1163 71),Z2252,(R u64 Z3273 64)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4061,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1426,Z2406,Z3514⟩,⟨⟨(R u7 Z710 7),Z4145,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u64 Z1616 64),Z2678,Z3733⟩,⟨Z922,(R u101 Z1939 101),Z2853,Z3914⟩⟩,⟨⟨⟨Z155,Z4009,Z155,Z155⟩,Z1195,(R (R Z2325 u105 105) u125 125),Z3334⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,Z1473,Z2463,Z3570⟩,⟨⟨Z758,Z4161,Z758,Z758⟩,(R u36 Z1727 36),(R u101 Z2729 101),Z3783⟩,⟨Z980,(R u36 Z2029 36),(R u57 Z2923 57),Z3936⟩⟩,⟨⟨⟨Z265,(R Z4026 u90 90),Z265,Z265⟩,Z1225,Z2348,Z3397⟩,⟨⟨(R Z571 u28 28),Z4102,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1553,Z2511,Z3635⟩,⟨Z787,(R u36 Z1833 36),Z2772,Z3839⟩,⟨Z1038,(R (R Z2140 u10 10) u58 58),(R u123 (R u121 Z3041 121) 123),Z3953⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4043,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2374,Z3446⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,Z1580,(R Z2619 u59 59),Z3689⟩,⟨Z811,(R u101 Z1901 101),Z2799,Z3883⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z2194 u59 59),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3993,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u71 Z1171 71),Z2261,(R u64 Z3280 64)⟩,⟨⟨(R u74 Z470 74),Z4065,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1430,Z2414,Z3524⟩,⟨⟨(R u7 Z723 7),Z4149,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1657 u128 128),Z2686,Z3754⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),(R u64 Z2861 64),Z3924⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4013,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1201,Z2333,Z3338⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,(R u94 Z1528 94),Z2474,Z3577⟩,⟨⟨Z765,(R Z4165 u60 60),Z765,Z765⟩,Z1732,Z2754,Z3789⟩,⟨(R Z995 u28 28),Z2051,(R u57 Z2927 57),Z3940⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4030 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1229,Z2356,Z3424⟩,⟨⟨Z579,Z4117,Z579,Z579⟩,Z1559,(R (R Z2563 u18 18) u58 58),Z3653⟩,⟨Z794,(R u36 Z1840 36),Z2781,Z3861⟩,⟨Z1056,Z2154,(R u57 Z3106 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z360,(R Z4047 u60 60),Z360,Z360⟩,Z1341,Z2380,Z3460⟩,⟨⟨Z652,Z4133,Z652,Z652⟩,Z1584,(R u36 Z2650 36),Z3707⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1908 37),Z2807,Z3895⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2223,(R u64 Z3221 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1177,(R Z2270 u100 100),Z3322⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4070,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1440,Z2432,Z3540⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),Z3767⟩,⟨Z945,(R u101 (R u71 Z1999 71) 101),Z2888,Z3928⟩⟩,⟨⟨⟨Z184,(R Z4017 u90 90),Z184,Z184⟩,Z1213,Z2340,Z3373⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,(R u94 Z1536 94),(R Z2485 u128 128),Z3591⟩,⟨Z773,(R (R Z1761 u66 66) u100 100),Z2762,Z3816⟩,⟨(R u82 Z1008 82),(R u57 Z2067 57),(R u123 (R u121 Z3027 121) 123),Z3944⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4034,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1245 57),Z2365,Z3432⟩,⟨⟨Z590,Z4121,Z590,Z590⟩,Z1564,Z2579,Z3663⟩,⟨Z799,(R u36 Z1844 36),Z2790,Z3874⟩,⟨(R Z1072 u69 69),(R (R Z2164 u105 105) u122 122),(R u57 Z3118 57),Z3961⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4051,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1364 u28 28) u59 59),Z2385,Z3477⟩,⟨⟨(R (R Z677 u10 10) u30 30),(R Z4137 u60 60),(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,Z1589,(R u36 Z2657 36),Z3713⟩,⟨(R u82 Z897 82),(R u37 Z1914 37),Z2824,Z3900⟩,⟨(R u7 Z1135 7),(R u36 Z2228 36),(R u123 Z3255 123),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1149 7),(R u36 Z2238 36),(R u64 Z3267 64)⟩,⟨⟨(R u1 Z398 1),Z4058,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u123 Z1386 123),Z2395,Z3508⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z4142,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,Z1600,Z2674,Z3721⟩,⟨Z917,(R u101 Z1934 101),Z2837,Z3907⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,Z1189,(R u37 Z2285 37),Z3328⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,(R Z1469 u30 30),Z2444,Z3566⟩,⟨⟨(R u71 Z748 71),Z4158,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u36 Z1724 36),(R u37 Z2714 37),Z3778⟩,⟨Z969,Z2025,(R Z2909 u128 128),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z259,(R Z4023 u90 90),Z259,Z259⟩,Z1222,Z2345,Z3388⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R u94 (R Z1547 u90 90) 94),(R u57 Z2497 57),Z3615⟩,⟨Z780,(R u36 Z1822 36),Z2769,Z3830⟩,⟨Z1028,Z2086,(R u123 (R u121 Z3038 121) 123),Z3950⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4040,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1254 57),Z2370,Z3441⟩,⟨⟨Z605,(R Z4126 u60 60),Z605,Z605⟩,Z1572,(R Z2615 u59 59),Z3674⟩,⟨Z804,(R u101 Z1892 101),Z2795,Z3880⟩,⟨Z1092,Z2185,(R u64 Z3172 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3990,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1165 71),Z2255,(R u64 Z3274 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4062 u60 60),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1427,Z2409,Z3515⟩,⟨⟨(R u7 Z713 7),Z4146,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u64 Z1626 64),Z2680,Z3746⟩,⟨Z924,(R u101 Z1940 101),Z2855,Z3920⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4010,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1198,Z2329,Z3335⟩,⟨⟨Z509,Z4085,Z509,Z509⟩,(R u94 Z1475 94),Z2466,Z3572⟩,⟨⟨Z759,(R Z4162 u60 60),Z759,Z759⟩,(R u36 Z1728 36),(R u101 Z2742 101),Z3784⟩,⟨(R (R Z991 u18 18) u28 28),(R u36 Z2030 36),(R u57 Z2924 57),Z3937⟩⟩,⟨⟨⟨Z267,(R Z4027 u90 90),Z267,Z267⟩,Z1226,Z2349,Z3401⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4114,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1554,Z2541,Z3644⟩,⟨Z788,(R u36 Z1834 36),Z2773,Z3840⟩,⟨(R Z1046 u5 5),(R (R Z2141 u10 10) u58 58),(R u123 Z3086 123),Z3954⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4044,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2375,Z3449⟩,⟨⟨Z638,Z4130,Z638,Z638⟩,Z1581,(R Z2643 u113 113),Z3701⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),Z2802,Z3884⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z2195 u59 59),Z3211,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3994,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2262,(R u64 Z3284 64)⟩,⟨⟨(R u74 Z473 74),Z4066,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1437,Z2415,Z3525⟩,⟨⟨(R u7 Z725 7),(R Z4150 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2688,Z3756⟩,⟨Z938,(R u37 (R u7 Z1974 7) 37),Z2862,Z3925⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4014 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,Z1205,Z2335,Z3339⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,(R u94 Z1529 94),Z2479,Z3578⟩,⟨⟨Z769,(R Z4166 u60 60),Z769,Z769⟩,Z1737,Z2757,Z3791⟩,⟨(R (R Z996 u18 18) u28 28),Z2057,(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4031 u60 60) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1231,Z2358,Z3425⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,Z1560,(R (R Z2565 u18 18) u58 58),Z3656⟩,⟨Z796,(R u36 Z1841 36),Z2783,Z3866⟩,⟨Z1058,(R u74 Z2156 74),(R u57 Z3110 57),Z3958⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4048,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1353,Z2381,Z3463⟩,⟨⟨Z667,Z4134,Z667,Z667⟩,Z1585,Z2651,Z3708⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z2811,Z3896⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2224,Z3226,(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,(R Z2271 u100 100),Z3323⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4071,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R Z1441 u90 90),Z2433,Z3545⟩,⟨⟨(R u71 Z739 71),Z4154,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3769⟩,⟨Z948,(R u101 (R u71 Z2000 71) 101),Z2889,Z3929⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4018 u90 90),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1215,Z2341,Z3382⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,(R u94 Z1540 94),(R Z2486 u128 128),Z3593⟩,⟨Z774,(R u36 Z1773 36),Z2764,Z3820⟩,⟨Z1021,(R u57 Z2070 57),(R u123 (R u121 Z3028 121) 123),Z3945⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4035,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1248 57),Z2366,Z3433⟩,⟨⟨Z597,Z4122,Z597,Z597⟩,Z1565,(R u82 Z2580 82),Z3665⟩,⟨Z800,(R u37 Z1875 37),Z2791,Z3875⟩,⟨(R Z1074 u69 69),Z2170,(R u57 Z3123 57),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4054,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1365 u28 28) u59 59),Z2388,Z3479⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z4138,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,Z1594,(R u36 Z2659 36),Z3715⟩,⟨(R u82 Z903 82),(R u37 Z1915 37),Z2829,(R Z3903 u90 90)⟩,⟨(R u7 Z1137 7),Z2230,(R u123 Z3256 123),(R Z3981 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1151,(R u36 Z2241 36),(R u64 Z3268 64)⟩,⟨⟨(R u1 Z402 1),Z4059,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1388 u89 89),Z2401,Z3509⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4143,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1605,Z2675,Z3722⟩,⟨Z919,(R u101 Z1936 101),Z2839,Z3909⟩⟩,⟨⟨⟨Z153,Z4006,Z153,Z153⟩,Z1193,Z2299,Z3331⟩,⟨⟨Z499,(R Z4076 u60 60),Z499,Z499⟩,(R Z1470 u30 30),Z2457,Z3568⟩,⟨⟨(R u71 Z749 71),(R Z4159 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u36 Z1725 36),(R u37 Z2716 37),Z3780⟩,⟨Z970,Z2026,(R Z2910 u128 128),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z261,(R Z4024 u90 90),Z261,Z261⟩,Z1223,Z2346,Z3390⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4100,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,(R u94 (R Z1551 u90 90) 94),(R u57 Z2499 57),Z3616⟩,⟨Z782,(R u36 Z1828 36),Z2770,Z3833⟩,⟨Z1030,Z2117,(R u123 (R u121 Z3039 121) 123),Z3951⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4041,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2371,Z3443⟩,⟨⟨Z609,(R Z4127 u60 60),Z609,Z609⟩,Z1577,(R Z2616 u59 59),Z3675⟩,⟨Z805,(R u101 Z1895 101),Z2796,Z3881⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z2191 u59 59),(R (R Z3183 u30 30) u58 58),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3991,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1167 71),Z2256,(R u64 Z3278 64)⟩,⟨⟨(R u65 Z424 65),Z4063,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1428,Z2411,Z3519⟩,⟨⟨(R u7 Z716 7),Z4147,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1627 u28 28) u30 30),Z2682,Z3752⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),Z2858,Z3922⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4011,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1199,Z2330,Z3336⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u94 Z1476 94),Z2470,Z3574⟩,⟨⟨Z762,Z4163,Z762,Z762⟩,Z1730,(R (R Z2748 u113 113) u125 125),Z3786⟩,⟨(R (R Z992 u18 18) u28 28),Z2031,(R u57 Z2925 57),Z3938⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4028 u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1227,Z2351,Z3403⟩,⟨⟨(R u74 Z573 74),Z4115,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1557,Z2553,Z3651⟩,⟨Z790,(R u36 Z1838 36),Z2776,Z3841⟩,⟨(R Z1049 u5 5),(R (R Z2142 u10 10) u58 58),(R u123 Z3087 123),Z3955⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4045,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2377,Z3454⟩,⟨⟨Z641,Z4131,Z641,Z641⟩,Z1582,Z2647,Z3703⟩,⟨(R Z833 u18 18),Z1905,Z2804,Z3885⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2196 u59 59),(R u64 Z3219 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3995,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),Z2265,Z3319⟩,⟨⟨(R u74 Z479 74),Z4068,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1438,Z2418,Z3530⟩,⟨⟨Z728,Z4151,Z728,Z728⟩,(R u37 (R u1 Z1672 1) 37),Z2691,Z3760⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),(R u64 Z2868 64),Z3926⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4015,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1206,Z2336,Z3341⟩,⟨⟨Z522,Z4091,Z522,Z522⟩,(R u94 Z1530 94),(R Z2482 u128 128),Z3579⟩,⟨⟨Z770,Z4167,Z770,Z770⟩,Z1755,Z2758,Z3792⟩,⟨(R u82 Z997 82),(R Z2059 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4032 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),Z2359,Z3427⟩,⟨⟨(R u74 Z584 74),Z4119,(R u74 Z584 74),(R u74 Z584 74)⟩,Z1562,(R (R Z2566 u18 18) u58 58),Z3658⟩,⟨Z797,(R u36 Z1842 36),Z2784,Z3868⟩,⟨Z1064,(R u74 Z2158 74),(R u57 Z3111 57),Z3959⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4049,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1358,Z2382,Z3469⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4135,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,Z1586,(R u36 Z2653 36),Z3710⟩,⟨(R u82 Z891 82),(R u37 Z1911 37),Z2813,Z3897⟩,⟨Z1129,(R u36 Z2225 36),Z3231,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3999 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1183,(R Z2273 u100 100),Z3324⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,(R Z1443 u90 90),Z2434,Z3550⟩,⟨⟨(R u71 Z740 71),(R Z4155 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2700,Z3771⟩,⟨Z950,Z2011,Z2904,Z3930⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4019 u90 90),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1217,Z2342,Z3384⟩,⟨⟨Z540,Z4096,Z540,Z540⟩,(R u94 Z1541 94),(R Z2487 u128 128),Z3610⟩,⟨Z775,Z1791,Z2765,Z3823⟩,⟨Z1023,(R u57 Z2074 57),(R u123 (R u121 Z3029 121) 123),Z3946⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4036,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1250 57),Z2367,Z3436⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,Z1566,(R u82 Z2586 82),Z3666⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),Z2792,Z3876⟩,⟨Z1076,Z2174,(R u57 Z3124 57),Z3963⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1366 u28 28) u59 59),Z2389,Z3500⟩,⟨⟨(R u94 Z681 94),Z4139,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1595,Z2660,Z3716⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z1931,Z2830,(R Z3904 u90 90)⟩,⟨(R u7 Z1139 7),(R u36 Z2232 36),Z3257,Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485851 ok2485851)
