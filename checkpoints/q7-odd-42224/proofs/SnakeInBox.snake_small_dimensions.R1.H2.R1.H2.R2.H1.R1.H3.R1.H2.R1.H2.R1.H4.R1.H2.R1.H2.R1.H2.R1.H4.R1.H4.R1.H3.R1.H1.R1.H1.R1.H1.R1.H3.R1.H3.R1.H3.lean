import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3959840803) (lf 9445746396616225063072) (lf 3482023)) (node (lf 46732801187861) (lf 105565935485086) (lf 13429788191944845393964) (lf 109963242962996)) (node (lf 14966841503) (lf 13758931085) (lf 140754468946140) (lf 14966841503)) (node (lf 26940786663461) (lf 53332287234073) (lf 3522871) (lf 26940786663461))) (node (node (lf 1122313) (lf 170428463366166) (lf 13134550210374361710628) (lf 3383707)) (node (lf 5838675991) (lf 125907840344261) (lf 7449927727) (lf 126456722931776)) (node (lf 8265006124671624741008) (lf 6107619411) (lf 3227907) (lf 8265006124671624741008)) (node (lf 129205167038635) (lf 16846135515) (lf 3408201) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 1126002723126591642) (lf 9076843046387410583718) (lf 98966515908636)) (node (lf 10404368998033204142098) (lf 14362935495) (lf 2056403) (lf 1753174)) (node (lf 29140078370853) (lf 12544200349672429617172) (lf 3260687) (lf 29140078370853)) (node (lf 3288719399) (lf 139103053766813) (lf 3539285) (lf 3288719399))) (node (node (lf 7674638256168252833928) (lf 8389042205) (lf 128108474212521) (lf 126455112319016)) (node (lf 990878240020267148) (lf 8560262138234951729288) (lf 2056315) (lf 990878240020267148)) (node (lf 125906229502117) (lf 122609976533143) (lf 3408169) (lf 125906229502117)) (node (lf 35737416622121) (lf 123710025195735) (lf 3424613) (lf 35737416622121)))) (node (node (node (lf 10872832132) (lf 12550824099) (lf 6778806307) (lf 3539315)) (node (lf 117108525670547) (lf 12953575601) (lf 139104127590605) (lf 125356405981236)) (node (lf 53328528777241) (lf 1712209) (lf 8255299647) (lf 53328528777241)) (node (lf 26940786647049) (lf 15101272279) (lf 3195197) (lf 26940786647049))) (node (node (lf 40134926082057) (lf 1581225) (lf 1062977070778040516) (lf 3539327)) (node (lf 117658348617879) (lf 125908377247941) (lf 1007715) (lf 123158724870216)) (node (lf 6644097059) (lf 14698602707) (lf 3350935) (lf 6644097059)) (node (lf 130304007577771) (lf 14967070875) (lf 3195211) (lf 130304007577771))) (node (node (lf 1433759) (lf 8389140539) (lf 57731273498697) (lf 116558702215196)) (node (lf 120409073868947) (lf 44535120453701) (lf 1728691) (lf 138553498501216)) (node (lf 55528894275589) (lf 121510330671253) (lf 3375385) (lf 55528894275589)) (node (lf 4228243495) (lf 123709890863261) (lf 3473751) (lf 4228243495))) (node (node (lf 12013707411) (lf 4362592315) (lf 7449976939) (lf 102266124582956)) (node (lf 6375612447) (lf 1925339) (lf 1007675) (lf 6375612447)) (node (lf 1368103) (lf 9076770979996205891734) (lf 3309867) (lf 1368103)) (node (lf 97318524526761) (lf 1843297) (lf 3359079) (lf 97318524526761)))) (node (node (node (lf 78582687194285503361908741) (lf 1387137825643986964) (lf 15369789603) (lf 3219847)) (node (lf 99516339626117) (lf 1153027620231053472) (lf 1135037413930598604) (lf 105565599039546)) (node (lf 53330676293649) (lf 1513254010118275088) (lf 210014103650366) (lf 53330676293649)) (node (lf 10920940892388331929608) (lf 15101272277) (lf 3408193) (lf 10920940892388331929608))) (node (node (lf 110511187435657) (lf 1531963) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 13745439023113) (lf 954875284611965060) (lf 811059) (lf 138551887888456)) (node (lf 15235063971) (lf 51132995625029) (lf 3522821) (lf 15235063971)) (node (lf 130303739076749) (lf 53332555767885) (lf 3178833) (lf 130303739076749))) (node (node (lf 3288473609) (lf 4362510381) (lf 1621353597059760200) (lf 126454307012636)) (node (lf 88521223397517) (lf 99135754527527676485877828) (lf 16577781975) (lf 1884262)) (node (lf 125905692565667) (lf 990909030104334484) (lf 3490073) (lf 125905692565667)) (node (lf 12819243183) (lf 139103053717661) (lf 3375457) (lf 12819243183))) (node (node (lf 29138736029715) (lf 4228341807) (lf 15906726115) (lf 117659287601196)) (node (lf 10805829783) (lf 7315529805) (lf 16846250171) (lf 10805829783)) (node (lf 10847144907794660253730) (lf 53332287348821) (lf 3473717) (lf 10847144907794660253730)) (node (lf 864788446912512144) (lf 12986944728738600517712) (lf 3539303) (lf 864788446912512144)))) (node (node (node (lf 13221601413) (lf 4228177943) (lf 1876069) (lf 3441021)) (node (lf 7822230218758660702340) (lf 55530236715013) (lf 1135037413527748780) (lf 116561118134336)) (node (lf 123705863938201) (lf 1728595) (lf 17248821441) (lf 123705863938201)) (node (lf 1400875) (lf 15101272265) (lf 3547567) (lf 1400875))) (node (node (lf 900812294652502148) (lf 855786745484361882) (lf 13208364209916567142438) (lf 1245208)) (node (lf 10330573015638421438472) (lf 56630687899719) (lf 2023651) (lf 1736788)) (node (lf 1351717) (lf 51132995510293) (lf 3227913) (lf 1351717)) (node (lf 1062946280693907596) (lf 139103322218715) (lf 3391829) (lf 1062946280693907596))) (node (node (lf 11879456905) (lf 8389140525) (lf 15638257865) (lf 105564391079976)) (node (lf 121506572230797) (lf 128107132035271) (lf 2105577) (lf 121506572230797)) (node (lf 99517145063557) (lf 12617996333166656897046) (lf 3178785) (lf 99517145063557)) (node (lf 16040452263) (lf 1826911) (lf 3514795) (lf 16040452263))) (node (node (lf 46731190542357) (lf 516143) (lf 1941613) (lf 1409068)) (node (lf 12819095707) (lf 14832771277) (lf 1711436586065690716) (lf 12819095707)) (node (lf 95668787273890) (lf 48934106505241) (lf 3408183) (lf 95668787273890)) (node (lf 3557187603) (lf 123710025212113) (lf 3211631) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 1859683) (lf 3359091)) (node (lf 46732801122309) (lf 1581121) (lf 139104127639781) (lf 116560312827956)) (node (lf 1318945) (lf 15906611405) (lf 139105000063196) (lf 1318945)) (node (lf 22542605918217) (lf 123709622509781) (lf 3359035) (lf 22542605918217))) (node (node (lf 22541666164741) (lf 1581237) (lf 13134568224772871192612) (lf 3408255)) (node (lf 10256777031044749778962) (lf 125908377215173) (lf 1648378493627318318) (lf 1572928)) (node (lf 8265006124671490523280) (lf 14430150867) (lf 3252619) (lf 8265006124671490523280)) (node (lf 1417261) (lf 14832853147) (lf 3424585) (lf 1417261))) (node (node (lf 385041) (lf 4362559541) (lf 9076870068535266164902) (lf 102265050841116)) (node (lf 102815008792731) (lf 15436677319) (lf 2056371) (lf 138552827412566)) (node (lf 29139809902597) (lf 119311307530437) (lf 3293455) (lf 29139809902597)) (node (lf 4228259887) (lf 139103322218709) (lf 3359063) (lf 4228259887))) (node (node (lf 1812111379) (lf 11658900732827557789724) (lf 15638012073) (lf 1376296)) (node (lf 990879889489035404) (lf 8560262142083443753096) (lf 1024123) (lf 990879889489035404)) (node (lf 125905692565637) (lf 9076798002144061571270) (lf 3424553) (lf 125905692565637)) (node (lf 35737416605737) (lf 123710025162911) (lf 3457381) (lf 35737416605737)))) (node (node (node (lf 2483101701) (lf 12550824083) (lf 6913024035) (lf 3252619)) (node (lf 117110136283283) (lf 12953575585) (lf 139104127590573) (lf 126455917625396)) (node (lf 53330676293661) (lf 53331750395977) (lf 210014909087838) (lf 53330676293661)) (node (lf 10920688686960707141640) (lf 14564384969) (lf 3277117) (lf 10920688686960707141640))) (node (node (lf 9740205143287027277828) (lf 1581209) (lf 1062977070778040484) (lf 85772107743256)) (node (lf 117658348609682) (lf 117111747289221) (lf 1007699) (lf 125357748158536)) (node (lf 6644129827) (lf 14430134419) (lf 3449251) (lf 6644129827)) (node (lf 95119232770189) (lf 9224371956933029675162) (lf 3244363) (lf 95119232770189))) (node (node (lf 11678236816) (lf 3959857197) (lf 57731273498665) (lf 117658213859356)) (node (lf 981871590655615122) (lf 40136939708425) (lf 1126035161941164210) (lf 126459138850916)) (node (lf 95119098552483) (lf 990910679573217476) (lf 3408153) (lf 95119098552483)) (node (lf 7449468967) (lf 139103322218653) (lf 3490135) (lf 7449468967))) (node (node (lf 10403111059) (lf 532543) (lf 7449960547) (lf 105564659515436)) (node (lf 4228112407) (lf 15705260236) (lf 16980599019) (lf 4228112407)) (node (lf 2751782947) (lf 9076798002144061472918) (lf 3309873) (lf 2751782947)) (node (lf 106114751783085) (lf 53332690051153) (lf 3424615) (lf 106114751783085)))) (node (node (node (lf 10000343173) (lf 12148056213) (lf 15772475619) (lf 3375485)) (node (lf 117108525670533) (lf 1613893) (lf 1135037413930598572) (lf 116560715481146)) (node (lf 87045020344130017658339344) (lf 123709085524113) (lf 17249050849) (lf 87045020344130017658339344)) (node (lf 10920940892388331913224) (lf 14564368585) (lf 3440961) (lf 10920940892388331913224))) (node (node (lf 110512261177481) (lf 94905178124557991190806554) (lf 1892455) (lf 116558433779736)) (node (lf 10330573015638421454868) (lf 1026932878649892996) (lf 679987) (lf 117661971955796)) (node (lf 11476983971) (lf 51132995624981) (lf 3547567) (lf 11476983971)) (node (lf 792728653582860428) (lf 68725987057749) (lf 3211601) (lf 792728653582860428))) (node (node (lf 5435957257) (lf 4362510365) (lf 15638257893) (lf 1277980)) (node (lf 121506840682651) (lf 99135164195684672269221896) (lf 2105591) (lf 138553901154406)) (node (lf 125906229436579) (lf 990910679573102740) (lf 3522841) (lf 125906229436579)) (node (lf 12819226795) (lf 139103053652125) (lf 3408225) (lf 12819226795))) (node (node (lf 46730922074131) (lf 4228341791) (lf 16846266603) (lf 123156845821996)) (node (lf 12819112095) (lf 5436448781) (lf 16846119099) (lf 12819112095)) (node (lf 96218610196643) (lf 48934106603545) (lf 3506485) (lf 96218610196643)) (node (lf 1466419) (lf 12986944728738600517664) (lf 3211625) (lf 1466419)))) (node (node (node (lf 11074183301) (lf 170428463464486) (lf 59930162274341) (lf 3506557)) (node (lf 1237015) (lf 55531042086981) (lf 1957999) (lf 117660629778496)) (node (lf 106113677893777) (lf 5839167571) (lf 141304157438144) (lf 106113677893777)) (node (lf 10994736874783114616866) (lf 14564270233) (lf 3211591) (lf 10994736874783114616866))) (node (node (lf 86321394720901) (lf 1126004372998078634) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 10805780631) (lf 179226167279687) (lf 2023635) (lf 138552693194836)) (node (lf 29139809902627) (lf 12544200349672429731908) (lf 3162383) (lf 29139809902627)) (node (lf 1062944631225090188) (lf 123709890977949) (lf 3424597) (lf 1062944631225090188))) (node (node (lf 14026940553) (lf 8389140509) (lf 15638257833) (lf 109962437656616)) (node (lf 720662262378037388) (lf 128107132035269) (lf 2105561) (lf 720662262378037388)) (node (lf 125906229469349) (lf 12617969311018801217558) (lf 3211559) (lf 125906229469349)) (node (lf 16040583343) (lf 6510338139) (lf 3539297) (lf 16040583343))) (node (node (lf 29138736029701) (lf 516127) (lf 68726792478821) (lf 138550008840236)) (node (lf 14966579355) (lf 15906513101) (lf 141304224653533) (lf 14966579355)) (node (lf 126455112851618) (lf 53332287332425) (lf 3424567) (lf 126455112851618)) (node (lf 483379) (lf 9445746397716005191888) (lf 3285391) (lf 483379))))) (node (node (node (node (lf 1335429) (lf 12148170915) (lf 6913040483) (lf 3391859)) (node (lf 86321931657363) (lf 4362477601) (lf 130307900350637) (lf 117659824472116)) (node (lf 53330676293663) (lf 14832738445) (lf 140754468831452) (lf 53330676293663)) (node (lf 26940786663433) (lf 119311441764553) (lf 3391803) (lf 26940786663433))) (node (node (lf 22541666230281) (lf 1482921) (lf 13134568226422339960868) (lf 3441023)) (node (lf 118207768879251) (lf 117111478853765) (lf 16040935654) (lf 116561655005256)) (node (lf 1335331) (lf 14698586323) (lf 3260675) (lf 1335331)) (node (lf 7315267629) (lf 14967070931) (lf 3457353) (lf 7315267629))) (node (node (lf 148437157003280) (lf 4362559533) (lf 9076870067985174806694) (lf 105563585773596)) (node (lf 102814874558611) (lf 15436792007) (lf 1859795) (lf 126458870415456)) (node (lf 55528894308389) (lf 121510330785989) (lf 3326223) (lf 55528894308389)) (node (lf 7449485359) (lf 123709890928797) (lf 3408215) (lf 7449485359))) (node (node (lf 10134659219) (lf 1564735) (lf 1049465172316979368) (lf 138549740404776)) (node (lf 2214846487) (lf 181426532859980) (lf 1007723) (lf 2214846487)) (node (lf 125906229436549) (lf 8191327264458147414166) (lf 3457321) (lf 125906229436549)) (node (lf 35737416572945) (lf 123160269373598) (lf 3506533) (lf 35737416572945)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 15504023779) (lf 3449251)) (node (lf 86321931657349) (lf 17248559295) (lf 130307497500845) (lf 1474612)) (node (lf 53328528744465) (lf 53331750395921) (lf 210014909087806) (lf 53328528744465)) (node (lf 10920940892388331929636) (lf 14564384921) (lf 3350935) (lf 10920940892388331929636))) (node (node (lf 9740205152083120300036) (lf 1384601) (lf 1044961022799544484) (lf 92369177608216)) (node (lf 1253401) (lf 125907840311429) (lf 1007667) (lf 126457259802696)) (node (lf 11208532131) (lf 14698569875) (lf 3482023) (lf 11208532131)) (node (lf 130303739125925) (lf 1810525) (lf 3293515) (lf 130303739125925))) (node (node (lf 1187857) (lf 3959857181) (lf 57731273269289) (lf 123155772080156)) (node (lf 1286173) (lf 44535120453641) (lf 2023655) (lf 1867876)) (node (lf 99517145063587) (lf 990910679573217428) (lf 3424537) (lf 99517145063587)) (node (lf 7449600047) (lf 139103053717709) (lf 3539287) (lf 7449600047))) (node (node (lf 7748434236364146507923) (lf 4362592303) (lf 7449960491) (lf 109962706092076)) (node (lf 6375596055) (lf 5436448837) (lf 16980599003) (lf 6375596055)) (node (lf 3154452519) (lf 9076798001593970114710) (lf 3375413) (lf 3154452519)) (node (lf 97318390276241) (lf 53332690051105) (lf 3457383) (lf 97318390276241)))) (node (node (node (lf 11074084997) (lf 99517749035156) (lf 15504007331) (lf 3391869)) (node (lf 117110136348821) (lf 55531042054213) (lf 1067481769849749676) (lf 1523770)) (node (lf 106113677910173) (lf 123159329734856) (lf 17249050817) (lf 106113677910173)) (node (lf 11879653543) (lf 119311307448473) (lf 3506497) (lf 11879653543))) (node (node (lf 756688309946753156) (lf 105015911211163) (lf 13208364209916567371814) (lf 117657945423896)) (node (lf 10330573011789929414664) (lf 1026937276964839556) (lf 1666398938913718322) (lf 123159530176596)) (node (lf 12013854883) (lf 46734814781461) (lf 3178761) (lf 12013854883)) (node (lf 1062946280693907620) (lf 53332555767837) (lf 3342673) (lf 1062946280693907620))) (node (node (lf 5436219409) (lf 8389140533) (lf 128108608659657) (lf 94569274638376)) (node (lf 86322065875085) (lf 99135754527523827993837576) (lf 2023641) (lf 2064508)) (node (lf 95119098552453) (lf 1761367) (lf 3277083) (lf 95119098552453)) (node (lf 16040452267) (lf 9298167940976811344076) (lf 3440993) (lf 16040452267))) (node (node (lf 46732801122323) (lf 516155) (lf 15906726059) (lf 125355869110316)) (node (lf 14966595743) (lf 7315497029) (lf 2072701) (lf 14966595743)) (node (lf 127004935774371) (lf 53332287348809) (lf 3522869) (lf 127004935774371)) (node (lf 434227) (lf 12986944728738332016672) (lf 3195245) (lf 434227)))) (node (node (node (lf 13221666949) (lf 170428463464470) (lf 13134568226422340206660) (lf 3539325)) (node (lf 1677910035) (lf 55531042021381) (lf 7449960551) (lf 123158187999296)) (node (lf 123708011454621) (lf 6107603027) (lf 3187075) (lf 123708011454621)) (node (lf 102816082665643) (lf 14967087323) (lf 3227975) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 1126004372998078618) (lf 9076870068535266394278) (lf 92369446043676)) (node (lf 10268876937) (lf 179227241136199) (lf 2023603) (lf 123159664394326)) (node (lf 55528088969251) (lf 12544200349672429731860) (lf 3211535) (lf 55528088969251)) (node (lf 1062946280693858444) (lf 139103053766869) (lf 3473749) (lf 1062946280693858444))) (node (node (lf 11879587985) (lf 3557138461) (lf 15638241481) (lf 117659019165736)) (node (lf 990879889489084564) (lf 8560262142083443769540) (lf 1908953) (lf 990879889489084564)) (node (lf 125905424130181) (lf 12617996333166656798742) (lf 3309863) (lf 125905424130181)) (node (lf 8781505959783715651750) (lf 6510338135) (lf 3375461) (lf 8781505959783715651750))) (node (node (lf 46730922074117) (lf 106115691405487) (lf 68726792429645) (lf 102266661453876)) (node (lf 12819095703) (lf 14832738501) (lf 1153060609606910172) (lf 12819095703)) (node (lf 126455515512999) (lf 53332287332377) (lf 3473719) (lf 126455515512999)) (node (lf 417827) (lf 8302034753247350751392) (lf 3309935) (lf 417827))))) (node (node (node (node (lf 1335443) (lf 12148170899) (lf 7181475939) (lf 3424627)) (node (lf 99516339626131) (lf 1441187619047604256) (lf 139104127639725) (lf 123157382692916)) (node (lf 35736342732825) (lf 15906480269) (lf 8255299679) (lf 35736342732825)) (node (lf 57727649128487) (lf 14564384981) (lf 3440955) (lf 57727649128487))) (node (node (lf 40134926016521) (lf 1482905) (lf 130307766132901) (lf 3506559)) (node (lf 86871620378770) (lf 125907571875973) (lf 16040935598) (lf 117661166649416)) (node (lf 2617548835) (lf 14295916691) (lf 3326211) (lf 2617548835)) (node (lf 97318390292621) (lf 16846151899) (lf 3162443) (lf 97318390292621))) (node (node (lf 1302673) (lf 4362559517) (lf 1908841) (lf 109961632350236)) (node (lf 120409073885339) (lf 1646665) (lf 1859763) (lf 1835104)) (node (lf 55528088969221) (lf 117112149942421) (lf 3277079) (lf 55528088969221)) (node (lf 7449468971) (lf 139103322218701) (lf 3424599) (lf 7449468971))) (node (node (lf 10403094675) (lf 4362592315) (lf 1925227) (lf 98967589650476)) (node (lf 4228128799) (lf 1925325) (lf 1007707) (lf 4228128799)) (node (lf 8412490009117514285188) (lf 9076798002144061571222) (lf 3522857) (lf 8412490009117514285188)) (node (lf 11215841098488869093392) (lf 122610177982622) (lf 3539301) (lf 11215841098488869093392)))) (node (node (node (lf 4630814725) (lf 3557187621) (lf 15772459235) (lf 3187075)) (node (lf 117108525703317) (lf 141300197744801) (lf 139104127393965) (lf 138550545711156)) (node (lf 53330676293657) (lf 53331750363153) (lf 210014908956734) (lf 53330676293657)) (node (lf 10920940888539839889416) (lf 123709622493385) (lf 3375425) (lf 10920940888539839889416))) (node (node (lf 110511187370117) (lf 105565197238424) (lf 1062975421309026468) (lf 94568200896536)) (node (lf 18143619768341) (lf 125908377182341) (lf 811091) (lf 1638472)) (node (lf 11476967587) (lf 1744981) (lf 3514795) (lf 11476967587)) (node (lf 130303739125901) (lf 53332555817045) (lf 3342667) (lf 130303739125901))) (node (node (lf 2214731785) (lf 8389091381) (lf 57731139051561) (lf 125354795368476)) (node (lf 88521223397525) (lf 44535120437257) (lf 2023639) (lf 138553766936676)) (node (lf 99517413499043) (lf 972894631594852500) (lf 3473689) (lf 99517413499043)) (node (lf 11879702695) (lf 121510330736797) (lf 3318163) (lf 11879702695))) (node (node (lf 1220629) (lf 4362592287) (lf 16040960235) (lf 116559775957036)) (node (lf 10805829787) (lf 6241787981) (lf 16980598971) (lf 10805829787)) (node (lf 6912548903) (lf 1777753) (lf 3391797) (lf 6912548903)) (node (lf 106114751766673) (lf 53332689952801) (lf 3506535) (lf 106114751766673)))) (node (node (node (lf 10000375941) (lf 3422871575) (lf 15772442787) (lf 3416479)) (node (lf 117110136283269) (lf 46734143692805) (lf 1135037413930401964) (lf 109964048269376)) (node (lf 106113677893785) (lf 123159329734800) (lf 141304224555201) (lf 106113677893785)) (node (lf 8560081976655523119240) (lf 14564368537) (lf 3522881) (lf 8560081976655523119240))) (node (node (lf 900803498022609028) (lf 138001528610971) (lf 13208337187768711561254) (lf 123155503644696)) (node (lf 10330573015638421454856) (lf 1630279) (lf 2056439) (lf 126458065109076)) (node (lf 8338730055520019054755) (lf 48933972254741) (lf 3211529) (lf 8338730055520019054755)) (node (lf 8707655931444491223180) (lf 123709890978005) (lf 3375445) (lf 8707655931444491223180))) (node (node (lf 10805715085) (lf 4362444829) (lf 128108608659625) (lf 98967321215016)) (node (lf 121506572230805) (lf 99135754527527676485877768) (lf 17248887001) (lf 121506572230805)) (node (lf 125905692598437) (lf 12617996333166656897094) (lf 3326235) (lf 125905692598437)) (node (lf 12819226791) (lf 9298167940976811278492) (lf 3490145) (lf 12819226791))) (node (node (lf 29139004497941) (lf 4228341791) (lf 9224444023324234498218) (lf 126455380754476)) (node (lf 10671579287) (lf 14027432133) (lf 8389615725) (lf 10671579287)) (node (lf 127005338427555) (lf 53332287348761) (lf 3359031) (lf 127005338427555)) (node (lf 3959857203) (lf 12986944727638820388896) (lf 3309933) (lf 3959857203)))) (node (node (node (lf 13221798021) (lf 170427658059798) (lf 13134568226422340206628) (lf 3359103)) (node (lf 2080579607) (lf 117111747322053) (lf 7449960495) (lf 125357211287616)) (node (lf 8265006124671624773784) (lf 5704933395) (lf 3195139) (lf 8265006124671624773784)) (node (lf 102815948431523) (lf 14832853203) (lf 3342663) (lf 102815948431523))) (node (node (lf 95118293049477) (lf 1126004372998013082) (lf 8781695141208057757862) (lf 94568469331996)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 2056419) (lf 126458199326806)) (node (lf 55528894275619) (lf 12544182333624451366932) (lf 3244303) (lf 55528894275619)) (node (lf 1433647) (lf 121510733455517) (lf 3490133) (lf 1433647))) (node (node (lf 14027202705) (lf 8389042221) (lf 15638241449) (lf 123156577386536)) (node (lf 990879889489084556) (lf 7969930299079227113608) (lf 140753999036632) (lf 990879889489084556)) (node (lf 99517413499013) (lf 122610110881943) (lf 3375401) (lf 99517413499013)) (node (lf 1450033) (lf 6510338079) (lf 3391845) (lf 1450033))) (node (node (lf 46732801155093) (lf 106115691405471) (lf 13429720636300764741676) (lf 105565196386356)) (node (lf 14966579351) (lf 15906480325) (lf 140754468946156) (lf 14966579351)) (node (lf 1384489) (lf 48933972287513) (lf 3506487) (lf 1384489)) (node (lf 417811) (lf 9445746397716005191840) (lf 3342703) (lf 417811))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18c119846d0336049400480870656037437e836680c70304031809d0165048e13381fb0e9e1dcc28984e90e8a086c04d809f02d205b435c86bf0d8e043c1be828703ca061c0c282bd0d821b44138812300fa1abc05c82970a9e150c16a46bf8d7e163c2c9861f0b461434287849b07b21f043d1850309820d9c36047a386fa122c36086d10d9a048c1b286af056e00a422787a28f831afc28986bd0d8a0d9c26284d908791efe266876e8f7b1a5412286788f6b09d40fd87b50e891eee3db86948f730afc16f47b7848e194a3dac27104351ece280850509d613b424782ea84e305b43d940f784e203da3d9c16b0ee91ec628a86a28ef715343bd45458d46088c34642bd8a8a0af23d5c7ab0c7e091432146bf899a133c35f47af88a610343d6c42d08560bfc15847ab848e095c33440f783f605b410d40ab81ee01ac05547a5807a06ca3cec4c106991d060cf85f905d51c5e105879d05d5185e10583a1079e031417584f10479184618980608c1f1b7c2bc460d89e60eaa305c36506ce1344161460984160824004460783de0c140dc830106a107be18182ff06a107ae0f581ef0c01181610587168c031c8c02580c3047117ee10482408beb13041a745ed89920d422ecc1f50439110e0fa821a887f10fc25c84428193032400445cf83420baa2c6c1db0f49149e2c685268aaf16342ab42e58b9e0b92022c5cf008900062fd80008b3b182c2ce45cb8c221d0228fc6110a3d166630885f48b1318442c445318c1e14c2008c5990021159e2cc85668a7f183429f45a38c1a168a29dc6170a75161630b85848b5b17642e545a58c0217b22a1c6010b4912d630484b48a7f181c25a453b8c0a12d2172c5ad05c901162a180448a6314ec02245258a7e0112008c5310021000629280008a4f149c00047a588de129a164c375059104261bd81088ea30dcc3d241238716048a396c4870ea10816102872c8e8b07ec3a247a9880a10d23d3c4d1057e10ea3d2c31b01420d622a3c547047f08fc022451f8a3e00023d1c29505a918860b7818e8b0718842c1472180ba1c8229ac6210a691e860cf823a8bf313c411d45a985ca128c2d486110bf11e7e11a81b2860b0c0c18281b88f3b13c40d0823a8dc305143664135826a132a2acc79906750b261f882c906ad044e02281130a76183c2ac436b8c421b821b2c36509760daa2a0c4d1057e0daa11fc5fb0a8108e611f84c304711e6e0fa874e87430e841d1823c8acb08442b2818c8f3312bc19a84208f2f0c6c19e439f873e0e741b1479585fa0be416e479386360d6a3c8c09b06cd1e3e04d83d906cd1e360a5819f03651e2e0cf81368f13186427c478789c6143a2e3c1c1043514e630585388a570fcc29585c68f0b0e1c1b345af8b5e0b92378c203042915be1be807f076602e4378856e8f0711e4281478187a20d323bfc30f05ad1df626482148ef717541fb477987660cf23bbc4ab06791dd604f809d0a4516e60a287328adf15bc2dc871f842212cc19e45658e3e15923b9c0a104391dc615c84368aa707bc0f5804a8a9b18342a645338a66154a29ec53d00891dbe22c84de8a5b14b42b245638c1a158a3b6c1610429042603c81088b5716ac172476b8bbe15823b4c3ed01651d9e1be810f01651d9621084af067d1d6e1bd829506810426084875a8ec712dc3b0c3990ebf117426f475d86fe1d6e01480b88eb31454282475788ae10aa3aac07f067d1d4e02081bc8aa317642a84751834206ea091c4cd08b2048a3a7c16f04351d36225816f0319170e0b7844d031d169e31085c282bb0574157842c8a3b14742d382e483ab11bc25381db03aa08ea091c2bf0e4a1314220411f823e011c091474b80a2013c14340fb81f60ea41f2474986360d623a3c4ad0a1d16ee30685ba8e8b09d410e4743854610a21b6c2bf06d91d062d482e48ce71b2412c86728e7f067c120473d87a20c8c1a6472384fa1c8a39dc3dd0a1d1cc611e824101e61cc20f4c1e900950e561ca808f017d1ce612882430cd11cde301833e8e6b095431d473383ea084233dc25104aa19ea398c1d300951cbe20684288e5b053c10a472b82c21ca6245842a8e4f0bfc17e84fc8e4b0afc2688368832f133426782c482e7052c0f48173032d1c8e13f804a8e430744079804a8e3f14b42b845df8c2e177a295c52b0ba91c7618d833e8e3713bc38cc48b09fd1c5e193806c8bc318342f04715899a114c26f47138c3e1742388c6e90abd1c3e05985778aee18842a4470d808a0b9429e86110b510f5e17483d6868713141a1842c8e170f141a6470985fe1412383c4ef07a21402382c3c30699175e2ec85d68e070c8c1b445eb8c1a17aa380c2af06a1160629985808c3f188430f46ff89de132a37ec0f700d6029a37dc6250af718342bd46f98c4a18342e346f7864a132a37ac10f050d15d629985748de70c8c1b146f18c2e152a301c52f0ae514d630184b4805b0114016853b0c1e14d2377c095042915162cf8529808a14a42a245bf807a012a297c52f0b7d185630b86148ddb0cb426545e98c4217a2375c58f0dd318842bb45238002011428f86110a79148600085230a41178e30085e28b2f14cc2cb46e78c2e16e2372c00105ca148430585aa8dc7031c12046e18aee087236fc6170add1b7611a81b88db7047414846d9844a1a3236bc2a30695) (q (ReplayFast.packedGroup 6 0x14b42d2883708411836225860c8fa716042f3460d880a05bc2dc87d3086d12be06380e08933031c306438386460e0a249c49305ce126218fc4af063d20de22688368ff705fc031474184121d02103c2070ff5179620685e490eb1fb433c448b891619e23d8c4cf0f61184601e86108f4707d403f87a3043d21ce2c084b490e31774210486f83420902436c2a3069d111e24384fe82cf059c10a435b82de11341ad44038b260a1a1d2c423084a100c223843c86c3121c282435f86c20d7c16f410182020e941f2480b87ba0f6c405486b89d6120c27f4869852611e435f48678e761a12432c30f02220fda431c0c501c11dc622484050ee121861e7885f877e0baa42ec34f069a0bf4159426d84da1284286433d85f60c5a085c10b076a0cf2429c4ef10a50ad617f82b490b7126c21f48598d46145436a48578a321a8a42ac34d0116002231bc7e90a7a18d61ef850e867b0cf41f946338c6618d435a83770d6518d61be83730d7918ce319863706e218d2382c10f109d0e0e1c187048a5f0dfc227852e90a7080c11e485186460e0c1e18806909f00a41c080b883af13cc17541d383a6075c09b48439086087a0fcc77709f101c60a281f900e2084219fc33f095e107223fc40708fd21360e281c10869212e08d8115009521262568772908f0c8c1c3834c908b0894408452382da05ac2914843830602d2404c0ff014d12ce149802105c112c637485e9043e10dc04d82b706d10d6e0508379057212c41ad84b3095e087c4048436896317342e485810b4a087c25884369083043c39d80b70a6618a2389c50f0e260fca381c323070e133c2cd8703106603fc1a6883f873a0f9241ec0950e1520ee039807d0a3d1df604a877d0e1520e6402821e906f05bc2e182cb086d1dee3bd80b88a5f0a54297433d867a174a164c5d705920cea41ac7870df20d72387c70f0bb120ce1b4836301fe20c603280a6904b15fc2bd85ad0c4a2092417c40d05ce120c3e28823904610a2415c4e510550d5e18d8356905b0c8c1a5482b89ce1c322c4c53d0b12098a414c0a106ee1dcc2598358904f12bc21147d1828a1f42412c35909561cea372c3af07621b92411c01f05611ece27683bd0a011dbe26683930edd19a63d98668867b1b9c19e48198a0a13fc1e083d31031208610f85770169207e1da831b067a0d5c37385c48ed301fc3b485b8903b0f0417545738b5a15ca297c07f0a5d206e22e8428903313ac17541c78a26071a2f7c2b90bdd1bae3758286902f0f0c2898500902b05440b180089027026c1ec860a90230954124867c8b37133c1c386f2863f0c6c18f84370a3e166c15d480f829208423d0c2090f41203610580c504791cde0fa826b043914be0a2852f096212bc39b821090170aec2ce85aa8a5f051429748098b4a15f2403c34b069a007415945f58bea0bf43ce480583fa07fc28f45ef889a17bc25884af0e9e1ff41ab45ef82de10dc2f885ef0b0216b43a784b306ad200e151842d098a0d3a295c37d0a561d42400c54d0ba91ffe1ee850a83b31334220843b02f307640bc41c7899e071a3aec079020e1d723fec5ad0afd02be1b983b309f2184c30c861b0b4e16ec2eb80ae81db194404880ec8e3b0dcc38e47fb810e085235fc37d07661afc27c477986e61e5a235c46b0a6902be1d9831b07ba1de41ac80af07e51fe613a81fb0f8e1bec3b947f786fa1de235fc6190b760d02076c6bf0ca1039607280ed07e51afe04380088bef11b435f427383f6027c139447f8b56102429042e588fe0b942fb47f5893e1432095c535025608ca3f3c4090fcd1fce206845508550db6268836c84e3086c138821c8fe31044004427384e608723f7c5690d991fb624787eb890e0baa3f4c27b04f214f23f3c13d083d1f9627582668ea7053c3a982ea8fc7021c3f0c09100111f7e1d783f28fbb0bbc17683408917122c36645178a2e1b1a3edc74f02451f66245850281d3039c074850e84ef13a41ef827680c7018c33147d7850608ba3eac7450aee1d9a29fc53f0c491f2e05083dd0f951d560338098863b0c741d7833c84ef09dc28745e58542115421440498092011c0f8452f8842179c2f285750a5e084425987548fa716942b8426f84da09bc29247d1880a112c20f451d862214742d8410980f20ed4084854b0dce1d6a3e7c48909060baa3e6c10f020e1932092c4cf02491f2e18d837d0ece0d642d385488f931b9c1a047c789d21cea3e2c40d08a610aa3e1c43b0882129e0ec84a68f830a4c21046e580ea020c37245af875e0ec42d7406380c61b523ddc16f08961eea3b4c0a106360df42b685730b4e154429787688f7b05bc3ddc405086d1da63a8876906791ec61c5875e8ecb113c14a876480c7018c34a47a38c1e084235fc0c104650a5e1ed83df0e19061e012810d0171018e03185450f62061c14b824b0cf117f627584ed0ad3122417542978eb2121c247850104cf13b4175419b8df61432031c19b00c5071e1c484de83370a0c0c3c20d045d018e03186d4824b11641c584de824713a42868233038e11b402285fd0945018e3de87bb0d2a18e43d98063007e038c048868c80c7136c28981a3024615e42bf86e90af616142a8858f0c4a1ae413381fb019a13a4286850f07b21b1c087837d07ba0f7c1ed828703ca078434686c1099e011411f85690aaa) (ReplayFast.packedGroup 6 0x11e41048005000e133411580990c72036c1388237053a07541d241ed833e035401b81eb0366053c35c868d00fe074e1158638822f02bc01b8005033e03540f581b3029e1cfc0b984f503a60c141ea40af800a1cfc0cf81eb01a603540d9814f0c0e00dc0dc82b508f205cc08e81171096046c19e803504fa1e8427080ae83d301fc1d9837d09f2187430c85750b761c7a057c6cd0d721a3433186c70c7202bc29786c102321aba0e9c005000e038c115809883a3067c06a81b903d6053c0ed81728363067c06a81b9000a1cfc2fa874082e7001439f81730fda1b520cac30301bd05ce0b986d482eb07440f880470be905ce0cf80d5037207ac277820904760744449824082330e2c3dc40d5800a1cfc02081b10e81034e0ba878a81571e340f681e880bf198c370868c806f08242df819f000a1cfc25d88670e6a00dc1c980d5098a130411d824104ca06c407c8607032a02ac09c812d00be06e423c81d302e6034c06783530526046426f828b05b60f9c1fd889e823312ec01b82090b7e219c0cf839301aa130411d84c503620654055812d0e6a090407c805f0372074c0b9828f0a36046411741d388b2163421e4173806e0e4c002873f041216fc433873501aa13040cf823b048203e40d8860700be06e40e9817307ce0b6413283190d821b5427186c70d1a1b343688835080a07d429f42d9878a0ff20b9c05b02e5076e34682550d45074e01b839301aa08240cf84c1047606c40ed8735048203e402f81b908f202ac09684bb098a0654002873f0c0e16fc43381d305f60bac23782d9088a05cc30882650cc61b5436086c709c61cec31486230aea177c30a84f9075a038c03783450d1a1f4436643458d9616e4345417387260cf41f383c502e60ffa16fc2550da90b6616c843d0589017e1c9872103a2012c02c805f03b6074e17182df08b20b12055c037072603542628209033e130411d81b1032a090407c87350b7e06cc0e9872103d6012c02c80aa83b70d1c1a280e2815702ac1ca822e832b067c104814b0f1a065409b4037833e082401b839108221314260823b048206c407c81db02961e340f681d30095076e002873f033e082401b83910822130411d81b10c0e16fc26283c50e6a219c25d81db08c9181e0a880d90375076e104819f0476090407c83e703b61c840e883fd00be012a0edc19f041206e40d9812d03b511961c8846509be05ce4478856806f1cd443384bb0412067c002873f006e023c1cb8411098a130411d8241036203e40b980bf037206cc06c812d072e076c23284df0456146a05fc0f90e4207440258059015602fa0b9c1b1033e17d43c64037841216fc43380370f42067c11c84c101aa001439f8741018622442a98607019e136c1484037833e00dc0f586a3006e077c39a8867041216fc13286c702e6163c30f86c1106b1b543d2c4e30e751cd6191838701a905ce0b9828681b3121406c463183ea1dca0b9c10f0e6a18c201bc1b1097608240cf803702e606e40d98427025a04c423281db0982137406a41db899607542228323058106c60cf80050e7e0824020803d05d61c8c20b85fb09e203e414081d303b606c423b4173833e001439f820902961e343d2804105d6105c2fd81d3112d00de0cf80050e7e20d40a5878d0f4a010401b82eb02e617ec44bc0f9009520d60028039041216fc0cf822f05161c8c01e81b9106a0182433c0050e7e13bc1e887ed0a0520d617d8314897712ec26a80d48c5b197c32d865d0cca198431683dd0572028441a45bf829e1bba06cc48d05d503560cf80050e7e0824208817705d61d0420b85fb09e2099407c84cb099e0f9c2df85f501aa22540dc8139029e121c3c680d5037211e406b8293099e133444e8867078a1c2c03780cf07fe146406c86570cb2095433240d9912e036421285e70aea16e43464867913a06e423c8899075a0d340378663112e138c36684250bba179c30f85750b72219c343489f913a1b1c331889709c6036421285dd0c3e1cec34282550d35036634482550d3d035606c80d5069917d60e885f4913306e423c8899113b198c366889b88961b4244cc663112e138c27c86130c321ba42f084250d121e6c36548978d1e1b3c36984250fa707d43e9874e912b067c10481d3036617d60f5828081af0d2c06b834e8b7f0a8c44b4411833e001439f82090bea22540a8841103a6225c15482eb090a17ec0dd80f90b7d225e2088151069610bc1e7848505d522562fa819f000a1cfc42e889506960f3c06b85fb05d522560cf800505660bfc17e830103721c840e881eb01be224e07c82808beb067c002873f0f421d0411c84ef0bea0f3c02080c3012a0d2c17f81b90aa62246351888f91161b52446c6cd089e1aba445c2550d1905de14f83cf069504ce096813302ee1e9430042a5854a024c1a74889871a0e6c160488789fe0c0c280477f804e1dfa13ac27504350f5e17383d68e7f031c27986090e7d142e13e8238839b143c0e6850a910b043401280b69107131c23b41f98dce18540fc48818dce1c7a2fdc4f10bf521fe27980c7047917e623a85f890fb046c01d80e290f70f0428045eb880a05bc22584370be217ac2c0862510f31d1c3a7478b841210540a5878a90ef02dc2bb82208de70c8c379883301fe217400180a6906f051420281f502de087c2bc857d0bbe))) (q (ReplayFast.packedGroup 6 0x42e02983f6814b021405241058a1e144425584e509ce12840ea8105026d02061cb8080819b05bc3b84081819a020434e864d04a6089c3434081819a0dbc0858645071a0e6c444869b07ba0204113867e81031a5c34c86590932020429c85c1057215d435085b902f21a7a085c0cd02160af61298219844e1a32085c39b071a1474113864b02161902066c3970199063600c82b282f31334229818c814b082c052841c81cb219407282bd05aa0b440c2830b050e20ac1f7850e81e703cc1404137822214a441585af07e20bb419d40cd819a1b1a096c441087604b40bc411384061bfa066c0cd06de02b41c6839b1112089c26a84db09ba04dc32c867f0d321a6c34b83dd05ce09ec13c83150d42063434f8145089e10242e285610ba61d241ab8219031e009c166811307e90c5613c827b07ba05bc15c844d06ae17242d385430b4a17443bf843902261fa424e846485cf1a641ee86970cb20a14350818d02d21a7a142c2b90f361ff41ab41378cc604dc34182510cde0e941d5843d09de123c1a24137826e09ac0c686c1050a1a0412a82430d621a542778501110e13fc1e0825105931fac336428585920f740668285089e0b9c0b4868e85930f741d982c90f4905a622784090af2188c22181690a210b9e14784bf09d61f0a147c29506360f7428084ff075a11e4164833b0e7616f4254828e850b1a241ba82430d2a13bc280888709fe09441fd418d881a07642208005025a1eba09bc26b0d820f74173843f0d021ab4355879b0c0205bc18a81450af6157c2b685d10bba06343128137050a0fca21fc3dd0bde1b42173c3dd05ce17bc340825504a2090c358866d0e361a52173c68b05ce090c34a84ef0e3216320b4c49b02d210fa14ec29d08411806374861f10f11076195841c8bf7217400f834e8b7f023c3c0458d88b613bc28084ff07821f3a2acc08f0ab10dd612a86ce82170f741ba831b0216194a080c101047915661e8879d0a0514fe1ed87de8a73020440f426d8a1a09b424e82968a0f12a428384348a4b090c34a451d872e19220eac28703aa0fd40f2851c84af095c32044e18d86002412c815f0ce112ee1ee86c289330ed4040879688cb0fcc0ea83af0b950d5e1ee835684df149413781e1050d102614a85df0dce051420444638cf61a3c12c866688b71ce433e82450ccd102621084490eca101c20486e488930a542ef86e70ab21d6a222c10507e510f627784fe85930c6c31186270dce16b4164441f812a1cf204bc08b012e002220ec0c500d9042e040810a85af0af416b441182c610ba1fec1570e510cfe31e833f0ca90fee327833f0ce90dd61ba837106f61a9a1bac6b306ea1a921f3c45b08c60b0a1dec169056e216a177c32305dd03c607882530486190a1d5c69904aa1aea1d2c69904861a4a078c691049a191202bc0dd01c203c402b812082ef0c8c1c28176872b0ca41d5435386220fc2154c2a905d50aae1e782aa868b140419fc3c10fd50cf61d68352862b0c5432d84490cc10c56227844b0d590c1619186f306d10bee404836285df0f4428182b50696123c159427d864609f2173c6d304aa1a82156c48d05590aae04982ab06a50ab60b182ad08610b6e280888709fe02bc1dc82eb090e18fa16cc24d0d290ad61a5801d06990a3e2f1841c84fb0e1436b42758652126211bc6030421076e36681db0d5d07c63b5842083db116435741db8a5e1ae20eac3f305de0fd20e8c4ef0a0506c61de83cd05d506ae1ee8824832b145427f417d807e03820bac3ad0f05052e37a858f0dd2169c414413787ba1cec3a384a904220ce42104133805614e4292411982c21bc208bc1ab01b503560b7822081a707ec13a40bd828a063a057c51307961402030c31500c1016601880d30cc600c4099868d006202bc351814f0de201bc1048227033e03540d98031082a034c05781b103aa07440f88059026e05a40ef82fb000a1cfc3038037056a11e40b986b90c7202f444681ed0d5d02f631c86b90232045c36086330d8e02841d9876703f2152a055c0eb016500c60d882e7006e001439f819f01aa181c00380ab03d61e340dc81b3060a11e417d8139029e129405e82650e46046c03080e300de02640188663113a1b3434685b90ada15c437485e30f36109435b82950d5902f60cf80d503d606cc0a7812d036206e417d8305006e001400381dd0c02212c03080e3017a0262055c1b1033e03540ba817d03b61c8411b814b015606ec0618194846f05d433141db8f1a198a0bec175033e035411c80c30156198a0bac173033e08240bf823702fa05d43d084bf03b604da11bc173033e03540d981db829e076a0bac19f02fe05d20e7c35b0d5d05f60e7817c836308dc0cf80050e7e0bac2fd80c3036108de11b80050e7e0bac23c80d5033e17ec06180ab0e82099430386cd0d46198c0f580af036622743688139029e101434687d3083d08de0b9888b01aa067c002873f05d617ec0618741082e053c44a41f1836604dc0e781f083db00a41bf82950322158437385df067d0756002873f033e035430386cc826705cc12a813283a303540cf81d1037504ce05786a2822f0e6422c82e2815f07b408b80af000a1cfc0cf81eb01a603540d9814f006e181c09c813303721b3434686630b7215b42b886e90bc6146436d8723009a099434681f50d72) (q (ReplayFast.packedGroup 6 0x8c4331807909ea07842c44053821e0df4143858f0b22164c2ca85970dd2187c37385df0a9a158c2eb853f011e0fdc0798865061a014c05c80b7044a198c097c07300fa064c0c5816f02d6085c41d85210be616ac22884e5080e143425a8469066a108a079c37d07e60f741fb853f040613bc0b6806f00f201f4079821510a608ec11286fd025e06fc140c2f1016214f20dfc2030caa197431e815f083a00220b6c37d01720d043ee82aa81e7080c037807900fa085411280f3022f14f407cc2f10cc503ce03784ef037e0a0407980f9048202c432a81170c7902c60b6818b01620882178c80504e10b7e28084ef0cd10b3e29485b503ce00a418842ab859e0aaa15ec3f50a1e0c4427284650b65040617682f102010aae18885b30b62172c29884e50fe90a5e021868c84eb13bc34a420f80fe0df41d982d10ba60434085856e83a314a414b85b506a5004601180108087010c351417189de14020a4c0650131010e02182de827f127c2d54137804602e2021c0430d71049e050810480871b1c135804281030ed4329404384a6194c1288337021e090c34a837d00fe0d1409b86cd008618a42cb85750a661604143876701721d2c0fa821b01021cca021c10f06fa01fc09380430b22152c15e4043824e010c08782430d2a09441a281370d9a0df403f86e703a20c741078145027e0524387809d0a42149c28f855b0556163c0b882748557010c087837d0e9602e42a4854d02e217542d7808c824f043c128837d00fe0aac2c885790a960a1c3b380b903ea027c10d81c1024d0aae08782430d2a09441a281370d9a0df403f86e703a20c74107813f02921c3c04e87750a42149c15582758b5616bc14d8340826f13bc184838d026e1f620e8c6df05a208441d684ad0e8e074439d83d90fda09d4360433d87a6207219dc40f08550cde017863886130f4c247850285a31b7c44042bd8e9602e20b8c4e50dd2187c10d850d093a05c2155c4e504d6127c28686290b2e16042e38286824f06140f340818102049c0e08774845b1174218842b054e1fc2017c22d005d044607a83e482071864080c5e10b76209c19d40bf89de0da40808364814b049c0b8408f87be1112046c111050e01541fb40818106203a017c02f0d8d00de2678847069e0a8c161859b06d203fc41f402f8d460af4168802f011a096c081402f81020af4168802f04d602940468259053a138c11386850cce1e943118615006e023c05f834d069e0eb41e783bf10c213e427881a108f202ec004803f003e06ea05fc037011e13242608325064e0b5c00482ab007e0bac0d08241017e1b740d98479003e0cf427c40a5810200bc15e82d1044e1a3c0478847077e0f3c17583ad099e096433384e3011e0c8c1a7826b1022029401b84f103420024152803f003e06ec23c847109f2132c30981f302d10b5e01b84c909820c94193800904760aac2e742d185be0af610c802f01020af40f640cb8476032c12042bd857a0d12166c2ff09290af62df8559064a1fb2147c6e90c021e3c06a4285882a07520f6c2530ca5075610486fe82eb128c2d485ff061a14a20b4c6e90c3e08744098786805f00bc351410583561762017c663057a00ba065c0f9019500be01786528207089c320402f805e0b7c10c40e589d2034c37d850e811b089c347408584161bb2017c6b9043200bc29283dd01021b04277826b04a20f6426780a5071a1b3404282c7011a1b440f682bf0cf20d8c02c84c503b102360a281f502de1e6c22584050af215f436f85df0b4a16e428387990a750216357814506f60a5422780850af2177c224817508490216227829506f609ac267808507ba0f7c39b844302da10242c885a10ba6188c16880e4810b07d41ec843302de1e6c16185790afa0d8c2d2831908961014283853a805f00bc34a8243043100be10c8081011a040c01783710d8100be10684ef04d60d1402c808500be1b34360800902d20b1c01781050ba21b4437485a70c3e07b42218357077a14420b4c6c10d9a09ac160888d0d5e0a14368828f09b205a2042c4ef010a082c062880d048206840ce80f301b60374020881c826f0f0405d410389de0d1402c87d906ea0f4c1e080090177082c062886f05d502361358251041a13bc26780a5073602ec1bd867900b21abc02f80090d9a075404640bb814a0e6c2678355041a13bc135834500b20b34357805f00121b34082808d811a02ec36840fb82da110a017c4ef005e0eb42818137091e121c06382ea805f00bc01f808d07e60fc4081830901c60f4c1e0833705d502ee0be80bb007e13bc07180db07a60f0407d80c305d6121c0d08413037211dc2fa849b0476144437d82d6859b09ac163888d0d9a0a5420485910af216842e986230f361cdc221850f0a2205b427284e7059a03921c6c38d0cf10e6e1a2838d80b200241bac4ef0fb20f041e9803f02c61cb4175434584a219e219bc4870e5a10f400f84d905c50c560b787a885cf05bc06941e7808a15ac0f3429d84921a520a3c14705390b5e0f984c90f220872168c3ed07d60a1c0f2818505ad0b361d885a883ab112c3cd84050af21b7c2ef85b9066e1082082c26b02de112c3cd84050af215f42bf86e90af61b9c2ef85a50bae163c31287d1084210dc21a810508d20a6c405417d8a821c94080c0fb0992040209bc08d02f9) (ReplayFast.packedGroup 6 0x34141802f065e01bc00783ad0ff6047c0678087012201542c785930dd2153406981830171015614182450331008e02480f506fa09ac029800d0272080c10a806f00d6003c0408073004605cc33c404d8f92152a024c0530da90046087837d016214fc035800f0762015437a8189030202e42bb80d2801f0df4035810f0022013405c86f50a92152c374861f0dce0124007834081eb0a0c19b405380a603be141832f052d030600c82b080a70034029837d021e0ecc2718139044a09ac12d82590e2609241ed8695040608540378109002202e42a4854b0a9a187c37381f90baa14341a083f708d2106c17682e480a7003409c8283005e096c31582590c5e092434a80590fc61bc2008c37d00d6062402686f4801b0a0c197800d04d60a0c19b8283065e010c34682250cc602c4141832f00861a341be83b3021e138c12486950e260f7c12c825b00a6080c0f281e10022194c33c86cd00b20584085876c801b003436a40bf8df21d1a058c10f06fa17442ed86e90c3e165c29986f500c60122047c2730df609da02ac37d0b1e164c02a854d00c501260f281e10091018e03e813680ab187c3748271009212b40ff81fd0a1a148409f405386fa062c08783f70a7e0a1c2c785910b26165c374861f0bbe15342b1805500fa02c4024802510ca014c44240558b2615342c886e70b1e187c087837d00d605b2008c5290b6a0ecc271853f07ee0044386831108f60a5408184f8802311f40808788801b1b1c19b8297001a09ac00882450d29008e1be810f0f9613bc0f18022809b16542eb810f06fa023c0c9401189de043c1be822500221f2c33181e300d6008e143858f0b261654374861f0a9a175c05c80b3109e008c04d809f03260eb41d8850109b61b043578271057a05f4256826d0da1004611284ef021e0df403e866303c60a1c2c785910b2616542cb86e90c3e177c2a685630b46175c29f801101620eb41d883390a02134c26d8049004a221404d80a1025e1b0418782d3056e02fa024c27105e212b431b4011821e0df40f182870b2a175c29f85930ac615342c885df0b1e187c2cb8011004a0152008c37d0316043c03e81e3050e163c2c986e90ac60a02006c26b066e0df414b8043005e00341d68049009a0044031806f00d6089433140738fc60202035c10f030e07942a6840280c708c427a822500c61fe4090806b01ea03bc08b867880bb160c1d783b1076a01f403983330b5e16ac2908557040203040954049805e010c19b8297001a0eb41be80f90022044411284e9046213d40178063023e033c04380910332163c30f87c7024601740248120833300bc08f866309d2043c14381df0ff2048c31485330b0202e40c280d28247143c1ec8679022e13b427587ed0ea6002208bc5030fda0e543604111805e0cdc14b8043001a0eb407c80110462043c27a82250cc6018c3fc81fb0faa027c04e806b0136140c23c848b0cf21b043f683290222078437580f6822313a41d783b1076a1c3411f84070aaa030408886230bbe14ec1988422822313a4286850f08da12741ec82330da20db42c386af0a9a1c12008c3ad0d2a13bc1018503010219e40088059042a042e10387e0821318f432a80590fc503e60178043066e0a5c006808d80de0894199807300fa0ebc1d883ad09ea00bc046823100c6198c3fc80f900d7047c26184c1096e13b410a811110ea141426d86790d8208140af8367001201ac02b40f983f613a4281848b0f6a11fc439408d875a1a5427782030a060854008c4ef010219e40d686e30fd90036087837d00221a54274871307b6003407c810b0e960424046410b8b2616542a685d7021602e207cc37d021e0894331802503ca0a1c2c785910b2616542cb861f0bbe15342b185d700ab02dc1fb886500a70c34097400d80221a540878055050e0df4274871307be014c07c85d10bb6174c374861f0a661b9c28680b90682071400687b503cd03e6112837d021e0fdc00880530d2a015414384e90e260f7c07c81e7038a070428686fb01a503e6087805506fa13a438983df021e0a1c0f0823f0aaa091c1ed837d03f61f5404e80c101e6008c05c85490dd2160c30f87da80a71a54087837d09d21c4c1ef807d044a03e42e886e90c3e014c28640f986fa043c1fb807300fa1a5402a84e90e2603ce331810f050e077c12383df07b60784137823f0a7a1554060859d03f60f741ef84e901f2148c29085790afa15ec2c285a50c4a048c119826d0816066418582bb086e112c366848b037e06d433c405586fa13a438983df0b1e1654374861f0bae14340c9807d044a014e06981cb022d0046087837d00a603cc047801100aa01443bd4109900202e2047c3df011e1c4c2e986e70eed004602980f304620894087837d002217442ed85d30dd2187c29986e701720d043bb83088023043c1be83f70cc6043c1be84f503c20aac11f853d0b16098c08487dd05da0bcc2db85c100221ba417841098a5216d41be82cf062202e4084854f0d9a122c29687c50b861b42184c00d0a1a071408b42ab86fa13d40f08529047e14f42da858b04c606fc366810906221f7417682f30b6e170400886e901f106fe0b0867883270df41fb853f0b1e16442c9861f0dce15340b640f386fa08940c580f303ca198a0c5c10f07be023c04f87130ba212b41b540f3844a)))) (q (q (ReplayFast.packedGroup 6 0x34c2fd4117899e0c8c10182150e06025c14282c2822302bc00783890a260404191885107861c241a540b18a26023c05840d58786205c05bc4c109d613b406a40af84d6003c01780b70d2a02bc07e410f80861a0a085c2430d0503f6121868c815f02bc36387f90d8102be08087b7072202bc260883c81f3000435a40f582161b0434681270d8d02de35784ef0202205c08586c70cc61b0401480a1016d015e37f820b0011015619184ef07a20bbc0708503105a075420b82cc8043080c377400f8daa015c01781010042015422f8283001e0e1c26780f8801f042c0078255044a138c342826b014202a61ee80a90e75003e12a800e80ab00840808057005e015414e80ad050603d419184cf0e060b0c229840d045e080c26584f109e60aa41a78213085903d614180f50a361c5207ac255021602b4135862d01ea138c08880fc8217043c354810f06ee1a9a02ac0210202015c017829d04aa0e1c160805506de02b4135810b0c5901562668453081a10ec09681d9085610b41a1820900a9042e135838709c603d4085811187ba1cec31486270b0216b4414410b870e03f6056868504b2096c00640f58d521af41ad86c480ab11bc265803189e60aa2010c25502020084422822504b6118c02a864080430a740808057005e02b4141825904b608bc1c8811101ea00c407e802081eb0e442668453081a03d431f883d0efa0c8c160812c81fb0e441ad812f0646047a07ac20302c204642168347069203d426540218042195202bc0570da90386091834c80af095402b86d4816f02ec0d5884880af1b34080802f015a0a0c124825b0d2a02dc02b83870646133c070865708c6190402a811707ce03e628d84de81c3096c12c8225021217ec031405784b602b402b86810d0a195c231864106f209ac05080550d0e0f743d280a983561be4414405580b20e441e2812b064e0b5c004809302aa00fc02a80e10e421e7a02bc25b04b20a0c112863d0212018c0088327018a17ec30283910152015c07e8616816f092434a825b04b2040401780ad050605fc098822f06460e1c1018137016e025409040b7815a045c15b83870646191c3e6864d0c7e00a42278381027a077c05b83ad108e20b415a813f0426067c07c40b78052113c1c0813d03ca078413584e303161c4c29e83d90c16026c05b85490a9e1ba42a1810b05e104fe15a8854827b09ac37a858f0b2605a42a68563016e085c0c8413786460e1c08f41318d1a096c12c84e3015a014c006813101da0f741bb826b014202ec0d5814b030a0882076c2030dde0254141867300b203b2098c6470c9a00a405d400d84060a0c338864b00b21bbc04a800d09c10446101866d0c8e01643778111107904be10186710c960164377883d064e1382095c3c50e16048e15a8089001104862fd86ee823f1a3441e8652822f0e1c267830482230c9c0af8008821f0e041bc86bc82170a6416a40bb84d6028405d410380020894341410180021ae207cc06b05660bfc0db40f7803e002207ac4c109e213cc06ac2a9069500be07a80d50c721a34141802f011e1b5207ac0d5111503ce000868281df0c8c1c184cf038e0f9c41940ed82be0024006c00d079e03961df804881ab089c31c40d38262025a026c4570099033e1b8849881770ddc42040b988960c52046c303067d021e226883680f3114c417407389de0652035c3010319013620683fc804305840314001800201ac04786d90cc6000403585130506013404680ad00421d843b1845d097208bc3958073015e1eaa010c00100d6023c03580010a2601341cc87bf113a01e434a826909d2000428983990f7e0b1c36686d1080a07ec0b7874f0af215f42ef853b0a5a16940a3831906360c7c3de86c1027a1f9c15b84cf06d210840c7847906c60a4c010850507f20d7a03cc51309de020428084ff110e0ee405c80870fd6125423a80788173068c24a84750d1a01e610182410196000c003806702cd0136000806b009a144c0398695048e194c1e580af0bfa1412039c4ef00e50136357808d0d9a00040358513052a013434a8247048a194c33c83cb015e01e41b0826680f30f1c2478504809b0dfc27780810a02194c1d68079009a1d72058c08104ae021a046c00100d60234047c24304ea144c129825105b501ce27f8501110e120c039408d843218e2043c667046213bc21e82df110e121c0394081879605c2039c3b905d501b62c0809b01a900c61018651006219da035c6d511160004029c2590492096c33c86950ca6080c02c805280c70424378405d815a1f5a02ac05901c6037401f80c50011014e3f18052806300c407680538de2057c00480c500a6218c06e8041007a1cc4279804880a70eec1e48049817613c4175402382a605940044011802205340ac8008802319540af814f0011003e1128686801b031402b886300da0104260832d0175000636380ef044a198c07a837d021e09ac006813900461a542748247001e08540f9808f0022163c2c985950dd2160c30f854d0bae1d1407b80d30e9e1434031853f013a05ac0c180b900020fdc199846b00b9000600081750aaa17da008c0f506fa043c13582250092008c34a800d065e0a0c37a8245031206040f280d301ca21dc058857f013a15440088063011a03cc1fb400f81ea008c34a804906fa043c112826b00a6) (q (ReplayFast.packedGroup 6 0xba4002887504461a3412e80810ca5006619180f909950016304802f0daa088c3468005018a018a002c47508e6182417482230d1a1b5400480cb00b2097c33c40038d46013401182e908e600141208239097a1324101827f0d1a00ec36a809704ca000c35181d3015a029c05786c707220d3c14482af003e00640d98492815f0fa41f280110f0a1b0201dc02308e60134002824104061a3417484f510ea2164383825d0ca50016351804d00460ba40028875000600ec040c5150e0d00ee17486530102080c12e868c800b1b54002868d00760abc00f8019092606cc0f58062807711e436a80050d1a025c2718467000600ec05783ad078a1b1c27c86130c36169c30f85d7025e132406b86d509c60dbc074838707260e5c36086af0c72028441a83dd01621ffc13c835907e20ae41908174825f1b5423884730bf209943d286c10646133c26540af8bda21f4057403b85d2020426485ed069e0e441eb4023809a1a8c09b8023000a1a3401d86d5012f024c031c2610ca500ee11c813d007613242f681ef07460baa01dc23b098204ba011c0050d1a1c8c0a58653012600ec43e806306060baa002c0050006080c04b82150046057c249414b84c21b52026c6a308ea013409bc1b1009d013623a86a3026e0134181885e809b024c23a813d0daa21f42f6872310fe0bac18380e31096067433c8493009a04fe12f868c827b0abc17f8490826f194c35186d5044604c6130868c825f07bc175849107421c02096c1ef05d504ae07080fd085903a61ef80e907e504a61c9834e824f0bec1b441258b860b442b0402d805a1b4202ac0550da1048e3df86d0824304b4368411f82f21b4208cc4331135045e3d386d082271cbc368407980f21b42088c76f0da1043e0ec86d0821b1794368410b8fe61b42084c7c50da1041e09286d0820b1c543684103857e1b42080c4150da103f622986d081f3134436840f5899a1b42079c4590da103be22a86d081db110436840e788661292072c4130da1038620686d081ab10cc16240d3886605ea05ac433058502ce0148620815704341fb40a58c72198c0e786c0803b131c304801d0821013e27785150a01011605580de805b10343ab400b814201fc0fa85b70b821ba42d385750a6618c410f8793042202d405980530392210c005804f005a011415c855d0149028e10f821b01d6028a052c183014903062028295089e07c42e140bf8a1214d205dc5b90ae2178c296844f028a101430685c30596108203ec067047901261d984e307ba0c6c00880a10a561d4413d8279021a17342e2853d0b021b9c3fb807d009100c6278803081630f741ae40af8e4617e2055c84b033a142a021c513008502a61c98015032e1d7a04ac3870581024603380690041023e1c3882c810313c4065406d81161bc2031c3bf095d0176242833a80b719b424782c880af1f3c36640558e4e1224397405381ce02aa024c83b100a012429d404d8122059410a40498252087a01bc3d90ea100be27880d2804313c4437400f86020302006c823085500060078001001a0e2c080803706460894346824304a21a540f680530cf100460508377009100061358001004200bc346804d0d8100060008011006d014e1e8805c8023003c00886c6809b02841bb8104806f223c010c22500190006000802f015a1acc13580a1004200dc07c863300930f740264037801a089404780f28043015c006825502050036331802f015a0a0c117800f009200bc056802102021c0c15f83930646003402987b104fa00dc10984fb011608b2029c02f004204040078393009202b438182bf056e0c8c267826b0d9a01b43684049804200bc024826b00a61b041bb83dd014202a2029c0210d8d012632f865d06ee0f7402a40158726117400a4021801a003c080801187320f0c40b84c109d613b41a5829f05d5003636a802f015a0a0c1178053001e0034141810100b6092412c825b0d2a008431e8063021219540bb801101ca211a010c00f005e02b438182bf056e0c8c1c584cf010202540bb82a50042211c1a78139077e0a4c13580b1015e012433a40b18cee012602c8049001102be2258405051e21c2040c64f0ca209ac036c5eb0f760f642f8806d06cd016e28d87b080a700bc056828300a608ba00ac2a305c20b7402d8035002a004c401405d80b20382006c02f00ba00bc0808081001a1b2433286c301420ddc1ee826b015306ac110821d016212b405d400d805e02b4271824904b2096c34a800d04d602840578377015102c60c2814a815f03b4326408180a61b5202bc0010d75015613580a1009b06ac3b980bf1051003e007802f015a02bc05880d50102133c19180ef0e060b0c1f38055081a01340ae845b050a015a02ac00f016202041c380d5099e03f4346805503d903be1c380ee81030354135802f01ea0354135800f005e020407ec0fd0d29020628980810d5e1b04346865306f2028408340b181aa02c40074107820e01dc38740b185060004058810e81ab089405740d388ea0902057c02f015a0a0c11780af01a6003c0808387005e02b420f80d502161c0c1618453081a1cac3d5410b81aa0c8c26781130e06103416140d5870e0352058c0b102161a52069c02f015e003c08880d30d2a03f40808387083e1eda069c0ad050608bc26780ad02020e1c1918113022e) (ReplayFast.packedGroup 6 0x1a8c07481a3010e013c0c040e98daa0cbc07441a38d72000435181230d1a1b3442c8199045618e43b48165023d068612f86d4833f034411c419d82820baa094c393080a0c8c25881290bba1f020cbc6650c7600140c4819683331ae400f868c82e305c41754197820e1b0a09ac1150269023627f808d0a01065627f850102e221d20c9c17b0eaa038a0c8c0670521024602d8090831f010406f418d81b608f401f860882ab030c0aa418b88e211bc08b4179841205e20abc0c702f6037c39181570471062603f800b0ef106160438504830705d402080e2826b046c0254101820204d20c0c69504961a320b9c1730a0905f602786a282f700f406f415581be055411c403385c20b7401980b882f3053402680c7048105de05a830481d703ac1b44021818a008206dc0db0ca5037e06f865281bb03743294087810e194a08ac1150ca500f601e8652807f00fc32940938126194a08dc11b0ca502260448652808301043294175879e194a0b9c3d30ca5031e06386528187030c32940d181a2194a062c0c50ca5001e1c58006805f0824017400b86e6002a002c52f0009058e0898162803f009c00f40a5804e029208fc1db02450216279808480fb13c403e404d84120132029c19700a5024627e809105d501f60a9807c81c7038c32940b3810202ca02bc41900ae047c32941718782194a0a0c3bf0ca5049e35d86650d8618ec03f81410ea215cc39940cb86460e14436406380c6032a02bc5151032049c02b40e984a2097407486528117022c329406780ce194a0b6c24f0d2905a60b4869482d700043518223027d05a612780c882cf08ac0124005828a00120b2c1070d810586275816082c70364215411d823a19e2074c1a301d103c60788678808b011433c402f805e19e2026c04d0cf100b6016867882c3111c33c401d803a19e2010c0210cf1057e156867881b3036433c415d8c0e19e20adc7170cf105662a98678807b00f433c4157835e19e20aac1a70cf1054e0d0867882a3121c33c414f890a19e201fc03f0cf105360cf8678828f06ec33c413d837219e2020c0410cf104de24686788267123c33c412f837a19e2096c1630cf1012602486c0824f13b443d411f80021a8c130811f0da901de2e0857500021a8c03b811f0d9a16e4091c0270cc5047e28a811d04ba19e208ec00d0e3104660ce8678820b06cc33c402380460022015c02b0209044e0a886788223055c33c40b3899e02ca07fc27b0fd2148c41c40f189921304194832b04761e8400481a1055a0baa074c5450d720f4433c86a3009e03a200bc017013103be43a850481d703fc05840d781fa044a066c2f7014d032e02c812280fb039423b40398ca619e401c869480d301a403e407b828601ec39940b786fa0ecc03f81e9095a08dc3bb402b8056016408f40b380ea137a021c0b30f3500ae02c80750581003627780d700021a54006815702b608a4065824b0cd5003600086a3044602dc35c8001001a19fc05b80430bfa141427584ef067a03c2006c02b001a198a015c4ed09d600ac175400d8bfa1d6405b84bf019a10a417e800c819b1a3427786950bfa1d6406b813909d603f4066822b067a03aa066c4ef0d2a07dc03f80cd042103ae126862a81d3092c34a402b8bfa12fc01540b38e2202ca06bc4ed09d610643f780b70192010c27684eb097e10bc28282fd05d5010e28a8042819b183c17340cb845219fa064c68d0183088c01240b789da13ac25f82a901921f941e680b70182109c26b8504818313ac27682a9018103262b4842e818313b427584bf0ad210a205fc0ef01c21d0a003c0f3000d02ce22680b2817b0fa41ea40b987d20c5a058c3e907c902be1ff86c6814f100436340a387c21b1a04fc3b90d8d025e18986c6812b0f8c3634091878e1b1a045c3c50d8d021e1e586c681070f0c36340818a321b1a03ac3890d8d01b61c886c680cf047436340638a261b1a030c38f0d8d017e244810c80bb03e408180ec805b055c016405987321b1a029c111012a137a028c0530c690116048881500b9001e2678103021e001c093403b85fa0be4171403983d6154c0d380c3008900be07a81010dee0132002c119000900ae150881a804f08a4012c0010d45008e127803b0d29007e106841900be198c08c801f0a5e001200fc66302321014106841900be008c39980bb0ada15c4374852d0bc6051c00f40238cc60464106841900be01d4011816f080a07d404382950182108401385dd0bce1ba42f485670f3603343a680eb0386151c05140238106198c0b78119080a07d4106841900be008c29685e30b4a1d3405e801f0fa210843cc80b9034a01442bc846905ea14ec01584f70a6e166424040238106198c08c840503ea083420c805f0afa1e6c00f855f0ac217a42ef80b90f3202fa00fc16f03ea087c3cd80eb0e9a02f40e18051026500160b7840503ea01fc3d187330c1a1594050809f0ada15c415d85e90a5a167c42680bd004a14a2001c69500461a8c0018545000a00ec36a40058daa00143048009064e007c02c82eb0922125c2798241047a06a40d681af0e460a34145806d0d1a08ac11480a9005e00e41db806080b30c9c0f78089011604c4329404d800e067c02c80ca8077098412f865300b219e2017c04500c5008e34a86a30006001409b401f80120324033812c800b))) (q (q (ReplayFast.packedGroup 6 0x1a5402580530232016c06380d1015a039c0698010800300140008015051a018a000c68d0246093c34a817f003200240028003000e03540008795017a0e8426380510c11000600280030002011400680710132056c062818e801b005c27980688003037407180c5018e00fc0008082800f001400184cf012e0074003800d00260d9c1ce80bd016200ec03580470069004e0018012800f08e40a68097000e006c1b3401d8dfa030c06380b106cd006e0c0804500360bac058804100c1006e0ab83a9074e007411e4019800a0e2c00ac6b9009218e2009c06510620264023804f002601ac05c82e2801b036c00d80410179001e06f80dd007e0522002c003000e0e4c0068015000a00ca006c009000e000c06a808f019205d40a08093011200340414017818e032c00b80dc8023046c08a81350e4605640b94005817600140268010801b007c1754009804a002428a8223016e1a3412e800900f6003428a805500320084033803c80430024111868d0a2a02dc12e805c80130094111800902621b52004c0c1003200940b38009010208a40154009801204fc36a4009804600b431c86d5004a1a3403f84e3049e1a5400480bf00f221a403e400980f6008402f804d0082002404f804b018a0bf406f40238d1a00640118027005e097c25d8126805b006435c4023804a1a3403d8087004601440108695045200bc31c824f0059008630480f5010e01dc010803080ef01ec043807709e6020e054800880ef05e40044051809e02fc028407180d60baa037c517016d017e00c8087014e01c200dc4f3018e063400d80da80bb017c006808d007b05c42804023809a01da008c011004500be01e802e80a7046c08a872301d100f604380f300b9003e007812e805f03e404380f3020604840414019804a006400680f500f6021c114851509be014c090810f01da01bc0804019803205ac36a402d8ff21b0a00cc019009a016c01781d7005900be06086d502da1a32016c02d01ea021c017800900630214175402d807a02fc03c401980f603d4060868d010e024403e802d013e029c09080f70582033c00c80310199033e10580cd8d2a093c36a40cb818e037a000c7f10001015e02b80008193032c00040bf825a000205dc111000102de08e8000805b00b400040af81b20002056c15d000102a60b18000814f044c000409f81ae0002015c02b0001025e0788000812302fc000408d90d60002006c00d00010116022800080bf017c000408781c2000202ac0550001007600e80008107042c000407d8212000203dc0fd000101e6095800080ef0434000407381520002018c0310001005600a800080e31eb4000406f86860002035c15f0001019e03c800080c71ec4000405b829e0002028c42d0001013e1538000809b04dc000403d855e000201cc42f0001008e2188000803f103c000401185420002003c2a300010016230800080071174000c0010d7203043468025009e000c28a80050f66058417540038296000a002c025009e04cc1e6875880070094001804f0a2a00e2001c1230daa00f400380c9049e1a54011804f0d9a051400f824f0506000c025816f03ea112c056804d000a1b041c384cf025205da002c04f02a613c4002801100a2099424d88830475001e064801f007a013c141824f0d2a000c02580070047024c0448022800f001c026404b822a046c0ac8723009604640cf813c809b013c02681830339001e0bf80ad009e03940a9807d0936014436083870646001c1a785fb01dd014600284e30d9a0ddc00880a10ffe18a42ba85330b0201ec038888501fd0136027818b01ba038c1c980c5007e01ac004804d06a100f600086b8803700f4391400180360cbc0008005009e1b34060868d0daa216401c81670c72047c03b80cf0d820664083403982c2045c0ca401b800a1b3427183b3024603043468145003e0df403f852f041e02dc168801b08f615e43118051039a0f6c2e580378fd203ea00fc1670c71006e00284e30d9a11f414d86be800b00e435c8167007200043518081009e01bc060800500360eb434686cd0c72047c00f80728037019c01b82890e4600f40bd819301c608d400d8104806f019c01b8190800b05a4002403782aa0562002c639009e000435180c900fe01bc03386cd010208a4041852f0b7200142b685a700b61ac40cb8059020e0eb405780370d85016e0408087030a018c28084ed00b5020e046866480e706240b2406f80de0304098406f8d9a18e402780010d46032403780830a5e001404086d502fa13bc0398063013e0544048408380021a8c02780830452199443a809f02f9020e00086a3045201cc332406f85b20322030c0c301bd00e601c8024809b1304192804c8073013c041806f00c202ec04580670102029c04b816904621c8c01c82908177051c064406f8192020c0b686af028e019c027808b02461b340d1808100da01bc0498089019a02ec00484c1005d068e033808b00da062a0a3c2610107013c04186d481df01ac0a340cd8696033440340838a2e020c3d980ee83171e740bc818181c6037401f80c5001105ce08c81dc81d70e7c075836280a30df41d984e3041e0b442a585d30c4601440e8408d82c2023408bc4ed10ea05cc17540e98096046411c405d822e062c253805c809f0304346825d0d1a097c36a868d0002) (ReplayFast.packedGroup 3 0x1314057815904c2064413280430272003c01c400780121a34001806f0daa000405a806d014a133c1918833069a0984045400580021aba001c0050d1a000435c81230c721abc1be807f00ae1b541d9800300121a3402b86d509c6048c00086af005201fc0fa816f024a20840a1813b013a147c3ba87e90942066c01b4003830e200400140058012000405a80a5099e0c8c1c380eb10660d32001c30f01550006111868d00ae1b54060813102ce000c000808101660164114807304461a3400480d500061ae4091863903ea1b0403f816f06e6002c050882109661c72000c2230daa04fc36a868d0002002409a8229049e)) (q (ReplayFast.packedGroup 1 0x1a340008057034100060028003000e002434686390d7201fc1bf806f0daa048c0148081000202d405284cf00ea07d40b7882101360d941b480a3012a) (ReplayFast.packedGroup 0 0x1280c102ce)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h30 h56 h58 h60 h63 h64 h92 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1253 57),Z2487,Z3830⟩,⟨Z459,(R (R Z1604 u91 91) u127 127),(R Z2777 u56 56),Z4022⟩,⟨(R u71 Z751 71),(R u101 Z1938 101),(R (R Z3207 u94 94) u122 122),(R u71 Z751 71)⟩,⟨Z971,Z2241,Z3579,Z971⟩⟩,⟨⟨Z141,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2565 u58 58),Z3881⟩,⟨(R u27 Z503 27),Z1750,(R u63 Z2824 63),Z4074⟩,⟨Z809,(R u57 Z2076 57),Z3321,Z809⟩,⟨Z1058,(R u101 Z2310 101),Z3653,Z1058⟩⟩,⟨⟨Z293,(R Z1498 u94 94),Z2644,Z3962⟩,⟨(R Z621 u5 5),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2940 121),(R (R Z4143 u56 56) u120 120)⟩,⟨Z875,(R Z2143 u58 58),Z3386,Z875⟩,⟨(R u7 Z1135 7),Z2365,Z3715,(R u7 Z1135 7)⟩⟩,⟨⟨Z386,(R u30 Z1519 30),Z2689,Z3994⟩,⟨(R Z703 u94 94),Z1868,Z3105,(R Z703 u94 94)⟩,⟨Z908,Z2214,Z3509,Z908⟩,⟨Z1187,Z2409,Z3778,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 Z1279 121),(R u57 Z2497 57),Z3841⟩,⟨Z473,(R u92 Z1637 92),Z2796,Z4028⟩,⟨Z771,Z2011,(R u63 Z3226 63),Z771⟩,⟨Z982,(R u124 Z2255 124),Z3599,Z982⟩⟩,⟨⟨Z161,(R u124 (R u92 Z1438 92) 124),(R Z2588 u122 122),Z3886⟩,⟨(R (R Z544 u67 67) u91 91),Z1755,(R u57 Z2923 57),Z4107⟩,⟨(R u1 Z827 1),(R u121 Z2102 121),Z3328,(R u1 Z827 1)⟩,⟨Z1106,(R u101 Z2317 101),Z3663,Z1106⟩⟩,⟨⟨(R u71 Z330 71),(R u30 Z1504 30),Z2650,Z3971⟩,⟨Z644,Z1819,(R u121 Z2944 121),Z4151⟩,⟨Z884,Z2161,Z3432,Z884⟩,⟨(R u7 Z1146 7),Z2370,Z3721,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z421 65),(R u63 Z1557 63),(R u37 Z2703 37),Z4001⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),(R u63 (R u57 Z3118 57) 63),(R u7 Z714 7)⟩,⟨Z917,Z2220,Z3524,Z917⟩,⟨Z1209,Z2435,Z3784,Z1209⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1312 u28 28) u58 58),(R u121 Z2523 121),Z3868⟩,⟨Z483,(R Z1656 u94 94),(R Z2800 u120 120),Z4050⟩,⟨Z778,(R (R Z2034 u39 39) u56 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z778⟩,⟨(R Z995 u28 28),(R u124 Z2261 124),Z3615,(R Z995 u28 28)⟩⟩,⟨⟨Z185,Z1447,(R Z2593 u122 122),Z3942⟩,⟨Z548,(R Z1760 u97 97),(R u57 Z2927 57),Z4112⟩,⟨(R u65 Z847 65),Z2122,Z3338,(R u65 Z847 65)⟩,⟨Z1121,Z2340,Z3689,Z1121⟩⟩,⟨⟨(R u7 Z340 7),(R u30 Z1511 30),(R (R Z2668 u56 56) u60 60),Z3975⟩,⟨Z680,Z1839,(R u121 Z3039 121),(R (R Z4158 u56 56) u120 120)⟩,⟨Z897,(R Z2168 u122 122),Z3437,Z897⟩,⟨(R u71 Z1163 71),Z2374,Z3758,(R u71 Z1163 71)⟩⟩,⟨⟨Z443,(R u27 Z1564 27),(R u101 Z2732 101),Z4009⟩,⟨(R u71 Z736 71),(R u37 Z1908 37),(R u121 Z3149 121),(R u71 Z736 71)⟩,⟨(R Z940 u3 3),Z2224,Z3568,(R Z940 u3 3)⟩,⟨(R Z1233 u120 120),(R Z2456 u64 64),Z3792,(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u27 Z1358 27),Z2541,Z3876⟩,⟨Z490,Z1728,(R Z2805 u120 120),Z4070⟩,⟨Z797,Z2064,(R u124 Z3309 124),Z797⟩,⟨Z1023,(R u124 Z2266 124),Z3620,Z1023⟩⟩,⟨⟨(R Z191 u67 67),(R Z1494 u94 94),(R Z2619 u59 59),(R (R Z3956 u56 56) u120 120)⟩,⟨(R Z572 u28 28),Z1773,(R u121 Z2936 121),(R (R Z4136 u56 56) u120 120)⟩,⟨Z864,Z2135,Z3353,Z864⟩,⟨(R Z1126 u94 94),Z2358,Z3708,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u30 Z1515 30),(R u124 Z2681 124),Z3984⟩,⟨Z687,Z1850,(R u124 (R u92 Z3096 92) 124),Z687⟩,⟨Z904,(R Z2193 u59 59),Z3469,Z904⟩,⟨(R u71 Z1174 71),Z2382,Z3763,(R u71 Z1174 71)⟩⟩,⟨⟨Z453,(R u63 (R u27 Z1571 27) 63),Z2753,(R (R Z4013 u56 56) u120 120)⟩,⟨(R u71 Z745 71),(R u101 Z1933 101),(R (R Z3179 u58 58) u64 64),(R u71 Z745 71)⟩,⟨(R (R Z964 u67 67) u91 91),Z2232,Z3574,(R (R Z964 u67 67) u91 91)⟩,⟨(R u57 Z1245 57),Z2463,Z3820,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),Z2488,Z3833⟩,⟨Z460,Z1606,Z2784,Z4025⟩,⟨Z758,(R u101 Z1939 101),(R (R Z3209 u94 94) u122 122),Z758⟩,⟨Z973,Z2250,Z3589,Z973⟩⟩,⟨⟨Z155,(R u124 (R u92 Z1433 92) 124),(R Z2566 u58 58),Z3882⟩,⟨(R Z515 u3 3),Z1752,(R (R Z2829 u39 39) u56 56),(R (R Z4075 u56 56) u120 120)⟩,⟨Z810,(R u121 Z2093 121),Z3322,Z810⟩,⟨Z1076,(R u101 Z2311 101),Z3654,Z1076⟩⟩,⟨⟨(R u7 Z305 7),(R u30 Z1501 30),Z2645,Z3964⟩,⟨Z628,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2941 121),Z4145⟩,⟨Z878,Z2145,Z3388,Z878⟩,⟨(R u7 Z1137 7),Z2367,Z3716,(R u7 Z1137 7)⟩⟩,⟨⟨(R u1 Z392 1),(R u30 Z1525 30),(R u124 Z2693 124),(R (R Z3995 u56 56) u120 120)⟩,⟨(R Z704 u94 94),Z1870,(R u63 (R u57 Z3106 57) 63),(R Z704 u94 94)⟩,⟨Z909,Z2217,Z3510,Z909⟩,⟨Z1193,Z2415,Z3780,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1280 121),(R u57 Z2503 57),Z3854⟩,⟨Z476,(R u92 Z1638 92),Z2797,Z4029⟩,⟨Z774,Z2022,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z774⟩,⟨(R Z991 u28 28),(R u124 Z2257 124),Z3602,(R Z991 u28 28)⟩⟩,⟨⟨(R Z163 u3 3),(R u124 (R u92 Z1439 92) 124),(R Z2589 u122 122),Z3939⟩,⟨(R (R Z545 u67 67) u91 91),Z1756,(R u57 Z2924 57),Z4108⟩,⟨(R u1 Z830 1),(R u121 Z2106 121),Z3333,(R u1 Z830 1)⟩,⟨Z1108,Z2325,Z3665,Z1108⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u30 Z1505 30),Z2651,Z3972⟩,⟨(R Z647 u69 69),Z1822,(R (R u121 Z2945 121) u122 122),Z4153⟩,⟨Z891,(R Z2164 u122 122),Z3433,Z891⟩,⟨(R u7 Z1148 7),Z2371,Z3722,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u63 (R u27 Z1560 27) 63),(R u37 Z2712 37),Z4002⟩,⟨(R u7 Z722 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3136 121),(R u7 Z722 7)⟩,⟨(R u27 Z919 27),Z2221,Z3550,(R u27 Z919 27)⟩,⟨Z1210,Z2437,Z3787,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1328 92),(R u121 Z2525 121),Z3873⟩,⟨Z484,Z1712,(R Z2801 u120 120),Z4056⟩,⟨Z779,Z2055,(R u124 Z3302 124),Z779⟩,⟨(R Z996 u28 28),(R u124 Z2263 124),Z3616,(R Z996 u28 28)⟩⟩,⟨⟨Z186,Z1473,Z2594,Z3951⟩,⟨(R Z569 u28 28),(R Z1761 u97 97),(R u57 Z2928 57),Z4132⟩,⟨(R u65 Z849 65),Z2124,Z3339,(R u65 Z849 65)⟩,⟨(R Z1123 u94 94),Z2341,Z3690,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),(R u30 Z1512 30),(R u124 Z2675 124),(R (R Z3976 u56 56) u120 120)⟩,⟨Z682,Z1840,(R u124 (R u92 Z3085 92) 124),Z4160⟩,⟨Z899,(R Z2169 u122 122),Z3439,Z899⟩,⟨(R u71 Z1169 71),Z2375,Z3759,(R u71 Z1169 71)⟩⟩,⟨⟨Z444,(R u27 Z1565 27),(R u101 Z2734 101),Z4010⟩,⟨(R u71 Z739 71),(R u37 Z1909 37),(R u121 Z3150 121),(R u71 Z739 71)⟩,⟨Z944,Z2227,Z3569,Z944⟩,⟨Z1235,(R Z2458 u64 64),Z3794,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2560,Z3878⟩,⟨Z493,Z1729,Z2806,Z4071⟩,⟨Z798,(R u57 Z2067 57),(R (R Z3314 u120 120) u127 127),Z798⟩,⟨(R Z1046 u5 5),(R u124 Z2269 124),Z3644,(R Z1046 u5 5)⟩⟩,⟨⟨Z284,(R Z1495 u94 94),Z2641,Z3958⟩,⟨(R u92 Z578 92),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2937 121),Z4138⟩,⟨Z866,(R Z2138 u58 58),Z3382,Z866⟩,⟨(R Z1127 u94 94),Z2359,Z3710,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u30 Z1516 30),(R u124 Z2682 124),Z3987⟩,⟨(R Z699 u94 94),Z1856,(R u124 (R u92 Z3097 92) 124),(R Z699 u94 94)⟩,⟨Z905,(R Z2194 u59 59),Z3500,Z905⟩,⟨(R u71 Z1175 71),(R u63 Z2385 63),Z3764,(R u71 Z1175 71)⟩⟩,⟨⟨Z454,(R u63 (R u27 Z1572 27) 63),Z2758,Z4015⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),Z3198,(R u71 Z746 71)⟩,⟨(R (R Z967 u67 67) u91 91),Z2234,Z3575,(R (R Z967 u67 67) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2482,Z3823,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1270 121),(R u57 Z2490 57),Z3835⟩,⟨Z467,(R u30 Z1620 30),Z2786,Z4026⟩,⟨Z768,(R u101 Z1940 101),(R (R Z3210 u94 94) u122 122),Z768⟩,⟨Z976,Z2251,Z3591,Z976⟩⟩,⟨⟨Z158,(R u124 (R u92 Z1435 92) 124),(R Z2567 u58 58),Z3883⟩,⟨Z523,Z1753,(R (R (R Z2853 u103 103) u120 120) u127 127),Z4105⟩,⟨Z811,(R u121 Z2096 121),Z3323,Z811⟩,⟨(R u30 Z1091 30),(R u101 Z2313 101),Z3656,(R u30 Z1091 30)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u30 Z1502 30),Z2646,Z3965⟩,⟨Z631,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2942 121),Z4148⟩,⟨Z879,Z2148,Z3390,Z879⟩,⟨(R u7 Z1139 7),Z2368,Z3718,(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z415 65),Z1553,(R Z2696 u120 120),Z3997⟩,⟨(R u7 Z710 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 (R u57 Z3116 57) 63),(R u7 Z710 7)⟩,⟨Z910,Z2218,Z3512,Z910⟩,⟨Z1199,(R (R Z2432 u103 103) u127 127),Z3782,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,(R u121 Z2516 121),Z3861⟩,⟨Z477,(R u92 Z1639 92),Z2798,(R (R Z4030 u56 56) u120 120)⟩,⟨Z776,Z2026,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z776⟩,⟨(R Z992 u28 28),(R u124 Z2259 124),Z3613,(R Z992 u28 28)⟩⟩,⟨⟨(R Z164 u3 3),(R u124 (R u92 Z1440 92) 124),(R Z2591 u122 122),Z3940⟩,⟨Z546,Z1757,(R u57 Z2925 57),Z4109⟩,⟨(R u65 Z840 65),(R u121 Z2109 121),Z3335,(R u65 Z840 65)⟩,⟨Z1109,Z2329,Z3668,Z1109⟩⟩,⟨⟨Z334,(R u30 Z1506 30),Z2657,Z3973⟩,⟨Z652,Z1825,(R u124 (R u121 Z3027 121) 124),(R (R Z4154 u56 56) u120 120)⟩,⟨Z892,(R Z2166 u122 122),Z3434,Z892⟩,⟨(R u7 Z1149 7),Z2372,Z3724,(R u7 Z1149 7)⟩⟩,⟨⟨Z436,(R u63 Z1562 63),(R u37 Z2716 37),Z4005⟩,⟨(R u7 Z723 7),(R u37 Z1906 37),(R u121 Z3137 121),(R u7 Z723 7)⟩,⟨(R u27 Z922 27),Z2222,Z3563,(R u27 Z922 27)⟩,⟨Z1220,Z2439,Z3789,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1339 u94 94) u122 122),(R u121 Z2529 121),Z3874⟩,⟨Z485,Z1726,(R Z2802 u120 120),(R (R Z4061 u56 56) u120 120)⟩,⟨Z787,(R (R Z2058 u103 103) u120 120),(R u124 Z3303 124),Z787⟩,⟨(R u92 Z1001 92),Z2264,Z3618,(R u92 Z1001 92)⟩⟩,⟨⟨(R Z188 u67 67),Z1487,(R Z2616 u59 59),Z3952⟩,⟨(R Z570 u28 28),(R Z1763 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4133⟩,⟨(R u65 Z851 65),Z2126,Z3351,(R u65 Z851 65)⟩,⟨(R Z1124 u94 94),Z2342,Z3696,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1513 30),Z2676,Z3980⟩,⟨Z683,Z1842,(R u124 (R u92 Z3088 92) 124),(R (R Z4163 u56 56) u120 120)⟩,⟨Z902,Z2170,Z3446,Z902⟩,⟨(R u71 Z1171 71),Z2376,Z3760,(R u71 Z1171 71)⟩⟩,⟨⟨Z450,(R u63 (R u27 Z1566 27) 63),(R u101 Z2736 101),Z4011⟩,⟨(R u71 Z740 71),(R u37 Z1911 37),Z3158,(R u71 Z740 71)⟩,⟨Z947,Z2228,Z3570,Z947⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2460 u64 64),Z3811,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2562 u58 58),Z3879⟩,⟨(R u27 Z496 27),Z1732,(R u63 Z2817 63),Z4072⟩,⟨Z800,(R u57 Z2070 57),Z3318,Z800⟩,⟨Z1051,(R u101 Z2304 101),Z3645,Z1051⟩⟩,⟨⟨Z287,(R Z1496 u94 94),Z2642,Z3960⟩,⟨(R u92 Z586 92),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z2938 121),Z4140⟩,⟨Z868,(R Z2140 u58 58),Z3384,Z868⟩,⟨(R Z1128 u94 94),Z2361,Z3712,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u30 Z1517 30),(R u124 Z2687 124),Z3991⟩,⟨(R Z701 u94 94),Z1865,(R u124 (R u92 Z3098 92) 124),(R Z701 u94 94)⟩,⟨Z906,(R Z2195 u59 59),Z3505,Z906⟩,⟨Z1177,(R u63 Z2388 63),Z3775,Z1177⟩⟩,⟨⟨Z455,Z1581,Z2770,Z4018⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),(R Z3205 u122 122),(R u71 Z748 71)⟩,⟨(R (R Z968 u67 67) u91 91),Z2236,Z3577,(R (R Z968 u67 67) u91 91)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2483,Z3824,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1271 121),(R u57 Z2493 57),Z3837⟩,⟨Z472,(R (R Z1631 u28 28) u64 64),Z2788,Z4027⟩,⟨Z770,(R u101 Z1941 101),(R u63 Z3225 63),Z770⟩,⟨Z977,(R u124 Z2252 124),Z3593,Z977⟩⟩,⟨⟨Z160,(R u124 (R u92 Z1436 92) 124),Z2580,Z3885⟩,⟨(R (R Z540 u67 67) u91 91),Z1754,(R (R (R Z2856 u103 103) u120 120) u127 127),Z4106⟩,⟨(R u1 Z814 1),(R u121 Z2100 121),Z3327,(R u1 Z814 1)⟩,⟨Z1105,(R u101 Z2316 101),Z3661,Z1105⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1503 30),Z2647,Z3968⟩,⟨Z635,Z1818,(R u121 Z2943 121),(R (R Z4149 u56 56) u120 120)⟩,⟨Z880,Z2152,Z3427,Z880⟩,⟨(R u7 Z1145 7),Z2369,Z3719,(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z418 65),(R u27 Z1554 27),Z2700,Z3999⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),(R u63 (R u57 Z3117 57) 63),(R u7 Z713 7)⟩,⟨Z913,Z2219,Z3515,Z913⟩,⟨(R Z1205 u56 56),(R (R Z2434 u103 103) u127 127),Z3783,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 Z1293 30),(R u121 Z2519 121),Z3866⟩,⟨Z479,Z1642,Z2799,Z4032⟩,⟨Z777,Z2029,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z777⟩,⟨(R Z994 u28 28),Z2260,Z3614,(R Z994 u28 28)⟩⟩,⟨⟨Z182,(R u92 (R Z1441 u91 91) 92),(R Z2592 u122 122),Z3941⟩,⟨Z547,Z1758,(R u57 Z2926 57),(R (R Z4110 u56 56) u120 120)⟩,⟨(R u65 Z843 65),Z2117,Z3337,(R u65 Z843 65)⟩,⟨Z1112,Z2330,Z3670,Z1112⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1507 30),Z2663,Z3974⟩,⟨Z679,Z1831,(R u124 (R u121 Z3028 121) 124),Z4156⟩,⟨Z895,(R Z2167 u122 122),Z3436,Z895⟩,⟨(R u71 Z1161 71),Z2373,Z3756,(R u71 Z1161 71)⟩⟩,⟨⟨Z440,(R u63 Z1563 63),(R u101 Z2729 101),Z4008⟩,⟨(R u71 Z733 71),(R u37 Z1907 37),(R u121 Z3138 121),(R u71 Z733 71)⟩,⟨(R u27 Z926 27),Z2223,Z3564,(R u27 Z926 27)⟩,⟨Z1222,Z2444,Z3791,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u27 Z1355 27),(R u121 Z2532 121),Z3875⟩,⟨Z486,Z1727,(R Z2803 u120 120),Z4067⟩,⟨Z796,(R (R Z2061 u103 103) u120 120),Z3306,Z796⟩,⟨Z1019,(R u124 Z2265 124),Z3619,Z1019⟩⟩,⟨⟨(R Z189 u67 67),Z1489,(R Z2618 u59 59),Z3953⟩,⟨(R Z571 u28 28),Z1765,(R u121 Z2935 121),Z4135⟩,⟨Z859,Z2132,Z3352,Z859⟩,⟨Z1125,Z2356,Z3707,Z1125⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1514 30),Z2677,Z3981⟩,⟨Z685,Z1843,(R u124 Z3095 124),Z685⟩,⟨Z903,(R Z2191 u59 59),Z3449,Z903⟩,⟨(R u71 Z1172 71),Z2379,Z3762,(R u71 Z1172 71)⟩⟩,⟨⟨Z452,(R u63 Z1569 63),Z2748,Z4012⟩,⟨(R u71 Z742 71),(R u101 Z1932 101),(R u30 Z3167 30),(R u71 Z742 71)⟩,⟨Z956,Z2230,Z3572,Z956⟩,⟨(R u57 Z1242 57),(R Z2461 u64 64),Z3816,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2563 u58 58),Z3880⟩,⟨(R u27 Z499 27),Z1749,(R u63 Z2821 63),Z4073⟩,⟨Z807,(R u57 Z2074 57),Z3319,Z807⟩,⟨Z1054,(R u101 Z2307 101),Z3651,Z1054⟩⟩,⟨⟨Z290,(R Z1497 u94 94),Z2643,Z3961⟩,⟨Z594,Z1799,(R u121 Z2939 121),Z4142⟩,⟨Z873,(R Z2141 u58 58),Z3385,Z873⟩,⟨Z1129,Z2362,Z3713,Z1129⟩⟩,⟨⟨(R u71 Z370 71),(R u30 Z1518 30),(R u124 Z2688 124),Z3992⟩,⟨(R Z702 u94 94),Z1866,(R u124 (R Z3099 u122 122) 124),(R Z702 u94 94)⟩,⟨Z907,Z2203,Z3508,Z907⟩,⟨Z1182,(R u63 Z2392 63),Z3776,Z1182⟩⟩,⟨⟨Z456,Z1582,(R Z2776 u56 56),Z4019⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),(R (R Z3206 u94 94) u122 122),(R u71 Z749 71)⟩,⟨Z970,Z2238,Z3578,Z970⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2484,Z3825,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
