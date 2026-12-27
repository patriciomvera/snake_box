import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1856964 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12544200349672429617172) (lf 1835080) (lf 9518817198302440767492)) (node (lf 84023517546408279781031942) (lf 66527500738633) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1368103) (lf 3457321) (lf 1368103) (lf 1368103)) (node (lf 35738222026781) (lf 94569274638376) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 13221666949) (lf 123709622509781) (lf 126458065109076) (lf 13221666949)) (node (lf 972865490711134344) (lf 1941709) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1044931881915941000) (lf 3391845) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735))) (node (node (lf 1302673) (lf 14832803997) (lf 15436071014) (lf 1302673)) (node (lf 123708011454623) (lf 1040487) (lf 123708011454623) (lf 123708011454623)) (node (lf 106114751783085) (lf 12886007872) (lf 106114751783085) (lf 106114751783085)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893))) (node (node (lf 46732801122323) (lf 129757943210148) (lf 46732801122323) (lf 46732801122323)) (node (lf 125905424130211) (lf 3227907) (lf 125905424130211) (lf 125905424130211)) (node (lf 1387141674136010772) (lf 13892780056) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 14832771277) (lf 15033958464) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1597573) (lf 122610110881991) (lf 1032264) (lf 1597573)) (node (lf 118209782145171) (lf 136904835916005) (lf 118209782145171) (lf 118209782145171)) (node (lf 127005875364007) (lf 3506485) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738221977645) (lf 13892911144) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1237127) (lf 136903762043033) (lf 125358687682646) (lf 1237127)) (node (lf 1286173) (lf 15906676909) (lf 1286173) (lf 1286173)) (node (lf 11678351531) (lf 3482023) (lf 11678351531) (lf 11678351531)) (node (lf 69823216705583) (lf 11543756844) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 1433735) (lf 123160269275294) (lf 1433735) (lf 1433735)) (node (lf 123708011454617) (lf 843831) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751766697) (lf 14228185172) (lf 106114751766697) (lf 106114751766697)) (node (lf 117111747289221) (lf 136351656640566) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 46732801187861) (lf 131407277777095) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517413531813) (lf 3482023) (lf 99517413531813) (lf 99517413531813)) (node (lf 12617949332) (lf 136349643374616) (lf 12617949332) (lf 12617949332)) (node (lf 13758931085) (lf 1597512) (lf 13758931085) (lf 13758931085)))) (node (node (node (lf 1597587) (lf 122060220711062) (lf 15302516836) (lf 1597587)) (node (lf 84628054144109948558278664) (lf 136904835915945) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 10920940892388331929636) (lf 3408201) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12953559221) (lf 126455112319016) (lf 12953559221) (lf 12953559221))) (node (node (lf 40134925950981) (lf 136904298930329) (lf 15302656100) (lf 40134925950981)) (node (lf 14966595743) (lf 15906709681) (lf 14966595743) (lf 14966595743)) (node (lf 8707709976289488437388) (lf 3416479) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 105015575691422) (lf 117659824472116) (lf 105015575691422) (lf 105015575691422))) (node (node (lf 927837191354318982) (lf 1013431976446263456) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11476967587) (lf 2040040) (lf 11476967587) (lf 11476967587)) (node (lf 12953460905) (lf 15436144742) (lf 12953460905) (lf 12953460905)) (node (lf 56630687899719) (lf 14362001466) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 117110136283283) (lf 127558852591782) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517413499013) (lf 3260687) (lf 99517413499013) (lf 99517413499013)) (node (lf 12752183462) (lf 100066027552796) (lf 12752183462) (lf 12752183462)) (node (lf 1695943) (lf 1835203) (lf 1695943) (lf 1695943)))) (node (node (node (lf 10000343173) (lf 48934106505241) (lf 1032271) (lf 10000343173)) (node (lf 119307280507029) (lf 16712016041) (lf 119307280507029) (lf 119307280507029)) (node (lf 792726454291169416) (lf 3473749) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12685058221) (lf 105564659515436) (lf 12685058221) (lf 12685058221))) (node (node (lf 24740957921293) (lf 15101305045) (lf 126459138850916) (lf 24740957921293)) (node (lf 1318945) (lf 1040505) (lf 1318945) (lf 1318945)) (node (lf 16040452267) (lf 11275395112) (lf 16040452267) (lf 16040452267)) (node (lf 106115624304800) (lf 12080627764) (lf 106115624304800) (lf 106115624304800))) (node (node (lf 11879587985) (lf 1603340847951945764) (lf 11879587985) (lf 11879587985)) (node (lf 55528357437477) (lf 1941725) (lf 55528357437477) (lf 55528357437477)) (node (lf 1482805) (lf 94568200896536) (lf 1482805) (lf 1482805)) (node (lf 12175328519692063703106) (lf 13087801408) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 6641530511650192507012) (lf 57731273498665) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6641602578041397330052) (lf 3473689) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1414164371881811994) (lf 15033663516) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 123709085556881) (lf 16644595832) (lf 123709085556881) (lf 123709085556881))))) (node (node (node (node (lf 1106053) (lf 120960776315076) (lf 15301640264) (lf 1106053)) (node (lf 100615582834835) (lf 57731139051561) (lf 100615582834835) (lf 100615582834835)) (node (lf 56628540153895) (lf 3375413) (lf 56628540153895) (lf 56628540153895)) (node (lf 33539064504365) (lf 98967321215016) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 13221798021) (lf 136903762043093) (lf 136353669906516) (lf 13221798021)) (node (lf 32437673631771) (lf 1941677) (lf 32437673631771) (lf 32437673631771)) (node (lf 32438747504683) (lf 3457381) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356244535) (lf 15033794604) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1433745) (lf 14832738461) (lf 16644030584) (lf 1433745)) (node (lf 123708011454621) (lf 1040471) (lf 123708011454621) (lf 123708011454621)) (node (lf 11879702701) (lf 1597575) (lf 11879702701) (lf 11879702701)) (node (lf 55531042054213) (lf 15033876534) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 29139004497941) (lf 127558718357668) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517413499043) (lf 3416479) (lf 99517413499043) (lf 99517413499043)) (node (lf 1387141674136010772) (lf 117657945423896) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 15906513101) (lf 126456722931776) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1204359) (lf 122060287959238) (lf 14228774996) (lf 1204359)) (node (lf 118209782210711) (lf 128108608659625) (lf 118209782210711) (lf 118209782210711)) (node (lf 6715398561535624495238) (lf 3522869) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738221977629) (lf 117659019165736) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1368199) (lf 136904298930389) (lf 126458199326806) (lf 1368199)) (node (lf 103914654638229) (lf 15906480301) (lf 103914654638229) (lf 103914654638229)) (node (lf 11678343330) (lf 3252619) (lf 11678343330) (lf 11678343330)) (node (lf 106115691372719) (lf 100067638165556) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1433759) (lf 122609909481630) (lf 1433759) (lf 1433759)) (node (lf 123708011454609) (lf 712759) (lf 123708011454609) (lf 123708011454609)) (node (lf 11879686313) (lf 14362402902) (lf 11879686313) (lf 11879686313)) (node (lf 125908377182341) (lf 12214845494) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 99516071190675) (lf 131407277777063) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517145063557) (lf 3514795) (lf 99517145063557) (lf 99517145063557)) (node (lf 12148048020) (lf 10201579544) (lf 12148048020) (lf 12148048020)) (node (lf 15906611405) (lf 1695939) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1597603) (lf 1777753) (lf 15436734566) (lf 1597603)) (node (lf 10330573011789929414664) (lf 16712016101) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 10920940888539839889416) (lf 3195211) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12953559213) (lf 136350717116456) (lf 12953559213) (lf 12953559213))) (node (node (lf 22541666230281) (lf 1008925627905638552) (lf 15436873830) (lf 22541666230281)) (node (lf 12819095707) (lf 130857723298000) (lf 12819095707) (lf 12819095707)) (node (lf 12819243183) (lf 3383707) (lf 12819243183) (lf 12819243183)) (node (lf 1581121) (lf 15033860148) (lf 1581121) (lf 1581121))) (node (node (lf 10805715081) (lf 1013430876934635680) (lf 10805715081) (lf 10805715081)) (node (lf 93469629776035) (lf 2040024) (lf 93469629776035) (lf 93469629776035)) (node (lf 11879653521) (lf 16643981319) (lf 11879653521) (lf 11879653521)) (node (lf 963883583311200390) (lf 1835066) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 117108525703317) (lf 1908841) (lf 117108525703317) (lf 117108525703317)) (node (lf 125906229502117) (lf 3277079) (lf 125906229502117) (lf 125906229502117)) (node (lf 12752183446) (lf 13087506460) (lf 12752183446) (lf 12752183446)) (node (lf 1827023) (lf 15302418532) (lf 1827023) (lf 1827023)))) (node (node (node (lf 13221568645) (lf 66526426865737) (lf 1695870) (lf 13221568645)) (node (lf 88520954912905) (lf 1941613) (lf 88520954912905) (lf 88520954912905)) (node (lf 1044931881915957412) (lf 3490133) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12685058205) (lf 13087637548) (lf 12685058205) (lf 12685058205))) (node (node (lf 24740957888517) (lf 15101305037) (lf 136354743648356) (lf 24740957888517)) (node (lf 18143888220177) (lf 991335) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819226791) (lf 11543830572) (lf 12819226791) (lf 12819226791)) (node (lf 106115489988768) (lf 13087719478) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 10134659219) (lf 1603338648727093284) (lf 10134659219) (lf 10134659219)) (node (lf 55528894308389) (lf 1941693) (lf 55528894308389) (lf 55528894308389)) (node (lf 169328817643556) (lf 98966247473176) (lf 169328817643556) (lf 169328817643556)) (node (lf 13826097346) (lf 13893107776) (lf 13826097346) (lf 13826097346))) (node (node (lf 7822122132367603810436) (lf 66527500755017) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8412526040113757855906) (lf 3490073) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548349) (lf 126454307012636) (lf 1548349) (lf 1548349)) (node (lf 1531274456747122756) (lf 1597566) (lf 1531274456747122756) (lf 1531274456747122756))))) (node (node (node (node (lf 1204357) (lf 120960776315028) (lf 15435874376) (lf 1204357)) (node (lf 100615985504407) (lf 66527500509225) (lf 100615985504407) (lf 100615985504407)) (node (lf 127005875314855) (lf 3391797) (lf 127005875314855) (lf 127005875314855)) (node (lf 33539064504349) (lf 13087604776) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 188423) (lf 136904298930391) (lf 14228111444) (lf 188423)) (node (lf 32437539397651) (lf 15906480301) (lf 32437539397651) (lf 32437539397651)) (node (lf 32438613270563) (lf 3539301) (lf 32438613270563) (lf 32438613270563)) (node (lf 69823350956091) (lf 125355869110316) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1695889) (lf 1008927826794610844) (lf 1695889) (lf 1695889)) (node (lf 106113677861009) (lf 1040439) (lf 106113677861009) (lf 106113677861009)) (node (lf 11879702697) (lf 1105992) (lf 11879702697) (lf 11879702697)) (node (lf 46734143692805) (lf 125356540198966) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 46731190542357) (lf 129757741613220) (lf 46731190542357) (lf 46731190542357)) (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (node (lf 103915996881045) (lf 15033630744) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832738501) (lf 136352327729216) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 1335431) (lf 122060287959190) (lf 14362992726) (lf 1335431)) (node (lf 7895918115861830975622) (lf 16712016103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8486285992611741450374) (lf 3359035) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557138605) (lf 15033761832) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1630343) (lf 123709622493337) (lf 136353804124246) (lf 1630343)) (node (lf 2214846487) (lf 16040911023) (lf 2214846487) (lf 2214846487)) (node (lf 1417261) (lf 3449251) (lf 1417261) (lf 1417261)) (node (lf 106115691372703) (lf 13087703092) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1695903) (lf 1013431976714764496) (lf 1695903) (lf 1695903)) (node (lf 7084274890716363292816) (lf 2039929) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106114751766673) (lf 1835143) (lf 106114751766673) (lf 106114751766673)) (node (lf 954875284410613892) (lf 1695802) (lf 954875284410613892) (lf 954875284410613892))) (node (node (lf 117108257235091) (lf 128108608413863) (lf 117108257235091) (lf 117108257235091)) (node (lf 125906229469349) (lf 3547567) (lf 125906229469349) (lf 125906229469349)) (node (lf 103366241058964) (lf 92369446043676) (lf 103366241058964) (lf 103366241058964)) (node (lf 14832738445) (lf 14228676692) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 873787397950718084) (lf 48934106603593) (lf 16643981391) (lf 873787397950718084)) (node (lf 10330573015638421438472) (lf 15638241449) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 10920940892388331929608) (lf 3244363) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12953559197) (lf 11275321384) (lf 12953559197) (lf 12953559197))) (node (node (lf 40134926082057) (lf 1810525) (lf 16644833400) (lf 40134926082057)) (node (lf 12819095703) (lf 130857723101360) (lf 12819095703) (lf 12819095703)) (node (lf 16040468655) (lf 10201653272) (lf 16040468655) (lf 16040468655)) (node (lf 11806208975238779502624) (lf 126455917625396) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 11879456905) (lf 1876069) (lf 11879456905) (lf 11879456905)) (node (lf 1351717) (lf 16712007896) (lf 1351717) (lf 1351717)) (node (lf 12953460881) (lf 16644104312) (lf 12953460881) (lf 12953460881)) (node (lf 1035941177349128326) (lf 16643981370) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 99516071190661) (lf 66527500755045) (lf 99516071190661) (lf 99516071190661)) (node (lf 125905692565637) (lf 3408153) (lf 125905692565637) (lf 125905692565637)) (node (lf 12282282134) (lf 10469572636) (lf 12282282134) (lf 12282282134)) (node (lf 1958095) (lf 15436636262) (lf 1958095) (lf 1958095)))) (node (node (node (lf 10000375941) (lf 48933972287513) (lf 117661971955796) (lf 10000375941)) (node (lf 972865490711134356) (lf 1941733) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1044928033423917192) (lf 3539285) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12684992669) (lf 11543314476) (lf 12684992669) (lf 12684992669))) (node (node (lf 9961593105864873607174) (lf 15101304989) (lf 15301853284) (lf 9961593105864873607174)) (node (lf 35736342732825) (lf 991319) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040452263) (lf 12080701492) (lf 16040452263) (lf 16040452263)) (node (lf 1614019) (lf 12214403126) (lf 1614019) (lf 1614019))) (node (node (lf 84672462880915) (lf 130307766132901) (lf 84672462880915) (lf 84672462880915)) (node (lf 55528894341157) (lf 1810621) (lf 55528894341157) (lf 55528894341157)) (node (lf 169328817643540) (lf 105563317338136) (lf 169328817643540) (lf 169328817643540)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437))) (node (node (lf 1237015) (lf 66527500754985) (lf 1237015) (lf 1237015)) (node (lf 8412490009117514285188) (lf 3408169) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222026805) (lf 136349911810076) (lf 35738222026805) (lf 35738222026805)) (node (lf 1531274456747122708) (lf 1695816) (lf 1531274456747122708) (lf 1531274456747122708))))) (node (node (node (node (lf 1335429) (lf 120960574849172) (lf 16643981384) (lf 1335429)) (node (lf 118209782161559) (lf 15638257893) (lf 118209782161559) (lf 118209782161559)) (node (lf 127005875298467) (lf 3473717) (lf 127005875298467) (lf 127005875298467)) (node (lf 33539064438813) (lf 11274879016) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 1122439) (lf 123709622509721) (lf 15034138710) (lf 1122439)) (node (lf 50031738724379) (lf 15906676941) (lf 50031738724379) (lf 50031738724379)) (node (lf 58827831877675) (lf 3285391) (lf 58827831877675) (lf 58827831877675)) (node (lf 69823216705591) (lf 136350985551916) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1302663) (lf 123710025162911) (lf 1302663) (lf 1302663)) (node (lf 123705863905425) (lf 843863) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953460911) (lf 1695879) (lf 12953460911) (lf 12953460911)) (node (lf 125908377247941) (lf 126456051843126) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 46732801155093) (lf 1892455) (lf 46732801155093) (lf 46732801155093)) (node (lf 125906229436579) (lf 3457285) (lf 125906229436579) (lf 125906229436579)) (node (lf 12617949348) (lf 126454038577176) (lf 12617949348) (lf 12617949348)) (node (lf 15906480325) (lf 12885934144) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 1335443) (lf 118761685827734) (lf 1835215) (lf 1335443)) (node (lf 1253401) (lf 15638257833) (lf 1253401) (lf 1253401)) (node (lf 1384489) (lf 3440961) (lf 1384489) (lf 1384489)) (node (lf 106115557138589) (lf 125355600674856) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 40133315338245) (lf 136903762026649) (lf 14362329174) (lf 40133315338245)) (node (lf 12819112095) (lf 131407076245678) (lf 12819112095) (lf 12819112095)) (node (lf 8707709976289488486540) (lf 3219847) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 105565935485086) (lf 13893009460) (lf 105565935485086) (lf 105565935485086))) (node (node (lf 1695919) (lf 1013431976714698912) (lf 1695919) (lf 1695919)) (node (lf 11208532131) (lf 16712007896) (lf 11208532131) (lf 11208532131)) (node (lf 12953460909) (lf 15301927012) (lf 12953460909) (lf 12953460909)) (node (lf 1026932878448541828) (lf 14227767354) (lf 1026932878448541828) (lf 1026932878448541828))) (node (node (lf 99516339626131) (lf 130857454854342) (lf 99516339626131) (lf 99516339626131)) (node (lf 125905424130181) (lf 3211535) (lf 125905424130181) (lf 125905424130181)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 1712335) (lf 14362894422) (lf 1712335) (lf 1712335)))) (node (node (node (lf 78582687194285503361908741) (lf 48934106603545) (lf 16644694136) (lf 78582687194285503361908741)) (node (lf 88520954929301) (lf 136904835899561) (lf 88520954929301) (lf 88520954929301)) (node (lf 10920940892388331913224) (lf 3391829) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 103915996946589) (lf 98967589650476) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 684626317392527492) (lf 123709890928845) (lf 1835134) (lf 684626317392527492)) (node (lf 14966841503) (lf 129757943038128) (lf 14966841503) (lf 14966841503)) (node (lf 12819226795) (lf 10470088732) (lf 12819226795) (lf 12819226795)) (node (lf 106115624304816) (lf 136351522422836) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 14026940553) (lf 1603340847951945796) (lf 14026940553) (lf 14026940553)) (node (lf 29140078370853) (lf 16712007896) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084346957107568115856) (lf 1106046) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 99135754527523827993837576) (lf 1032250) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 117110136316053) (lf 57731273498697) (lf 117110136316053) (lf 117110136316053)) (node (lf 125906229436549) (lf 3424537) (lf 125906229436549) (lf 125906229436549)) (node (lf 1414164371881812010) (lf 117658213859356) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 15101206733) (lf 16643981379) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 11074183301) (lf 66526426767385) (lf 15034122324) (lf 11074183301)) (node (lf 972861642219094152) (lf 15906676909) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1044931881915957384) (lf 3514795) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 864795044384964764) (lf 13892943916) (lf 864795044384964764) (lf 864795044384964764))) (node (node (lf 1187975) (lf 14832804045) (lf 136354877866086) (lf 1187975)) (node (lf 123705863954585) (lf 991287) (lf 123705863954585) (lf 123705863954585)) (node (lf 35737416605737) (lf 12214919222) (lf 35737416605737) (lf 35737416605737)) (node (lf 1630403) (lf 13893025846) (lf 1630403) (lf 1630403))) (node (node (lf 1220629) (lf 129757943210180) (lf 1220629) (lf 1220629)) (node (lf 99517145063587) (lf 15839494332) (lf 99517145063587) (lf 99517145063587)) (node (lf 169328347742228) (lf 13087473688) (lf 169328347742228) (lf 169328347742228)) (node (lf 14027432133) (lf 117660629778496) (lf 14027432133) (lf 14027432133))) (node (node (lf 47832447000599) (lf 57731273269289) (lf 47832447000599) (lf 47832447000599)) (node (lf 8412526040113757855876) (lf 3424553) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738222026797) (lf 10470015004) (lf 35738222026797) (lf 35738222026797)) (node (lf 1531272257522401300) (lf 14362001480) (lf 1531272257522401300) (lf 1531272257522401300))))))
set_option maxRecDepth 524288 in
private def p1856964 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6cc20d83fb0106109418a81db07ae0d5c06d8489060e0ba4191845305b610dc0fb822d0342093410182050156025c22b80bf0382067c0a1824b04ea0adc15a820f04d21102063c3fb0836020c2128315018e0b6c22940c788360fec0418425062a076c1ab843703ee08b40d0824d040a025c05f80c704960a3c0ea820e80ef106c1fd8083084a0c5403b8205045a10da0d1c083084a0fec20d81db0502068c0e3843c857b0fec20d81db0106109418a84370172061415dc22b0437110c11082ba83470fec20d81db04e60a0424b843c834308b40c2c25303be080a08ac2e90601020e04184088223003c02d844f02ea04ec0b9408b865a0bfa041c3fb0836076c045843d054e06141eb82fd0886086c18d817b0322066c0cc83e706fe0ea422e8395050a04fc08882e5061e020c1b58065017a00d40da81a3012a06841e582f902e20ba408083010229020e0c2831b03220f9c1fd841b03b60bf422182dd03360dfc0418437057a10bc0fb832085770af42174111850a0442041c185063606641d4819107ce0fec20d81db011610f415382fd088605ec16e845d072a04fc142843703ee020c18782e502230bfc15d811108820354185c28704c1020e1eb841b06ae0fec0da81a303420f2c0b9808701060214185824b02d602641264321817202f4129822706d50c6e1fd841b03b6022c21e82a709210bf604583130879022e045828105061114221408b8116110c18d82d08117022c1ca821b0386061422380d508b6124c0c8819907ce0ea419082e305fa0442249c05f02d2061222dc4a104b5111e04583950436070c1fd841b03b6116c0c2805f02d5022e18d818507f6106c1ab82bb057e0af422083cb085e04140ba81710112022c223431b83860614139831b0886086c2538493032206641f383a9095a0b8c17e84ab022212a41ca4111827e045c08882bf057a00d408083cb085e12541b544ad830a09cc19084ab81aa05aa249c3fb0836076c1508492894f129c22184a985760a3c22044a780be09cc1fd841b03b60e5422dc2a1030a124c22d84a186460ba418c81fe88b706641d480d904b50c86190825a862f116c18b446b86620bf218dc2d3030a0c6c19182e90632129c02f816903360dfc03284a106d50c6e0c2831b01aa11ac1d480d9088b112c1ca431b84e60bae0e1825a85c3021c107418587f6106c0ed82a107ae0fec20d81db07720614221831f05c210f4175806900ce0dfc1b5844505be06741d480dd02b60c1c17483230812070c18d84a1059d0c6e1d480dd04e6096a175c3d707f6106c0ed83b9030a110c18f815d06120bac18d82e1087a0b4c253c213081212960e181fe894308c421b42e1830a110c1dc82e100ce0dac243843685c30ee4250815b030a0b8422144a384520b4a170c30905d60c6c2048293059e0b8410981fe8943061422180d5093f0a4c130449d843a00d404a448784620b4a229c3fb0836121a0c2c18505761102156c08702e506160c282ad07710b860e081c308a50ab620483d7057e0f2c24e83e7055a09cc143843d03860b8406d828f07290ab615e842f07f6106c0ed8357055a0a04142843d072a0a9c130810501c203bc00a849b811205d223fc06703fd0ab610d83fb083611141eb849b055a10f40e182e101ba0ea40ce82de85c311fc24442ad857a10bc1fd841b03b60f5c130825f01aa07040ef848906120bac18d81ff00ce0dac15982ad05c112761fd841b088a0654243449b87ae0fec20d81db05360a9c155831f087a0ea40e180dd0892095a0c2c3b907ae0fec20d81db06fe0614034815d06120bac18d82bb0882102410d81ff0382070c21e82a709330a1c12f4497854e097a242c3fb08361212229c25f08790c7e20d83fb02f606140c1837f0752111415582de85f70c7c17d4447888e047408d813300aa0142170c41b06ae0fec21b82e108ae089c12941558306114a00dc15501de0474130826303ce006c0e64457817e115a24ac08702e9124e20d83fb092310dc247c2e105bd040e13c810302211236081827f022503fe24381e503b503ee07d800701fd03d6058805900a1039607a80e50029122e10181c703b5055607781cb04c505160428050818f031c0a282b6828f05540a38050891305f40ad448785be121615081da889311240ad4483876e036c21d42d785320b5a037c06f02d1058e12d832305d20c1c0b1447583320a8c16f414b829611d2066c24d04a602c406641a3834606d213ac27504b512060af847f8892096a23ec32306520c62057c0af00a105160a2805086630cc4190447b81be059a23cc29d04c111de18a82de88eb0a8c15b4473832205a2238c06b02d111be0c982de88db06340b3446b8332059a1f6c3ed00290cbe1a4840b00a1047e0a8811e86270a4c16842ef84460b4a0ecc03d03b20bbc197831288d305c40ba80b50119119e2028465851a0b3a231c22b08c308e4102445f85120b4222ec0ed052a0982185c0e701ee0052176c2ed0615116e19882f488b304ac1844457818e014222ac0d504c1114e06b815a853f0a7c130412b85d60c6a068c131025e0344095422f845e0b4a228c191036d113e00a810d00b605d2226c005001e03f2225c29905a11126183832b86520c8a18ac23f03b50b8611d81da800300040ec82e106560c52223c0df01d60052222c24303b5) (ReplayFast.packedGroup 6 0xefc02282d3075e103c19c83fd017e104403b82310816046c1b0404f867207d40f7804d05660a341648412808b0134027804503de07d415a8157033208da05fc33903ea07bc0268293056502660c88167066a05a2026c04d067101f606481a2809b04041a7829b05460e7c16882b1051a104c1fe80e502aa0b6c169821304aa043c0f8804f009a07cc0b38169003e03f4067817102ea06bc04c81bb06c2023405c8035041601f420582f5066202fa0aac413059a0ebc12c832505da05540e940e5851a104c1cf81b1079a03941d7818305e503961cf80e5027e11441ed40e5877e03941cf423782ce03c40718169022208da1a7c34f07110d7e0c88166869f112c19cc4170572106a179c0db08920962140c2c3076107f603381fc81030a0411e83c2807b00f4179808081a702d40b880d3026e06ba045c08b0671045e1418116868308c416b40af805202ba070c28b01c104460028110817f09dc05f433b853a1262173c39f05cd0b2e20b82ca837f00ac0df41a1805a06820e9c34107a902460c8833a80fb06440b4817500be01f4048411d805211a2077c02d03a500de07780370239090e0ca824305bd02ce05981ae816b05d405a8170805300a40158174869b03ac0b6434b83220f540d283e481ff0a7407f826484df0884230426d820e05d20dfc26d0341046e141826e81df046c02a811c81c303bc07081bf04e1073e1108239039d0a9e20b82a705950c3620b830c8363013402781b08693039c0b34187830e05e21a3c2b900b10d16111820484df070c137434186820f4a12cc0db04b10d0e14882d083f711f40fd4341868201dc1e7426f80ce09ba1a0c083012e0b0c1e8433d81da0cda19dc29d01fe097a19cc30f03690cde14a847882bb11640ae420b8446082a19ac01f00f509be06d8480839f080c1028021039d05160a6817102e604240a240e581b2039209ec14f031a06ea085c27104de04f408542cf844a0b3a18bc1ff062e024a199c065017a127210bc21703fd03ce079846c865b0644196432783760c9c0dc42ff85420aee20582ba85c70b7c150811386c200241714101853a0bfa05dc101022500ce01980bb01290bfe20882a10026002417f42e386c20b8a196c2df05420ca61c48009002600441284327835a051a188c2c308590aee00482ba8203040403e817484f30b0402c4071837606e40d68070833f035c0cf425984f209620ebc1c303ae096c198831086470c64195825a860b0a8c182428185be0a841404321854e0bf61d782fc863f05c40ba80b5011b016c046431b817a0de2140c3bf00260024008828085d70a0c1754315882e0b7c186c2a10597002416542e5882e0aac1724305873e0a84173c00905cd0c06151846e85ff004412b42fd80260044004827a85f3019c0ae42f7844a1192178c0e302cd0aae16f82ab00110ba614682d085cf0044009824a85cb0b7c15582ca85c7004c00882ae8577004c15d42cb8026004414242bd85a60e9a131c28904c609840f381cc824b04940bb411781b2045a15dc011057504460058110802b0d3400a42af866a0aba142c35505090a0619f828084fb0d0413e427b867a09ea15dc34907d909d61a5827484d70d441354269866e09a212bc34f04ad094619c825084970cec1254249868a09220edc34703b506fe01681be83a707c40e941a183e2068211bc347046d076e1a181da8027004c0ed40098012076a008c01103b500561f88014855f0d7c00a428587f20052140c3bb002909f61ec801484f70eb400a427587de0052135c3f5002909a61b9801484af0fcc00a4251870a0052125c39b002909261f48014846f0fac00a41bf837e00520dec1bd0029005e19482e7002d044600881108037002400d40ff837a03fa0c2c23703090206012808081eb07cc07a41cd837a073201bc027006d0236014808c821b00ac086410b8056042a116c1f30491073e0de81ce843f07cc12541d3837e074a0eac1f5055d06860df81d48137009c04d403d834200f210dc333061907ae044817283c3094c1278227049507260f581ed025d06ae0f081eb0569068e0f981ef04a1068619382f0833f036c1d2414d835a06ac028414b81ba035c1c7414382860a1413d839082870e1c13e84048283110416483ca825310bc16583ca8137014c00c809b006d040e0ae845903f9039613c810308d60962063c17d02b902be0ba8173027602ba05fc1c304ad025e11282d280e305340a0805080db0cb417b405988360fec0418425062a10dc02c843d0576122a02cc43708360fec0418425062a016410284630435016604b805905a6110a02cc3570106109402f809708360fec036848508ee076c18a8437030a02ac02c8203039201e402d81df049a02c4125820f03aa070420483b907ae0c7c1b582bd043e068c0ae8305060e0b8c17482f50646025401a839504b603741d4828f0295016621b806d08360fec0418425062a076c1ab82a103ee123c0c8819b0332025c1018205030a03340e4807102ca010c02c801502520adc15a80d304d60aba04bc083084a0aec21b407784560b4a039c1df056d01b620d83fb0106109418a81db00da0f9c21b80c9034101b60418425036601b421e8097045e110a036c07708360fec0418425062a076c1ab82a7038e11dc103826500e601b4072819e812f01dc1dc80c7072a)) (q (ReplayFast.packedGroup 6 0x6c02640e380360d6a026c2c1058a038c1db836900ae10fc1e481030099038e174814709460372070c1a503a5037e13b81068103063c040409d821e0272068c239026d02d610a84a480cf004400480e0809f0e040cb806f01a2059a00cc17102ea02d402d8067009e066c0d7807b0266006408c40ab81560c52068c0d101d2037c075824a81a30e0407880e304a100f606a8166804b009401e40b3851e0752044c245039207b40d5813901a101760b580eb01be019c0a280890936017409d80b281ef03dc0b6406180c205740854143854204ba094c47b025205062388014826b02c4116412980ea0d32085c06103fd039e07380f70509027e1748432800f0a24003409d828610fc13f8406800f042c1388007019e098a035c3a503860e72029c00903990136043804d04da01aa026c087013e0274029804c820f070c0fd825a814308b4108406b80d601d4142406781be03ac142404f88f605a4027816680af0c44221405580360a041dc401b868e006a027c01f0509006e00d814b06d2013c22182c505860f24216808700aa0d54062806702e50156027814b00360da422182c3058a0f242168103010e0d540b980a1035a019c02a80570376083416e805180a208b2081c227086902460838270809f013c048844301eb0b141e44091820603d417b80908207050416082c5078d03d621b82c50785024609482c505860f02027c01b009e0244221836905820b0c21f842d020a1252048c0f5068203d400d81470122053207ac0f5020608a4043820f05aa0a440d0410380360d9207ac34301b9013e0a583e5072605542218159009e03d421d848302b60c1c195810308460bac203410388860b0c21681030506101a07ac01b06d20b0c2168227058210fc1aa815f053a0cec143830b0046073411d81f7056e094c12682b3026a03d20afc23902af03ec1014155829610d20a6c36b05860d8a0a5c2d105a6052c114828d01b9052e168801b051a051a06ec0dd05820b0c215414786d60b041b3414583d60a1209bc23f025d040e11c8221020504be00880090026005207fc00901f103ee0e581c703b6004400981bc81cb0044009800904d50386009824881bb1104163842e81b70b1c1f140d38296067c1c0409185220b3a022c0450121031e02280fe80e3011403840bf808a0512057c045064d0026022800880230114008407d808a0aaa009c0450025019e022814c80a301140f0404d808a02ba01bc045028d008602280508037016416282b9006e0f24160843f00fa0e4c08282c3085a023c010806701a6101c10e849b003610ec026831d05da031c1f281d3017e058406e80da817f05ec0c180bf074d031e0108037057201f41c982c1087e0b0c21682c50792101c10e808f020a126c00d843b009a0c741768067018e074a00dc28b0035008616282b9006e0f24160843f00fa0e4c08282c3085a023c0ac842301a6088411c820309360b2c0e3802081a70ae421a803781a60b0c160803708560894219403781a601f41618037044a0d0c1c540378686039200dc0e1003600da072c07d0719034e03e82c108ca0b5c1c8407d81a60ae4072843b02b2120c161807d085a101c07d82830206088421a41038406081402f81c10901034e03e82c305820ba406940fb847210d2072c2b901ca0b0421f807d0676071c16540e580fa0b0c160845f01a70bbc215407d8582034c03e40bb8176024a069c2e908420c4c21c811b080901f615c8423086a0ae403e83e501a6036e1d38193017d034e03380d702be0ae408140bf85ca02ae11d82ca80fb02fc16182c101a602ac2158433059e01f4149843880fb0b0416180ab00fa10cc21582cf04e6089406d815f060e0cac12d81c10406108408d846680fb017c033807c81570b0c055846501ca109c115841d07fe046c19d842881cb0894111841f0802046c19d843081570704232821301560894111841f0802019c23f811b063a10c4176828905f2057c0c480d5053e0e8a055c04504260b0c213822b083a0ffc033847f02360c7421482ed05f2057c0bd80d501fd01e6235825a804309bc0e7802103ce061403c80ab05bd034e05f81b3021e0b0c16282c10572023c0ac8435087e10b41e480e502aa108c137820301a6022424d820d02e6042412381ae81a700841428079020e05c405a81af0596034c09b813303ce071c0f480fb033a04ba0aac2b9009e0ae417c8103861204ac08181c108fe087420341038572040c21d811b080d040e15c82c1067610fa072c2b9058610b4160843f086a084c1108423080e046c21d804f05f20c24095847f03820cea05fc2b9046a039410980bf086a08e411e842302aa0df205fc213046a0b0c16081570866109c111841f0802019c0fe810302360c740c4843105da02fc1d14157842608d41158225047a10741bb815580ce0552072c0e5046a08ec11c823d05820ae4165846708ca10841bd8067043a05560c5810281cb0b0415c843308ca10d205fc28902be0aa422a407d88560d14210404f82fa074a026c1c308fd011619c804507b6103c0268361046201f2026c33903ea07bc026804507b60acc1fe828d0826103c04b840d03a20a641c480bf08220ad40a7839f01b209cc01a821900ee075c2054045867201340f781f5008a0a64159404583660ce402681ef03ea0e24159828d009e) (ReplayFast.packedGroup 6 0x2041b8401780420f740c882ff002d0086025842480170244049800a802f026415d401381e20b1c050841c801f063c01e8020800f063c037400186260002002c2cd00b20064041400380960ae41f24001800600041a383e48007012c02c400180b20b0400b80010022004c00180ee800300c4007810f00da00b400b80d500b205ec0ca8193015e07741a381d308460e9c1db837d00d205841818307043600141e481a702f2101c0528000800b01b40168347076e005c06a817b032a0df4211806902c20c2417d8193001e043c057800505ba0a740038407004e0da424e80b900ba00dc00a808d0129009e01380c5008201c40288014800f0d1c01780cf000e0b1c216402f80da00b41a383b7002e03540bd819506fa108c0348161060e045418482fb001e0da40348407013a087401a80ba800f0ab40d68006801f00b4017801b07050016002800f01f100be01d80328003025c1a983f702f205dc09280a3014e048c093804d000200e40e2802e80770a7414a815100e6097a019c29d002e0044009832900060a5412f4031853a0262016c059057201140c8801701da016407380f502d20374016402580b6004200bc255020201b400b826505be07940294017802e0b6c24f4017866e0d1c0e9808700b200640368423054e0b2c1f2839304ca09840e081df03ca101c00b81a9034e0f241808315013e0e9c0bd837d01ae01a40b0830905f604ac012808506d1009604b8069043a00d410b803300c2009200bc0b5068e0b2c1538265080e07040ee808700da0cdc1c980590846074c063809700320f941a983f7032a064c1be83a700d2035c0b08303060e086c0c38177024a029c0528127000200ec0188016810f0d1c043835f068e016400c80aa810f0c8424f83b6810b01fc0598085010e02c2059c17302ea06b40df80b2816b05ec06340b3800e02c610f801480db095407d806d02020992036c06d04ba02c411f82df016603ec058823f040e01640b282b901d502ce149806c816303ec058806d04ba01640088013009609f400d82fd0322034416f40b1803e002411f8206815f004c07f40ad82a206da050c04705a5026602d82de812f09e404b4089843e02c4044409788320ae40788414802b093c00a409584a60052049c0cb00290246060801480ff032400a407183f2005202ec1f70029016e11d801480ab08f400a404984620052023c225002900fe1158014807b030c00a402b890e0052012c095012602b4012401580aa00541f08019086d005602a843501e2015421a801b076600ac00a8431032204a41c68049046a00fc169822f0426107c03884010746036406f402b80aa10d4169803f06f20d9403f841f00ca084c024823500360ecc02a843503221004168827300560a5c21881c304020c64195803d04b500ae00d83b30322059c03f8055086a006c1d98233008e00fc024801f00f6016c0158071089900ae0c8802b00ba04d41168089816e06e203fc0d1009101d60c8816708e6007c22680fd01660262038c1910546053c044404980360ecc0c88102802b006c1d9819108e20d2400a804901ed015615c84368093006c1d980750281011e00d8473076500fe0a18243025d008e04b83b28007000c011403780060242014c00300e1009e00180be8043000c057400d800600da005c0030041001e1708087044e0282001c00b0006003400a80b500520124023803f001a000c00580cd04260894115823104ea0cbc12482af00fe015413e802704a2001c01a82570386046c18b827b00be0194134818f02d1033605a80290592038205ac0cd06a9010e133804280bb099c02e4091812202d204ec267013903c617480b481df0cec05a40e5868602d205fc0bf0169038623280b481bb099c08840db821202d2067c267034100b614380b48057117c05a4007819a0d54014816f005a043c164800706a1009e066800d0006002c013827d00320d5a013c0cd06aa0a640158027023d01b614e806c819b0afc014c029067d02f605b821e816b02d400d83b4816b110405a8191017900be0178016817b10cc05e82df0542039205ec23b01c902d602583e28167033c177811c8157020c1f2409f832a031a03cc1c3050601e4246408d841203ba041c08307c1022e19180b48107025c1ef82e901b5010e021831e80ef006402a842480db03ec12f405d83420842021c0430219015e074816680ab012c041404d87ee0d4c20a82cb03ba0762025c2b90031010e18f804b027602340b9401980aa03ac02a843500aa02ac02b8055080e01340bd834b0332066c1d3837d017a006419e8393027e06d4187806d0666108c11c822102ad006602a804d03360df405e8199074e074c1a58057080e023c0d9843b00ee0e4c00c8239044209bc0e78203030a05940fb81e7013603340218153024202cc15a401980aa0134203834b03a606641d3819b06fa02f421d80770726015c04781b305820b1421f83c9020a006402e4077806a022a02bc05700ab112c02a8076811705fc04540778582027a02ac0970626038402681d300aa03740788077080103c606e80f1071a00d4083831b08620de40c0808b0746034423a41078482066c081c14305bd03c603b80dd811e03c4119846501b9022e09f808b022d03c6174809701b903ae00d83b681230a1c185825f0122008e01181bc809b))) (q (q (ReplayFast.packedGroup 4 0x5a2014c2d3000a028401f804900520f041de803708e500a60028031014205a4029802880030174041803102d20284005800108520e3c20180390066010c169403980fe014201bc05d0106010c01c800b806200dc05680410376002c04d813b023100e6027801100b60ca2008c0310096011403d80390021010e023810f005200c40b380d5009a005c02f82d104e603c416483c5005f070c0454029806200540148043005e0c7a02ec2cd006601da02bc12d00e90056178801480a7015c00a402980520052028c13d002901360798014809701f400a404588de0052020c149002900ee098801480730a9400a403781d20052018c18d002900be06d800a805b0dac025835d005a038c0c882e2805b016c089402381e2008c16383b0803f053c00a4019806a01e2006c1b7037202440064015802a0ae41d44015874e0af401f83a1008e00dc00c8031073a00b41c0802f011e000416d82d9074a0b9c08d81e3072e05a40b38089003e113400a803d00f500de1d3801900620e740168381005e00041d282e7013206441cb811b074200ce01f82d280630e9c00c8305057a00fc1d0839d005e00041d2806b05ce09dc04c824302f606441b7839700c6112c0698162805f0e9c0158358805b03941d34019873200641d4402780ba02f400a40218756) (ReplayFast.packedGroup 3 0x2402e8083007e004c003802b000200b40878255023600140114001800e0a0c004803f0026011c015802d01e2046c03280230002036400c802f0781002601f8013001201740418007001e00ac01680f10236008c010800101b20062007c10f04aa00ac016811b0046000400780568017112c163838a80130174041844b06da015400d832d0045001e18980f1058210f2002c0a9000200ac02b400185a600fc00b804900520014018801501420004019800b001200dc1b1838b01e200d4003807904ea007c18280d5003a00ea004c005006600c400a80070492012c02d8008800f0014024803f000e009400840338062)) (q (ReplayFast.packedGroup 1 0x141de82c508110016003800104aa017404182d30896011c0048375000a006c0114009807a065402a800d004e019a000c2d30002011c00580f08003) (ReplayFast.packedGroup 0 0x590002000c0008347061a0b2c04c81910036008c1db40018002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1856964 : (runProg 5 (evenMask 217) (s1856964,get4 s1856964 0) p1856964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h59 h92 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1856964 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2143 u58 58),(R (R Z4107 u48 48) u100 100),(R (R u1 Z18 1) u5 5)⟩,⟨Z519,Z2661,Z519,Z519⟩,⟨Z917,Z3512,Z917,Z917⟩,⟨Z1503,Z3980,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z70 65),Z2250,Z4135,(R u65 Z70 65)⟩,⟨(R Z597 u92 92),(R u126 (R u120 Z2793 120) 126),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1022 u92 92),Z3776,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1553,Z4008,Z1553,Z1553⟩⟩,⟨⟨(R u71 Z320 71),(R u126 Z2374 126),(R Z4161 u127 127),(R u71 Z320 71)⟩,⟨Z794,(R u59 (R u57 Z3010 57) 59),Z794,Z794⟩,⟨Z1210,Z3910,Z1210,Z1210⟩,⟨Z1712,Z4042,Z1712,Z1712⟩⟩,⟨⟨Z450,(R (R Z2589 u113 113) u122 122),Z450,Z450⟩,⟨Z894,Z3321,Z894,Z894⟩,⟨(R (R Z1313 u25 25) u58 58),Z3950,(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 Z1933 101),(R Z4072 u48 48),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2201,(R (R Z4113 u100 100) u127 127),(R u65 Z23 65)⟩,⟨Z535,Z2675,Z535,Z535⟩,⟨Z961,Z3569,Z961,Z961⟩,⟨Z1511,Z3989,Z1511,Z1511⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2259,Z4141,(R u71 (R u65 Z125 65) 71)⟩,⟨Z652,(R u126 Z2797 126),Z652,Z652⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z3830,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z1568,(R Z4016 u127 127),Z1568,Z1568⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z2432 u109 109) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z803,(R u59 (R u57 Z3014 57) 59),Z803,Z803⟩,⟨Z1219,Z3922,Z1219,Z1219⟩,⟨Z1756,Z4047,Z1756,Z1756⟩⟩,⟨⟨Z459,Z2626,Z459,Z459⟩,⟨Z901,Z3335,Z901,Z901⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3957,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1938 101),(R Z4080 u100 100),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2222 u105 105) u123 123),Z4121,(R u65 Z32 65)⟩,⟨Z568,Z2682,Z568,Z568⟩,⟨(R Z992 u28 28),Z3653,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u126 Z1539 126),Z3994,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨Z157,Z2268,(R Z4147 u48 48),Z157⟩,⟨(R u71 Z740 71),(R u120 Z2898 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1128,Z3875,Z1128,Z1128⟩,⟨(R (R Z1605 u93 93) u127 127),Z4026,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2486 u128 128),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u65 Z843 65),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z1226 120),Z3930,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1773,(R Z4057 u93 93),Z1773,Z1773⟩⟩,⟨⟨Z476,(R (R Z2644 u113 113) u123 123),Z476,Z476⟩,⟨Z907,Z3386,Z907,Z907⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3963,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4090 u48 48),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2232,(R Z4130 u127 127),(R u65 Z63 65)⟩,⟨Z576,(R u120 Z2691 120),Z576,Z576⟩,⟨(R Z1017 u92 92),Z3712,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u126 Z1544 126),Z4002,(R u126 Z1544 126),(R u126 Z1544 126)⟩⟩,⟨⟨Z261,(R u126 Z2367 126),Z4153,Z261⟩,⟨Z758,(R u59 (R u57 Z3000 57) 59),Z758,Z758⟩,⟨(R u71 Z1171 71),Z3900,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z4033 u127 127),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2563 u49 49) u58 58),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z877,(R u126 (R u125 Z3192 125) 126),Z877,Z877⟩,⟨Z1288,Z3941,Z1288,Z1288⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4066,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z487,Z2651,Z487,Z487⟩,⟨Z911,Z3436,Z911,Z911⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z3973 u48 48),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z2052,Z4098,Z2052,Z2052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2164 u105 105) u122 122),(R Z4108 u100 100),(R u65 Z19 65)⟩,⟨Z522,Z2663,Z522,Z522⟩,⟨Z926,Z3563,Z926,Z926⟩,⟨Z1505,Z3981,Z1505,Z1505⟩⟩,⟨⟨(R u65 Z71 65),Z2252,Z4137,(R u65 Z71 65)⟩,⟨Z602,(R u126 (R u120 Z2794 120) 126),Z602,Z602⟩,⟨Z1025,Z3780,Z1025,Z1025⟩,⟨Z1554,(R Z4010 u48 48),Z1554,Z1554⟩⟩,⟨⟨(R u71 Z321 71),(R u126 Z2375 126),(R Z4166 u127 127),(R u71 Z321 71)⟩,⟨Z800,(R u59 (R u57 Z3011 57) 59),Z800,Z800⟩,⟨(R u120 Z1212 120),Z3914,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1726,(R Z4043 u48 48),Z1726,Z1726⟩⟩,⟨⟨Z452,(R (R Z2591 u113 113) u122 122),Z452,Z452⟩,⟨Z895,Z3331,Z895,Z895⟩,⟨(R (R Z1314 u28 28) u58 58),Z3952,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 Z1934 101),Z4074,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2217 u105 105) u123 123),Z4115,(R u65 Z25 65)⟩,⟨Z538,Z2677,Z538,Z538⟩,⟨Z964,Z3570,Z964,Z964⟩,⟨Z1512,Z3991,Z1512,Z1512⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2261,Z4142,(R u71 (R u65 Z126 65) 71)⟩,⟨Z690,(R u126 Z2799 126),Z690,Z690⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z3854,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z1584,Z4017,Z1584,Z1584⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2434 u109 109) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z804,(R u59 (R u57 Z3015 57) 59),Z804,Z804⟩,⟨(R u120 Z1221 120),Z3924,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1758,(R Z4049 u127 127),Z1758,Z1758⟩⟩,⟨⟨Z469,Z2627,Z469,Z469⟩,⟨Z904,Z3337,Z904,Z904⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z3959 u127 127),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1939 101),Z4084,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2223,Z4123,(R u65 Z33 65)⟩,⟨(R Z570 u28 28),(R u120 Z2684 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z994 u28 28),Z3663,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u126 Z1541 126),Z3996,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨Z158,(R Z2271 u100 100),(R Z4148 u48 48),Z158⟩,⟨(R u71 Z745 71),(R (R u120 Z2906 120) u128 128),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1163 71),Z3881,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1606,(R Z4027 u48 48),Z1606,Z1606⟩⟩,⟨⟨(R u71 Z365 71),(R Z2487 u128 128),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u120 Z1227 120),Z3933,(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R Z1813 u100 100),(R (R Z4058 u48 48) u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨Z479,Z2647,Z479,Z479⟩,⟨Z908,Z3427,Z908,Z908⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3967,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4092,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2237,(R Z4131 u127 127),(R u65 Z65 65)⟩,⟨Z583,Z2753,Z583,Z583⟩,⟨(R Z1018 u92 92),Z3713,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u126 Z1545 126),Z4004,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z264,(R u126 Z2369 126),Z4155,Z264⟩,⟨Z769,(R u59 (R u57 Z3001 57) 59),Z769,Z769⟩,⟨(R u71 Z1172 71),Z3902,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1658 u92 92) u128 128),Z4037,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2565 u49 49) u58 58),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z879,(R u126 (R u125 Z3193 125) 126),Z879,Z879⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3942,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z4069,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117)⟩⟩,⟨⟨Z488,Z2655,Z488,Z488⟩,⟨Z912,Z3437,Z912,Z912⟩,⟨Z1500,Z3975,Z1500,Z1500⟩,⟨(R (R Z2138 u41 41) u58 58),(R Z4102 u127 127),(R (R Z2138 u41 41) u58 58),(R (R Z2138 u41 41) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2166 u105 105) u122 122),(R Z4109 u100 100),(R u65 Z21 65)⟩,⟨Z525,Z2667,Z525,Z525⟩,⟨Z952,Z3564,Z952,Z952⟩,⟨Z1506,Z3986,Z1506,Z1506⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2255,(R Z4139 u127 127),(R u7 (R u1 Z99 1) 7)⟩,⟨Z605,(R u120 Z2795 120),Z605,Z605⟩,⟨Z1028,Z3783,Z1028,Z1028⟩,⟨Z1557,Z4011,Z1557,Z1557⟩⟩,⟨⟨(R u71 Z322 71),(R Z2377 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z801,(R u59 (R u57 Z3012 57) 59),Z801,Z801⟩,⟨(R u120 Z1215 120),(R Z3916 u100 100),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1727,Z4044,Z1727,Z1727⟩⟩,⟨⟨Z453,(R (R Z2592 u113 113) u122 122),Z453,Z453⟩,⟨Z897,Z3333,Z897,Z897⟩,⟨Z1331,(R Z3953 u48 48),Z1331,Z1331⟩,⟨(R u101 Z1936 101),Z4076,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2219 u105 105) u123 123),Z4117,(R u65 Z26 65)⟩,⟨Z541,(R u120 Z2678 120),Z541,Z541⟩,⟨Z966,Z3589,Z966,Z966⟩,⟨Z1537,(R Z3992 u48 48),Z1537,Z1537⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2262,Z4144,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z710 7),(R u120 Z2839 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1076,Z3861,Z1076,Z1076⟩,⟨Z1585,Z4021,Z1585,Z1585⟩⟩,⟨⟨(R u71 Z331 71),(R Z2482 u128 128),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z805,Z3052,Z805,Z805⟩,⟨Z1222,(R Z3926 u48 48),Z1222,Z1222⟩,⟨(R Z1760 u100 100),(R Z4055 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩,⟨⟨Z470,Z2630,Z470,Z470⟩,⟨Z905,Z3339,Z905,Z905⟩,⟨(R (R Z1340 u92 92) u122 122),Z3960,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u101 Z1940 101),Z4086,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2225,Z4126,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z572 u28 28),(R u120 Z2686 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z995 u28 28),Z3665,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u126 Z1542 126),(R Z3998 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨Z161,Z2329,(R Z4150 u48 48),Z161⟩,⟨(R u71 Z748 71),(R (R u120 Z2909 120) u128 128),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z1165 71),Z3896,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1627 u28 28),Z4029,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩,⟨⟨(R u71 Z366 71),Z2541,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z864,(R (R (R Z3102 u92 92) u122 122) u123 123),Z864,Z864⟩,⟨(R u120 Z1228 120),Z3934,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1814 u100 100),(R Z4062 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z480,Z2649,Z480,Z480⟩,⟨Z909,Z3433,Z909,Z909⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z3968 u100 100),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z4094,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2238,Z4132,(R u65 Z66 65)⟩,⟨(R Z595 u92 92),(R u126 (R u120 Z2790 120) 126),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1020 u92 92),Z3715,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u126 Z1546 126),(R Z4005 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u126 Z2371 126),(R Z4157 u127 127),(R u7 (R Z317 u5 5) 7)⟩,⟨Z770,(R u59 (R u57 Z3002 57) 59),Z770,Z770⟩,⟨(R u71 Z1174 71),Z3904,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4038 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z2580,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z882,(R u126 (R u125 Z3194 125) 126),Z882,Z882⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3945,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1905,Z4070,Z1905,Z1905⟩⟩,⟨⟨Z493,Z2656,Z493,Z493⟩,⟨Z913,Z3509,Z913,Z913⟩,⟨Z1501,Z3977,Z1501,Z1501⟩,⟨(R (R Z2140 u41 41) u58 58),(R Z4104 u100 100),(R (R Z2140 u41 41) u58 58),(R (R Z2140 u41 41) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2168 u105 105) u122 122),(R Z4111 u100 100),(R u65 Z22 65)⟩,⟨Z529,(R u120 Z2674 120),Z529,Z529⟩,⟨Z958,Z3568,Z958,Z958⟩,⟨Z1508,(R Z3987 u100 100),Z1508,Z1508⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2256,(R Z4140 u48 48),(R u71 (R u65 Z115 65) 71)⟩,⟨Z609,(R u126 Z2796 126),Z609,Z609⟩,⟨Z1032,Z3823,Z1032,Z1032⟩,⟨Z1566,Z4014,Z1566,Z1566⟩⟩,⟨⟨(R u71 Z327 71),Z2415,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z802,(R u59 (R u57 Z3013 57) 59),Z802,Z802⟩,⟨(R u120 Z1217 120),Z3920,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1755,Z4045,Z1755,Z1755⟩⟩,⟨⟨Z456,Z2594,Z456,Z456⟩,⟨Z899,Z3334,Z899,Z899⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3955,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1937 101),(R Z4078 u127 127),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2220 u105 105) u123 123),(R Z4119 u48 48),(R u65 Z31 65)⟩,⟨Z546,(R u120 Z2680 120),Z546,Z546⟩,⟨Z970,Z3616,Z970,Z970⟩,⟨Z1538,Z3993,Z1538,Z1538⟩⟩,⟨⟨Z154,Z2265,(R Z4146 u127 127),Z154⟩,⟨(R u71 Z739 71),(R (R Z2858 u117 117) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1126,Z3868,Z1126,Z1126⟩,⟨(R (R Z1603 u93 93) u127 127),Z4024,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z2485 u128 128),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z840 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 Z1223 120),Z3928,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z1761 u100 100),(R Z4056 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩,⟨⟨Z472,(R (R Z2641 u113 113) u123 123),Z472,Z472⟩,⟨Z906,Z3384,Z906,Z906⟩,⟨Z1341,Z3961,Z1341,Z1341⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4088,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨Z61,Z2227,Z4127,Z61⟩,⟨Z573,Z2688,Z573,Z573⟩,⟨(R Z996 u28 28),Z3708,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1543,Z3999,Z1543,Z1543⟩⟩,⟨⟨(R Z189 u100 100),Z2366,(R (R Z4152 u48 48) u127 127),(R Z189 u100 100)⟩,⟨(R u71 Z751 71),(R (R u120 Z2911 120) u128 128),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),Z3898,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1654 u92 92) u128 128),Z4031,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2562 u49 49) u58 58),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z875,(R (R (R Z3104 u92 92) u122 122) u128 128),Z875,Z875⟩,⟨Z1229,(R Z3938 u127 127),Z1229,Z1229⟩,⟨Z1842,(R (R Z4064 u93 93) u127 127),Z1842,Z1842⟩⟩,⟨⟨Z482,Z2650,Z482,Z482⟩,⟨Z910,Z3434,Z910,Z910⟩,⟨(R (R Z1469 u25 25) u61 61),Z3972,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u120 Z2051 120),Z4097,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2243,(R Z4133 u48 48),(R u65 Z69 65)⟩,⟨(R Z596 u92 92),(R u120 Z2792 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1021 u92 92),Z3763,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1547 u93 93),Z4007,(R Z1547 u93 93),(R Z1547 u93 93)⟩⟩,⟨⟨(R u71 Z319 71),(R u126 Z2372 126),Z4159,(R u71 Z319 71)⟩,⟨Z791,(R u59 (R u57 Z3003 57) 59),Z791,Z791⟩,⟨Z1193,Z3906,Z1193,Z1193⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4040,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z440,(R (R Z2588 u113 113) u122 122),Z440,Z440⟩,⟨Z892,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z892,Z892⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3947,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u101 Z1932 101),Z4071,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z503,Z2657,Z503,Z503⟩,⟨Z916,Z3510,Z916,Z916⟩,⟨Z1502,(R Z3979 u127 127),Z1502,Z1502⟩,⟨(R (R Z2141 u41 41) u58 58),(R Z4106 u100 100),(R (R Z2141 u41 41) u58 58),(R (R Z2141 u41 41) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1856964 ok1856964)
