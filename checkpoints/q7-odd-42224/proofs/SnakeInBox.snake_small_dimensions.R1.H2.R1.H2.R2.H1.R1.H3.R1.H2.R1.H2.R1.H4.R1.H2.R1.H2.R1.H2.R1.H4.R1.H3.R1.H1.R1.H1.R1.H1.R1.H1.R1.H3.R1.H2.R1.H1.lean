import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 139654889193596) (lf 141841429446662) (lf 141841429446662)) (lf 69823350956087) (lf 66528037642343) (lf 3424585)) (node (lf 1237015) (lf 12175328519692063703106) (lf 139104127393965) (lf 3416479)) (node (lf 125905692565667) (lf 103367511432038939215052822) (lf 8121147495) (lf 131952938975276)) (node (lf 11879702695) (lf 53332555800657) (lf 141304359002337) (lf 17047249022))) (node (node (lf 882795696314450053) (lf 4362592289) (lf 132506789404873) (lf 3359067)) (node (lf 1310856) (lf 15906513101) (lf 140203773485231) (lf 12483354682)) (node (lf 127005875314855) (lf 14832853203) (lf 2056315) (lf 139650191573046)) (node (lf 62125695672337) (lf 1013431976714698912) (lf 3252619) (lf 15034081376))) (node (node (lf 13490004101) (lf 125908377215173) (lf 8855486620552901755048) (lf 3457381)) (node (lf 4228112411) (lf 62128917192777) (lf 141303419363561) (lf 16644104312)) (node (lf 1044931881915941000) (lf 123709890928845) (lf 16846119099) (lf 548928)) (node (lf 105015642841239) (lf 13134568226422340206660) (lf 3211543) (lf 15436775526))) (node (node (lf 1187857) (lf 44535120453701) (lf 62129722466349) (lf 3506545)) (node (lf 6510092321) (lf 14698602707) (lf 2007251) (lf 123156577386536)) (node (lf 1417261) (lf 105784551419033653416149022) (lf 2089087) (lf 1736899)) (node (lf 1414197357364863018) (lf 108203214782563847118798886) (lf 3359035) (lf 138553498501216)))) (node (node (node (lf 1597573) (lf 69823216705567) (lf 66528037642341) (lf 3195211)) (node (lf 14429642899) (lf 1794243) (lf 69826572574823) (lf 3539325)) (node (lf 125905692565637) (lf 118211594469526) (lf 8523800663) (lf 102266795671606)) (node (lf 12819226795) (lf 12986944728738600452128) (lf 141304224751857) (lf 123158724870216))) (node (node (lf 581639) (lf 581699) (lf 128108608430249) (lf 3277151)) (node (lf 102815008776339) (lf 663631) (lf 9372026984762365821102) (lf 13422878792)) (node (lf 8486285992611741450374) (lf 14698569883) (lf 8389615675) (lf 109963645616186)) (node (lf 91880723694654925561987088) (lf 6913040483) (lf 3416479) (lf 15436734566))) (node (node (lf 110512261177481) (lf 117111747289221) (lf 9224444023324234498218) (lf 3424615)) (node (lf 10805829783) (lf 132506252353741) (lf 9445818464107210014896) (lf 17046757502)) (node (lf 10994736874783114616866) (lf 1135030266232520916) (lf 208915598884956) (lf 1695808)) (node (lf 104465887019174) (lf 1603340847951945796) (lf 3359011) (lf 17047388286))) (node (node (lf 10805715085) (lf 99135754491495030974873608) (lf 139104396091627) (lf 3424627)) (node (lf 123156108132496) (lf 1098999269653364932) (lf 2056371) (lf 136350717116456)) (node (lf 8707709976289488486564) (lf 140202833862871) (lf 14093884496544365527102) (lf 15033983072)) (node (lf 7010609527555859234970) (lf 128108608643239) (lf 3244351) (lf 136354743648356)))) (node (node (node (lf 1597587) (lf 140200551866551) (lf 66527500738601) (lf 3457357)) (node (lf 118209782145171) (lf 1679437) (lf 69826438291503) (lf 3441023)) (node (lf 1368103) (lf 66526426882121) (lf 2039929) (lf 14228570166)) (node (lf 16040583343) (lf 141302345490653) (lf 1157564759124410592) (lf 136352864600136))) (node (node (lf 1630343) (lf 1630403) (lf 136904835899593) (lf 3440993)) (node (lf 221197) (lf 1712335) (lf 62129856946225) (lf 14362402902)) (node (lf 128104447402149) (lf 8389369947) (lf 17114833147) (lf 117660227125306)) (node (lf 132503030833321) (lf 6913024035) (lf 3227913) (lf 16644694136))) (node (node (lf 253969) (lf 8412670172895966150788) (lf 62129722712109) (lf 3211631)) (node (lf 12819095707) (lf 132506252353681) (lf 1007735) (lf 11274813480)) (node (lf 102815948431523) (lf 53332690034775) (lf 141304224522429) (lf 15301640256)) (node (lf 855784546461073558) (lf 130307766132901) (lf 3408169) (lf 131955757547606))) (node (node (lf 14026940553) (lf 110514274869385) (lf 139104127639725) (lf 3424633)) (node (lf 11208532131) (lf 1098999269653364932) (lf 1126034062429536434) (lf 11543248940)) (node (lf 1433647) (lf 140202699612319) (lf 141304358756543) (lf 15436636262)) (node (lf 9224218816401005428890) (lf 1044962122311188646) (lf 3440961) (lf 136354877866086)))) (node (node (node (lf 13221568645) (lf 140200551833759) (lf 62129453998121) (lf 3473751)) (node (lf 10738647176) (lf 7315628109) (lf 140203907735783) (lf 11274616839)) (node (lf 100616656707747) (lf 6241869851) (lf 140754200461544) (lf 126456051843126)) (node (lf 62125695688745) (lf 141302345474257) (lf 3187075) (lf 1736911))) (node (node (lf 9731907717) (lf 55530505183301) (lf 136905372803241) (lf 3539297)) (node (lf 1302559) (lf 1712209) (lf 13577312605488510992432) (lf 15436144742)) (node (lf 792726454291169416) (lf 8389369933) (lf 17114816747) (lf 131953878499386)) (node (lf 12282388627) (lf 15772475619) (lf 3260687) (lf 17047347326))) (node (node (lf 1302663) (lf 7896134315035445444742) (lf 62129722662989) (lf 3408241)) (node (lf 14966841503) (lf 6107619411) (lf 811091) (lf 11274936360)) (node (lf 129204361715875) (lf 53332690001951) (lf 9445872513900345000124) (lf 16912449600)) (node (lf 532521) (lf 9003056068993060733092) (lf 3375405) (lf 125359358771296))) (node (node (lf 7674638256168252833928) (lf 8560226109437932765320) (lf 139104396091565) (lf 3187075)) (node (lf 15235080355) (lf 52232775721031) (lf 16980549861) (lf 117659287601196)) (node (lf 3154468903) (lf 9371950412022486253726) (lf 1153061709118423230) (lf 16644595832)) (node (lf 16912982202) (lf 62129454243941) (lf 3547567) (lf 138554572243056))))) (node (node (node (node (lf 1106053) (lf 69823350956079) (lf 62129454243913) (lf 3457353)) (node (lf 1252030385236402182) (lf 1679555) (lf 1957999) (lf 3441021)) (node (lf 95119098552453) (lf 103367511432038389123694614) (lf 8121147479) (lf 136350985551916)) (node (lf 12819243183) (lf 53332555735073) (lf 141304358969585) (lf 13893173320))) (node (node (lf 73735) (lf 4362477601) (lf 132506789404841) (lf 3391835)) (node (lf 1269787) (lf 14832738501) (lf 140203773452463) (lf 524295)) (node (lf 100617059360931) (lf 14832853147) (lf 8523849851) (lf 12482773050)) (node (lf 62126769446953) (lf 1153045214564941984) (lf 3285391) (lf 15301640271))) (node (node (lf 110512261111941) (lf 117111478853765) (lf 1925227) (lf 3539301)) (node (lf 4228112407) (lf 53331750363153) (lf 132507192074417) (lf 16912449543)) (node (lf 1400875) (lf 139103322218709) (lf 2072701) (lf 1597504)) (node (lf 100617327796375) (lf 1603340847951945826) (lf 3227927) (lf 16107864176))) (node (node (lf 5435957257) (lf 48933703852101) (lf 68726792429645) (lf 3539313)) (node (lf 53330676293649) (lf 14430134419) (lf 2007219) (lf 125355600674856)) (node (lf 1351139265060642858) (lf 105785658223678075989245982) (lf 14093884496544902529118) (lf 14362001475)) (node (lf 1414197357364863002) (lf 108203214755541699262988326) (lf 3391803) (lf 139653010145376)))) (node (node (node (lf 1204359) (lf 96111964126363120197550110) (lf 62129454227529) (lf 3244363)) (node (lf 12282224791) (lf 1925315) (lf 62129856897071) (lf 3359103)) (node (lf 1026915284316102818) (lf 122060220711062) (lf 8523800631) (lf 12214337590)) (node (lf 16040452267) (lf 12986944728738332016672) (lf 141304224751841) (lf 125357748158536))) (node (node (lf 1122439) (lf 680003) (lf 136905372803301) (lf 3318163)) (node (lf 119857371898002) (lf 647239) (lf 9372026984762097385646) (lf 1695879)) (node (lf 8486322024707295297670) (lf 1810525) (lf 8523833451) (lf 12482895930)) (node (lf 97318524526761) (lf 7181475939) (lf 3449251) (lf 16107044943))) (node (node (lf 13490266249) (lf 125908377182341) (lf 1941613) (lf 3457383)) (node (lf 12819112095) (lf 132506252353737) (lf 8892402629997261095088) (lf 94569274638376)) (node (lf 10994736881380318601250) (lf 1135030266232520908) (lf 208915598770268) (lf 1736768)) (node (lf 104465887019158) (lf 130307766132963) (lf 3522851) (lf 123159664394326))) (node (node (lf 11879456909) (lf 99135754527523827993837576) (lf 132507057873069) (lf 3252619)) (node (lf 1335331) (lf 120960574963908) (lf 1859795) (lf 138549740404776)) (node (lf 8707655931444491223180) (lf 123710025162911) (lf 14093884494345342271550) (lf 15301640259)) (node (lf 9224227824150620029098) (lf 128108608413863) (lf 3277119) (lf 138553766936676)))) (node (node (node (lf 1597603) (lf 140200551866543) (lf 57731139051561) (lf 3359063)) (node (lf 118209782210711) (lf 5436448837) (lf 110621361578709332567638062) (lf 3473791)) (node (lf 56628003282983) (lf 66526963769417) (lf 1693419988264484952) (lf 117659958689846)) (node (lf 8781505959783715651750) (lf 123710025212065) (lf 1157564759124345056) (lf 138551887888456))) (node (node (lf 1122313) (lf 1728707) (lf 136904835899561) (lf 3473761)) (node (lf 761883) (lf 1695943) (lf 62129856716849) (lf 15033491552)) (node (lf 128104984289447) (lf 68725987057741) (lf 16980599019) (lf 123157785346106)) (node (lf 132503030800529) (lf 15504023779) (lf 3162383) (lf 16912449615))) (node (node (lf 9961593105864873607174) (lf 1630279) (lf 68726792478821) (lf 3285391)) (node (lf 14966579355) (lf 8265082710607389065360) (lf 974947) (lf 11274838056)) (node (lf 129204227498147) (lf 69825498701915) (lf 139104127525053) (lf 15435874368)) (node (lf 532535) (lf 130307497435301) (lf 3522857) (lf 136353804124246))) (node (node (lf 11879587985) (lf 128106595147913) (lf 139104396091621) (lf 3449251)) (node (lf 11476967587) (lf 134155184283844) (lf 16980582645) (lf 11543273516)) (node (lf 3288719399) (lf 140202699579551) (lf 140204578824383) (lf 16107044931)) (node (lf 9224227823600260169882) (lf 1071984270166769830) (lf 3473729) (lf 138553901154406)))) (node (node (node (lf 11074117765) (lf 860289795624386718) (lf 136904835916005) (lf 3490135)) (node (lf 1310870) (lf 6241755149) (lf 132507192058031) (lf 11275395112)) (node (lf 127004935774371) (lf 8255168603) (lf 17181909236) (lf 131953610063926)) (node (lf 62126769446959) (lf 141302345474209) (lf 3195139) (lf 14362001487))) (node (node (lf 92918464454789) (lf 1459208065542299714) (lf 132506789159081) (lf 3375461)) (node (lf 4228128799) (lf 53331750395977) (lf 13577312605488242360368) (lf 16107044871)) (node (lf 1044931881915957412) (lf 123709890978005) (lf 17114816731) (lf 136351925076026)) (node (lf 12550824099) (lf 15504007331) (lf 3293455) (lf 14363033686))) (node (node (lf 1433735) (lf 8486430125394151096454) (lf 62129722662957) (lf 3441009)) (node (lf 1318945) (lf 14430150867) (lf 1666398940256026706) (lf 13892911144)) (node (lf 837765199746654370) (lf 69825498701855) (lf 9445872513899808129212) (lf 17046683712)) (node (lf 991297) (lf 9003074083391570215076) (lf 3457325) (lf 126458870415456))) (node (node (lf 10403111059) (lf 1044945627757707400) (lf 139104127590605) (lf 3219847)) (node (lf 8338730055520019054755) (lf 103367511432038939215151174) (lf 16980549845) (lf 123156845821996)) (node (lf 4228243495) (lf 1843297) (lf 1148555359906676926) (lf 16912449603)) (node (lf 16912982188) (lf 66527500755045) (lf 3227973) (lf 139654083887216))))) (node (node (node (node (lf 1204357) (lf 69823350956063) (lf 62129454243881) (lf 3490121)) (node (lf 10671546515) (lf 1794253) (lf 62129856929895) (lf 3473789)) (node (lf 125905692598437) (lf 122060220809414) (lf 8121147447) (lf 138550008840236)) (node (lf 16040468655) (lf 12986944728738600517712) (lf 141304358969569) (lf 14228717640))) (node (node (lf 188423) (lf 1441187619047604256) (lf 136904835915977) (lf 3490139)) (node (lf 3959676955) (lf 15906480325) (lf 9372026984762366017742) (lf 1105984)) (node (lf 127005875298467) (lf 14967070931) (lf 8389615723) (lf 12482797626)) (node (lf 62125695639569) (lf 1153045214430625952) (lf 3326211) (lf 15302516836))) (node (node (lf 11342585993) (lf 125907571875973) (lf 16040960235) (lf 3359079)) (node (lf 6375858207) (lf 62127843385361) (lf 141303419314353) (lf 16912539772)) (node (lf 32438613270563) (lf 139103322218701) (lf 1711436586065690716) (lf 13422362688)) (node (lf 105015642742935) (lf 1603338648727339076) (lf 3277079) (lf 16644735096))) (node (node (lf 5436219409) (lf 44535120437257) (lf 68726792429613) (lf 3359091)) (node (lf 15100813471) (lf 8043744303020015894674) (lf 2056419) (lf 126455112319016)) (node (lf 1351139265060642828) (lf 123710025195735) (lf 14093884496544902529086) (lf 14362894422)) (node (lf 1414197357163397146) (lf 108203214782563847118569510) (lf 3440955) (lf 126459138850916)))) (node (node (node (lf 1335431) (lf 105015911309487) (lf 62129454227497) (lf 3260747)) (node (lf 14429708439) (lf 1925339) (lf 69826572574767) (lf 3383707)) (node (lf 1026915284114751620) (lf 53332287348809) (lf 7986798679) (lf 109963377180726)) (node (lf 12819226791) (lf 12986944727638820388896) (lf 141304224686305) (lf 126457259802696))) (node (node (lf 1237127) (lf 811075) (lf 132506789388489) (lf 3375457)) (node (lf 119859250970779) (lf 778319) (lf 9372022478413690945710) (lf 1736839)) (node (lf 1384489) (lf 68725987057755) (lf 8523833435) (lf 13893058618)) (node (lf 132503030849705) (lf 6778806307) (lf 3547567) (lf 16107823216))) (node (node (lf 7379454313395251101828) (lf 7822338331541218279556) (lf 62129722712165) (lf 3506535)) (node (lf 14966595743) (lf 123709085524113) (lf 9445818464107209818288) (lf 100066832859176)) (node (lf 96218878664867) (lf 1135030266232471756) (lf 141304224768221) (lf 14362001472)) (node (lf 100617260679318) (lf 128108474425541) (lf 3211559) (lf 125358687682646))) (node (node (lf 10805715081) (lf 99135754527527676485877768) (lf 139104127639781) (lf 3375481)) (node (lf 2886000675) (lf 134155184283858) (lf 1859763) (lf 139649252048936)) (node (lf 8707709974640019669132) (lf 140202833862815) (lf 141304358985919) (lf 15302418532)) (node (lf 9224227824150620029082) (lf 1071984270166999238) (lf 3375425) (lf 139653278580836)))) (node (node (node (lf 873787397950718084) (lf 140200551866527) (lf 66528037642313) (lf 3408215)) (node (lf 7896026205551422750854) (lf 6241787981) (lf 132507192090855) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 1549304248956297302) (lf 141303956283625) (lf 123157516910646)) (node (lf 1450033) (lf 141302345490641) (lf 1157564758855909600) (lf 139651399532616))) (node (node (lf 40134926016521) (lf 1859779) (lf 128108474212521) (lf 3490145)) (node (lf 761889) (lf 1827023) (lf 62129722499121) (lf 15301927012)) (node (lf 128104447402121) (lf 6510321741) (lf 16980599003) (lf 125356808634426)) (node (lf 12550856883) (lf 15772459235) (lf 3211535) (lf 16913129596))) (node (node (lf 1302673) (lf 56630687899719) (lf 59930565189677) (lf 3309935)) (node (lf 12819095703) (lf 8855446076609906966672) (lf 1007715) (lf 13087604776)) (node (lf 129205167038635) (lf 53332690034719) (lf 9445872513900345131228) (lf 16107044928)) (node (lf 450601) (lf 9003074085041039229124) (lf 3244331) (lf 138552827412566))) (node (node (lf 14027071633) (lf 1044949476249747652) (lf 132507057823917) (lf 3473785)) (node (lf 15235063971) (lf 1761367) (lf 16712114405) (lf 109962706092076)) (node (lf 4228259887) (lf 8265145767599913156766) (lf 1153061709118554334) (lf 16107724912)) (node (lf 139100906021037) (lf 1071983720075411622) (lf 3506497) (lf 139653412798566)))) (node (node (node (lf 13221601413) (lf 1144019321196232862) (lf 128108608659625) (lf 3539287)) (node (lf 1228936) (lf 100344827939109294114897932) (lf 140203907735727) (lf 11543085063)) (node (lf 100617059377319) (lf 104576584825608357357961242) (lf 16712106216) (lf 136351656640566)) (node (lf 62125695672361) (lf 141302345375905) (lf 3219847) (lf 14362992726))) (node (node (lf 110510650499205) (lf 1459221259950268482) (lf 136904835670185) (lf 3391845)) (node (lf 6375612447) (lf 62127843418185) (lf 13577312604388730732592) (lf 16107233392)) (node (lf 1044928033423917192) (lf 139103322218715) (lf 17114816699) (lf 138550948364346)) (node (lf 12550824083) (lf 15772442787) (lf 3326223) (lf 15034122336))) (node (node (lf 1433759) (lf 8486466157489704943750) (lf 68727060930637) (lf 3457393)) (node (lf 6509830175) (lf 14698586323) (lf 2056437) (lf 14228455464)) (node (lf 1053937981860438178) (lf 69825364451415) (lf 9335178535360133824700) (lf 13422362691)) (node (lf 991273) (lf 1892455) (lf 3522861) (lf 131956428636256))) (node (node (lf 14161240211) (lf 1044949476249747592) (lf 139104127590573) (lf 3375485)) (node (lf 95119098552483) (lf 103367511432038939215151126) (lf 16443547861) (lf 125355869110316)) (node (lf 7449468967) (lf 53332690051153) (lf 141304359002361) (lf 16913031292)) (node (lf 1564735) (lf 57731273498697) (lf 3375433) (lf 138555109113976))))) (node (node (node (node (lf 1335429) (lf 69823216705583) (lf 66527500755017) (lf 3162443)) (node (lf 12282159251) (lf 1925325) (lf 69826572574827) (lf 3506557)) (node (lf 125905424130181) (lf 122060220809366) (lf 8523800679) (lf 139649520484396)) (node (lf 11745452199) (lf 12986944728738600517664) (lf 141304358904033) (lf 117661166649416))) (node (node (lf 319495) (lf 565315) (lf 136904835915945) (lf 3211615)) (node (lf 6107389979) (lf 15906611405) (lf 8855513644349823500462) (lf 1597575)) (node (lf 127005875364007) (lf 14967070875) (lf 8389615707) (lf 13087752250)) (node (lf 62126769446929) (lf 1859683) (lf 3350935) (lf 15435874383))) (node (node (lf 13490069641) (lf 125908377247941) (lf 16040943787) (lf 3408231)) (node (lf 86441664369572614550798358) (lf 62128917192721) (lf 9445818464107210014928) (lf 17046683655)) (node (lf 58827831877675) (lf 139103053717709) (lf 208915598884972) (lf 647232)) (node (lf 855784546461073558) (lf 1603340847750594628) (lf 3522847) (lf 16913170556))) (node (node (lf 82209907429036952849055752) (lf 99135754527527676485877828) (lf 59930162339885) (lf 3391859)) (node (lf 15100813457) (lf 121510330785989) (lf 2056403) (lf 131952670539816)) (node (lf 6936768500368374268044) (lf 140202833862875) (lf 14093884496544902398014) (lf 15033172035)) (node (lf 105016045559979) (lf 108203214782563297027211302) (lf 3522875) (lf 131956697071716)))) (node (node (node (lf 1335443) (lf 105015911309471) (lf 66527500738633) (lf 3342667)) (node (lf 14429905047) (lf 1053962173398220994) (lf 69826438324327) (lf 3408255)) (node (lf 1026915284316102788) (lf 66526963769431) (lf 7986798647) (lf 13893025846)) (node (lf 16040452263) (lf 123710025212113) (lf 141303956250849) (lf 131954818023496))) (node (node (lf 1368199) (lf 1614019) (lf 132506789388457) (lf 3408225)) (node (lf 270363) (lf 909391) (lf 1974385) (lf 14362001415)) (node (lf 10920940892388331929608) (lf 6510321755) (lf 8523833403) (lf 14228602938)) (node (lf 97318390276241) (lf 7181492323) (lf 3178761) (lf 16643981391))) (node (node (lf 95117487743109) (lf 8412634141899923931268) (lf 68727060930667) (lf 3539303)) (node (lf 10671579287) (lf 132505178546321) (lf 9445818464106941382832) (lf 102265856147496)) (node (lf 102816082665643) (lf 1826911) (lf 141304224653533) (lf 15033172032)) (node (lf 104465886920854) (lf 130307766132933) (lf 3227943) (lf 126458199326806))) (node (node (lf 11879456905) (lf 99135754527527676485861384) (lf 130307900350637) (lf 3408249)) (node (lf 1306097770826088483) (lf 134154714497220) (lf 1728691) (lf 102266124582956)) (node (lf 8707709976289488437388) (lf 140202699612375) (lf 141304358887615) (lf 15435874371)) (node (lf 9224227824150619963546) (lf 1071984270166999206) (lf 3408193) (lf 131956831289446)))) (node (node (node (lf 11074084997) (lf 140200551833775) (lf 66528037642281) (lf 3424599)) (node (lf 10738647176) (lf 6241755205) (lf 140203907735787) (lf 3539327)) (node (lf 96218610196643) (lf 8255152219) (lf 140754200461544) (lf 125356540198966)) (node (lf 62125695688749) (lf 141302345490593) (lf 1157563659344281824) (lf 1736783))) (node (node (lf 1188972292932182022) (lf 1613893) (lf 136905372803273) (lf 3514795)) (node (lf 6241394701) (lf 1958095) (lf 13577312605488510992464) (lf 15435874311)) (node (lf 128104447385737) (lf 8389402717) (lf 16980598971) (lf 126456320278586)) (node (lf 12282388643) (lf 15369789603) (lf 3244303) (lf 17046683727))) (node (node (lf 1433745) (lf 127008023060679) (lf 68727060930661) (lf 3375473)) (node (lf 14966579351) (lf 1728595) (lf 1007699) (lf 109962437656616)) (node (lf 102816082649251) (lf 69825498701911) (lf 9445872513900345131196) (lf 16643981376)) (node (lf 991287) (lf 9003074085041039229092) (lf 3326251) (lf 139652339056726))) (node (node (lf 14027202705) (lf 936859236700815496) (lf 139104396091597) (lf 3506553)) (node (lf 11476983971) (lf 48934106587207) (lf 16712114389) (lf 14228488236)) (node (lf 7449485359) (lf 9371954918371161129118) (lf 1153061709118554302) (lf 16643981379)) (node (lf 12685099180) (lf 1908841) (lf 3522881) (lf 136355548954736)))) (node (node (node (lf 13221798021) (lf 4362592305) (lf 136905372803303) (lf 3227993)) (node (lf 10738647176) (lf 14027432133) (lf 140203773485287) (lf 12482723847)) (node (lf 127005338443943) (lf 14967087323) (lf 17181909224) (lf 138550679928886)) (node (lf 62126769446957) (lf 1153045214564942032) (lf 3227907) (lf 15033172047))) (node (node (lf 11342520453) (lf 117111747322053) (lf 9150666052579048063176) (lf 3424613)) (node (lf 2080595991) (lf 62128917192781) (lf 132507192107217) (lf 16643981319)) (node (lf 1044931881915957384) (lf 139103053766869) (lf 16846250171) (lf 139650460008506)) (node (lf 1499191) (lf 1876069) (lf 3457297) (lf 15302557796))) (node (node (lf 927837191354318982) (lf 1646665) (lf 68727060930605) (lf 3482023)) (node (lf 6509830161) (lf 14295916691) (lf 2007267) (lf 117659019165736)) (node (lf 1053944579064422562) (lf 69825364418591) (lf 9445872510601273245884) (lf 13423370312)) (node (lf 1531963) (lf 108203214782563847118798918) (lf 3178801) (lf 136354475212896))) (node (node (lf 945853788618670227) (lf 1044949476249731208) (lf 130307497500845) (lf 3391869)) (node (lf 125905424130211) (lf 103367511405016791359471638) (lf 8523817079) (lf 126455380754476)) (node (lf 7449600047) (lf 53332690051105) (lf 141304359002353) (lf 17046683715)) (node (lf 69823350956091) (lf 57731273498665) (lf 3408201) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x255e25b84bd090e069442545e78bf2179a2f0c68d0bc121ae039886a8ccb0edc07d40918122072a2ebc04b0e89169e346866485031a2c336414982920a042d385d692ab01140504953869e0c124a8c0930395253e2748578929b13a40e44933811e0c2a0e3c93300be06d4016802f038d24ce39689329297012c050494989d6139c2244947836a14fc0aa81ea928b1404200851292870d7c1ae884a9283044409f4653870a098417d45eb8a4615222dcc5eb00a507be32985b883d307bc27481e8927f1ccc39f83570e6109461178250927b125c23584cc828f051c0f0467f856e0acc1f945a98b5219fa44dc1cb0392022c44d493b8096027a49cc2170432017a49bc08f013d24d6232845f0fcd234616084bc8087010c46849338d42017a498c44702b924be26f811f09360fba496c1b3009204fa495c1c5027d231626f88c492530b641a882fa924f148c2b3460b8a06144a11dc2810c1608ec2fdc66b0bf524960eb870a9247140c2048512924304841f7856f0391243e04082fe8b6319ac2d8490d887a012c13f46178806095413382fb021e17f22d5c5ab0c2d20d6184830b05c20dda1a6c0cd019224343ca834d121e0c343e488350fad0d361a6875a923f1fd42878720869b0d34487491b8b4219f21a6c89d122e1ffc06580c9069a1f2427b82ed09de072c48d434d86560dec48b87ff121a032406680db00660d341bd87950d921e043dc87fb05820e3431886730c0224741fb842704da1fd412d825506161f5a48ec51f1106164a1a6c43912320d261a68285110e0d221a6c8870699246e0e98720923310e42c4851e922f076c3ad49158a52244e19b85488c1f183c140491185b60bba471c4f511c5243e07287e2921b012c485c6ed10d307643ad42f3839a072c0c6886885d70bac27082f2921319041e14907887a012c13d4905875e0ec4408490382220732480c54710ef210425e45df84aa0f8a0d4c1a90bbe014a320c8770c8123fe22b85468b6b16d402948fb8a6223ec3ad48fd84aa23361d483de913b0764376481d8a621ee429987810f92207444e84e709ba233247dc5310f92208447cc1db0ffd23de2d6822491eb04840e448f38a2618f445e48f18b161f8a477c2c1071923b604881cc91d7182c14048e9811e0c22473c43d0a3923960fe81c891c710c428b48e1811e072a46fc1190391183612383da8b470a042d1860c9033061c07b815e87af13e427283b510321552126c8cb020e04f41eb83d9054a0064126482781ca209a46ec08f0399236e1fb83c891b30f0c26a8546819f13c40f982dd019e02aa46bc33f1191184e286848906ae12ec17d8657021f1a34309410b8216001c08748d5864602aa2f5c5b90ca617aa469c40908ae144c407854691a3041c09e48cf819a01cc02f48cd848e0ba21c8c2db01120bb41c88306919713f4083824b07b10d961b282e1060920ae41585e091930b7417448c7835a017a462c12107e1230e020824304f5181e039818500bd16662cc860705012306047887e917f12241ab8568917b0ea41e1459b8cf6166a45dc2c7097922e612e842904b122ce0f683270af515ae291854680c709ac03182668ad315ac26885688abf14bc0f0439d81920e722adc55b09ba157a0a7c14f116522de12083d4916b122425b46098c120a02459c20d03d522c62be8558842b084c10a805e915f1d442398754915b1d442048754915703f409c45a78b4e183a454c3570acd229e10881ca914b047410681c6914710f428f48a189d60bb244fc1fd044922762998535051d213e09f80f10281191642786449137047402f489989e615f428b4897836204140a0489581fe04f2449c3b307a9224623983d6911f06c40a0488d8432072a445c121027922262988554910f13dc28e488589ea1472441c4f30a3916a62d4866f0a25220629e81f290ff095c184487d8a4621ee232854690f314a42a4439d873a03a22edc1650bb6151a43bc65f0d0921d608c8873836e0732438c3a907f60f12437c015045e08c413d486d823206dc0e3486b830621a6065805e901b0ac4159827c8bb71a1432f85da8c7b203431e48678cb22196340863c90c7050409f80f10219218616e82ec8b5716ac318485f89d60bba42ec6f103621d523b0c7610029216e165827c90b30b7c03f463f8ce618fa393c7270d42005242bc7bd0f9216143e248558ac6214e345862c87970f2c278485181a602aa427c68d0cad213624584851097014c14085b50cf61822424c23705dd10ae21585168c6b18dc31a4847870e211633f86810c5d210e16d83089083208c32c483f8d16195a324c6730c911a2e346868a907b192433986908ce319cc338483b876610741f7483987c220de2d0866c906b0b6c18348338d2220c63398616905f0b74278482d85b60c12415c68d0cf920a616f82ec904f039c02f46658cca136a2dec0530b4e16f2412c1b3008a04fa411c6810cfd208627b851a903f18ec2d0c68d0c89167e00085a10b3d17de32f86408b5b16b42fb481d867e0d1c147481b842207da40cc33d068a0a3a40bc05500ae086a40ac3430aa9204e022809690230a0430785a58002169c2d2480f8cfe2036340866e8bbf16cc33c85de8b3b16742cd80009017108c090813e85170a2c00a4809857e0cd41c64807865e0d441c3480584820ba2401c1d30e39) (ReplayFast.packedGroup 6 0x162439c89f70e6e26dc1fb89e30e52184c350825b0e5a023c41ac30b061220d427780d912a1278e4db89f10e45184e398873f0a0e1ccc4f9830d0c2526de4e7857d0b12272448e46138442100c39982c10e7e141c244873113c609544db821f09b2184a4fbc72309e627b428e49f580ea02824f9c7310e660c344f149f1887a27aa4f7c2db05d927b621389eb83b21b3a4f4c1d30e1114b6295852c93cf099c1ef85a10bf914b6296884a93cb214c1c549e38e7e12243998731127e22fc12a86950d26186c30182fb13c313641ef49df877213c24eec2ef003202724edc37713b30cfc17649d7935e1cba4eac24305dd274e32284ba8ddf14d419f85588cf719ec37749d18cb221941e149cf90421cba322c64507bd27361ef864d0c92186c34882fb1397135c4d149c98b16271e279851a938b186c32649c38afa146a2e5c5cb0c6527060808109051526fe1d983f0937b13bc17643d385e20f4c2ae4891885e22424ddc4db0d0526e606d80a082bb061c0ae482f89ee20ba0aec0f702b9231e0d988c6936f141c12a835707be0e2c31a864c91cb044447249b589de138c17649b38d4e0a8c26e49b185b220424d7c08f108526b60db81b9045d0f6627e824107b2217e26f885e935712842bb49a98c7e0f0a4d3c56b134b210425c499f933e11942fbc5f70d0a151a4d1c50906ae158a4d0c547108212da4cfc4650785215642a8384909b12f425c82c7057e21324cec4e107a9266e26c83e2933323ac1d6859e932f1b1c3bf884a932b1aec3b9884a93270aa415784b693230eb41e1498f821e0bfa4c6c3b707b518a63cc8628931713e4239855493131da423b8754930f11e424087ad002600240088014930b06740d186f09307037c1c64981846608d4278497f8eb615fc3aa40bd89f2157205dc0bb017a159a4b6c52f06b625b24bec52f040e12342b249778db625da4bdc6930c060f7a4bcc4db0d2125de004801300221882450c1ff114125d6212851c92e710c444249718912141c2b1496f889a0eac1e1496d8412159a4b5c7b10ab6156423484770a6a1d7a41fc83f097118a600486288ed31d243b4496989060fb24b3c203040a16da4b2c26b12c70f142ffc8650bfd258629781ff1009111622284a692bf219c25c48a9831a04a2452c52f10092286297878089530fb41f8818f095122062b1883305f5201628488a88f03141c24485648efb180432d477987520f8a3bac2b909791d7e004875e8ee30d4c1ad884a8edb15f43ad476980260044004864a8ecb006c32e467b8e5a19ec2ac855b0a6614d424080088ec31a2c2b2467b8ab2156c29985350902004c00887268c53004c33d423d8c5208f23afc013002219723a1c58b0e9d1b560ce84bc8d93067c25e44dd89ba1b1627382ec8d7b137c45041c7835e06ac0e346b9836a03f408c81cd0392022c106805f008a06bc09c407f810e01fc04b8897008a017a35ac4fd076a13c2359c1b50422220203cc047059e01e2358c4fd10091ab615382a505e11aae01d8078837b13f41ed40a98dc6115c373407f837a0b7c04280a900fd1aa62a5854706620ce429288ea8d4f137427382ee8d1b138c340c4ef05e119ee008866a8cf308bc17846738e920554004874902a20554008864a802b1af400a46678d66199a32fc6c50cbd1976360865c8c971a94325466b8d5a1d8231bc6b10c6d18ae35c862a8c4b1ad431246238d92188a310c69b0c41187e354861e8cd30acc452428f8d560a3a118c03104610976159825c84b30acc12c425b8566096a147c6a7051d004e009828e80130024147401180220a3a00ac7750029199e3b480148cbf1df400a465d8ef20052325c743002918de3b280148c571dc400a46258eda0052311c7810029188636a80148c3f1d7c00a428985120052118c231002908ce119801485070a0c00a422f845e005211ac2350029014e31580528c1319ac30f45cf8cd6173a2e1c66b0b8517e633d86088b6719e42d940ef8bf203ba063c5f9018d174e2fc85d28bbb17e42ee44db8ce6136a300c6730c01172634085c88b7f1a042df45c78c6e171a30dc6370c35181631b8604853b197c14e40678cbe019a308c65f0cb9180e32f864a8b97197c301431d8d1a0c722ddc68d0b75136e33484da8b93199c26d431d8c420c722e3c625063916fe311831c853b184414e40ef8b9603ba2ddc5c901dd031e2e380c680cf16fc03340538b76014a2d9c5b300a516de2db80528ca70c3432946178a1a185a126c00904992416116890491671504459460b861e182a1ebc23507ad24b621d892c91730fec45e48a5846222e20a7c1b5029d225e0da88a4873b01d41ce4493885e225a08ac0270229020e012808286c70abc2494361855a0d8a11ec2ad06c100de113823c8047008c01b492f884624ba4adc21112b5181e15b8606919f0ad446748d789f6235a026c02b00990b4e15882d285ab0ac416a4095805a0252094c02f0251129e15b84a6825700bc0954377856a0dda172c23305c9093e117824e894b0adc25244a9856e12a2255c2b709550de615a837886eb0ad41ba425d8462097212cc23104b112b615b84ac84b708c412d4931831624c24aec48907520f822cdc25707d907be0f78052800300042cd85c092b714f42bd45b98b72082a4acc03b0271178e2f186810d1d105e20884170fcd)) (q (ReplayFast.packedGroup 6 0x1b9c05489fb0a3a138c27081cb11820c1c372857107f21d8437649fb8da2166c0ed86e90d9a1bac4b980a90dce023c1fb84250dca1d8437689a984e60e0243fc1cd039e13bc4d447618a46141c244856b134e19f410f87608d9b023c36d84f30b1615f428e883504e709cc04e459b89521b440e986cc895307641cac1d50e150dae12b887f0b360c141f884a9005a0adc0c7836b072a0a1c02f827d04ea00f412848cd836e08c21bcc3790741231621381210cfe27e426f84e3118a0fbc0e681c90062064406a805f008a233409f49f9884e14724fbc1b9010e07324f9c35713db03844f5c52307230cdc1c848ed837223b21d9c3b3020e03fc11883f08e7b148c284845708161cf4243848d0a8e068c33e82bd058a1a2c4a18566939b109c462851c91030954284830d06ae273426a84d9110127a63d8847708d21d7a4ebc52508a6151a1a9c32f06a60e1a4e8c08f060d273e1608384933311ac39143ab875626624bdc08b039d25a6043809c9213242443e48478116026a198c331108d257619783530709253e1e2893f846e0baa31ec63d0785246e025808f0139244e045809e81930284064809c9203048409f80a1013a032446348cd90d6028240ac4fb102922f60bb817307c111ae08981db0e75059e0b7816708d6057a24ac4950772166a45bc4fd116d221627b89ee8e130fe438448538c8215aa28cc4390a3120fe2b38853070d1cf641f85648e131e04244883e8a33160c28c411382261c240e987228bff0f042ff82668a4f149c494873d0a9121de219888490e7148c489484d865a211e293854890830ccc22e854a8efb106c442472f89121cba39ec8230c290e0e1c1838486a30d641a8884a8e6f067439241138226273a395c45711791ca606480cd129d1c9643b854a8d3f01d413b411393d2044a227c44f0a4a151a309c48d090e212a1c8c8470a910df621383f284c315bc11dc1910439088608883e48347115c2058900822708842c2858f0e461ce428e837d07220884391858f0e7214741be872907ee184c39e85850e7e148c11d869f0e4a1cac28482610e6e095424486a10e6a10cc36781a3134e113c089845d0efa250c440856309b225ea3bec035058a0c5c3be84ba8227122410181130e5f1e0441e83e48d43115c47e891b0ad5098611085850e7e1424391858f0e7214741be872907ee184c39e852304761a7c392872b0836109c39a86cf08ae068c2b589a7120219f4341848d090e0b1415e810f0d1618fc4a18927040a212c16c82fb04c20f222e1c40304aa122c4e943178806095413642218e661cb4350851d0442023c39183170b861ce42c1843704b620d22e1c2210c2612bc2c989f30e5d0e0604788e9061613bc2b881ca862f0fdc309873d083e109420d84270e721ca439a86cf0582115c0d183171201088628e83f70e66184c39e82210e6e107c212841b084e1ce439487350d9e0b0422b8317070116ae2a2884507090e0639982c10c261cf448081a30e450c5e309873d08ae135439181a313a212f2110c73104421ce428e83f70e66184c39e85c309aa135c39183810e5210c421e87350d9e115c4e88316870716ac17d438184aa0b04286851d07ee08ec309873d07020cdc1c1854a87031c8c28e861307021cf22e1c7390a3a1ccc11d86130e7a170c39482c10e460cdc2a486870c6a03841c643838cfa1a0c343810f0c0218d417f826d071a020401983828b870fdc309873d0e4610c421e87350d9e115c2a38841062d088639887330476184c39e85830e461cfc49f83370a46152433e86870d1618d44028221070d098e2e1808284771a8411d87390b1e1ccc13189e90a3a10dc394825b061a275c39843ed860e07340c680d90439098e20f884c8477184c39e872304761ccc2c2873f04c6137c27184f50a2a1cd422b856b0cfa16841f682530e4e1cdc439812113d521ce1f781cd03920644045821c8e4f0fe4283848911990fb622b856b0cfa1a2c2d084e109c6137c29188e90e62142439381fd039204441f6873707f225721f6c45709be23141f686cf090610340d189a68e4f1e042b289690e6d098e131872e87231cc4047839106120c2c277836b039607340c6821c87231a844f6825a84c71c8c11d87330a3a0df435082630e620e4404782db135e277412d872707d621ca131c72304761ccc28e837d0e52184c39e85850e7e098c1c0c4570e6a10cc4f5426387ee184c39e82630e6a10cc20d86cf0e6e068c1c042638c261cf42b586830c7e19f42d083f70a4623f439b84270d9e068c4808263079123f6284848911f90df6309873d12ea10c421e87370e6a1b3c22b837c847712bc309873d0e461c94395837b0b2627a428e83f70e5e27cc398830d0e5210c421e84250e6a1b3c39b845707520c5c32c886510460f042a3854b052e1494293823a93e7023c16d830713ba15c40e581b9036e1c9a4f8c1cb135315c4183484d93d214721c1c0db013d0df61d481a307ee26a41be43818912269a1bec5f10d06196c25c84bd0906122415c873f0b0a152c2a3832b0a420e942bb80db113d0c5e0d183a9078618ec31f810f097a143434f87250e5617c4341854b0a8e0df418b83810706135c17e884d018608924f4c4f70e5d253e4a781ca93c7271418049b785820e2a4a8c78109aa0f7a309c72313d2272439189cf0afa) (ReplayFast.packedGroup 6 0x29763ea850d0fe5269e1958388930713ac17383da92730bac1e78554843f087c52e4901843e29b20b6c21f02d920d610f8834918f087c480489b843e231a004c21f0011004610f801080ff087c03f41c7843e071a35cc21f0d71004e10f801290d7087c4354827843e24e210ac21f0429203610f889a849b087c12643d7843e0f5a3dcc21f104d017e10f805e8f6b1c2c28787528f63115c1e147ad84920baa3d4c33f068e1d7a038c07100ee04fa3d2c42708361b8a3d0c6e514061e323cec6e510ee1f923ccc427084a1b5a3a4c40d07850dae212851f084a221c3be851d09be13841b546db848a08ba33fc7cf110a1f022adc5370ab615742798594852b0e1c14a838a856b0204159c1b503990ac63f884390fdd087e53f821f0f6a0ac415a82b30f42162c54187988567087c3da84f30cfe0acc4fc87a885670acc36d874885670acc15a8a7a82df07d40b7478383ea15723a4c21f0f6a1ee42988a728e5b0954525470f836a2382384c2c71305087e10f87488db719fc3d68a2f0f0610f4406467f94f21b6a2ddc19f08be269a10fc21f14ed0ade12a82fa843f087c39685290f5a076c0e987b10e1e16ec3ce850d056e1e9422b83f90752151c33e85a705ae1e6427b8a22856f076c3d88a7910ee1b6a10fc7ad14f21b6c15b87b914fa080438781b50cfe1ea40ed821f0e121ec253ec2b70f72148c3d68a8d0f0229de3d48a7d0cff19fc53b4a8d8f72148c3d68a790db61a3c411854703b6115c54687b08e131c24546c8770f4919fe53c86db0242109c33f42b7856e0ad44ad8a7c9517208c48a4a8988ba0ce42a5493385ae0bf22ddc2b3056a24ca1d6c3ad0b752a1e0408300950b208c4394a8386860e7a3d6c7ad14f307643a447ad8f5a1b6c53c87b10872221c3cc48b98d0618fc45c4a818622144a53fca790f6129f60e9870e94f71e74416879894f3076c3a4480d8096203253bc1db0f6129d60c884aa9423122450886fb12bf067c4af4a11891228444af8a750df128460cf8a1114eb28bc37a4a438fca290c3ec4a73856e0ad43dc857d0ae9257e22d8a3107f2257a52ec0d51466017a20bc6e7082e1fda4a9ca5d1409094e2d0868b0e4e25c41298952800300040414a718fd21fdc22b87fc84ef09fc13b842504b905b60808a6d02d91836080847f0c1929b62378a6c94df1d3c3aa87450eb628bc3a94a6d88fe004a52fc6e10dae1b7c52f86e494d729ac53687e5080a1f9a536c3ff081a1fba535c6e30dce0fe43724a6994d2103420c878a94d31f9c209878e94cf115c1e44a658aae0a9c2ac4a6389a2151a530c75b0b0a1d3a2c3c7ff0fbe161c3fb4a5f8dce28bc3764a5d8912257a150c4cf0542132252dc80f10f919562b3817f0ac5014e029865494b311a42ab4a5781aa072407d81890439295621b888694a713dc3e3499d89d62672516c24110bd287e47d89e189f60cfc2aa499387f2287a03fc00b00fd1ae600686b892af264c4ab49cb8a1a272a480c423120120461138810936314245164613855e184a1a8c2ad06a1170e28685c287a713e41e94943855a250a3b8c2ad0ee1265e28689e08e571014395422b845626c24cac7b7132d0bce3d58994849b28841794043808609321a6c06d06990ece20e83b291fb0fe447e472984321ca24acc1af12b1224627c8890892b28243a74421884212524c3c471130d1d7e3d8875e918300bc4604669806219a212ec03104b9096e018825a8e77044c39d4a5181ee04a204ac0c901290136036804c949f05540f8434d869a03a21cec04b014209f41ce809c949b0c344774a4b8582100c1334a498872163c28f4a4784820bba522c1d30eb5290e3c58a2f0f9929063e282db0fa528fe1d483fd078528f618687d3135e1f1251dc40304aa278608785a113c20bfa51cc1b90cb928de09089be946b06d40e4495982062562021c435008526fe20e89be84b300c412c4a33836a047410681c89463116c5024a2f88061224440477987fa1de2161c2c30715177e1fe83a90bbd204611c8810945b0d5c40284d705f503560e680d5039128ae29e82110aed28a600c8138944f0b9427846458c8a12da422c33701c22112512c5291439288e17782ed046e0cac1e086410a950a8e17782ed0546093a510c02d005e0732422c38d108a152a4e2c50d09aa135c1f189c505fd287e286845707520f8c323864d1046186c2a384d705fd287622b85f7140d286e09d8017027d00ee0d7803b1433040c0a048df836e237a4cdc99b05fd1c26283848908ae0fe438484b903fa195c0e485a10222280250bc0ed02292856283820309221592509c10702811c2629184570e110f1e341863f078d0a96152825094231d340cf86f8941f1c142be87068dff1d4c0cf86fe90a7115c4298a06941b06dc0dc864a94171d542c487589413163c3aa47438e861f82503c457140b0ea41fc83c28257213c0954a0389ee239a4e5c3570912280432686490c361a444e582fc94030ea41fc83e093ff10f44fec04b028127ee02481408d9b0ddc18f88848ae31a6c368859b03b6023c37485710d9a14544fe81cd13f623041c049fd811e13bc0db81b911d208c44ee86dc93f7166c047869b0db60734460883506160e5c04d48c187d6096a2b8c6d103b61ba42b884370d9b221c36e45718da2166c0ed86e90d9a1bac4b986e3011e))) (q (q (ReplayFast.packedGroup 6 0x48447681cd09c613bc0db8aa914e61d2a558c03f02712aa604789af13ba08c2021c4e309da04840218aa894f729ec53986d09537076c3684a8f8062140c546c1db0e992a0e29c853b00251ed627e87b494f707740184a7782420e5c4df88cd039929ce0ed803094db23c402f487f9472197409281c88f6b092c1774109849604240de45f788ae17da1b9c10701fe1972018c03106e6143e38e81d30ead00c61b9803110fe29cc3da850f10422a32287c57d0a1e160c536887715062a6c341863f08ae074c502871894e721fc2138a73110e1d2a539c87f06e6109c4438a6383a61c42490c04500bd21fe1b9859a87d7160c2c287dc878f07d42ab437380620fac3ab887f078e023c25683c7011e1b0408e8373008a02721b9c08f1276017c2778372878f0f1c3ef86c1155a24840458a73125b011407380a092432ab4269c12109590f1e55681210d8229ec490808b010e1ff4539804511561c0c53e87f714c6048402288ab0e06134c2688429125a222c03887f7076609fc22f87e9046e0f1c2a34921924229da53ec89b101529ee55681210d8207340e784ed147206e44138ab3007e0e5c4ac849908521c0c53187f694ef2ab409086c1095a022c0438a7314ee0114455825915621f1429884fb0ebe1ea417684ef1036072253bc6c1155a0484256808b14e610a4025813f13e301cc0504921955a0484360857f0fee27c4045808714e6011445587031242298e556879104b20b044df87e90816116c5314921808a0484214888b00e209fc00f8a390cba0eec4904a73824224ec02f84ed0947128c55948ab92b206bc455865c94c72ab426983c30c7e196c25b84bd090606540cf8ab302721c0c1dd81030cb9297646f81c90cba13bc4ea49f1824207340e784ed0ade2aca4d4c077099122760ec875690ff0fac44e447d88fa0f6a3d8c12507e10fae01883eb0f6221fc5318a690a3d21fe3d8808f14c629a44f8851c8f6321fc3d88821151d24ee51088271019225608c88948f6321fc2be8a5d0b0629ec269887714e62a6c22b86830c7e1ec41fb83c290ff109c28f842713f2137c271892087d700c41f58585139a00c41f5858512750fae01883eb10fe298c4d4825a94c70e0447484e10a3526a653184e31351298e0478a2103962b2441349a990fe023c28e89a90a35270e35a8aa290ff29dc0ec8a7c8f63221c547443789e6270a1f5c7b10062298c21283eb0a36138c270843687d7023c1c083eb10fd298e01887b1011e147428f89f189c6269627089f08f6300c456283f70836107c4d287510eaa2adc3ac87b108ae18fc3418a62956f15f44e6c8210e952696562841b083e26942128ab703b21b8437586e70dae02a418682c110892696018857d12772084561491f8f760c343c248f180720282285ca21104e07240e581270116017a284c04700bd09ce4d28546806300c413987ff0a161c72139c2730b36109c44387c90a161c42139c91f0a0e142c38c403184e600c43ff85070a121fc43e98121011e12b60e682a514710e5e01f8121039e0734555886b012d010e20e8042854b00fc04e403180620a9404784ad0616138c2708a2111ba23a408e825b0f7224ea185c4ad011e239c28e851b04b623a418584ef072e237409a809e895b04844fc84e311b90a9646288f0806327340478877106a00c453488870a3a247427184e111ba072c183811d0242036412d837700be226c14682cf13fe12b4486801f054a132a534c427087a096a4e6c8f11183048421389f9139a2474271892f0062096406a892d00bd09ce139889d8eae0dae0ec86e884e709cc28d851f09c6138444e875b0a0e14243a9836b0e9910de46e88c111d10dae46e83eb11d109ce139843709a2163c44e875b0da228243ac85070a121d4c3a6877d06d61d4453484570bee1ec244ec89d0a0e2ae455dc1d90dc92ae62848ab915862ad604784f7156a221a55cc1d90dbd10de4e48273886e2ae4478808f0a3e20d4139825a9573208455c8abb09c6146a55dc08f11ba147c1f5883495732aec3e444379572164c56388f1011e20d4018825b086e147427184e111ba072c183818d01b2017c564c04701392b1e55c8593083e2b16443874b1587076436e4ac1910e1eea55ccab9157e141c4854abf8dca2af60ec87529573162455c808f123a20d41f588dd039e0acc277830701b2087402b80e901352aee28487ba95732adc284890a956f1b7c0ec874c956b0b6c4d789dd07d6233446e48f191e2141c28487ce812328e4048865c95670fd433483ee9563127c1dc83f4955f11b41ed4aad955a140428187ce955b1f4c28687f0955713b409083f114362332552c34715492aa609088cd137d0dce1b98306954f047402f48cd83722332552c0110012004c3334aa38496091c1478aa18022004c11747b189a61ec254fc3b709e11d7e27d855914ca0cfc3af48a7836a229a54ec24305d528e60db8a3893131d5423489889537134447f4a99805a00bc0e74a978f2a10f437648f191e21fd254ac111152707f40e748f18a1a1f5a3f0c7e111e220023f0c57d0b0a1f82548c7c90afa1f1a547c7c10a1a1eea287c7f30a1e1c7a546c7110a1e1f0213bc23704ed2a0e3f2850f0e2d29fe1a3876894fb1d34286875294f71fbc53cc50d0fa129de372850d0dbd29ce3e6850d0fc929b638d850f0fdd) (ReplayFast.packedGroup 6 0x107e0da8a3300be0fa43fb89cb117e044431d88ab14621c0a1f4c43b15090eb62e082b3909e21ba063c0c70a2502e601c802f00b6010412e80b9048b076c3f440b9809610d444a827d04f6091443789ad010e027c041c0750499016e01c825b106a016412d81bf00b6076c3d787770d7e1fc43c8873b147a020a02dc25b03b61ebc3bb86bf0fe21e4451e80a5010202e202cc1db0fa500be016802f00b2016c54c82b30439031e063866c852b137449c427789ee1ef201cc039029f1b840ec874e81330ed42244039936209dc01c87590f4a2084443859307ee107c52a875304b61d144d7874d06ae0c3412a80990e46245433e80c7821e2a1c0634099910e107c3a983f70eb229543a2825b135e1d344408491061a0d5c3518747037e077c43989eb0cfa037c06e868b0b72249a01cc2770da226c42a184f30a36147450583f70f4a02643a68357029e1df421287510e8a096418688b50e460a5401c854f07590a5634a8635139e02d44db4039937a14bc1ab896d12fa22942b181fd090e1b1428e84250e8a0c3435286a30e821d1c0e581c90102021c0458127024a0fa4325805f09e2018401c82d701420bf406d810f0c5a0a521d6c52f05821a8c3a0874706560cfc1a3854d139e21543b4862d0c62120c246848707721784345860108920fd44b68143022207941d6859d014e204452185b4916b02643a684f30a3a10943a2830d0efa1d441ab83f70a86146c50588b50a9e2394240847110c21da245ac537036a23940fa88b50ab9239616086f1130a116c25e86630cc2177431a8165139e02dc4db48b5867e0d1c3b48673128e277c0f8820f05be23520a7c27713621e9404c874d06ae13cc28e83f70a3616242a18a0b0ea6159c21887510752053c391852f12e21a3c43285c9078a0b5c424414f8ea60ea40da8537117e18ec5028a31078a112c378823703ea053c2ae84ab067e0d1c3b4867310be11223d2c2770e95159e12d8a6f106a1d3213bc9b11586208444382770b26107c52a825b135e076437586df0dae0d5c18689ec8ab7177c186825513c509de4d88ac3110e20842c4809903b21b7c373835704ee1e64186855b022607fc45286950c6a03844db455b9362026436f8357110e0fdc41085890dce1e6418687a509ee06d429b80e1136e18b431c862f021e1a2c2d68865096a07f40e481cb07d2020449984f0896b15a42b3822509aa12c41e1427793622b0c410858903b21b9c04c86df0d321b4c44381bf14be1b9421884890dc609dc089852f03fe229434b86930bce180c0f08a0102f207be07681ee84ef1b944d888871042162404c8a5f08621b8c1d486df06ae1b9c1fb81b50a6e22fc2f6862d0c76195c0708a310d9607d40a7896703fa083c1128509096a22d41e082b904ed12d622584b5134e156a45fc4890b421a2c50088e5117d026627b8ab501312a16167827c906b023c41a4a7f810e2162523c33f14fd290e01a826e8187030c17e432986520b9214ac295100e212a020c08f106a23e404e804104b526c61b58ac50ead0fb604782db112e0fb40e549418a6e13ec0da808f05b60acc510898101f223a2216c241085a09d21b5c1db06d5010602088cc9207076c3e248f9811e027404d806d04990266047809884e32a14347409990860b6c12d830705da0bbc18f827106ee033404c48e98a6e13ec27845e589fa291a26dc4db0bc9225e27788cd11d120c611b8a4a8b5316a42a445cd91f21d6a2e2c0fd027206ac0d7805e8b83022c025889b027e05040e281c3156e0b3c406452b886610e43ec88fd0fb9132e21c8785145e1f0a1f3ca2f00290d4e52187e685f71f3450887d084c7047409c42058e9e080e0ed87de83df16742e68114818f1a2c08785a105f6135c26c8567152a0f8a052c25506ae0c044188691018d020e070835704aa14bc0ff8961107e1a5c34a8693066a0cbc2d685e70c3618d4301822503c60c0417d82c3014a136404140b981c20d5c12a86bf0f5e06fc0da889706a61a5c34a86930b5a186c31a8603060224a417d82c307160a5426c82b9017208941028262817328bc3fb82550d821afc3bb87af037e065404180b900be01140f78483040507be12a888107ce0fdc4a04083810617042e285f903de123c0b983e686a706d41a981fd03950d4e0708a2f0fee0d5c12a85670ad226c426a84830c3a186408785ad0c0618b4112838b032a0ae4101c20307ee0ff426584730fd1080e48183e2818f03841ab825506021874087862d06a60b0c1c38295018e081410140c78ace15a42958491109602cc06342038406212c296848f134519e611986788ecb07f40ff870f0e7501e6025843b113601e442787650281294654c8aa7039d22a60da82b31152072a1e3c537078d259e0da81eb0392061e0c38a5082ab0554224426384c6259a284c02b0a112b360c88ab2872303841c842b58e9a0d5c090810f0d162b2426b852f05fa0ad439149bf8e8a096420789bf0ea12b2e31a88ee95930d5c09088050ac607f42418ac7839213b45594ac583ba1b42161c0df05852ae64b0868f10461f1c37b887d0f7d27ce4f987ba93bf14cc4ef47b187761ec255bc017003e09e2554c08f135e096c539c04b013900c653980310a022a3e0ed875294f7076c385426b84d6018c0114a738062141453d8a730e1529ee547808f14f6)) (q (ReplayFast.packedGroup 6 0x35e24485a10d162542052c3b5155d01c616a82b1014a01c401c870b03ae04ac3ab407185aa0294158803909f6035c3a682fb13f2246403b807114dd0d3627d82dd13b1035e05282b101ae0bee16a80390e16075c3ab42d5814a0b5415882fb0257221c095882085f7029427d82b100720b544fc891900ee035c03881d30e321c6c3898a2f0e1901c6025843d120e09f411f807081af01dc27d82db105a210c06b89da85ab074c01c81db0e3904ae21c859280ef29a4441407185aa015c03b812b00e10bde205845b05821b22052c0a503a61d2a156c2af055a15a2178c64107910ad61ab830d139d0ace16c85be856300e42cd41f1861a0bf2055c1eb015607c209ac3bb026904de21888b6826b06ec47440d18c2614b42b240ab81a202aa089c8330ad103a619f8aa4814b00e4388405b8a6a010655182f0807300e43f1805b014a044c09b87f509ee01043eb8887087204b454b87fb0582095418683f710ee280c0748033007e0d3413682a3013617f416b8081131d03a601c87e30eb6016c0528113026e1fd427b80410fae221c21c80e110ee1fb41d4812d152e095418687fb07ee280c04e80a10192020404380e900d201cc09a813104a213bc16b81c905fe07f430e86150c3216b44328603044a28fc25883de84a30a8c00f82ee826b04e408881190ef2188c32680210c0a20c2089c0390b99029601c890a80b71f2401cc03900b602943a58137110e280c21c8566814b00e402d8137005e02943ed80410f96044c022804b0f121ef44438439026a14ac3ee86490d22228439981b5043d044e01c805b026e029402087cb10ee1f643ed87bd1042221c50183f708721e243ee85930a562844324869111421ccc35c811312d2199a089c0c9022505be21c888e826f16d446040a58072016c0178877014a00fc022804b04b620d40b784f7110e10e409a813704a2021c045805f054628cc27584ef14ae08ca128c875039a06e41ce416f80b600e4052804b04b620d4022803f005e05bc043808b00be0acc15a416f808a00fc43a866b0372093404d40a58072016c0178877014a09444108887140601041fb843906a6164c04e8087011605bc186878d0f1e284408983ad0c3d05be43b8a03110e10e41a983f70f9e0bec3e883e7022712241d48103014203a4039806912b2008408882371402191c32488650d220f04450844b02de044a128c25104ba0e2448f40a58072016c01788770a2204b417b8821110e280c02083f708720d4c2c9809d0102021c045835b06ae10b405287a1056218ac16080e10232237c1c585c503fa18e437f88f6814b029451789cb1422187c08885c4885b21dc501888707ee10e41a9809d010e022c1ad83570102208427b8511025a028406d80e9085a1e8415889b70c5a18e4317810f0d1616b443282fd12c212d416b811303fa0bb40da853711aa15440f6442d814a272c508811112b102963c786bb0ee61eac052435b86a61e6c35787630f9e1e1c17d87d106b60f9e31b83ad823217121adc2c109120ea40708103014203a4030806912b2008408882371402191c32685a110ca18d432b83c1136e20244ae84bb089a0d6c0cd884a873b18dc30f83e70c550bde01c805b04a2097417b8389914610f41ce42f78072016c12882f7056b247415a87ba85ef24644f987c6856b132c3e0425190ee023c41a809f14d2096c28e84e309c20934183805500e601d41bb8141121a0a1400f8250856728cc089811d10ee246421c81ad02761eec55c80fd0cd5020e21c82f680b7081401c805b01061d5c3ac82b30b6a1d3418782b50cfa21ca159c7590a461d4c43983370cfa1a0c343868b0ce218d4020825d0e9a0d5c187860b12e20e14063874b07f61d5415c8745085a1d42138c513050225c2041c05b0b2200e40ed87fd0a46020c2da87d304e22b22041c7fd0a461fc4041825d0fa60d5c0708873066e27b433e8687061a1a2c31a879112e20e2402587f7057210ec13e40838fe2148c04788350eca096c02580e110e6027c33e86890d1616b449387810aca08941a787f709060654183843b099e13bc041405b8072016c3ab86a5056604842da874d061e0ad43368513137e012c539808701160ecc53e88ac85671a9401c8753008209743a68357061e031c3a2804b0e960eb43a883fb0a2619b4087868b14e60204043808b05fa0acc26b89710ea9031e2038255018d016e2ce803900b600bc2da812103b612b43e9808701c21f142dc830d0f22012c2148a5d027e21ac05045b98fa60d5c09084ad010216e42f6862d070e0cac2e089bd039117061c3832b024212b404581fd044a06542e0804500be1af456645c1824229f409f87f7085226dc3c845b986ae043c34582fd09ae2b221d9c121083a0ecc44545b58242023c41a88ed10ea0a94118405b80b6167627d89028567012c159454d8912257a159c43b1136230c1594491807e0a8a20fc04b075b090421a827a85ef226c09f40b98d821fa421a827b112a1b6a02dc0390172016c02580411206097401781db0fe21f4c1d480e114e60204043808b083e12444cc852f03fe258434b868f0d2616b42e48603044a0bdc0ca87270fee10ec1d64491805e06d4519853700be0fa42ca87f7117e18ec518870303ea0f1c238875e883f03841ab841f133214bc0ff8961107e1a5c2f380b303c5) (q (ReplayFast.packedGroup 6 0x540c080310ac200e418583290fa606fc3f48319025a1e443fe86c10f5e1afc3bb81c701a215ac538814907fa0bcc1e6873a81a300540c0803106160ca412c87d3037e1fa418c812d0f221ff429187af0d7e1ddc33e86830d1618042b2848308d61cec0f787f1029204841f987f707ee0342235c0150062158401c830b08571b041e6c20f041a1ee427c4329935e023c269825a838f06fc00a87e906320c2c09687910ffa148c0c087af0d7e1ddc1e6856b0a9229c4195814908d60ea41fe825b135e1f4c179873b038e0ca21e6c015061606fc3f48319025a1e443fe852300621afc3bb867d0d16249c2b2834f09060f3417a81c70e7607bc3f88121158d071e00a80310ffa0c643458927069e0f342d0830b0fd21e440ef81b511ea1fc424085df0222071a1e6c0591482274218cc30b04030054100871d03fe1cec0fe80310ac200e40c086c107620c6421643b1823210b218cc11d0f7201fc17c865c861700541b5426f803e08ba0c0c0150f8905e602584b51116060412e415580961c3c47a859c82931fc421186c10242231c256803f011e021c12c87b10cb9005600a8877002a05243be8aba829300c42b08039139214ac315801503b2166c36986d90d360f740188561007213dc4b9842b110e096c36b86e707ee26bc24486df0b76095436581490d9e06d40aa833b068225dc29f86b508de0b7c4e0861e829312242dd852303fe228406b83ab0d2e19f42f3856b089e17ac0f181e108ba0c6407681790291055641481b50082055401784a514ea111c32081ca82ab06d4020802f09d6049c2378154824f0b7455182ea805f0ba41e684f0802b00bc0188561007200544e487ea805f005431580310ac200e4093802f13921572017c0310ac200e4524861d09ee239c185802f13921e4c3ea87f30ff223f42a686490e0a1a44450873b14661ae43dc807f05f2197a093c62b002a00c42b080391042162c29540158c56049c00a855f0c3a1f940188561007229243f384890f461dac096852309ee06fc473830b0a3a1e2c3e683f704aa16ec37e82690f02035c1d586970d2619f408885e70c0615ac2f5844f07be117419583b1105209bc39d81e303c20c640bc811511d509be35c821f12b2189200ac62b024e187400a85910c5618740188561007229243f784570ad61a0c300867d0d161dbc3d386b7025a13dc473830b0a3a1e343e783f701a209a60fe81ff04d21cea00ac0310ac200e452488530ace00c42b08039149204b442986bb0ee61eac27b81bf11ce0c2c28e878f0fa20fdc13780150e760bce29181ef0bd60cac2b5846313ae0ea419888eb0b9e0bcc194c63b129d0bce2f085a10d1607842ef8a15142d07be33e85e10b421a2c0f085df142a07ba00ac0310ac200e4429826f005e28cc3dc807f05e621f438086b9002a0be601f80a085e709541d485230cfa1a0c2d0868b0c7e177c1ef8a15124e0444247835f06ba087c03082f304720ca2137c1fd03fe1ce4134c1b50739049e09381d90dc5049e31580310ac200e4338858f03b21b9c05486e50ad619f4341868b0c02166c36986990db21a6c0188561007213dc55a8975110e1b7c36b83f701a207f40ff86cf036a072c0e4808b010e0494093867b0c4103462918031124e159439e835f06ba123425981a701a216dc11c85b1004609a417c826e8cf71ee453646718c5600c42b080390ce2163e2c788208ce3214c0ec86e68c8313ac27380ce8c57298c31587bf10ee2b0a315c62b118a2b0a315c0310ac200e44e487c70f822b0c52488530f85156e01880388857163c2154491869a0d0c2c689e909ba2052014c04b0921009e014802707c50ca623183c080fb01f419445278012004c4c044f992aa017a05ec489146212e43f4844b01790e260ce8388843f06d410f42ad89fa13e2068c2ad01a10ffe0db8a56865b0cb429343e188061a821d5c5070e5d0e261ff83e0810b28841c4400b8016021206bc50701ad08b611683aa872f14342ad400380060e5a20ec41d14ed087e510821e8b8b143451d400d801a17121f4c04907d1177e28685de8c3f13844c1460d862628f227cc3b70c1903a61a180e8814b13e4052461d89ee27e22f1c0450271024e016809300bd172623c83c6822b173c08a45c18f0220f447e45b9844e08b41e045b58876226c4fd805e88d70dac09086c1095a023c043808b04b211aa191c323015902163dc80a101360114042805e8b3b097425a43d78b1a0f5a0c0c43b009604f40a0818111361ee4046809e8b23074c38c456783a61c6a2afc1d30e2d15760e9871e8997012c0908429027e2acc27681c90306132a2a8c121027e065422b856b0d1215062d689b9044911ae2118a7d0f6200fc1f340b980961fc4047808704ba02e425a846b0fed14ae0ec86ea89971ee404d80a10116142225ac43b10b511ae1fc84570ec10f5e23983d71121071e0e7808706d611ac35c81c702060f9a240c1db0fe21e4438187e910fa11943208a3e885b28d423541c7839e022c043836b08d61ae40e38ab107cf076c32e43e188b6254a1d6c87d08ca22e21ceca99125a20321c4c0d5113604e21adc5590a6e19ea0bdc17b07c10d4e240876885f7109c28f42d589021572038c04f0041010627385410a7e010201cc03900e2291439042b18bc6157a038c0710e9e00e4095c1d30e29) (ReplayFast.packedGroup 6 0x102c1e040958eb61d642918295025a1a8c3a0819d08be151c34486830d0a177431f861102c602543a8840d061625bc4c882b1091a077c0a5859f0ba9025614a84f50efa25cc28d8753017a02543a243d9901e152a1ebc04b085204f21e7c40f08160d9614a875685c300c4170830506ca0dbc01c4309806214bc2d342e388462aac47a408985c602241844379866e0de2106c4fb12d6083429987a880330a8c177800500310f362ef881f147d0ec629884f3116108fe121823f15410ebe29c89aa84631a0c31f8a048123024421a841f119603fc118410b821603c455943a188f60a3a1a9c3530de10a3e14780130012004433c42f989de0b5c48781cc812b12e425e84890582298202dc4f7012a0ebc1a1858b00b6155417c847b07410ebe21b855a874311b41e7855311921da204ac8990ab613dc04a439d88fe11bc3b44295852a27320c4c57703121122158c74b09ee115c20687230a5204b435187470e820e743a28a1d0a8e1d4c34186850d0e166c55a863f0c2227343a6896f14ce26441e182370472136417582ef065613bc158875b1022029c1ae85c6856315842858a6100c20b0418685ab056212f21cec74b0e4614a44438425143a1d4a1a9c47106a50a563aa8a090b06156a04ac58b06860a5428b4019803202520ccc1a50332212a1bcc45f0a950ca629284530a890c9616784ce863314fc278430b881a09ca068c48501a10c0e018851285f315642ab8a65067e11b43b442f3939214c401c42e58a7e02aa0bac5630ad205d429642cd866e16a2006c11900190b1e00586f0858b119446c4095812a027208fc11f09450ae62bd84c10af10ac60cc83508533039c01c42798af616141ba426d8a06095420383e284d30a5c1e04053855e014c1b141938a7a064c359423b83ea0f1c2ac833f130d08a6213821d824223d427683f0843713a42bd420f88ae1efa09dc0ff0275083627d8a590ebd080611482270eba292c3b741d1823a085c0e8406d90d601b409f40cb8196086a024c04904f107fe10881c883df0b1c1c6418b888e062c25341c7851e071a07cc00f01f213c419282e483cf03e40078a26838f004429341a3864e21420c9c9310aed0576223815c830314fc5274179881e2a020abc1db0015055608c865c8293148c47f41358efa096a02dc4e70a66016a089c53f0d6903461d783de817b02f437284190f1902f620184050dad02e60d382c5034502ce1c585cb04d902be08885de813f11944844091886a0f6203fc5370f05002e00580151005002e00a81810062158401c800b068613ec41486c1061601fc54e804b0cba027c05187f701221fa421a8894814710ec44d884e8123005402581810062158401c834309f620a454e865d0232027c00687030d8202442a683ed0fe2132c11d887e813f03944894091802a0604018856100720d0c27d8829153a197408c8a390d82250435c87030a9a1fc409a8a3301aa087c16e87b9059a0de203fc30b002a060401885610072002c1a184fb10520ca412c807f00f228dc51c865d0fe2046407f83b707ae03ec3fb81430122027c39d82b11141027e00a830b001600c42b0803900fe06041a184fb105201e432e80ff07ae1fdc3c883290fa6096451b87f104aa100c51c8119076e03ec04880d70cae18ec2ec8489028603ac36087af0d7e14dc35c81570e061ee40cf8163017a12ec230845103ce0ae443683a1010208ac1a78113060502460188561007207f41ce407f8016060400a8561012201fc3fb40918062124401c407f80160c2c03f80150fd20604018856100720ca412c87d30f220d0c27d88290d82024439d852f0b821fc409084ad0116027c01f82ed0d7a028427783f50f72064447a409f8cba21fc1dd821d03220fd2048c015061600c42b080390d8206d41e6839c80ff00c42b08269007101e612582ea80170054401801500160c2c3fe8523030201e41008241086a02bc2b5854908960cac4ce86b080f30054185800b00961ff401885610072060436087e90146024403c80af0ad621f45388703059610ec25a81b102f209fc405801f07da097203cc0a3002a012c018856100720604360820f041a1ee402f807f013e01e405c87f708521542048c0150ffa002c18587e90146012c018856100721b04057856b10fa29c438182cb087612d40d88179109e09fc405801f01220972057c0150616002c02587fd0a4600c42b080390d8219f434585650906027404784cb0171028e00a80310ac200e40fe81ff0e7606d40aa88f50fee214c3f8400b802a200c00a80d106160604018832904b228dc3f884fd06321ff429187af0d7e002c051856b0a920cc414c832b015e1cec05982ed120a078c16b84da815f00540188561085600e2051c0150a4600c42b0803903021b0433e86890bc21a2c2d687810fee10bc0a4873b03c6028c0578225032a064c50d813b147203fc53f83e6832704740e287b901350526107820d11361ee402f80451256027a005c01501a20c2c0c080310ac200e41948259146e1fc427e83190ffa1b040e3873b001621e419589bd0739002e00a85230062158401c86c10cfa1a242f0868b0b5a15943c084830fee10bc0f181e1015e050c11281950326047408c87b9001605220c9c1cf032604fc0458920838f077c1d8842d023a1ee403f814985f20f9a068c0151006))))) (q (q (q (ReplayFast.packedGroup 6 0x156a0a7c25707d904ce3a3813303b61eba099c7470266076436c4133826612343cb4133855e0aac154803102661ebc10287a307521d1c00587b704a61ecc0a785830405094e3a381330f5e002c21b87b6840b04cc3d7874703b221dc36c42038f56115c1fc8644829f20843cb414b887a220a099c1db0e8d04ae15d8333071900e60a7814b040a00c401c825304e604ac3338119061606dc06a82768257052c15887df006200e410282530a321f74101847d025600fc0998081011e022c3e5827713fe04e40a08789022210cc12a89930fb109de0d781ab00bd04ce10282b10fbe00c401c814b062a06bc28b81cf026609da18ac2b10fbe00c401c8205114e1ccc1018529007e052c12985190fba11f40a084330fb20ea447f867d0f7a169c27b82d713b909ce0a582b10fbe00c401c820504a614643ee820308fa06e449d81af008a05041fb84330fb20ea422b87bd09ee0b7c511425385621f7c102814b01fa040c33381b9010e07340988276840b159438a412b840a1ef4410827307d61ef427b84d30a22080c3cf876702561f2c18a851d05b621dc30487150fb21aa40e9867d14c2148c129412b87d613dc2698a030f12080c43b87d907c21f8c53083b1025504561d4840301a21de41ef88eb02fa04521f5c20308ae0faa2d6c087114d14660b785ad0a3116d6271893a8b5b138c2d5c0451275167621d89fc8b23134426a863d0a2515ae52d81788297052c10242b183b61d3a0a5c14b04e616420a5c14b0fb21ef4443874f08660764370413589ea04d4158414b84061bec22f85650e2a16743c4814b0fc61d3c0ec86e10f7a0ec6101848d0a3a28743e58529079a1ccc0888265836a07fa0a5c6fb0aca1c542ce87890816080c22f852310a615ac34186850f7a18fc3088887091a126446d86e104b20ec4132814a8b3b1d3c0ec86e114061ef22c8c8210f79107e12084fd083e244412e456583a61d3a1f5c8770fb10f76291856484e7144424a83eb00161f8a0a5c19d08ae052c139899f0ba2120c1d383dd025d022612b80888b1f108c1f8456984de28a2101c2030e9d159e0e2809c8a3b246c12d89ae8407147410143dd82220fca110c5a10912100412a822107b9157e27184df024207340e4808f0ade126a1ebc12107ad1576045805e8a3b1ef4288851d00161d0c410451d8fc2208213bc2770a390dbe28888871042154c534882d011a0dbc3fd800b14121b321b7c4f7110e29a443b882d10420b6c2c2857d06de221417782a304920d2a2a9c88714d2210a0a8c10f0b42266a055c00f02a202aa11fc2a70f5900ae015823e84df00ac137406d805601b2051c02b0145154601585b4810700ac04144a38056128a20ec02b083911ae015846a8a9b00ac4d645498056270229fc02b113514b60158980845f00ac1174235805608d2144c02b0511149e015886e851700ac1454233805608ca141c02b0505145e0158826842b00ac10a450b8056203227cc02b0c0d0e0601588ce80bf00ac02f42b18702146a135c25504d5083e10787c281d300ac14182890516158415880390cd613ec1bd80e9051d012621d82cf00910f7612a8407091217140408a9301ad00b6211812107d900ae015802d01390ac627f800a83d30f740f4418b87ba062a08fc11f0561042e08582b087af0f5c15842e385c60ac2222c3dd088908061ee8200843b0874158422984520ac226dc8f50561134e4fc82b0899728dc15844b587ba22a2259c9bf05610ece1d982b08957142c15844a787ba2ab2252c83b0561010e02182b0894729f4158449f91260ac2001c0030561107620e82b089372acc1584499956a0ac2248c7990561123630e82b0830f0f740c342fb85f60ac2240c3dd14d511f646282b088f725d4158446b918e0ac2210c42105610df61be82b088c31df41584453925e0ac208dc11b0561049609282b084af095c158444789360ac2220c49f05610eee1dd82b082430484158443f87ba110220dc41b0561108e21182b0884f109c158442988520ac2094c3dd02510fd61ee84a687e70fd415843f187e60ac21f7c3ef05610fb61f882b087cf126415843b987ba12aa1d0c3b9056109761ee825c86930f7421f425b87ba096a174c80b05610b0e009815e85631d4c0ed87f107ce144415887db0b0a0e82158c2b10e32074c3a942b185622a3c3f842b187da1fbc1bd803105d21fcc55e86e50f3a115c1a482b1087a1e343e08aa90f9e0c341f687ef05821fcc161832b0ea6152c392868704462b2a1a4c03106f60ba416183f706910ba617489c6885b0fdc28e41e9851a02ac276844914ea12ac0f4805d11a90b0e3a98a8f0fe20b0c0ec879c85870fb43f78a8f0fe21f043a9888700620dec41082e90fe610b43c682c1058610d622b8844885b10f455d42c38f820b0c3c68a8f0fe2280c55f42c3951e1fc4186867e82eb0b044ae82b506ae0cd41c582c301ba184c0ba84ba816b02d41c5442b820a11f21adc45f0e6d0ba62be803883bf05840ef81f505d20d6a03fc4fb00fd0fb61f68752884b00fc509413b823204ea1f6c1db0fe2002c3fa858307cf20843e043e38afe22221d8c45f0da90e863fa800b0ea50c2e0db81190bc624ea0f1c1e31056151a174c58b076200e2162c4fd05d2263405282dd07410ac644387c082c724044c6414b9046219416240bd88ae) (ReplayFast.packedGroup 6 0xefc3e28075036a229c29e81ff0422039449d80810222048401d839706920d3c2bc84c112b501d61df8791007e040c0d584c307821d5c00587ff00b203940188075032a06c41c081af0fee020c08f83f90582120c12a83a913a501d601f8103035604e42658121069201d449d851700be13a40668729098215ea03ac075009e00840b3824903f215fc23c893d02d6287c16140ad8dd2130c1e0875700161ffc02c80050372021c2d689f703a224ec446873b0222048402281af01ce01a414787910f8a0b7c42c80ad050a0a3429d815f020a1fa412785df11ae191c54587fc820b041427e8141079605aa147c28f0dd1130e1e0875700161ffc26181b9010e204c49d43c18eae002c3ff81b70b560f02261c65d11e200fc08181ab1226017a1e0c00f036e0464455893a845f09641f940e58142039c07281db00be06ac081811d001a002c1178a510a2e27dc311422f810e022c02f800d0356040c32e86230b6a165a08fc12100b20bd449d851709da073c08f855c8437039c4aa418589de142a0b7c05905ea00fc125810700e204e4035805f1276061434680930107145c10d893a8093012400f855080e3092c083802080b3016447c8059011e0a9444b40598b2608bc3a6858d00e205bc08c800f0b0a06dc06a81ff0e62016411b87cd01061f442d784370fa908be0b781b7023216340ff80d511be1d341dd849b04c2076c17d87d282df01c42c6874d045e27dc2c2826f027a05bc213805882df05bc2c64085827a04e40d980850986131428b84e90aed08be2c6812102df05bc2c9822f0b2a0f043e88439151a1f4a1e0c78702c212bc2cc8348845f01c41e0822f04861eea1e0c3c10b1916260b0810c82df16340b783c1837224ec022896882df1be4038858d0b0a09bc117816f0272256413b851712f505be2c987cd0df216342c2816f0fa204841fc83a9022201c411b874d0b1216cc0fa87d50062115c1e0863b0c7e16843418a0103b6152c24187d3066e081451545b38a7a08440da81eb03da068c2c04589824201c411b85930f9a1cc42d785890fa916be1fc83a908ae14a42fb83c08b1316343a6843700b105be3a6816f00b101c654685950cd2164c3e6858d0e9a1f4c213890708721e1c3e880711276138c0dc81b70b2e161431b85a30df2040c0d5805f011616222d1c2f710ce28c2038c5950fa610e433489070f0e164c2c680710b331f443e686f90e9a16642cb82f70cb2208c21b83790fa9166627b87ba80e3011402a87d30cd2241c0068599020601c22ccc6370fa61eec16f84f70545165e102851a8b2b2a3456087d28b271d3443b80588b1b1d340ab87d68b1710bc2124589854a18da2c2c03f008a161431b426381ce025a0d5c1ab04c516060c585808b0b06dc49d45818af6256c29c8818803706cc07382d10035132e01f8a18827706dc08c813b01aa14fa00dc01b0d550a3e025896885170bbc3e2428985160a24141834b051d107628984d510710a06289828111490ece41187c30f7e1f1c22b83b1866e152a1d2c4570a95024e18f836c808713c42bd82dd06d9009626583b3004a107402184db04b201140c880928733039c072805e84670b7c119421582c207da065c5750af2145c10a81910195053e16f82430465046e1dd811b029d0b2e1558828847b080c2e440b3874a08f2028c3130a25008e40087e109e61db42c487fb05961bb43e4848d03a61c84011851d0fad008e16083a90336095418687210dda0384018840b0efe01440118061034e02cc08785a10bbe044417c884912c6099a059c5ed0bfa18b41128267071a07f411b832b0d02142a011c30d05821b1c1cc85af004617f42c040238d8e0e642d78255061a0ea4018840b021e168449480d1132a08e4011896480a3095418680310582102c0288359016626dc3168631021e1684300892901a2099c0118239076216ba0cdc19b0b8516060118316811b0b8404642cb83b21db214cc313081e16a213fc43b059609fa126c937011e0a64126430589f60aac2aa42c985920c121d9c41d010e0eca1d7c183075d15961888357018d158e24e805e8ab70a042b145198022262a25fc50302f11296288851f10ae0fb6005874a86eb0cf41578008811b02341ba43eb83b21d2a099c5fb06cd03a60ab874a802303a40084115826604520bac13302e906660998198845b04cc11641a9826606a2115c13304550f86099884a876304cc2cc43a58266168a1d1c1330bf10e7e099860e873704cc2de4399826616ca1b3c13311d503a60ab881c817f0aec1b3402582421292000c025017e0002008c3990e9500263b480110026002407443998a6614d455186a6832f122c0cb84ba86d300e403a836887270aac1b484bf0ae90a7e13e827b053e0022063c507018d0886283822083c714a40f142b78a1a0ada0c9c21103250dee1bd859286970dec1a5438f86f616521bbc37b0b2d0b4e1bd82d286eb0dec1bb436d86f60dd201cc3a300710da61cf803886cf0e9401c40e781ce00e2072c0e500710cf619e8038868b0e6c01c433b867600e21a1c39900710b46168803885970b2c01c4341872600e2199c38f00710c561b6803886170d9c01c42c986d200e215dc2c900710ac61a08038855f0d1401c42ab868600e2154c58d007109ce2c0803884a7162c01c42058b0a00e2101c57f0b1a)) (q (ReplayFast.packedGroup 6 0x20417f8337034e185430c810f1046180c31683290256009a0f5c511032e10dc3fc415989ee239c1b74117877a045c0ac80fa839f022412b804b085201d40e741e3861e07460eb81db03ba062a0e7c8c30a4d062e38580590da1058e0b1802081a707b40f5818b1166034c2bd41c388b61b520e0c40106ae14bc13841bb92ba0f820d7c2c10869069e19b80e1034d06a623a8020834f0e441c384d70c5a043c15b4177897a05dc25b41a18ab6144a01bc03704cd065e3fd800b0529064e3f6800b0ea104060808020831b0ea44bc8970830729a4443417f85ba0e7430f417d8a0210720bdc41500a1030e1f0822b018505be22b88d082cf0f1c010415f8a2e07220aac9f504f9023e271808f1349053e0c185768267089c0998036828f043c16c85a706360ada0a2c3050a6614d400488fa828301644d786de80a705fc0bd40278752009c3bc83df02fa1dc41b180530ca20d541d1413993520b4a026c09b009a0272098c3110441047e0d088ba823710241e4410d800e15a2082c2910ed103be007871c81cf0c9c069c0d306d9038e257885d08761322066c0e303dd02f6194854508c60e7a05cc3b7037613c2056c2030a31019625c84b700ca06a204bc1b7153d008637881db004102160a782ea80eb10a408d407387420c62038c4f708f501b620d849e80d3036404940218de200840ec86ca80431c0c034806d07ee10e421e84330e021bd437e82c70e0e00841028a0f0a2a1bc403884d109ae149437b845705820ea451182db0df20c3412a85ff046e08e416086f30d3a0bbc17582db06561be4392830d04aa066c0d38351070501c637b845705820ea4379869d11fe268405c867d0d061a1c2458485021e18fc31a80bd046e08e401882ef05d60b5c16d832b0df20d44329406d8e06221c37b40698e06123437b4049811e26bc16d825b13ba0c1c46688e111ba09340c680d90a11008641086f6803f0a341fa401b803e28a2007c6e9001e1fdc00d8121084601d200dc0210dd21d5c00787f700161ffc02c82f504ba01b400d8791009610ec03a811d007e015410c893b030a138c0668a38807f10ec29f855100be01a4431401b8dd20084007801b0fee012402c82f504ba01b43f484a70e061cec35f87770c1a095401f81110bbe193430d89290bbe191c432864f075228fc2338455073e16940a280ee807f1ba4007801b0fee01643ab800b0ffe27dc03a8071036e28e401f808504de12b427482f5011607043e2868d01260ae2038c6e90eae002c3ff805905ea0974010800f003618343fb804900da1fa425387030e761afc49d81cd0392018404081fd0f8a01c423287fd103615fc106407187fa09541e68a3f0c761784087899705fe0c040be84d706b2051c029401b8fee1d5c00587ff0b0e01c4039875700161ffc2748a39007e021400d8517039e15dc045856280eb1d5c00587ff104a24ec28b8a39039e286c045853e80e31d5c00587ff00e201ce10d893a80db01b4217813b0eae002c3ff89f706e6197401f808480db1d5c00587ff00e224ec03680450acd01c651c81c3054901b6217875700161ffc49d81cb008a06cc0438373028101263fb87030eae002c3ff805905ea06d44538a330a7a16b40ff821100e624ec040808b0222046409081b304ba01243c8807100da162c3f440718ffe084429e85870af2068c0c9406d87fa095417a825d094e002c3ff860d072e27140a8834f0cfa15e42bf887b0ff901a61678ab6801f008438186e90eae002c3ff805905ea067c034800f036a16b40ff807306e6044409081310fd209741fc8a3108b618fc1e6865b0f221dd455b400f80d2003c0dc81b704de13bc271828a801f008438186e90eae01a400587ff12760154022806d010e072c0fe800f0fd207dc131819f00161ffc07082250bde208c1bc87c50ffa0b7c42c853106460f4a007c00f000a0efc086406d8dd21d5c00587ff12760114010870300d20dcc3f480710cba02843ab800b0ffe24ec022819f00b20bd406d80e700ea048426d806d03fa10a411287910be6184417b407581ce09742d180750f2101c638183730fd2116c3ab800b0ffe24ec022819f11be07f40388a050a82190a038c75711be07f438183730fd2116c39d819f00e21ff429481e30162176a038c0f50eae002c3ff811900b20bd424d88df0ade15cc22081f70ebe1f12034c6e900d201c2039ca390eae002c3ff85ad02aa07fa038ca3900e21d5c00587ff127601144f8813880e31d5c00587ff147224ec022811912d21972034c4af0dd21d5c00587ff007e02b4034893b023e13bc3e2807103860272038c03f027a1ed41a440698dd200fc0348121027201cc47840698dd2016417a8021015a09643c88703020a183416087570806016412a82f5094e0154030803f033e002c3ff86bf0eee1f142d187e902de01c40888069012e020407081510bda18b432b82250716202440388d1032e031422883e0820b039c47840e581ce0282056c75700161ffc056893b09c613bc066c9d50f8902b602c82f507ae097401f80758f8a013e121869f11e1008637483c1015a197401f8103035601d43e2824301920084027805e810706c42ce407580ea1fa43e2803f0eae039424981030356130c00587ff049613f4038804f1276017c276872908560dda03ac791007e1d5c00587ff00b2) (q (ReplayFast.packedGroup 6 0xcec1764047808e0392053c2a70695019e033825c80df05ac084403980de0d3401c80e9004501be01c8023055201bc004837508ee03a427d86c5060901be01c802305520a1c234814501d100e629882a9014e00e415782bb017e02ac1cc4039807214c4053822700de18a2055c49d029e133201cc53105520c2c19e803906d2032a053c06f0a620aa423b80a703b61da418583930e95029e29882a9043627a418583930f8901be29882a9092e15d4154849708d2029c2668315075e017c03783810141029e18a84690a620aa419982d107c6017c26f8188812b1d143ac816d0ea9023610686eb140e1b8a043c00b0ead01ee37480778436083203ac25502a101ce043804c80cf0b6c2f2406580be048c0af4053861e0a02024c19107e50106288836a806b012c21d842104ae01d4170829e805f0e9c1d4802c800300bc00080230a22002c3ac400180ca0efc024825f047a014c096802f0082008c10d8821110e094c21f807703aa00c4288800b0e1612643a680730e460c341ab851100160d9416086a30e82104c000844d08b2019c05a8067065e14bc018862d0c7218cc2f0868b0ba625b401a89a280cf14bc1ab8031056a18b431c862f0c66178434585d312da268c01a80a7056500d629782c1073e184c0cc803501be019c2d2812f016203b40f24073836a01ca000c30d06ae1444005836505821a8c3a0841304be00c4096807b097a05dc25b81a5090e023415a862d0c5e043c3458865079208844c8823909aa136440282fd018600042df408d8a22002c1b281770d461d041958335065e077c4ab872301ba27944b6407b861a0d5c16086610c6a02d415a40778a22002c1b282c1082606c422d81d503861c2c33186610932177431a874d02ca0d5c18682b5016e0e2a032c23d005e0192024c23d005e0124032c0230a22002c3ac805b0325012611e80230a22002c024806480e7077c0868347067e291c0d3807305be0b92032c0710e89012611e802f00461444005806509120122032ca0b104101260118511001600bc0208053047a07541df821b025a120401887590e16012441082f30e9a094c1c480650e4606d40ef810d068e0cfc2a78a47034e02ac0c081e900f612d2032c357075200c429789a3031a1a3c16b886510920f12029c0230a22002c3a5821b041a00bc011851100161d64368848d029601dc3a28053145e1d342a9808d0305014e1298820808313cc529402f80461444005823104861d2c0118511001600c435187410a4600bc3a88457029219f434186850b421a2c31f8611008210340ea872b0e92299c4c884a900e2136411b84990e8a1d3411c82eb045a167c195835d063a17a44938655014e030410540418a22002c01886a30da2123424483a907f225c43c08a3100a60314032402f80461444005802f10ee1b42017c461004614440058395080a008c2448511001600bc3918543012a00c427b86a30e82148c02489730e9a1d1412a8041105201e432583b7020206dc0a683ff0732044442383ab07ca017c10382090c8e0184411839b15120cc4227839e8083122419582b1067617ac3b481f70cfa0ed408485a101ae0f940fe8111039227dc0db864a805f008c288800b0a8602542548461036a221c01782b106761da40fb83b50226042430f8101046500be0da84f700461444005821b1052010403c802f0c960b740938101029a07dc1dc817e84871444005821b0f86125441042318462208411ec0230a220fb2118c54304360dea0c1c1831059008e5228022833b0cdc118854a812313f4120809105be0bba011c7c9004606744348721122e003c10d837b1041008e43486ed0046052c2e640238a8621a43908795047a1fb448b800f09e6008c28d423d90d21bb42e68433110506760ce85cd09e6094c28d419d8b9a200443486ed0e42086c10688770fda11f404d8a33144a1cfa04dc3990142026c022855c829b048c0a6866482db067422f816c84770c34396416d883223420b4c43b0649054e0a9816c82c713f4177885f05ba0b7c1a5816302d20424141422b881e0142113c27306090226084823280eb10a402580750112149a110c3c30e92102c36b41638202058a10dc51104360884257829500161bb421c88870f9108862c188210a3e10e436e821b895e076414a420d804e1b9a0bfc3bd02a611220b0c53b105d021604282ec804305fc010403f82c200fa0d5c1ab0041020e041802083ff0b540104109821200820fdc23d004102ae05580208217058408541df83be008203fc07f004107de1ce8020801b003401041f5847600820c0c181004105760b0815c83df256401041ed855a00820b6c16d004100ee01d802083d7152401041b182c226120d3c673004105360a6802082a7054c010419788e200820b5c46f0041056e0b0815a82d311fc010415982d20082095c479004104360fa80208207040c01040fd81fa008206dc1b1004102760b081fa804f00643fb801d83b61d5200cc01909ee1f0a00cc1eb0a22065c47387c302b2221c219848d0fce0ea41fb8821040a009c51182a300320bbc01482ed04a2112c49a800513ba00740648093004209dc0b5810d038a1602013c7550a22065c47387c302b2221c219848d0fce07ac3e8878f10420814186825507ee29e43b984ef05ae074c38d893b00c20114050809d01b6) (ReplayFast.packedGroup 6 0x40ee8756800304bc00f84f7000a0bbc16d874d05ba0bac19580370e8a00040218759052a1d04351834b05820c3414882a700d61d4422b83cf0a961a0c34286870c7e184431a81770e120e144b78350800b001402680430eb2007c27b833700c901363a8823700861d6414a80370e8a0f3c1d2829500861d6422b82f0806f0004038801e800b1184000c0430eb2007c27b8295016a1d44002800109ce148426e80c70bca0cac2f5874504b619f4343868b0c6a25c41a7882d0e9a0ad40324005816a1d440218759003e13dc14a800505d60bbc42f832b05ba1da415882a700b60f543a283f708660b04368835b03da0222002c005016a1d44018801f09ee0a543a086a3046e0904551874504b62184055840306560c7c160882d0e9a095411d830d0bfa180405385a10c62034438483510709000605a875110ee110c00280b50ea2010c3ac8031003e13dc14a821b0e821b44202859b00ca25cc00087450e9a0b0412a830d065a0d9c2fd80370bfa1804087865b012a01b4506804d0d6a020416b82fe80b702d402d8750800b02d43a88877000a010c3ac829508ba02d43a88067053604bc2a586830c02166c4b980010e8a08ec3a6412f803e04a627b806480cf0a54033800500861d6422e8129053a1a142a5412980860ce43ac4067816a1d4414a82bd057e019c3a2412781a60422010c2df024d00161498297046e010c3ac8295052202d43a8801f09ee21dc368840502521c2c4b9800506b60bac17782dd004104a605a875110ee07543684021804207ac3b4412783d6008205ac01f10420a54021875908ae0ea41fc8031003e13dc51182d7016a148c0ce8a6081cf039c085411b84360bec09082290236035c1be40a7891617f430085a10cb60f940b984ba80b7007c27b805b0482019c093813705d60bbc19080a6824f28b400f40678862007c120812700ce09d2093c01f04820bac1a188e281fb03f4092c1030c9502be271850b01e2017a016c031081e144c33685a1005a14a4291872309c607740eb81d10da21c2c06984db015e0722016c031081e144c337882313ae0cc433b860504be137c3a088ff0b521d54195833906ce16c40ee81d703a21b44385893f05ea0964135802c824715841c7411b8ac20dea011c57b0045044e2ba8022821715e401141098aee008a080c205004503ee220802281f30dc401140f78942008a07ac213004503c610b802281db086401140e9893a008a072c4970045037e1f3802281af15bc01140d38422008a067c57f0045032e2be8022818f14e401140c38a7a008a05fc531004502e618880c6816f13fc0d0409d8a0e070204cc50d028d01ce07a810a800b001403940758a1a01d2029c50300a5025e281856a809f102c0b7403d807a013a048c45b0235023e27d81f480fb06cc0b4406f885e04ea000c13500010056299801480db0ed4037406b89ea01b2032c5970001018627d82ca808710dc000403b804e105a00cc21b0031007e05f874a802f13fc47e883702f100562368098802728b40484007800e10cc443808e800f166c05b80e10196030c2888015004625cc09a808f10ee208444383f7000e01e412587b506560c841a58163136608fc0cf803b0c3e120c00b80c904f207f411285ef0bea208c31a83790f2629343ea40078a22005406180b712e6008c003873b011e21dc27a80730512007c0db81c903fa004c0a1852b0a52245441581e08027030c05b80cb0a2200544b98023026a001c04784f510ee01cc1448821036e007c0e4856d012e0b5c0af8061039a020406a826103fa0edc0b0888707ee1184070803101f604041e8819f00762524112848b090a004c2f685ef0522043c41183790d861dec3c987d506a207c200fc0c3016e25cc04784f510ee01cc1448461030e144400a802309ea0edc078801f09ce14e429d8a83011e2a8c35681bc803f007c4b981c50232013200fc0cb09ea144400a8119024a10b409180f1036e0edc0618023016e001c0fc8973026a086c0e5808b00ca007c0218161090611141fa803b02a601ac0ac403b833e035c32c882303b20de4375401f81f2079c00f857a800f25cc09a84f50a7a06d41088265114e16b4003852d076e02e407b80cf00fa07ca003c03b000e229c04585ad04ca08440da853d0956017c0c3818f03e6068c4ad4007800e099402b812908c100ee2d68211036a14f44b9813509ea086c21984d31276237c069852d013a00ea06bc4bb09720b0422f87928197086c0ec820c816f144400a80b70045030e2888015086e008a060c4fb068e07fa05fc08f120502de27a8596811f2b0c43b81db0f7e055c01187c504361f0c047840b07f210343c286dd11ce02fc451408f8f8a055c01180b70f0a0fac36e88e7114602fc3e280b70f0a0fac36e81570046239c271843d1146012c531808f127609740aa40b7816e1f1c0ab8023086e1f1205bc0c109061f14018821b0f86055c01187bf0a860fac36e80b70b2e12942708a69084e0b241d487bb04aa0f7c3238865140d03063e281570046030421b87c681831f1410d87c30182055c01187bf07d61b745318a2b05f6289439d40c18f8a086c3e1815700461efc548820507d61b745318059061a06ba05fc55f14c502de3df87c504361f0c20587c7041e0b0425b83b30cb102d64dd8546816304e426340ab85ba)))) (q (q (ReplayFast.packedGroup 6 0x26dc05d81ba805700640ee8033000a055c00d8745003229ec00281570006006404087590da2007c15584fb123602ac04d804705d6021417689b5046e00ac16b81850122045c51981910c761c8c03983a9061100ce00281570e8a01b404080190006116c002803f02ae12bc01d81e300be00da00dc1d700330014005c00b0195000e00c801b03ba08340028081075a000c018c09703a1006e00d8029800a055c01c40038006001200dc01903ba08340f181dd000a055c04084ff03a2019c01486d100360bd42b2851304ba1d14337843b00962194438823704f500a604083fb0822006a001c15700ce01b40018744803700140ab86d10846075c385818b02420bd4412821f0e46000c12c84b3043a07f4029400388460f5c025801b0b12128c0458002803300140058364800b00a40408005003200f40188745006a010c16080cb08b6103c096810102f619bc33a88650c2212dc24180cb025a075c1e1870b03160e9c09080328087032c0218080806b00140138029007a032c0188745062602042078019025a040401a8759017e033c02680890846037c08980d90a7e049c15082d3008a0ba4492404d800a009c014803d003202fc067801f009a032c10a81d70e1614740da80d301ce02d2018c03d0032001401480810062013c065801f039e1d34187892300bf19bc432804b0852032c204845b03ae0f0c38583a70242252c02ac0c907de13e409f404f8196010e22d803f83c6010a01ac465066e0192018c0050096009c01e80cb003204b4014808100621d6423281d70e16062c187804308d500c60028027003200a405f80cf0062037c01a808900fa044c03480d900be03d422982150ab100c60028027019e02fc01e804b019600640e8806705ea0974018810b021203a4072803f00aa03e4285876909c606d410a8a6480870fec28088f2807b076c00c8005025a00a4040803d01ee116c00f81d301de12345018a310b461e4c31f8683076100f60968043015d00c600c800501da03c401f401b823206dc06a80a28033006c00c80050062076c096804301dd00ce17a849a8063074c00dc019000a00a400d8027025625fc05f812d00621c2c0c582f5003e13ec046403192fe009c095885d017e06fc00f84fb011e15541a38a4701ca038c26682d3102e042200dc01f003200140148081021a0bd400d825d02361c2c0198745009603244b4803100be003401e864a80671c2c04083a901960c3c49186770c0a19b42d0812d020212bc000874104be0b0404c823b04aa09b418b8239069204440198115027a27dc07581248037032c18789230cea184417a801f09f6102405f81d70e16048401189f70e8a0b04027849b090603ec25d84b7148e0654225855501ae136c506801b0d19013e09084ed077608d405e80d503de017a018c0bd0356040c5064023824227dc07e83d68033013c0ed80a90ef61b0c0278005005202043fe80190062074c38f8059003e030c2468a0307520fe43c982c1061a09540cd80e1019a008c09c8a4d136e20242f8844d06560d44300893f00c5008e01180cd84aa0c343168631021e1684300813480470b041d4819b04aa0c341fc8139089a1164066832b05d60bb426e823705ae185c4f3834f06fe120c258889f004504e616083a90336095418683f90bfe191411b8239090a0bac19580cd870a03341a841358476177c11b811105f20bba054c04f000a02a40ed80f7803204b405740a9809e076c05440af83a603ba054c04f01020014014801f025a074c0778457033a1232027c005005202043ac80cb009e009c42e833700ce07440f180a905ea04b408080cb0c1616a433685290e46034c0da82e3026a142c12e83e90e8902a61fd83cf0bae0ba2049c84f04dd013e09681010eb2032c19b810d061e02ba002c0050da2010400286e90086013a026c4fb0aae01344c4406981be02240348112811b155452380e50212044c0768092809f01b402080f700da00a400f86e91042221c2b886df0dd6086c05483370a961a1430886870c6a1a0c31f807704361bac040808d0922013c1868337044623ba09bc4eb05b608ba07bc1d900d900ee2888081081200ea014c0f703b600a209ac1b500ea136a07bc01f01ee04b4094812f801e143a093c0df0846133a057c40908ae0192014c0f7003e049c04d805700ba047407880af129a142c0c28029136a02841a083450215049e385811b83ae032a086c1d1019502f608e80bc8203032c2818505031503de00280f715361ba207bc1011042007a002c1d90009030e27d84f70ff902d606180c101a602d40f9406b81ee01aa065c0010ead03060618126810304343a882450102030450187be81831d4404080190182038406587eb066e1e2c0e9871700b20bd41868a4d04b218b4317811b1046100c03a88790e690306060810d82ae1d42060c751048a040408640818dc607643a84075836a034c06081c90102044403a40cb8ea2076c3a881570fd2032c086c8210f7d031e29a89e08183034c0e540bd81e2072205ac15d0391029e1af835d12860e6c231826901790256173824b0a9a270a044c0df021101c60ed8758801313ec08685370182059c0268197001101b600286d080d703c4084406783b62492032c3d90a25016e27f85230b51013627d86ee80731d5401c8758806f00041818756800b) (ReplayFast.packedGroup 5 0x314059404780260c4c280817b0cee181410086350cde208c33685a10582100403883371082113c42682cd0e120e341c283a309aa037431383e106c222f42e1402790e601c2012c4e509da006c0e340138026007a011c4e30372011c0114013800e004c033850e802726c40098024802f005c0134007800e0002001c095000500860108002802b00540014025804a000a003c0070005004e0098002808f07ac0014045815a000a021c06f000500160028132802300440014041884a000a01fc41f000500f61628002807701e40014039814a000a01bc7b5000500d655180028067001445740318a32000a017c6b5000500b607f80028057041c0014029848e000a011c3db0005006e1da8002803306a40014017885e000a006c4730005002627e8002800b0efc001c005001600a43a0801f001a001404085110006019c0df801b07f6005c2a1800903ba1c8c368818b061e159404e875510ba006200bc00d000a005c19b81e300b5006e03386a3037e003400284ff0a22000c00d800903ba1c8c368818b0a5e048401182f5061e0d5c3a282590966144c05b866d0cee19d4241868b0c6a18442c781750ea9006e00284ff001a000c04080170a460cdc036829900461d12004c4fb001a000c00281fb0246002200bc00502ae1d62006c01f000a002c0ee8005001a055c368400d802e04a400280870096000c0ab806712d2026c06481ab001a049200bc01b0102005c00285230252021c27f81570e8a019c02c831111a5005e0948005010e019c00281570eb20aac001802b00fe13ec3a28129010e020402c801701360bb426e812100ae01740c2830504c204da015c4fb000621841a9401b803601ec020801b0da100a60ab80048037006c03b800500ce021a00dc003041a036c00d843b0096020c4b4809304fd006e03b8005010e083401481570102016417a8259005e1d1404d8171023a006c211844707e1006e0028081097e19dc302866f1046219433685a1021e0c4420786a30e8213fc291825501720f7c17c848f014e018c11b802d05dd0066002808100061d643a2870b031604ac101804b08760d5c07182e9027e120c1fd811102fa02da001c01903ba000c00d8005003200c404040038102006400184af0076001400d81d714f600ac0ed83ad013e1d140908429074e012c02a80a080572a6c00c401b805600640ee801b0066097c00281570032000c04087590da2007c385818b0556026c17a8017136a1af408e82590092136a019c0810006001400c84ff02ae12bc01d845b062608ac16085910cda19bc33b86750d16219431a86110b7202444b7811f02ee08e416086a30ee2)) (q (ReplayFast.packedGroup 4 0xc4a2804901e202f40c280371419000e00986d10002019c04d800b03a20c440048759080e007400b8043035a01043258a0d105202f4195805a8003001c000875703b2001c097800183ba076c009800108021404003800300121b440058759062600440bd866d0cee043c2d0860503a2075c03382550476003449480d1046e0014016802b11ae0a441198a0d004a13c2006c0130016001c00187590316095411d892901a208dc00288d700720412000c1db0026003400e800700061b440058759008a080c01f8017080e00040198925068e096c058814109062202006c01d03b6001c001875904060062001c0030eae0764097800383ba078c00181db0026251433788230a861a8c368800b007e009c0234003800622740ee80038026150c004800303c601ec01f825b0f220c343e98a4113de0bbc01482e10695002e00986d1007e1d12001c00303b602ba001c01300061d5c3688101007e1d1420380510cda19bc41189150e46074403a80668007055c00985230016141c368803f0e8a101c16640018eaa00043ab801112fe003401880c7124a291c00180e500d600e4060801501e6056a00cc01900021d5c00889250062031c523800300360084011802e8093004c33681310026148c24485010cda19bc345882307ba25c4198844f1512) (q (ReplayFast.packedGroup 1 0x143c000c1db03ba1b4400180010556018401d864b005a00f400480ab136a00d408b809b1249000e00980010eb2002c368874103a2019c188809b00ae) (ReplayFast.packedGroup 0 0x3e00040038757000607640074003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h10 h14 h26 h28 h58 h64 h76 h96 h108 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u25 := (R u28 (R u26 (R u10 Z1291 10) 26) 28)
  have u30 := (R u28 (R u26 (R u10 Z1300 10) 26) 28)
  have u18 := (R u28 (R u26 (R u10 Z1302 10) 26) 28)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4167,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1560,Z2652,Z3654⟩,⟨Z493,(R u37 (R Z1888 u5 5) 37),Z2799,Z3875⟩,⟨Z897,Z2195,(R u57 Z3001 57),Z4013⟩,⟨(R u71 Z1161 71),Z2446,Z3293,Z4102⟩⟩,⟨⟨(R Z87 u74 74),(R u28 Z1612 28),Z2679,Z3733⟩,⟨(R (R (R u76 (R Z598 u74 74) 76) u92 92) u108 108),(R u101 Z1934 101),Z2847,Z3908⟩,⟨Z952,(R u101 Z2307 101),Z3105,Z4049⟩,⟨Z1198,(R Z2483 u108 108),Z3322,Z4119⟩⟩,⟨⟨(R u76 Z182 76),Z1752,Z2696,Z3780⟩,⟨(R u7 Z719 7),Z2028,Z2890,Z3934⟩,⟨(R Z1022 u92 92),Z2366,(R u121 Z3150 121),(R Z4065 u96 96)⟩,⟨Z1379,(R Z2562 u58 58),Z3424,(R Z4135 u42 42)⟩⟩,⟨⟨Z334,Z1819,Z2769,Z3831⟩,⟨(R u14 Z774 14),(R u121 Z2102 121),(R u121 Z2933 121),Z3992⟩,⟨Z1076,Z2404,Z3211,(R Z4086 u42 42)⟩,⟨(R (R Z1469 u25 25) u30 30),Z2616,Z3589,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1569,Z2658,Z3663⟩,⟨(R u76 Z523 76),(R u101 Z1898 101),Z2811,Z3879⟩,⟨Z909,(R (R Z2220 u108 108) u123 123),(R u57 Z3011 57),Z4034⟩,⟨(R u71 Z1169 71),(R Z2459 u64 64),Z3301,Z4107⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1672 1) 37),Z2683,Z3754⟩,⟨Z637,(R u37 (R u7 Z1962 7) 37),Z2856,Z3916⟩,⟨Z966,(R u101 Z2320 101),(R u57 Z3112 57),Z4053⟩,⟨Z1203,(R u57 Z2490 57),Z3331,Z4123⟩⟩,⟨⟨Z186,Z1756,Z2748,Z3787⟩,⟨(R u71 Z736 71),Z2051,Z2907,Z3938⟩,⟨(R Z1046 u5 5),(R Z2378 u78 78),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4069 u96 96)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z2567 u18 18) u58 58),Z3477,(R Z4139 u42 42)⟩⟩,⟨⟨(R u71 Z362 71),Z1841,Z2781,Z3837⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2164 u108 108),(R u121 Z2941 121),Z3996⟩,⟨Z1124,Z2414,(R Z3235 u64 64),Z4090⟩,⟨Z1494,Z2624,Z3609,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1592,Z2662,Z3675⟩,⟨Z535,Z1905,Z2824,Z3883⟩,⟨Z917,Z2231,Z3052,(R Z4041 u42 42)⟩,⟨(R u71 Z1175 71),Z2464,(R Z3313 u96 96),Z4111⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1698 65) 101),Z2687,Z3760⟩,⟨(R u14 (R u10 Z657 10) 14),(R u101 (R u71 Z1988 71) 101),Z2863,Z3924⟩,⟨Z1000,(R u14 Z2339 14),(R u121 Z3132 121),Z4057⟩,⟨Z1221,(R u57 Z2503 57),Z3353,Z4127⟩⟩,⟨⟨(R u7 Z304 7),Z1763,Z2757,Z3820⟩,⟨(R u71 Z745 71),Z2057,(R u57 Z2919 57),(R Z3984 u96 96)⟩,⟨Z1054,Z2383,Z3200,(R Z4073 u96 96)⟩,⟨(R Z1393 u123 123),Z2580,Z3509,Z4143⟩⟩,⟨⟨(R u71 Z367 71),Z1848,Z2788,Z3860⟩,⟨(R u65 Z840 65),(R Z2168 u74 74),(R (R u121 Z2945 121) u123 123),(R Z4002 u96 96)⟩,⟨Z1129,Z2424,Z3247,Z4094⟩,⟨Z1498,(R Z2644 u123 123),Z3616,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1598,Z2666,Z3721⟩,⟨(R (R u76 (R Z594 u74 74) 76) u108 108),(R u37 Z1913 37),Z2837,Z3899⟩,⟨Z945,(R u37 Z2285 37),(R (R Z3100 u92 92) u123 123),Z4045⟩,⟨Z1189,Z2475,Z3318,(R Z4115 u42 42)⟩⟩,⟨⟨(R u76 Z178 76),Z1724,Z2691,Z3764⟩,⟨Z705,Z2011,(R Z2881 u64 64),Z3930⟩,⟨(R Z1017 u92 92),(R u14 Z2349 14),(R u121 Z3142 121),Z4061⟩,⟨(R u121 Z1277 121),(R u121 Z2525 121),Z3386,Z4131⟩⟩,⟨⟨(R u71 Z327 71),Z1813,Z2765,Z3827⟩,⟨(R u71 Z751 71),(R u57 Z2076 57),(R u57 Z2926 57),Z3988⟩,⟨Z1062,Z2389,Z3207,(R Z4077 u96 96)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z2591,Z3527,Z4147⟩⟩,⟨⟨Z386,Z1867,Z2794,Z3866⟩,⟨(R u65 Z853 65),Z2175,(R u121 Z2977 121),Z4009⟩,⟨(R u7 Z1141 7),Z2434,(R Z3260 u123 123),Z4098⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z2648,Z3620,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1562,Z2653,Z3656⟩,⟨(R (R Z514 u9 9) u12 12),(R u101 Z1890 101),Z2806,Z3876⟩,⟨Z902,Z2196,(R u57 Z3002 57),Z4014⟩,⟨(R u71 Z1163 71),Z2450,Z3295,Z4104⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1623 28),Z2680,Z3735⟩,⟨Z599,(R u101 Z1936 101),Z2850,(R Z3909 u96 96)⟩,⟨Z954,(R u101 Z2311 101),(R u57 Z3106 57),(R Z4050 u96 96)⟩,⟨Z1200,(R Z2484 u108 108),Z3324,Z4120⟩⟩,⟨⟨Z183,Z1753,Z2700,Z3783⟩,⟨(R u7 Z722 7),Z2029,Z2892,Z3935⟩,⟨Z1023,Z2367,Z3158,(R Z4066 u96 96)⟩,⟨Z1381,(R (R Z2563 u18 18) u58 58),Z3425,(R Z4136 u42 42)⟩⟩,⟨⟨(R u7 Z341 7),Z1829,Z2770,Z3832⟩,⟨Z778,(R u121 Z2106 121),(R u121 Z2934 121),Z3993⟩,⟨(R (R Z1098 u18 18) u30 30),Z2408,(R Z3232 u64 64),Z4087⟩,⟨(R (R Z1470 u25 25) u30 30),Z2618,Z3591,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1574,Z2659,Z3665⟩,⟨(R u76 Z525 76),(R u101 Z1899 101),Z2813,Z3880⟩,⟨(R Z912 u90 90),(R (R Z2221 u108 108) u123 123),(R u57 Z3012 57),(R Z4035 u96 96)⟩,⟨(R u71 Z1171 71),(R Z2460 u64 64),Z3302,Z4108⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1677 1) 37),Z2684,Z3756⟩,⟨(R (R Z647 u69 69) u78 78),(R u37 (R u7 Z1971 7) 37),Z2857,Z3920⟩,⟨Z969,Z2329,(R u57 Z3116 57),Z4054⟩,⟨Z1209,(R u57 Z2493 57),Z3333,Z4124⟩⟩,⟨⟨(R u76 Z187 76),Z1758,Z2753,Z3789⟩,⟨(R u71 Z739 71),Z2054,Z2908,Z3980⟩,⟨(R Z1049 u5 5),(R Z2379 u78 78),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z4070 u42 42) u96 96)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2568,Z3486,Z4140⟩⟩,⟨⟨(R u71 Z363 71),Z1842,Z2783,Z3854⟩,⟨Z811,(R (R Z2165 u74 74) u108 108),(R u121 Z2942 121),Z3997⟩,⟨Z1125,Z2415,(R Z3236 u64 64),Z4091⟩,⟨Z1495,Z2630,Z3610,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1594,Z2663,Z3716⟩,⟨Z538,(R u37 Z1906 37),Z2830,Z3884⟩,⟨Z924,Z2240,(R (R Z3073 u58 58) u64 64),Z4042⟩,⟨Z1177,Z2465,(R Z3314 u96 96),Z4112⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1703 65) 101),Z2688,Z3761⟩,⟨(R u14 (R u10 Z659 10) 14),(R u101 (R u71 Z1997 71) 101),Z2869,Z3926⟩,⟨Z1003,Z2343,(R u121 Z3136 121),Z4058⟩,⟨Z1227,(R u121 Z2516 121),Z3382,Z4128⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1765,Z2758,Z3823⟩,⟨(R u71 Z746 71),Z2059,(R u57 Z2920 57),Z3985⟩,⟨Z1056,Z2385,Z3204,(R Z4074 u96 96)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z2586,Z3515,Z4144⟩⟩,⟨⟨(R u71 Z368 71),Z1854,Z2790,Z3861⟩,⟨(R u65 Z843 65),(R (R Z2169 u74 74) u108 108),(R u121 Z2973 121),Z4003⟩,⟨(R u7 Z1135 7),Z2427,Z3252,Z4095⟩,⟨Z1499,(R Z2645 u123 123),Z3617,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1600 u96 96),Z2675,Z3722⟩,⟨(R (R (R u76 (R Z595 u74 74) 76) u92 92) u108 108),(R u37 Z1914 37),Z2839,Z3900⟩,⟨Z947,(R u37 Z2290 37),(R (R (R Z3101 u92 92) u108 108) u123 123),Z4046⟩,⟨Z1191,Z2477,Z3319,Z4116⟩⟩,⟨⟨Z179,(R (R Z1734 u2 2) u42 42),Z2692,Z3775⟩,⟨(R u7 Z713 7),Z2022,(R Z2884 u64 64),Z3931⟩,⟨(R Z1018 u92 92),Z2356,(R u121 Z3143 121),Z4062⟩,⟨(R u121 Z1279 121),(R u121 Z2529 121),Z3388,(R Z4132 u42 42)⟩⟩,⟨⟨(R u71 Z328 71),Z1814,Z2766,Z3828⟩,⟨Z758,(R u121 Z2093 121),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3989⟩,⟨(R Z1070 u69 69),Z2392,Z3208,(R Z4078 u96 96)⟩,⟨(R u28 (R u26 Z1407 26) 28),Z2592,Z3531,Z4148⟩⟩,⟨⟨(R u65 Z424 65),(R Z1868 u108 108),Z2796,Z3868⟩,⟨Z859,Z2191,(R u121 Z2978 121),Z4010⟩,⟨(R u7 Z1146 7),Z2435,(R Z3263 u123 123),Z4099⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z2649,Z3635,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1563,Z2654,Z3658⟩,⟨(R u76 Z520 76),(R u101 Z1891 101),Z2807,Z3877⟩,⟨Z903,(R (R Z2217 u108 108) u123 123),(R u57 Z3003 57),Z4015⟩,⟨(R u71 Z1165 71),(R Z2456 u64 64),Z3296,(R Z4105 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1630 u30 30) u64 64),Z2681,Z3739⟩,⟨(R u14 Z602 14),(R u101 Z1937 101),Z2853,(R Z3910 u96 96)⟩,⟨Z958,(R u101 Z2313 101),(R u57 Z3110 57),Z4051⟩,⟨Z1201,(R Z2487 u108 108),Z3327,Z4121⟩⟩,⟨⟨(R u76 Z184 76),Z1754,(R u101 Z2729 101),Z3784⟩,⟨(R u7 Z725 7),Z2030,Z2903,Z3936⟩,⟨Z1028,Z2369,(R (R Z3179 u58 58) u64 64),(R Z4067 u96 96)⟩,⟨Z1384,(R (R Z2565 u18 18) u58 58),Z3427,(R Z4137 u42 42)⟩⟩,⟨⟨(R u7 Z344 7),Z1831,Z2771,Z3833⟩,⟨(R u76 Z791 76),Z2112,(R u121 Z2939 121),Z3994⟩,⟨(R (R Z1102 u18 18) u30 30),Z2409,(R Z3233 u64 64),Z4088⟩,⟨(R (R Z1472 u25 25) u30 30),Z2619,Z3593,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1590,Z2660,Z3666⟩,⟨(R u76 Z526 76),(R u101 Z1901 101),Z2815,Z3881⟩,⟨(R Z915 u90 90),Z2228,(R u57 Z3013 57),Z4038⟩,⟨(R u71 Z1172 71),(R Z2461 u64 64),Z3304,Z4109⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1678 1) 37),Z2685,Z3758⟩,⟨(R (R Z649 u69 69) u78 78),(R u37 (R u7 Z1973 7) 37),Z2858,(R Z3922 u42 42)⟩,⟨Z970,Z2332,(R u57 Z3117 57),Z4055⟩,⟨Z1215,(R u57 Z2497 57),Z3339,Z4125⟩⟩,⟨⟨Z190,Z1760,Z2754,Z3791⟩,⟨(R u71 Z740 71),Z2055,Z2909,Z3982⟩,⟨Z1050,(R Z2381 u78 78),Z3187,(R Z4071 u96 96)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2570,Z3500,Z4141⟩⟩,⟨⟨(R u71 Z365 71),Z1843,Z2784,Z3858⟩,⟨(R u1 Z823 1),(R (R Z2166 u74 74) u108 108),(R u121 Z2943 121),Z3998⟩,⟨Z1127,Z2418,Z3241,Z4092⟩,⟨Z1496,(R Z2641 u123 123),Z3614,Z4157⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1595,Z2664,Z3718⟩,⟨Z545,(R u37 Z1907 37),Z2833,Z3885⟩,⟨Z938,(R (R Z2246 u12 12) u42 42),Z3089,Z4043⟩,⟨Z1182,Z2469,(R Z3315 u96 96),Z4113⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1704 65) 101),Z2689,Z3762⟩,⟨(R u14 (R u10 Z665 10) 14),(R u101 (R u71 Z1999 71) 101),Z2875,Z3928⟩,⟨Z1006,(R u14 Z2344 14),(R u121 Z3137 121),Z4059⟩,⟨(R u121 Z1274 121),(R u121 Z2519 121),Z3384,Z4129⟩⟩,⟨⟨(R u71 Z320 71),Z1773,Z2760,Z3824⟩,⟨(R u71 Z748 71),Z2061,(R u57 Z2923 57),Z3986⟩,⟨Z1058,Z2386,Z3205,(R Z4075 u96 96)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z2588,Z3521,Z4145⟩⟩,⟨⟨(R u71 Z369 71),(R Z1865 u108 108),Z2792,Z3862⟩,⟨(R u65 Z847 65),Z2170,(R u121 Z2974 121),Z4005⟩,⟨(R u7 Z1137 7),Z2430,(R Z3258 u123 123),Z4096⟩,⟨Z1535,(R Z2646 u123 123),Z3618,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1603 u96 96),Z2677,Z3724⟩,⟨(R (R (R u76 (R Z596 u74 74) 76) u92 92) u108 108),Z1931,Z2841,Z3901⟩,⟨Z948,Z2299,(R (R (R Z3102 u92 92) u108 108) u123 123),Z4047⟩,⟨Z1195,Z2481,Z3320,Z4117⟩⟩,⟨⟨Z180,(R (R Z1737 u2 2) u42 42),Z2693,Z3776⟩,⟨(R u7 Z714 7),Z2023,(R Z2885 u64 64),Z3932⟩,⟨(R Z1020 u92 92),Z2358,(R u121 Z3144 121),Z4063⟩,⟨(R u121 Z1280 121),(R u121 Z2532 121),Z3390,(R Z4133 u42 42)⟩⟩,⟨⟨(R u71 Z330 71),Z1817,Z2767,Z3829⟩,⟨(R u14 Z762 14),(R u121 Z2096 121),(R u121 Z2931 121),(R Z3990 u42 42)⟩,⟨(R Z1072 u69 69),Z2394,Z3209,Z4079⟩,⟨(R u28 (R u26 Z1409 26) 28),Z2594,Z3534,Z4149⟩⟩,⟨⟨(R u65 Z431 65),(R Z1869 u108 108),Z2797,Z3873⟩,⟨Z891,Z2193,(R u121 Z2980 121),Z4011⟩,⟨(R u7 Z1148 7),Z2437,Z3291,Z4100⟩,⟨Z1553,Z2650,Z3652,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1568,Z2655,Z3661⟩,⟨(R u76 Z522 76),(R u101 Z1892 101),Z2808,Z3878⟩,⟨Z906,(R (R Z2219 u108 108) u123 123),(R u57 Z3010 57),Z4016⟩,⟨(R u71 Z1167 71),(R Z2458 u64 64),Z3298,Z4106⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u1 Z1666 1) 37),Z2682,Z3752⟩,⟨(R u14 Z609 14),(R u101 Z1939 101),Z2855,Z3914⟩,⟨Z961,(R u101 Z2317 101),(R u57 Z3111 57),Z4052⟩,⟨Z1202,Z2488,Z3328,Z4122⟩⟩,⟨⟨(R u76 Z185 76),Z1755,(R u101 Z2742 101),Z3786⟩,⟨Z728,Z2031,Z2906,Z3937⟩,⟨Z1032,Z2372,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4068 u96 96)⟩,⟨(R Z1388 u92 92),(R (R Z2566 u18 18) u58 58),Z3467,(R Z4138 u42 42)⟩⟩,⟨⟨Z360,Z1839,Z2772,Z3835⟩,⟨(R u76 Z802 76),Z2148,(R u121 Z2940 121),Z3995⟩,⟨Z1123,Z2411,(R Z3234 u64 64),Z4089⟩,⟨Z1475,Z2620,Z3596,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1591,Z2661,Z3670⟩,⟨(R u76 Z529 76),(R u101 (R Z1904 u69 69) 101),Z2817,Z3882⟩,⟨(R Z916 u90 90),Z2229,(R u57 Z3014 57),Z4040⟩,⟨(R u71 Z1174 71),Z2463,Z3307,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u65 Z1692 65) 101),Z2686,Z3759⟩,⟨(R u14 (R u10 Z653 10) 14),(R u37 (R u7 Z1974 7) 37),Z2859,Z3923⟩,⟨(R Z993 u18 18),(R u14 Z2333 14),(R u57 Z3118 57),(R Z4056 u42 42)⟩,⟨Z1220,(R u57 Z2499 57),Z3351,Z4126⟩⟩,⟨⟨Z285,Z1761,Z2755,Z3792⟩,⟨(R u71 Z742 71),Z2056,Z2910,Z3983⟩,⟨Z1051,Z2382,Z3198,(R Z4072 u96 96)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2579,Z3501,Z4142⟩⟩,⟨⟨(R u71 Z366 71),Z1844,Z2786,Z3859⟩,⟨(R (R Z833 u18 18) u25 25),(R (R Z2167 u74 74) u108 108),(R u121 Z2944 121),Z4001⟩,⟨Z1128,Z2420,Z3246,Z4093⟩,⟨Z1497,(R Z2642 u123 123),Z3615,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1597,Z2665,Z3719⟩,⟨(R (R u76 (R Z593 u74 74) 76) u92 92),(R u37 Z1910 37),Z2834,Z3886⟩,⟨Z944,(R u37 Z2284 37),(R (R Z3099 u108 108) u123 123),Z4044⟩,⟨Z1186,Z2471,(R Z3316 u96 96),(R Z4114 u42 42)⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z1712,Z2690,Z3763⟩,⟨(R u14 Z667 14),(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64),Z3929⟩,⟨Z1012,(R u14 Z2345 14),(R u121 Z3138 121),Z4060⟩,⟨(R u121 Z1276 121),(R u121 Z2523 121),Z3385,Z4130⟩⟩,⟨⟨(R u71 Z321 71),Z1799,Z2764,Z3826⟩,⟨(R u71 Z749 71),Z2064,(R u57 Z2924 57),Z3987⟩,⟨Z1060,Z2388,Z3206,(R Z4076 u96 96)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z2589,Z3525,Z4146⟩⟩,⟨⟨(R u71 Z370 71),(R Z1866 u108 108),Z2793,Z3863⟩,⟨(R u65 Z849 65),Z2172,(R u121 Z2975 121),(R Z4008 u42 42)⟩,⟨(R u7 Z1139 7),Z2432,(R Z3259 u123 123),Z4097⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z2647,Z3619,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u28 Z1611 28),Z2678,Z3727⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R u101 Z1932 101),Z2843,Z3907⟩,⟨Z950,(R u101 Z2304 101),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4048⟩,⟨Z1197,(R Z2482 u108 108),Z3321,Z4118⟩⟩,⟨⟨(R u76 Z181 76),Z1749,Z2694,Z3778⟩,⟨(R u7 Z716 7),Z2025,Z2888,Z3933⟩,⟨(R Z1021 u92 92),Z2361,(R u121 Z3149 121),Z4064⟩,⟨Z1341,Z2541,Z3395,(R Z4134 u42 42)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1818,Z2768,Z3830⟩,⟨(R u14 Z773 14),(R u121 Z2100 121),(R u121 Z2932 121),Z3991⟩,⟨(R Z1075 u69 69),Z2401,Z3210,Z4080⟩,⟨Z1447,Z2615,Z3545,Z4150⟩⟩,⟨⟨(R Z436 u74 74),(R Z1870 u108 108),Z2798,Z3874⟩,⟨Z894,Z2194,(R u57 Z3000 57),Z4012⟩,⟨(R u7 Z1149 7),Z2439,Z3292,Z4101⟩,⟨Z1557,Z2651,Z3653,Z4166⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
