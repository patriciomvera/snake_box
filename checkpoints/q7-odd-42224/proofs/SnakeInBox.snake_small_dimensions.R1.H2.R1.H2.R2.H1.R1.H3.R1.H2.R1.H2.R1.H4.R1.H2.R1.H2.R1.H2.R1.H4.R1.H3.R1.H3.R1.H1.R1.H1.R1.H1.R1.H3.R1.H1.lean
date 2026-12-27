import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 138550948364346) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 135252682399894) (lf 68725987057693) (lf 9445881518900173848766)) (node (node (lf 1253525) (lf 131955757547606) (lf 1253525) (lf 1253525)) (lf 105015911309471) (lf 1612349146718330950) (lf 3359011)) (node (lf 18144022470681) (lf 8560262142083443769540) (lf 132507057873125) (lf 3473761)) (node (lf 128655344124075) (lf 122610110882003) (lf 1859795) (lf 117657945423896))) (node (node (node (lf 10268844169) (lf 1695811) (lf 10268844169) (lf 10268844169)) (lf 1548349) (lf 69825364451415) (lf 141304224686273)) (node (node (lf 84628054144109948558278664) (lf 136354877866086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 96716463925156082222497824) (lf 66527500755017) (lf 3277113)) (node (lf 106113677893777) (lf 128657491869900) (lf 8855504637150434525356) (lf 3285391)) (node (lf 7449468967) (lf 48934106505241) (lf 16577781943) (lf 10469670940))) (node (node (node (lf 1695889) (lf 131954818023496) (lf 1695889) (lf 1695889)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3449251)) (node (lf 1270064574955225115) (lf 581699) (lf 136904835899593) (lf 3408201)) (node (lf 1876133) (lf 778319) (lf 140203907735727) (lf 3391869)) (node (lf 62126769446957) (lf 119311441666201) (lf 16980598971) (lf 123156845821996))) (node (node (node (lf 14026940553) (lf 16644694136) (lf 14026940553) (lf 14026940553)) (lf 35738356211743) (lf 9445746396616225063072) (lf 3211543)) (node (lf 2214846487) (lf 126457663258823) (lf 16040943787) (lf 3359063)) (node (lf 15637717129) (lf 123709085524113) (lf 132507192107241) (lf 1695751)) (node (lf 8855301943827497320592) (lf 14967087323) (lf 1139548160517701820) (lf 125356540198966)))) (node (node (node (node (lf 4630585349) (lf 12885549120) (lf 4630585349) (lf 4630585349)) (lf 66524279136281) (lf 139103053766813) (lf 141304359002337)) (node (node (lf 30238650343447) (lf 125359358771296) (lf 30238650343447) (lf 30238650343447)) (lf 140200551833775) (lf 131407277777063) (lf 3309863)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 130307900350637) (lf 3375461)) (node (lf 26941055082509) (lf 8191327264458147414166) (lf 991317) (lf 131951596797976))) (node (node (node (lf 24740957921293) (lf 15301640259) (lf 24740957921293) (lf 24740957921293)) (lf 33539064438813) (lf 123710025195735) (lf 141303956119745)) (node (node (lf 84628054252200188107194376) (lf 138554572243056) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11806208975238511067168) (lf 136904835916005) (lf 3350935)) (node (lf 123708011454617) (lf 5436448781) (lf 62129856929895) (lf 3482023)) (node (lf 12819243183) (lf 53332287332377) (lf 141303956300009) (lf 126454307012636))) (node (node (node (lf 113261375897744) (lf 688207) (lf 113261375897744) (lf 113261375897744)) (lf 139101174472861) (lf 123710025212113) (lf 3178761)) (node (lf 120409073885339) (lf 55531042054213) (lf 16712081641) (lf 3195211)) (node (lf 56628540137507) (lf 1827023) (lf 9372026984762365821102) (lf 3506557)) (node (lf 12953460911) (lf 136904298930329) (lf 16846250171) (lf 136350985551916))) (node (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823216705591) (lf 128658297356515) (lf 3424537)) (node (lf 6375596059) (lf 99135754527527676485877828) (lf 62129722712165) (lf 3539287)) (node (lf 127555161342088) (lf 8855378520966094717072) (lf 141303419347121) (lf 16912449543)) (node (lf 1343636) (lf 14967070931) (lf 210015244632126) (lf 138550679928886)))) (node (node (node (node (lf 319495) (lf 123158187999296) (lf 319495) (lf 319495)) (lf 34638576050203) (lf 1008927827197264028) (lf 141304358969537)) (node (node (lf 10256777044239291965446) (lf 138553498501216) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 9371810785588483047582) (lf 8781695141208057757862) (lf 3522861)) (node (lf 53328528744465) (lf 876623) (lf 132507057823917) (lf 3457383)) (node (lf 90673421238059478307651620) (lf 9076798001593970114710) (lf 17114800375) (lf 94568469331996))) (node (node (node (lf 9887797121270329483268) (lf 17046683715) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 68723839311901) (lf 140202699612375) (lf 9482770504547611443392)) (node (node (lf 720660063086346376) (lf 139654889193596) (lf 720660063086346376) (lf 720660063086346376)) (lf 141300197728433) (lf 132506789404873) (lf 3473729)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 62129856897071) (lf 3375481)) (node (lf 12819226791) (lf 66526963769417) (lf 1153058410315186392) (lf 139648446742556))) (node (node (node (lf 2214731785) (lf 15033172047) (lf 2214731785) (lf 2214731785)) (lf 139100905906333) (lf 141302345474265) (lf 3178765)) (node (lf 1286173) (lf 125907840344261) (lf 7449960491) (lf 3178833)) (node (lf 12282355879) (lf 62128917192781) (lf 62129722695761) (lf 3441023)) (node (lf 11879686289) (lf 1117015867454570648) (lf 141304224768189) (lf 105565330604086))) (node (node (node (lf 1269911) (lf 15435874388) (lf 1269911) (lf 1269911)) (lf 106115691405471) (lf 130307766132901) (lf 3195163)) (node (lf 12819112095) (lf 110514274869385) (lf 68727060930661) (lf 3244383)) (node (lf 58827026571307) (lf 1794259) (lf 9445818464107209818288) (lf 100065759117336)) (node (lf 31339772698647) (lf 1810525) (lf 141304358887615) (lf 13893058618)))) (node (node (node (node (lf 40133315338245) (lf 136352327729216) (lf 40133315338245) (lf 40133315338245)) (lf 105016045559963) (lf 69825498701915) (lf 141304224751857)) (node (node (lf 118209782161559) (lf 136354743648356) (lf 118209782161559) (lf 118209782161559)) (lf 35738356228145) (lf 62129454243941) (lf 3424567)) (node (lf 106113677910169) (lf 1925325) (lf 139104127590605) (lf 3441003)) (node (lf 6936768500368374268044) (lf 48934106603545) (lf 17114783975) (lf 10469531676))) (node (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (lf 139101174472891) (lf 1843297) (lf 3285391)) (node (lf 972865490711117960) (lf 1153027620231151776) (lf 15638257865) (lf 3195205)) (node (lf 1351717) (lf 14832738445) (lf 69826438291503) (lf 3539321)) (node (lf 35737416622125) (lf 123709622509769) (lf 140754200363224) (lf 109962706092076))) (node (node (node (lf 82209907429036952849055752) (lf 15436734566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35738356244527) (lf 8302034753247350751392) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 56630687899719) (lf 16846266603) (lf 3391829)) (node (lf 11879637157) (lf 62128917192721) (lf 111225344864161882050265136) (lf 10200743943)) (node (lf 12953460881) (lf 6376104027) (lf 139104127525053) (lf 13893025846))) (node (node (node (lf 46731190542357) (lf 17046683732) (lf 46731190542357) (lf 46731190542357)) (lf 140200686117047) (lf 1062975421309026468) (lf 3391773)) (node (lf 12819095703) (lf 119310502125705) (lf 68727060930605) (lf 3342687)) (node (lf 58827831894059) (lf 1540282755513507910) (lf 2023651) (lf 109961363914776)) (node (lf 11437260579666835849238) (lf 68725987057749) (lf 9445881521099734106334) (lf 125356808634426))))) (node (node (node (node (node (lf 872488965) (lf 139650460008506) (lf 872488965) (lf 872488965)) (lf 135252212498582) (lf 51132995575837) (lf 9408965512754617893054)) (node (node (lf 1286293) (lf 136353804124246) (lf 1286293) (lf 1286293)) (lf 140200551866551) (lf 1612349146718330918) (lf 3211559)) (node (lf 35736342749213) (lf 7969930299079227113608) (lf 139104396091627) (lf 3490145)) (node (lf 1417261) (lf 122610110881943) (lf 137455464104146) (lf 123155503644696))) (node (node (node (lf 13490069641) (lf 688195) (lf 13490069641) (lf 13490069641)) (lf 35738222026797) (lf 69825364418591) (lf 141304224555201)) (node (node (lf 84628054252200188107210772) (lf 138553901154406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11806208975238779568176) (lf 62129454227529) (lf 3359035)) (node (lf 123708011454621) (lf 1679437) (lf 9298240007368015970476) (lf 3375473)) (node (lf 91277957943850287122169894) (lf 66526426882073) (lf 16577650871) (lf 117658213859356))) (node (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (lf 12953559213) (lf 12986944728738332016672) (lf 3482023)) (node (lf 1270064576834289691) (lf 1613893) (lf 16712016101) (lf 3424585)) (node (lf 15369347237) (lf 909391) (lf 140203773485287) (lf 3416479)) (node (lf 62125695672337) (lf 136903762043033) (lf 17114816747) (lf 125355869110316))) (node (node (node (lf 11879587985) (lf 16912449615) (lf 11879587985) (lf 11879587985)) (lf 69823350956087) (lf 15504023779) (lf 3277079)) (node (lf 4228128799) (lf 126458200178887) (lf 15772442795) (lf 3424599)) (node (lf 96768164659336) (lf 132505178546321) (lf 141303419363565) (lf 688135)) (node (lf 12684927125) (lf 14832853203) (lf 1153060608667254972) (lf 126456051843126)))) (node (node (node (node (lf 4630618117) (lf 13893107776) (lf 4630618117) (lf 4630618117)) (lf 66524816023577) (lf 139103322218701) (lf 141304359002305)) (node (node (lf 47830836387863) (lf 126458870415456) (lf 47830836387863) (lf 47830836387863)) (lf 140200551833759) (lf 131407143526599) (lf 3195179)) (node (lf 35736342732817) (lf 8560262142083443753096) (lf 139104127639725) (lf 3391845)) (node (lf 59927477755949) (lf 9076798002144061571222) (lf 1024101) (lf 136349643374616))) (node (node (node (lf 24740957888517) (lf 15435874371) (lf 24740957888517) (lf 24740957888517)) (lf 68723570860061) (lf 140202833862875) (lf 141303419248833)) (node (node (lf 88520954912905) (lf 139654083887216) (lf 88520954912905) (lf 88520954912905)) (lf 11806208974138999439392) (lf 128108608659657) (lf 3375425)) (node (lf 123708011454609) (lf 5167947789) (lf 69826572574827) (lf 3506545)) (node (lf 16040468655) (lf 66526426865737) (lf 141303956299993) (lf 131951865233436))) (node (node (node (lf 1187857) (lf 1695828) (lf 1187857) (lf 1187857)) (lf 12684992669) (lf 123710025212065) (lf 3211529)) (node (lf 14698143899) (lf 55530236715013) (lf 16175145161) (lf 3244363)) (node (lf 56628540203047) (lf 1958095) (lf 9372022478413690945710) (lf 3359103)) (node (lf 16174686383) (lf 136903761928345) (lf 16846119099) (lf 138550008840236))) (node (node (node (lf 1237141) (lf 14362001492) (lf 1237141) (lf 1237141)) (lf 69823216705583) (lf 1876069) (lf 3473689)) (node (lf 6375596055) (lf 99135754527527676485877768) (lf 68727060930667) (lf 3359067)) (node (lf 127555161325704) (lf 8855446076609906966672) (lf 141303419117745) (lf 17046683655)) (node (lf 12617810068) (lf 16846151899) (lf 210015244501054) (lf 139650191573046)))) (node (node (node (node (lf 581639) (lf 125357211287616) (lf 581639) (lf 581639)) (lf 1414164371881812010) (lf 1135028616763637916) (lf 141304358904033)) (node (node (lf 12282175639) (lf 139653010145376) (lf 12282175639) (lf 12282175639)) (lf 9371806279240076607646) (lf 9076843046387410583718) (lf 3457327)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 139104396091597) (lf 3506535)) (node (lf 90673421184014633310388236) (lf 1777753) (lf 16712130791) (lf 100066027552796))) (node (node (node (lf 112161730035853) (lf 13422420040) (lf 112161730035853) (lf 112161730035853)) (lf 68723570745373) (lf 140202699579551) (lf 3195139)) (node (lf 972865490711134356) (lf 141300197728417) (lf 16175145191) (lf 3506497)) (node (lf 8265006124671490523280) (lf 14832738501) (lf 69826572574767) (lf 3424633)) (node (lf 16040452263) (lf 53332287234073) (lf 140754200477928) (lf 100067101294636))) (node (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 9298023808194401632412) (lf 123709890961569) (lf 3195149)) (node (lf 18143888236565) (lf 13691846853) (lf 1630363545496281130) (lf 3211601)) (node (lf 15503581351) (lf 53331750395921) (lf 62129454063665) (lf 3473791)) (node (lf 16174686381) (lf 1117012018962432152) (lf 141304224653533) (lf 12214362166))) (node (node (node (lf 1728663) (lf 16107044948) (lf 1728663) (lf 1728663)) (lf 140200686117051) (lf 1062977070778040516) (lf 3244315)) (node (lf 14966595743) (lf 119311039013063) (lf 62129722662989) (lf 3277151)) (node (lf 32438613270563) (lf 6241820693) (lf 9445818464106941382832) (lf 102264782405656)) (node (lf 1396149973103861798) (lf 53332555817045) (lf 141304358756543) (lf 12482936890)))) (node (node (node (node (lf 40133852209157) (lf 138551351017536) (lf 40133852209157) (lf 40133852209157)) (lf 1126004373065261226) (lf 69825498701911) (lf 141304224751841)) (node (node (lf 12282224791) (lf 138553766936676) (lf 12282224791) (lf 12282224791)) (lf 35738356228129) (lf 57731273498697) (lf 3473719)) (node (lf 123705863954585) (lf 1794255) (lf 139104127590573) (lf 3457387)) (node (lf 8707709976289488486564) (lf 53332287348809) (lf 17114783959) (lf 109961632350236))) (node (node (node (lf 9961593105864873607174) (lf 123158724870216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685107373) (lf 12986944728738600517712) (lf 3326211)) (node (lf 1269787) (lf 1153027620231053472) (lf 136905372803301) (lf 3227973)) (node (lf 55528357404707) (lf 1695823) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 62125695688749) (lf 136904298930391) (lf 17114833147) (lf 13892943916))) (node (node (node (lf 10805715085) (lf 16107044943) (lf 10805715085) (lf 10805715085)) (lf 35738356244511) (lf 9445746397716005191840) (lf 3260687)) (node (lf 85837127663781805736230924) (lf 98531217821735768159698950) (lf 15906726059) (lf 3424597)) (node (lf 11208532105) (lf 101553901283135817486237712) (lf 13577312605488510795824) (lf 10469212167)) (node (lf 16174817457) (lf 6241869851) (lf 1153060609606910172) (lf 12214501430))) (node (node (node (lf 46730922074117) (lf 123159664394326) (lf 46730922074117) (lf 46730922074117)) (lf 140200686117039) (lf 1062977070777794724) (lf 3440925)) (node (lf 14966579351) (lf 119311039013061) (lf 62129722466349) (lf 3375457)) (node (lf 10994736874783114616866) (lf 1540282755513507862) (lf 2023635) (lf 10201194520)) (node (lf 1396149973036613654) (lf 53332555767837) (lf 9445881521099734106302) (lf 126456320278586))))) (node (node (node (node (node (lf 1409359877) (lf 12885450816) (lf 1409359877) (lf 1409359877)) (lf 35737953558553) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 10537345173) (lf 138552827412566) (lf 10537345173) (lf 10537345173)) (lf 140200551866543) (lf 1612345848116068390) (lf 3227943)) (node (lf 35736342749209) (lf 8560226109437932765320) (lf 132507057873069) (lf 3514795)) (node (lf 26941055131661) (lf 119311441649815) (lf 1024121) (lf 125354526933016))) (node (node (node (lf 13490135177) (lf 14362001475) (lf 13490135177) (lf 13490135177)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 141303956250849)) (node (node (lf 84628054252196339615170568) (lf 139653412798566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11806208975238779568160) (lf 66528037642313) (lf 3391803)) (node (lf 106113677861009) (lf 5436448837) (lf 9298226494919463764140) (lf 3408241)) (node (lf 11879702699) (lf 53332287332425) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 1695903) (lf 138551887888456) (lf 1695903) (lf 1695903)) (lf 12953559197) (lf 12986944727638820388896) (lf 3547567)) (node (lf 10671595675) (lf 46734412161093) (lf 15638241481) (lf 3457353)) (node (lf 1368103) (lf 1712335) (lf 140203773452463) (lf 3441021)) (node (lf 62126769446929) (lf 136904298930377) (lf 17114816731) (lf 126455380754476))) (node (node (node (lf 14027071633) (lf 16913129596) (lf 14027071633) (lf 14027071633)) (lf 69823350956079) (lf 15772459235) (lf 3375385)) (node (lf 2080595991) (lf 1646665) (lf 9224444023324234498218) (lf 3473751)) (node (lf 127555161342116) (lf 132506252353681) (lf 132507192107217) (lf 15301640199)) (node (lf 1540260) (lf 16846135515) (lf 2089087) (lf 131953610063926)))) (node (node (node (node (lf 73735) (lf 12885590080) (lf 73735) (lf 73735)) (lf 1405189058732695606) (lf 139103322218653) (lf 141304358969585)) (node (node (lf 47832447000599) (lf 131956428636256) (lf 47832447000599) (lf 47832447000599)) (lf 7084410014100092207262) (lf 9076870068535266394310) (lf 3391789)) (node (lf 53328528777233) (lf 647245) (lf 139104396091621) (lf 3359079)) (node (lf 59926672416781) (lf 9076770979996205891734) (lf 1024085) (lf 138548666662936))) (node (node (node (lf 42334217805837) (lf 16643981379) (lf 42334217805837) (lf 42334217805837)) (lf 35738221912093) (lf 140202833862871) (lf 9482770506747171700960)) (node (node (lf 119307280490633) (lf 138555109113976) (lf 119307280490633) (lf 119307280490633)) (lf 106115691421857) (lf 15638257893) (lf 3408193)) (node (lf 8264866511433774596240) (lf 14027432133) (lf 62129856929839) (lf 3539313)) (node (lf 11745452199) (lf 48933972287513) (lf 136905775456473) (lf 136349911810076))) (node (node (node (lf 1140957193) (lf 14362001487) (lf 1140957193) (lf 1140957193)) (lf 16980091053) (lf 123710025179345) (lf 3227913)) (node (lf 14698373275) (lf 46734412128261) (lf 16712016073) (lf 3260747)) (node (lf 10846928735012479320070) (lf 1712209) (lf 1974385) (lf 3383707)) (node (lf 132504104607919) (lf 1117015867454570696) (lf 2072701) (lf 139649520484396))) (node (node (node (lf 1269909) (lf 15033172052) (lf 1269909) (lf 1269909)) (lf 69823216705567) (lf 13134568226422339960868) (lf 3490073)) (node (lf 10805829787) (lf 114912455614661) (lf 62129722712109) (lf 3539291)) (node (lf 1400875) (lf 14698602707) (lf 9445818464107210014928) (lf 85772107743256)) (node (lf 1499191) (lf 14967070875) (lf 1720444884026638398) (lf 105565599039546)))) (node (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 1414164371881811994) (lf 1826911) (lf 141304358904001)) (node (node (lf 14429659287) (lf 126459138850916) (lf 14429659287) (lf 14429659287)) (lf 1581121) (lf 9076870068535266164902) (lf 3359031)) (node (lf 53330676293649) (lf 1695949) (lf 139104396091565) (lf 3539303)) (node (lf 90673421238059478307602444) (lf 53332287348821) (lf 16712130775) (lf 102265050841116))) (node (node (node (lf 647185) (lf 13893173320) (lf 647185) (lf 647185)) (lf 12953559227) (lf 8265145767599913156766) (lf 3227907)) (node (lf 972861642219094152) (lf 141300197630113) (lf 136904835915977) (lf 3522881)) (node (lf 2886000675) (lf 15906480325) (lf 69826438324327) (lf 3449251)) (node (lf 16040583343) (lf 66526963769369) (lf 140754200477912) (lf 102266124582956))) (node (node (node (lf 5435957257) (lf 15301640271) (lf 5435957257) (lf 5435957257)) (lf 1564735) (lf 123709622460577) (lf 3162383)) (node (lf 85835946946058649289785356) (lf 15302492357) (lf 16040960235) (lf 3342673)) (node (lf 15503646887) (lf 62128917192777) (lf 13577312605488510992464) (lf 3506559)) (node (lf 132504104607917) (lf 1117015867454455960) (lf 141304224653501) (lf 109963377180726))) (node (node (node (lf 115459056910484) (lf 16643981396) (lf 115459056910484) (lf 115459056910484)) (lf 106115691372719) (lf 1062977070778040484) (lf 3277083)) (node (lf 12819095707) (lf 128107132035271) (lf 62129722662957) (lf 3293535)) (node (lf 58827831877675) (lf 12544200349672429617172) (lf 9445818463007429755056) (lf 105563317338136)) (node (lf 1396149973103861782) (lf 53332555816989) (lf 140204310388927) (lf 117660227125306)))) (node (node (node (node (lf 40133852274697) (lf 139650862661696) (lf 40133852274697) (lf 40133852274697)) (lf 1126004373065261210) (lf 53332690001951) (lf 141304224751809)) (node (node (lf 14429905047) (lf 139653278580836) (lf 14429905047) (lf 14429905047)) (lf 35738222010417) (lf 66528037642343) (lf 3506487)) (node (lf 123708011454623) (lf 1925327) (lf 130307497500845) (lf 3506539)) (node (lf 8707709976289488437388) (lf 53332287348761) (lf 17114783927) (lf 10469629980))) (node (node (node (lf 1302673) (lf 125357748158536) (lf 1302673) (lf 1302673)) (lf 12685107357) (lf 106389051217826615441096736) (lf 3350935)) (node (lf 32437673631771) (lf 1153027620096835744) (lf 132506789388489) (lf 3342663)) (node (lf 55528357404677) (lf 663631) (lf 140203907735787) (lf 3219847)) (node (lf 62126769446959) (lf 123709622509721) (lf 16980599019) (lf 11543412780))) (node (node (node (lf 10805715081) (lf 16107823216) (lf 10805715081) (lf 10805715081)) (lf 69823350956091) (lf 9445746397716005126304) (lf 3326223)) (node (lf 103914654638235) (lf 127008023060679) (lf 16040943843) (lf 3473749)) (node (lf 15637733541) (lf 132506252353741) (lf 13577312605488242360368) (lf 12214255623)) (node (lf 16174686353) (lf 6376087579) (lf 1153060609606910140) (lf 117659958689846))) (node (node (node (lf 46731190509573) (lf 125358687682646) (lf 46731190509573) (lf 46731190509573)) (lf 140200686117023) (lf 1892455) (lf 3473693)) (node (lf 14966841503) (lf 119310502109321) (lf 68726792429613) (lf 3408225)) (node (lf 102266259734699) (lf 1540279456911376406) (lf 2056419) (lf 13892780056)) (node (lf 104465886920854) (lf 68725987057741) (lf 9445881521099733975230) (lf 131953878499386))))) (node (node (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 66524816023607) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 140200551866527) (lf 13208364209916567142438) (lf 3260711)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 139104127639781) (lf 3539297)) (node (lf 24741897609229) (lf 9076798002144061571270) (lf 991333) (lf 126454038577176))) (node (node (node (lf 109961364504713) (lf 15033172035) (lf 109961364504713) (lf 109961364504713)) (lf 68723839311931) (lf 105785658223678075989245982) (lf 141303956250817)) (node (node (lf 84628054252200188107210760) (lf 136355548954736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11806208975238779502624) (lf 132506789404901) (lf 3522875)) (node (lf 123705863905425) (lf 6241787981) (lf 1957999) (lf 3457393)) (node (lf 11879702695) (lf 66526963769429) (lf 1693419987324829752) (lf 125354795368476))) (node (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (lf 16980123837) (lf 123710025212121) (lf 3383707)) (node (lf 12550643867) (lf 55530505183301) (lf 136905372803273) (lf 3490121)) (node (lf 56628003266595) (lf 1695943) (lf 8855513644349823500462) (lf 3473789)) (node (lf 132503030849709) (lf 123709622395033) (lf 17114816699) (lf 131952938975276))) (node (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 34638576148511) (lf 15772475619) (lf 3408153)) (node (lf 4228112411) (lf 44535120437257) (lf 1941613) (lf 3490135)) (node (lf 127554490237064) (lf 8265082710607389065360) (lf 141303419347153) (lf 16643981319)) (node (lf 1540244) (lf 14832853147) (lf 210015244632158) (lf 136351656640566)))) (node (node (node (node (lf 188423) (lf 117660629778496) (lf 188423) (lf 188423)) (lf 1531963) (lf 139103053652125) (lf 141304358969569)) (node (node (lf 10256777031044749778950) (lf 136354475212896) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 9371810785588751483038) (lf 9076870068535266394278) (lf 3457325)) (node (lf 53330676293661) (lf 745551) (lf 132507057823949) (lf 3424615)) (node (lf 90671650296583557193433100) (lf 9076798002144061472918) (lf 827477) (lf 139648178307096))) (node (node (node (lf 9887797112474236461060) (lf 16912449603) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 68723839311917) (lf 140202833862815) (lf 9482770506746634698944)) (node (node (lf 119307817394313) (lf 139654620758136) (lf 119307817394313) (lf 119307817394313)) (lf 141300197744829) (lf 136905372803303) (lf 3440961)) (node (lf 8265006124671624773784) (lf 14832771277) (lf 69826572574823) (lf 3252619)) (node (lf 12819226795) (lf 66526426865689) (lf 141303956185305) (lf 138548935098396))) (node (node (node (lf 5435957261) (lf 14362992726) (lf 5435957261) (lf 5435957261)) (lf 16980091037) (lf 123710025179297) (lf 3326217)) (node (lf 981886983952629915) (lf 97926681079912863791333380) (lf 1925227) (lf 3342667)) (node (lf 10847144907794593103878) (lf 53331750395977) (lf 62129856946257) (lf 3408255)) (node (lf 12953460909) (lf 1008925627905540248) (lf 1711436585126035516) (lf 102266795671606))) (node (node (node (lf 1728661) (lf 15301640276) (lf 1728661) (lf 1728661)) (lf 106115691405487) (lf 130307766132963) (lf 3522841)) (node (lf 10805829783) (lf 119310502125765) (lf 59930565189677) (lf 3211615)) (node (lf 32438747504683) (lf 1761491) (lf 9445818464107210014896) (lf 94568200896536)) (node (lf 34638441930775) (lf 9224371956933029675162) (lf 1720444884026638398) (lf 109963645616186)))) (node (node (node (node (lf 13745036271621) (lf 131954281152576) (lf 13745036271621) (lf 13745036271621)) (lf 105016045559979) (lf 53332690034775) (lf 141304358772929)) (node (node (lf 100615985504407) (lf 131956697071716) (lf 100615985504407) (lf 100615985504407)) (lf 35738356260921) (lf 1908841) (lf 3408183)) (node (lf 106113677910173) (lf 1794253) (lf 132507057627309) (lf 3359083)) (node (lf 130304812916909) (lf 48934106603593) (lf 16712130743) (lf 105563585773596))) (node (node (node (lf 647199) (lf 13422461000) (lf 647199) (lf 647199)) (lf 106115557187741) (lf 9371954918371161129118) (lf 3252619)) (node (lf 972865490711134344) (lf 1153027620231151792) (lf 16712016103) (lf 3547567)) (node (lf 1306066984232058915) (lf 15906611405) (lf 69826438324271) (lf 3506553)) (node (lf 1450033) (lf 66526426767385) (lf 136905708339416) (lf 105564659515436))) (node (node (node (lf 5436219409) (lf 15302516836) (lf 5436219409) (lf 5436219409)) (lf 35738356244535) (lf 9445746397716005191888) (lf 3211535)) (node (lf 85837127537679366701088780) (lf 1630279) (lf 15906726115) (lf 3375445)) (node (lf 126456052433063) (lf 53331750363153) (lf 13577312605488510992432) (lf 3539327)) (node (lf 132503030833297) (lf 1794139) (lf 141304224522429) (lf 12214460470))) (node (node (node (lf 1220629) (lf 16912449620) (lf 1220629) (lf 1220629)) (lf 106115691372703) (lf 1044961022799544484) (lf 3326235)) (node (lf 14966579355) (lf 128107668906183) (lf 68727060930637) (lf 3318163)) (node (lf 32438747488291) (lf 1761367) (lf 2056439) (lf 10201096216)) (node (lf 1396146674501730326) (lf 53332555767885) (lf 140203773386943) (lf 123157785346106)))) (node (node (node (node (lf 9740205138888510980100) (lf 13422362691) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1126003273486385306) (lf 69825498701855) (lf 141304224686305)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 35737953509409) (lf 62129454243913) (lf 3522871)) (node (lf 88521223381137) (lf 1925339) (lf 139104127393965) (lf 3211631)) (node (lf 7449468971) (lf 66526426882121) (lf 16577781975) (lf 13892812828))) (node (node (node (lf 1433745) (lf 126457259802696) (lf 1433745) (lf 1433745)) (lf 16980091067) (lf 12986944728738600517664) (lf 3416479)) (node (lf 50031738724379) (lf 565315) (lf 16175145189) (lf 3375433)) (node (lf 1417381) (lf 647239) (lf 140203907735783) (lf 3375485)) (node (lf 35737416605713) (lf 136903762043081) (lf 16980599003) (lf 117659287601196))) (node (node (node (lf 11879456905) (lf 16643981391) (lf 11879456905) (lf 11879456905)) (lf 35738356211759) (lf 9445746397715736690848) (lf 3457297)) (node (lf 1302559) (lf 117661570236615) (lf 16846282987) (lf 3539285)) (node (lf 15637815461) (lf 132506252353737) (lf 13577312604388730732592) (lf 12885426183)) (node (lf 132504104607889) (lf 1558297154291458074) (lf 1153060609606779068) (lf 123157516910646))) (node (node (node (lf 10537345173) (lf 126458199326806) (lf 10537345173) (lf 10537345173)) (lf 105015911309487) (lf 61029942616103) (lf 3522845)) (node (lf 1318945) (lf 119311039013001) (lf 59930162339885) (lf 3440993)) (node (lf 128654538801323) (lf 12617996333166656798742) (lf 2056403) (lf 10201235480)) (node (lf 135252682399910) (lf 53332555702301) (lf 9445881521099197104318) (lf 136351925076026))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26ac4aa46438176021c00c80150c8625544bf8875027e05ac4b5896f8b1e22624b5c98f03ca065c23a48fd8b2616541714643802a000c002804b0032014404380bb056a25ac14a80d100a6001c32187b9108620dc45988fd0d1e211447c81e3016202d403a83c90af604c42d980430c320782321c0150032021c4b588f912de25fc321496f82b225fc4b749a78af211d24b5c95512d626cc2c789a6936705040b549a792fe226215ac05300a2006400b804b000e00140018015056a0ac44a8c78b0b121dfa33ec16b03ca076c3c48221048e1e3420284f90cf90ac63ba8779099a1dfc15889a70edd0ac63bc84cd0eea1df44d9804912a20ac40a081590f0a1a3c3c682470c3a0af407882b6856305ac0f282b10b66164c2cb8156936707240b58169028206c43c2868f0f1a187447242b5810e00640258015056a26cc40389b51373162440649b5901620641e584cd136a02da4dbc967103526d609f816702d616e42db81e5034e074c2c8824d0092046c31749b3917a0ad24d8c24303c926be2c389ad8b1221ba138c271009126ae26284cd1353190c44c49a7839e04fc0b549a182a226824d2c7050e91268e0d4896181e201222b5c5b90b6e15ac2c9859512c1268613a81fc933f02dc08c8049133b0d141a3830893370f2c4b2467f8c8a19fa15ac05300a20064003800500060ad4403898993121ee24cbc2471165262641b88b3048e211434788fc856b021c00a82b513121eda4cac1c90091262615987bd12b716243e442b5810e014c028804b000e0014001801505691c2e3a1870a8c87163c43a42b581760ad44ca85870c851a3e11984fd080a19f64c481948c87163c40682b310e90ad615a81410b121614406899910ed0ad60a084c5131e11d427382b50466065434786430cfa036c202840112b50ad64a984c5028205ac0d38997056a07824ccc24703c9265e0ed850d10352656409886f0566264e2c4889885670f2c26685b9016e0acc459499186120c1c19682d4931f16040408074931b11144c5c6410dfd262606d868f0e5219f24c3c59b0715261633086718e7a19c2346c7430d1925463bc89511307163c3bf4981872616da4bfc3cb12b10ad60e482b510c225fa15ac3cb0b720ad405b492f888a1b6649786d892ff02040248119016125f62c3878a92f7073c09f816292f304fc0f449778a3617724bac4c10b6d1a2e39e868a92e716243c54971849a0792477c8ef0cf125be4a9889892db18642dc496b92c625624b4c3c512cf186c2dc49658c3a16e24b1c3cb10e92586171830892bf021c4ac495d828207924adc86d101a0f1c4ad49518f0a13144a8495b825202da4acc0810169255e43688790c1e21d24aac949108525464a8878492a713144a8c14102cd253e0ed85728d0f1c84343493392660a8a480c507120125362cb85b492931fbc41b858f107a25244a5c4c30b71252641b858d108a163c41e89490af216b40a0847508ee14641694949906e163c41e87ef1289251e47f82a6928b130c2d949438bce250648e86fa8d2b1a543a68664927f00ec18986570e7a1b2249ec5bb0bb924ee2c984a90b6524e621f89318d661c0e38287028e831d04497c7430df91fbe3f788451247163441b4921923a1c8a3f7c7ef125e201a3f7c9310fde248a48fc22103c91fbe48f84c3123e050448f87ef12421de430d883b0226186442081e5121e088412684630f7220fc49bc1c1126b14bc153893391fe17a23f7c25504ba1fbc495c5c1047e079c036821c91ff23fc3a5470f8e6a1c3a490c921125e201c040825503ce08fc3f7825d04ae211c3ea859d01260802490c92f100e24ac41d89211263211c3028922925f1874491492d848e079a495c61b124524864918921123e24a61e18595124b130c2db469f8c8a1a7a490c8391242106c2f587510c821b8c3a7863f0d4a1d2c32386fb106e0e541bd8087124a02143cd892787f6043c21f492583ce088411f87ef00ea02ec10a49219242248e47388429243106c2f5874b0c8e1aac30c884112420884126824f0f721e6c0e0810f054d248603781e6923f20f42c78836923b1d343a54907920e17a248dc70f0e6a1d4248cc5c10b05234e15588d30b4d245e39a8732922b118c256848e9227191c370837a9223106c21f490f88ea24362ea81e492171d4434cc7350d3124260aa81ff0926125423381b50a91241e1bd89058ea2240e39a86e29203146419048ff8e9a1aaa47ec83d11f7050447cc08103d123de093804891eb03fc00a80a68c9300ec00f86550e76192235ec36f0721197635e863d807618f432e48f3880210fa478c5910b6523be3a186ac91db1ab4475c7430e8123a60a081e891cf162441b48e5848e0ada471c3710b0523861f7807107211c363a6870c91bf1aac46ec74d0d2923660a088d891b701ac10148d9897e07740b580610ae9235e049820291ab13242d948d38e66234639a86ae8c6f000401d86330e7a195a31ac0010c6e18d235ac6450d69233e3a186d8919b0b4c23948cb880e102c19048c9807a00fc1464217835e085c0be48c7848e1772462c31f0825230e0ab81689183050423a48bf86ca07742b9463b86261b3c000863d0c7522f6121813f03c922ee204840f064122e61a883ff87fe111245bc3f5082e10fa45ac7ff0f92229c111825703820a8a459c08103cd) (q (ReplayFast.packedGroup 6 0x2341bd46338cb600ea000c63300011a9e35b86a68d471d34351406380c6268a29dc09d0401075e216835f0772115a0e3c1d7038e0122189c3130a761b2439e871e94e30f941f085fc94df14f42fd4721865e0cdc2b844238b92136c10d44218846108449f438f8b3e2452149c03f007a0a4a1c4c3890af60e3a32dc7210cb50e9e1d383af0f0529b61f283e7043912c6258853f0ae5104e0688412939b0d2c1a38494812f08040ff8097139929ae1f183e1070d29a6043837a84eb09dc13a8048932b07644ca460185120a2c02445ff8c0215dc2ff48c586322312533c34b068a15ca27ec4fd09f2225a532c3550abd15160a98545091d298e231848c94c314fc2fc4a5f88c611942a5498b83ba008c0b446bb8e5e1aea326c72f0c991b8e046810906f610fc4c586e281570174055802692db13244b646cf8d9e0c4a52ec23d13b5296e11d81ea94b316dc2da84c70c5d295e05388d1055529561ab82ea92c3080c10081b112c126360fe815b03d11cce1aa85a7131a1cca183c3cb099a009418348df840a095c15088df1495294e26383c50b7129460448636949f10541c84a4d877616d2278c4c9098613c44554a4b811a07d2278c4f11139292616c8484948f042422249a587662862336c9a50cd919a639a8668948b095c50b466f8b76174443c46458c8a19ba521c1c10416234a32bc657007529061da820b038228ca51fc2d9090128f625a85b094770d6c01d86d10e76195251cc06b03d128de0aa8a00946b05540ff4a33821e234a518c1730c7528be2c7889c945b15dc515c61d0b65287e03581e68ba3287c2e885bb1453163c4ae889c943f16ec50f8a278b1222ba512c4a708e9288e0a08478943f16ec2c7889d0986287a510c9310889287e2bb85b2943b186446a4a1b8c36224a50cc3550889285e1128a168d971b2c1894a17820e0a9250ac4cd14270f2c2db4a118752044c0514a0f87f60e941648374941b0f0c2da4a0b898216c2504c3c90b69281e25684748d9b146423a4639862618e43664181835a0602502c5a701461cdc501c7050cd9232e2be84651196176a500c20303fe021c12a80a305422346468866891ef046c47b49ff876e169a4fec4ad02c927ee09785dd0666274a4fcc4bb0c4e16ca370c74d0dc127de09281d9057527d611a81e481e703cc031804893e7091c33e49f188520db41c349ef86de0e1a4f6c2630545137e26f858293d7072c02449b38b7626ca4f4c4cb0ae9279e12385de839b077c0e6804893cb140c4ec49df86c601224ecc513064124be03181ab00911b6e297841b0bd911060e283590abd04ce17184b905bd04be2f185df0a06144c2204053825e00f4099405180a6014415440f781ee0fb421b42b190e6187c43640d5836606ac0b440198e6a1b6a00bc26903e9001e03681e6800b005c06a801500060014003804b00320144029892f056225424d6c52f0aa91a3e2d182008cfb182c49e42b18eea1de4266877f13b21e34158824504861db43b7867d0d1e26b2158c9db05621db24ecc24703ca271e2c789ad82821e124d5c06d03d5267e3648312925f035400b800500a2005402580190ef2002402a892f12a1262612789da92bf08ec10e492f8efe133449789df0ed9035e30285de81ab035c06a8589101a265c4eb40d581ae006406a88e68cf3093c0f340d581ae276406a463f8446200215ac24f116503564f1895f010e035c15a805500a601440028003137e0f041e3839301aa19e431f86ad0dfa1624436886b088626b4153841b040e095443c87db050f16741004285850a0a1c024497f9026143440b49558c121906216859b0bf909c613782708ad7106c2f542b381da087410f80f1138d035e15a808700a6014400c804b000e00140048003002a035c068895481af021c159856b01ae201c45e898881af0acc4bf8875103222f44d589970f9222b4202868f01ae226433d81410c8205ac36d81c913ca267a2b5c087056615ac42188b30442035433c863f0d5a021c4d682a704aa07bc3ea89598b2e08022b5c295010e0acc2b5887513c6035433d86410db625644f2c393078e0dd41fd888e93c70884459456b879613344ce856a93c309042ef474b85060802323c6470e9617aa4eac4cd139126de4db8810935b26b406a42b5802e275415a876d0efe277e4ed824f13bb16343c649db8106079a4eac087002a27540258019056a25544ecc5891166093c4ebc58510ed275600a804b0032021c15a8955137f16243d042d5937e0b524aac2b3010a02d44aa83cb12c61634459824f11590ace3cf879b0f5a0f2c26682b30ad5274e2de84418b7e0c821edc3dd07b611024e8c91d0e7d273e13d827d009127360a880489397072c0b449c9879616e24e3c1af00912716231847292fb050c28d84748c871d0c33c42b58032005c3218779056a1314266897d0f09270e2868474856b005c32182b512a1074e09f81d302d5270609f81e0937f0cd419985da937b04fc4b842b5802e190c00c8779056a0154028804b000a002400a892f8efa0a543bf856b07260f143c183fb125e0dd22b5c5b70af223f44c8814102ce05ac23a81e5034e15ac0cb81e093770f244b349b58b76176a4d9c53f0bf526b647782aa92bf00544af496b85ba167c1c646438c86161c4b5498f810202c24b5c64311f626b2321c0190c86) (ReplayFast.packedGroup 6 0x1afa5b1c265037a0aa25b0c087016d2d7e25b85b696bb13341704ae795ce120a47ec35911f92d6e386848096b325045814b57897611cc1968b558aea15b40d5854a96a7131c48449a38aea15b40d589a296a30e7456d89130d552d3e26685b2969b164c25b85b2969710542fc4b49874a11125a3c4810e261b9c1bc4b4582422d0e0ec82bc9683057446d4b3f8b7a1772484c5951211157e1fd8355074a043c2af4adf8e362b7a59ec37b1516028a59dc3c50b612a2630d8afe8ff31fe43ff85890fe524ce123895c8ff324cc26187f8926724cc3fcc7f90b1e1fca499ca89127616cc3fd85790b22165c40187cf0fe61634400897d02821ed40f2847508ee2c9c1108247066a1ff43f682d30a5e070413189c9126608143b94b2b8212028a544c14103ca2a24400858d0fe52a2630c87fd0c361fdc30288030c3a1fb45958077049e17543ca8475150e11ec2bc87fb058616dc297839300d61fcc1fd83750dae24742f4825504c62a22595c7f30b1e2caa59cc50d0bba27ec2be8472966f0ccc23d4b358dce1c4a599c6050bf52a264ac87ce8abf1114544855e966318142da4b2f896e2a6a596c46309252cae47487f8965319bc56b4a33876228ca593c4bf13852c161138b04964b13342db4b23838213e4590c2a7163f157c58ec6ed0d612c6e0d881b30bf52c663078a4c835b06b40bf4b17818e08724f5c1dd13d52c562ca83bb13df10b44f74b1389862c462c7889a961f04fc11d81e4961b25641018255028a0aa424186eb0d612c2e04680a281cf036406d80e70062194c32b4b098d3a29be373837a9243172430982830b3a29ba2aac5e712421552583c6690dfd2c16110823113b61e52581c41b0bcd2c062ca83ce83ab075412182bc95ff16541dd85b095fb13041e28af883ef1ccc0fb4943928610ea57dc9db0f212be62cb85b695ef092c4ed4101817a040406c4af584d22bce2b58af19216292a577c61111e10f7e05f83de95db020c3d440e181c203ac21f4aeb88021e82133c08904cd2ba629e85c30bf12b9e0a281fe95c710b45714ae584d217a229bc5370bd120a63b58831127d0ede1db88368ecb21544148765127d2b8e1dc845a95c30db42c14adf820e290a133c26703e92b76432832095b7044c1524ad990960c8256bc50d0bb5276656a89d895a7145428f8ad295ab143428c8ad390ba0c824ecc89710ae2762568c35f08b92b3e043820091a7044c46949d38efa274a566c225021e0a92565c3f3087d2b26007800d014d2b1e123824f0f2d0c96193832506e92b16126824f0f210416082825b05492b0e28d85e09583041407580a287bf0fcc20c83de954f107c5534abf84d614cc2f44a4d8b2a293255ec527091d2aee046841b15191a1e12b82a50d562374351891d002e07cc1098215156e17ac2f48089034204d41ee80c1029e1a1c33a4ab984ba17aa55bc25d14bd29ce08483fb06aa29ca556c3c515592ad60f38ab381061eba558c25512b12abe0ff8203055e287a555c4b515552ab625a85b695570efc2db4aa98a5e179a553c26d0bd504be430812e954b24842ab4aa3802a02a2550c25d142d2a7e12785de953b0e141014a9b8b2e16ca54cc5910b2e1faa54bc25d0ad52a5626a85469527051446d4a918226041c3d24a8f8fb20c82546c3a914220dec545c6e10cc929ce539855c95131c0c3954a8788c612a423a4a8585de11ca541c56b0fb92a0624684930366152253fc5e714fb24141bc46cf87e60fdc3674a7b8a4e155a53cc25d14ef0a8c47f8a5e94eb0d5c1a78a5294e71cac381844494bf14bc2f44a0b877e282a529c419083e24fa09bc173026d28f630e86051039267e405832092130efc2d848fd86a224fa3a6c59314791d0e30c84af0b651cf612a84150bf91cee30e861b10211cd60b786368e671a7432ec6e706f90b6e19f865d05b51cbe0e0855e8e371c6c3c882230f291ca6254872788c61c7623b8475066a0b4a38dc225045a1ed237cc5990a861232275c1bd09d624fa31ec63d0df11c661c4838b0b3e0b8238bc5cb019a0872248c4910af21252388c5a112111c161d8873282670d1c09946f7836a294a354c34711f90b8e1a382e285bf0d1c16f42e1868e0b8216dc33f05820b6a33bc6a90ced193e354864e8deb1bdc37a46858e5e1a1235cc73d133d000639e80008d6f1cf435c46538e7a194a01dc73b00751a4635b86908d871cd436146a58e861a92373c7050dcd1b1e38286c68cbf1ca432f41a38e52068a02cc72900b11bb639487268dd71ca438846c58e521b12340c74d0d010f7e3a683de826f1d3409b44d38e32134a349c71d09a51a0638b84d28cbf1c6c26943df8dd60f7a32ac6ed07bd068e34981a2826f1a0409b40598cbe016201dc6550075196632c803a94a717c426a85630a9129460078a5086270d0c1894733894a1cca520c22d14810ace02282b28c930034324465b8732196a4c5c4cb131515162cc854492a700944a9414d802205320a7c011029d0d6e19e835a859f0afc16744278682109a212c3410849007e006801e85b7004c16d4091801e0242047c00f011d268e1a58a5e925f1894529471f869624ba079c34901e50da61a2836886cf0d141b3436b868a0daa2a3c34b0a8d10de1a484368a930d2c2a44435869210d22a5c34b0a9503de1a480f68d93167c16e848c8cb7))) (q (ReplayFast.packedGroup 6 0x2034313887297a70a6414f8bd317b52fbe43688770f42106c2008b9c97a72f4c436887703d2106c5ce8aeb81062baa5e9cbd317db16344484bd3883616345ce83fb15672acc0f44b778c3a186440b888110e6223414c829f083607a40418beb0f551e461258981099a06dc0b281450a9a2ddc2f28bd30b6e16cc5f083c516e607940f48971047e093c3fc806b0f222034407873b158e106c485810907f61f44558cab117391e4614c829f03821ef43df87c10f22106c5f5c3fb17392f862db8be10b652f4e5bb824b130213340db8165028a28ac5f285b316e627d431487f903ca07a4157806b12b22f4c5ec8bdd1217023413481fb121615aa5f2c4cd145616cc5b98629110a224420d88770c5222440f281e9048a0abc3d783fb00d61b8c4ac87e881df054413a8049057603bc4ac4b77849613345a78b7717ca18745f4c8b117cf163443c4be58a9a20740e087cd03ca09342db8be1878a18ba5bbc4cd036e059454286050c2210145bb8be097bf163440d4b77840a19b45e947d78b1a1fa2336c1510c02012404d8958880b212c2c68864853b0d2c1a485f88497260426681b702d600540b28a850b22165c2c9859504962a644438205011a20740f281e90442091c121824500ee22c43e687b1053a13e45ef86291126100408485cf0cda028214ec5911532081440e88ab0c4e2f9a125c5930b2e16444c084cd036e05ac00a816516ee0a7414f8205178207940f4807704961f945f285b905fe06ca125c5930b2e1f8c3e9875d0fae07043d98b0f049a092c3fc87e90f262adc3ab874f0c8a19fc47580a1011613ac20287da97cb165c30c8bd296ef16542cb8981099a06dc0b28a8516ee2f945f386290c3a189c45487e51102223420d81e5048a08d43d587f9080204241348b9c97cf164c2cb8bdf8b720f145ef4be58b261644266816b02ca205c5f282ff0b5606ce2ba8573036613542a54be592da2f865f1881a96ef16542cb8981036e13340b2814502d62ddc3e8880f03ca02345f08439078a26dc5f1c58d10192f862ca880f0b2620542a685910af22044537881308ee11d417e85b90baa18ba5bbc5930b2e260426681b702ca2a145bb83c50b562f7e0f2824502ae010c0d8812d05752dde2ca85930b2e13345d1896517a62ddc4488bdd8b1a21b25bbcb7717b722145ecc58d10d52dde20d8b7710ee079412287af17ab0fec3714b7788362f5437d8b770b1a1e845ebc24503c92f5620d86e1123a196c581852f10e12f4e3f48bc38b1a1f6a537c41b0a5e2f44537871293032f0c4c041fb84d207ea5e8c499090526062668bcf0b2a26025e7c39317962e8c40687750732203a5e5cbcb179a21b41ce886a979b0ea41cc887a97971dfc3c183950f0126062668980978713341c98bc30b6e165c3bf8bc9840a1f6a275c1c501b2173c05f84ea978f1ecc0e087e4978713341c985b917860e541cc8783178b186c4ee4bc3872613342db8bc18b2e16543ee82050f012a76266802502d52a16266802302d527ee3198675018208523ffc23f048e1ffc12e88188def16742d188af0836220a365c50d13f617742be84788be31b2c0bc8658892710ac2e285fc870b118c249848f070a1bdc54282de80bf059402f816689bf07fc0da85f1040601cc54e84df0a912a7623381ff0be215224e6c155153a125213fc15503fe080c07c84b70b6e2d344e6806b013a07a40f38aaf027e2efc5de81691782125413f8b7497830be416f427f896e055410189cd169a024c04e8aaf03fe01ac0f4813f03ce2efc5de8169028203e42db839304fe08fc024802305be125438885270c4a2f045e1889d0b1622c25e1c1ff04aa2f0c44888850836241a5e1c5e90eaa1c0c2c58785111221f4084841b11e52f063d3858b0f5d2efe302828304a52ef60aa81ff040603e44f581a900d6079c04e8b4d096e1c4414782df047e2ab4317479f8f3e0c825afc59316bd2d1e16c839b08362d1a5ddc621129d2406430890093cb21844f24ae18b8a166c5704bb9845208524e2c37100da0fba1fac3f5083210fa4d9c6070b3226ca253c4a713892ede20785130bc1277e09089de976b076c0b248bb8fe222ea4efc117009112c62588bb113bd2ece21686130bf12ec629f85990bf203f42fd4baf869a15ca5d6c11305552d7625b8b5c9757164430785b0975316542d940f383b207240ed85910c22273c15c80f30bfa17fc2e18ba7969a151a5d2c03f004d13de47f8ada89d713dc2754ba38c5216e25d0c69514950cb619682d29557164c55543a1848a276a0fbc08d07420b640fb4b9f8d3e292a5cec5eb128210fa5cdc08d17330b641be4aa5954a17a25cbca5f0a5e2a925cac52f123a2c0a5c9c59516e52e4648e8a5e971f164430685b2971b16445c5c60d11a92e262c8860f14112e1e2c984a90b6d2dc62978b70970b164430885b496472c140898b229707165c46a4b818b2e25125bfc4bb0b652df62cb8b2496f71b841bc45338a6614ac49f4b7986aa127c4d64b77821223ca24ac4b709292dd62f881b5051d1af604e86bc96e70efc5924b7194be246c2434b6f893e0b641754a3f8a5e28fa59dc4c716752db61aa844296d701ac1c64b699262110a483c1ff04060954043890696cf0b8c1df82e08ca30554101402f807619440174b65851e0802487c141121d1afe17484810e1a) (q (ReplayFast.packedGroup 6 0x23c60a08c2c8cdb088411f824f0ff209fc12e893510fd0a6610284cd053216442d986050b1a1fa443288f10f9604fc4b381e50b1e226c23d8197150a19b40b248f1899a16442d98605052a060c47884cd0b2216cc0f281e901062efc035820092cf04fc2c88b25099a0bf40b5816703a219b2414cb0f15f519ae11e81e68533081414a80430a9a03bc26682990cd620a41108967164a2f841e2823f049e1f7c3fc827f15220974608c9351115259e10284cd0b2e1f7c1e289670fad20a626688290b2e07943ef8141078a259c3f0858b0fd120a659283c503ca1dae0a086bb8b1e2222335ca9911260f145924299840a0a54021854d01de13341728c111532302c5f08299145117c60a08a2e85331dac418886702260e64110823f049e09343fc87b104fe1f3403c83fb114a17c412a825b04b20804043866b0cf6190c33480190dfa02841ba844500120a62335c86701b2036c05f8211005200b401588290c9214a4276865f0cd602822f8c3fb00f2044c1cc82a70d561ab435986a30c86233c381810101b60dd445c88b7005200ac2c782cf04261aec2f84c118086044c14a854d01de1334608859717c22ac44a3c221047e1fe454b825d128d2ac62cb839903ca079c0a08ab1186a1c3c57689db04fd30d604187a69563106c1cc83fb00d62ac2618c2551739304620d858d02260e6410287e916b201e41fd843f0e0e2e7433f8255052e097406c87f9017630062e0823f04392d664c48792921f15e448749c788360e642d98b4d0aee1f8c4bf852f0f232d6421f4043899a1e4454d8043138e30045bb89c7899a1e442d980430af22a6c60887890f1a1dfc2c789c7164e1e12608c2050fca1f6c3f4858f0fc2270e0a089c292ff0fc41fd8a9f0f25010e26687910b6615e46088043103620342c7881312fe2302021c043115221cc4998c3298231e445e48be3008713342d985910b720f145a68a9b0085262e26685b30b2216e41e28b4d15362074455804383b630c40b4898b05fe15cc2ba84d50a96010c0da8c10986306cc0ab8363008606c4608c2bb056e09140964bdd82822fda3c8c79114d3304c2c68bf08f231e4451d8a69179316344394a698f2228ec5c68be68f232f243c887890c321e323c8cbc9099a08143c88af918221f923c8cbc9099a08145ee8bfd02261e4420d8393184e29a430c8c3103ca0504619c58f112d30c611f824f0ff21eac12e8bea94d3044c20d82050fd2163c44d814103d2020c3d783fb087e29a45ce4c2f8442276a5fec8910c3222325e4c58b17912f7631283c515f21f925e4cb771792050460e4bc9840a1e445e184cd15f207a41c983c517ba1734089841b0b1a020c3d08bef11e629a612a86fb12b21b8453447919726220430c8bda8533015432441ef840a2f045b987dc81df03bc0f787911792165c0a08b7317fa0a644358c2d8b1e21f214cc1410532225c43786191857163444d42998532162c51dc29f0c322e34458429f915218144554299853217342c78c268533133457c83c5184a162c20d84cd15f20e4c09f82e518261da443187cb05320a7c0dc81bf0ad61d54373870306f6110c21f808b064e28ea614c37b12061d442b54c2790ee18644394c258b1e21b25fec4cd17922be41e283930b2e2dcc077813f02821e440db854d05f22ff45578a6f183630842f2862f18461c3c39d81c10f81308e40781c10f7d308648381c1147a206a483c7cb0c0a1f32387c41b0e1e14bc0a28906983f20340e087bc955f165c14a86110c3a2abc60688b11136221445181450e1d30762c6886e983720540e087c494df204c0e087c28e1f14bc5e88a6f0e1e021c3a8820104aa1b6a17cc4cd0b2e16dc0aa816905f2306626f84909827304c313861d1151304e40b861910352f4e5e9881d0c1a205a5e4c1ef18262f2460980ef02821e445fb8c17901a187443b4c1584d2297a609c0ef027e1e440f784cd182630542c689b78b6e16545e78c0f08722e8c4db4c15840a2f1c30c8c010fd1304e077813f0f2207bc1c983c5077e16346078205178e304630c87e8981f30344c0861d101e187451e87d1083626245ea8796981b1cec4484bc7840a2f1a605c81d040a1faa604c4e3180f06bc0bf4c0583ce020c3cb4c0397c630061028bc297ff244c37d47918f222ff6077814117f716345fbc58b10dd1e460f780ef17f608143c8880d028223962c788128f232fdc07784cd0b720f143c881b7169e165c4c08577027e2394123892d17fa1774036826f043e136c0bf4bfb81de2d3c2cb8bfb0fb52ff6472824705260af4078812c97f705045fcc58f0fc12fde0778989130321dc478c14116211e4626688f0849718142d941ef81de271c3bf40ef836e1334542816502d605144c0824b0efa1e443c48bf90b720bf41e283bf0efe1e0c3c088f10f1e2fdc3ba80ef0ee216cc5a685790f0e11dc297878517a229bc38781ef0ea21b6a5fcc24b0efe2fe430e89dc97f3092c3bf87910f121dd45fbc1c10ede25c44ee4791849613340db816b02ca1e445fac61917cb1e345bbc58d0efd1e4626685b905fe23542c885930365092e3c8824b099a06dc0b28a850b662ddc5e98be50c1a18645f44bf38b1a22c25f2c81710ba22ac102866d0fc92f4e308862711552dde266824b0b6616dc1e28b730f2226045bb8bd317e216345f2881a97e3) (ReplayFast.packedGroup 6 0x27362cb89cd0b6d2dd61ab81150889292624d8a4895632fd40e542c7858e0b2c31d467d90161df410287d8839713240d98b830cfa077402181cb164605045584b6788360de2591c02702cd072e5c18b4d0cfa072c0ab4b218b1617ca58fc20301f207fa33ec67d1307164c46a467d8992057c021867d13060d7458f8b7f0af205041698476930715d44c18572963f13240d98a9b15630be4557c44f0b1e273e40982050fc1230e2c787848cfb13240af8043153619f20d9c4c902be010c31381db0b722d345c181b30cfb19f42b7857306620d9c01f88c28cfb260c2ba867d0a960c641b388c380c2230a4c1c4d50a9619f601f802701a90a762b78573066201941b341b383b606cc0b48027007e22fc1b2854b09aa15d20d9c1db0366115415d826d8362055a0afcb8d139e0a74136885d115219f4136829d139e22a45a685910b6a260c0218817040a057c3f24a85902a08143f1429d853a273e136844c938f163c425444d8b161132269c52902ea134a226c591128a307214ec59104da25142268857113619f42c8826d128a113444d8b4d0b6a15344c18043102608143f0815f82be0eec14e8380889b260c4e389cf089a163c2274a3b88720f3a4b3c7df040a2042227c7db040a20321c0c5bb0bfa17e40da8380889b16ec1368b4d0b2216d42a6804302be1a841dd829d0bf20e062a38319063e13542ed85dd049e104214ec5910b6a0eec2dd8b4d0b6625141c184310702080c2c1815d08d2079418c84d7049e10442ed41618632259a0afc5910b760a745a685b50b6625144de844f03ce07a4127815d02be05840ff820305161804039858308d20c6418f84dd006617e42268434889f16445a685b5128a28ea226c44f089a01a251dc5bb00de0f3c2c1846909ba135c2fc84470bb528e608983551641271e13685e5138e19bc4e7c58f10ed271e2c885b30e82164414e867c930709b42c8894505f119f612385bb0b2216d446a894501e619f42ef82bd056e0cdc22989cf168a260c45e852093070cdc4b3426d8c0a09b45f24981960a08bc587876e8dc7100408786e284db09b4261860517f61d065898876891f0d541d9874084db18443028043091e09b44b2cc030be5241e04181e88e83042420086e3888a1d042e745f38fd2081440d4539900e08143ea426d8b2216dc30786110c0a17943718141027e17cc10181ff04aa0a0c29c809d03ce0b7c110826d120e25242c5881311121f0c44a8355093e2c8a483cc211036211444888a31136241c08982a706aa127c27a8b1e8be7183c2c8815516ce0f3c04e836f12b217cc1c846e38b2216dc29c81e88d43054414481fe8a73183c2c8806f00d6020c1e7895904fe17cc5b38390891f18342f28bc914750e1659a837c84db18342c881551831099612e8113054d0836161834d002a0c120f7c155091e07fc10180f916e9053609a814c81df099429c85e880872e4c021878101de13340f7878f041a1e344b4878304da257417cc9830f0909b61238775049e251c087876c841b010c5bb41ef808613342c885b30efe18144ee4043899a07bc17c8a9b008628f41068aef070a22c2106cbe31471010e26682f915f20f141c9859703de010c2a68b930bca08344078be1101a20441368ab102123012136c41b0b2e2b1c12783fb021209fc21f8815172a1bea106c1ef0b4a0be40f6820d0d42133457c83c507262a6c2cb8043172628ac4b28245046a0abc13f87f90402021c4c089c710ee21ac424876310e21e84371841b0a5e1004135826d12860d6431949c78b1a2214451841b0a5e0dec48285e6930321b42c68c0c92cb133417c859715f20f141c98a9b00862e4c4ae89db04fe2fec55742f983de010c2a684cd05f2260451c8aef12ca22c451e8a2d138d28e640e881b04971644125498185f207bc5f18385899a2bbc5f342f985f22f0c17c85cd03de2e4c2668385101a2f744fa87f904d225945e7886b17ae1b8a4b2c4cd13011b8e3d0886d02122fba1c2c58d05f307bc0218b93099a0be41c285b3164a2f3c60b83c5181a303c4b286e310352596515880f08362f5456381e4870b010c0f7854d099a15dc1c28877101a25941e2861d138d26de4b38520870b010c0f782f9172613341c2881b0dc622444c0c3c517451b8e442841b1302196c4fa89030ff21d44134856a870b13340f78b93179e164c02182f9070a16e44b289b70e76203c0f286e307f62b1a1c2c5930aee15345c983c50b5628e41c2881112661aea1c2c3850dc528e62bb880f138f279c123893303ca177409f83370a42276c4b3c31f08211b8e046841b06f6240c3a886e3158e079c2f3852f15d90e161f883fb158e177a17ccb93099a1f443ee87e90c3a25945ac83c50fb61f7c08489c683df010c5c980ef040a07bc43582f90b2e1f6a17cc4cd0b662c943ed8393078a21b408982f910e20e1443b860510f2251c0f281410e1e21ba1c2c385123e08bc09f87bc870b0e1412a820117ee19b60a08a38870b13342d98b25078a0a542a685cd0c5e21b442582a70d5a23ac2c5886f028207a404187a10802173c27384f908f6259c3de42f9899a16cc4258b25052a15340aa82f9040607fc5de83850c0a0a66437858b10ed07be0218b9301de133414c8bc103de16cc59283c510f6044c542866d177f1634442466d8c0a19b44434a8583ca)))) (q (q (ReplayFast.packedGroup 6 0x27040b342db82b20d543be83470692213c42583a912ca202c089859510d20d2c42c834510ba125425b88570fb219f40a2848d0592128c13185810722021c0fc8abd0d361a7446e801d0d8a1c0c35582e916da2d8c20f82da9677165459d49659876299a279c3c909d3186c2da41bd838a06f427484f314a521a618a886510d216ec4b24c498382088c6244c4b8012192251ac5a11469312610382570545311e0898a42988704540e282aa987f08245254c3d92ba26f42904c3b862a24cc4324bbb8282241a59dc94514cf212c531c58f10ad28a616c837890bb055425b8b3a8ad3139c0c9440588360dea1a2c4a90ad10566430885d0992218442e834b068a05642b6861910ca30ec42e886106960d140ac84bb0ada1864202486190c2162442549ef812602d24e3c095071126762e087f1847e17723ddc2571599141611f81e6863b166c4f7431b8c4e2a6a0acc85d063605642888a291876141217ec47d02ad05660ac886106360c742c2858713b221920bfc0251339056617e87bb02fe21741a2834b09920c5443286191776299c405815911aa15dc61e87f10446310c0f24569868e0d2c2c98a62862b163442542fd90ba0c7418a89c70a4a0504432831d062a149417e84bf0ad230fa622c20b054515a646a856902c92ed625f814117690bf661f84bf0af2050417e8476938f0c6c18e89c713b1310e18a831b063a093c3cf896509922e0c46a8a670fb216540db884f18821df45968853021e251a620c10711bd30f62e0823f000e087a0bfc31b008e0c7461e8a2902fd28362ca8a0c987b011c18e8c3d02fd0bf625d816502ce15a42af82fd129530fe2c28860987b217443285111877162c42b4c398b020e425a2c61b081a177a38bc8950e2e22224b2c0ad06960d2443486050bf108de11b8b4504e2259261bc3c507760b7a228c44708a217e22a4c087140906ae0d585489843204440b8807103a243c40a4a8395061f7a60cc3c307960b7a607c6050b7630362ee83370bbd301e457888f0c26229a602c26903e5300e128851b0b7e17825fec40d0ba2177a5fac573066215ba5ebc62717ad2fbe2808be78a7a15c25f0c513151d2f761fc837497af076c15e4bd58a0211d2137c26f04392f4e2ee8bb70812140c5474bcf8c66198c0484bc9913a098c3f0464795b6191c3554bc78802043c20d839b173919ae042866a9767143c2808adc8d2b1a540fa4abd814e1a540fc4517828a2af2282c5170a0a2b72596c3c916592e862c08472973702b42d84b57804202c2387c3950e1d1a1e1028686950b164c5424b518a1e2d5a56ac18315a9262e5e9898a939b12dc4e6427f8b4209fa59dc34706961242275c22509d52c362cb8b0c95bf106c5a84ad581a22b7a539c3ad14e5262e4ea898a858f0afc1634a75868229d226fc5a109bd14ce1a1853291fb0cf447e442186821082529c34114a51b8e11886e29577081455d4a3f893228fa2e5c397173503362e580cc8d43167435041cb813e072a569c59b176528962318a24955b189459d44958b26125254cc59315590b6e00982da856700f415946f78b2e1bda35ec5a30d79129e28684a69453142c5694a0b8a0e2b5237cc5951415119e23386f88b5b218419045a99452091c5f940ad8b2221e42f88a99015a164443c8595110e0e642cb81e503d201dc5f9808d013e093c123823f0f6220740e58803020e095c5d080a2816f01ac05b40ad8b5a16a4056859110f2252c51745ad815a16443c786a90b7216b45e381e51746164443c857908ea17545f94bc78b5a16443c780ad0d5205045d1c025132116b62c888790be2164443c8539145d02b62c8878f10f216544438593114a16b42d583cb0792211c44982d9178e07a403b8085015a1ec429c889d141e1b5c38688470abe059c44e814517452f1e2c885f110f12f0e26485b8978328f42ef4b2b811a0e745954b9586aa127c1744b4791a2028a596c4c90c4a16e2590c86906411c5e41e890f10f90336066831f0e2e301c10f426f843e09bc0bf4ae7920a2c0a17bc39105ee0e2a558c4ad16592abe28385dc950b118c2468a810632135446649df8e1a2b9a4e7c249081e178a4b2c2b7057207244ef41cb8086072c2af8aae921f127c2978b468abf130c4a281410a7315e438e426580f2283a0e5c9650086057c0d982650e762abc02185390366072c1aa83b30c36057c60584c30282243c48381e503d216dc5de85d500d601bc543844f079e0b8454283fb072214bc20a894284cb072c6058539040a2ac4590862f12ce09944e784a3137a2f1c3d984f50abd09960e581e504421754126823f150e2f1c3fc8a85156e23fc1324b218c362592558c2050396050409f89cf178e1ecc25184f50abe259c30d8b208abf08140e584390c5e2d642af844e83971f941028816836706cc0e5861915622e544b24bbd8f2608143cb4ba3893612125cacaeb039618942648043079e2be2575c5971562072c312854d02be010c5ca883710f2309c5f8886d02260ecc1b7809d040608040aa825505c21af420a80f7173a2bac03a4b958b2e2ac40e586250c3206cc2a6815f008616344588bfd108a206c1d9811306de0274101820102aa095417086bd082a03dc03a808317d61eba591c09d12b10a3e1b7809d0406080403a815101ea0a3a02fc05f16452dde26e836f0b05) (q (ReplayFast.packedGroup 6 0x1462a408f88c6270a002c3130e32098c0028207131222cc3d68221049a043c3e4808f072a0e944418843004a0d4c1ef82a7016a1aaa1efc1b7038205ac26588a686a7078c47b40b59106098c48e85eb082a02d2047c3fb021e098c5ce8415083602d4441405985c20e22002c263013e22cc110824f047e09342c4885f105a1d9c3d687f90f92043c47f8acd0d561ac446e86a3123a0f7c00b8213154e05bc0b98175011e198433186b9000218cc0168353000a06fc02c4057822a0aa402b844486271c641c98a83101a1d8c411887504c6081c4598221049e08fc12687a10fe61ef408788ff159a21ac35586af0d660f0446e86a3123a245c3818837180a084c2f585e90b4e0fd40d0817508fe12941898a7507fd31562c4881898a705d453a4c5183822864627c931054d2a0e2c488fb13511d761a183410bd91c6605987d10fb61c640858b590ff203b4627896d0fca1d740e089bd0f651d7611283fb021e0a9c355891d07be2a9c3ae8a82989f0e4c1e1853508361f7204ac59506de02542db8b5d07191c6605980dc816b02041b78095016a009438c4bd3821e2d2611682a48f6b1f2c11387b48fab14cc2f447d3874a28623aec7d30eba0a9c35586b3123a1c0c52f85e9157e1f8c2958aab11fa2d243ea497d896a284a3e7c61917a6177a3a1c055088915ee231897c8907164c3a141318b261d0c4dd40f788e21772076c26304ba1f3a06ec7e70b121f6a063c36f018d02ce627802101ee120c2bd8081012601d405981e701da03740984483989e008407b80810126120c0594c4f81ee27ba626c58710dd30ee0a084bf0e3927be04089ee848309042ef85dd0846213a618c8130e1e203a614c395124d309e1aa883695a72b4c5b34beb8f521eac487879a973f1efc3dc890f0f8d2dee11d87ca829b053445b893e96d308fc0f24acb8b46026405a80b300ba120a478c419159503de07b85f1810221e42f881e88ed728744584717915e162443c40f781ee19ae436876b11f103de07b83cb0b2e2704478866b102a201c610880d121e23542c68c128cd7106c1e58393010207a438b814110e219ac04987a912b2043c1fd8c308e2f106c1e58597072607a40a0866b0e2e20dc3d0890f05b2043c4398b7b11aa1bec4798c268e2f0f2c2cb83c313d628742c787168cd70ad4335829891e302041e1886b11e207a238bc717112d2d960a08b3b8b0e22224dcc9b9103103de4e08b3b01ee258c5b1c58f11f6226207bc2e1079a020407b4b3b8b12161c47d886e967316343d74b338b0e21f229ac10f17d5047e010811f016103be2f480ef0a6a294a335c66b0ff22a5c2c687551146211437382d916cd2c26281840906412b4e3d482d90f3510162028884950b16142c48876821708fc45941038206042c32c4a678f462a5c3ca4a31866628c2531c885152e2002518c2d3094d286e2e085dc93d7163458849c7883630a24e0c1550b42235a4ddc4a91509265630c85b291ff2b3447f8a9681ef0dbc04e807501ee1af2063c0c700e926162e38b168233049408c804892cb05d451849618a1e14042d649058b8a10c42fc48f7812a02d2073c00b01cd232e1e185b8917f16ec599456d823e01fc05840678ada019c2b740978aa6025a434c869072a0e9441c486990d60e6c41b4865886a180a430c4930b59217645f855290b316ec30485f8876f0ebc1db48578a8616b2429c409081e2a3a427c409081e16b2425c6070bbd20ee20485de906b102c28c89b4904314fc569480b8c12184c45447d984a22b0a3bec60715ad10ce2a985fd0bf610cc3b0c54100911c46436840d0f411b6e36d8a1b11611b6e302860f11211b2e43c860510ed1b160e08bac8d37044c5b482a4846f11141ec84268083010411b467d80822652336c0410d9503ce02080f289630104258465f80822ce2300c04113d50c86020832084eb010413a40638082018a2a9c0410c010a160208284812f010404b41c78082071a241c04112c1073602081cc870f0104465434b808223da138c04104e10d260208710809301040244347808229b4190434586da240219dc3a9075a20ea030c06100ce05a2193c4c70b710c56060898501210b6e4568891077622120acc7bd158621ba0a6c43f064e110a022c8a10992227a020c86110960c54432804510a6186c5a6885900820114429815910d205343be831510ca186c4b2880b0b6625a42cb88350fb219f4131817f8b962e7c37441598986298a0a6c31510ca26ec2618a66808b011442c834514cd022e1208b16808f106c584404590962594405815910d20104487883502fe1df408980430a5e106c410876106760e5416d80470db601143ab87550ea6139c35a86e70e061bac1548b6306f6110c21f80570aa6022c1f9865911fa1a1432f814d0905011e0ac886912ca202c020890f106a05fc3be82db0fb2165c12a870f040219b442b404582b221a44b2880b0082243c41a817f0efa0b6c3ec8597072a044c021841b0bca0c544328047008a1b6c3ab87550d6a1b9c38182a506f610fc110808707e217842e08b6485b7106c131865b120a1b6a0bfc4cd079605fa020c3470692213c02083c3138d055e5c8872280830c54432884f1676186c429834706922e4c41a82db08fa1af41b78965172616540ac854d068e011c0208349070e16bc013815702d2) (ReplayFast.packedGroup 6 0x20945c9881e80a301443f285bf0b7a2f8443440578226088c3438b588023141403b83251576004420f859501061e8a008c50500ee0c940f685c102260ea40e082a90d5a1abc358868d0cd21bb405480150022071402683f10ad2178427384410326125c0b6821f01ea0a440d881a902d1004608983a900ee1abc33480a301121acc381835111e21aac48e801100ae1f52192c5050b820c940288597083f287443f43258a0a044c0e082a902260ea403b86af0cd2028c04386ab123a2d6452f85970406055457642e78d661c0c08983a909c60b9a028c7e50f9e1e4a003c05104aa09743fc80071801014616286d300a20fec477405781061e62028c11307520c943f6835900a2201402b43598d5e1acc33487030e8602a20e2c1c506b228841544325864a1fe4089841f154223be4de8afa90ff020c3d5441f87522e7420f86b30e061fb417348698f261f9442986190bc5201658380a889c7107c5ce43258fda17040d681e7161e1ecc55d87bf00da01bc2ca8c01043e302448c41ad8b82165c0f389bd00d601b40378203043e246427181ac85cf0ea422288f10d561ab4357891d119e19a41734011801e00340088abc85cf0ea4564875d01520dd419282bf05cd1fb603b81e6805f000c01745698b82086c2f0816d0ad11dde12e825512561fe23afc22d055623bc06c4759827e07aa38bc9bd0f911b4e2c481e50da305044d442e785ce14cc01d45378fa6312a1adc141113100ee1ad86d30da21ae429b803a80ab0fec03c8113075215340d982a50d5a1abc3598643119e19a438180db06ea002c02a42c5800a1e0c16285890f16193c03b81b31312010c3c4876d0ef2043c1fd83a50fa61bf44678375141e0b0c3c281410986157c486847a8c9f1d643c181b31312010c0f387890eda1de4110824d021e0fec1d28c510edd103e2d1850d144a12fc593847b0b0201ac35e838b05de0b82162c0050f060b143c4864f0eb21864207876d0e2e287429a859508361e0238bc78317960e945a98778881f093c30c871713a6103c28985e2858b00143c1864f0eb20b141fd89890ed91d6612a826304ba1dc4397c7f90dab25640358504858b193c0028783058a0e4c5e583a50b2a2c943bc42c58c9e00143c187590eee1b5403b80830eda043c29a8419083e106c3c08b930ef2286437d87070dfa247435a88cf05520dd40e282c50fa91b5600288e91185193e002897287cf08fc60085dd0bbe30341f38423064101561d48375088a02a402a832505ce0d6c00f864f0da919c62e089e08caf19c432b45338bd214cc2f544a795ae28c425347198bbe0fde6068a6d08210d461fb8351088914ce20f85328e2f18645db85df16121772335c46508e9198e28183208acf103c28f85e0874f0ed41d3877e800b00145f480b3000a1fac40e88930ace21e405688b3143a0884127824d047e22ac3d887cd1006070408783fb04ae0a9c35987030fa6285442345678e2e0016002866a88ff309444443df838229e21a9c589111d0b365f587a281a726fc3d6408f8966023a002c00501a6275c43a83df01a6203405987db04c6001443b89d710ea0d4c4358837178e1e84042858b11d221ba069c00517be0b3400280d307bf275431784cd004a0f2c4ea8b250d520c244c885670282269a069c2cd000a0d4c434858d07be098c1a982df110a21142c7856b11361d5426181410abe1b9c3178b6705b2228c2318a250ac6034a1ffc0c10cee1b3a1a9c59507860d4a1efc0b30fad0d4e2da85b7099218ba166c005026105362c688ac82631634086c5891159034e2c9848c800b1c6400280d3101a098c086839312da21cc5af88711166093c12682210261043638c80d3101a098c00288b3044204344b6887316be21c4127824d02631e8460f810f1269043611082631092208c3b183c310d6106c127823f049a1e843fc87bd021e2a5c4a387570eaa06fc0dc86a70e06084c10a8175017a0532069c0050e320d4c40488050ebe22cc110813112da205c5af8815047e0934563852f0fda1edc1348a5f0eae1d3c3aa86a7119e1c0c109821502de05cc0ba80bd017e23f40698395074a203c5c9880681a70fec4a18445021a034c529865906ea0b3431a413186a600141e183cb1832203c1ef813111c90f7e61086190abe23921a9c0050e32098c459822106a60e4c1ca83a512da2d7c1ef810f049a0ffc440887f184624d21ffc595172616dc4928841107e1ee424b83ff10790f7e1d28395049e02d21a9c8b304421c64131800506a6043c1ef896d16be025429a824d08361efc440893710fd0ffe0e083f589ea2e5a1efc263021e0fec11083c3079614d4126841b0f7e20e462888810c32157c616435391661c64131800506a625b45af83df049e1e8c3d587a9158a070448789470f36271c07f802516c10f7e00288b306a61654492824f071f163c3d3435387860f2c60c824f047e2b143cd87a314ce1d543a986e70dda2b4c09884830f4e1eac189c4a309ea0d5439740b58f362e4c3d140058e320014406887504c6081c05a83b1106e22cc127823f0f421fcc56686ab11ba30140a28953189902d6002880d0e3221d41038263016a22cc127823f0f4223fc3f940b5840e098c43588b3049e08fc3d087f3159a1aac35788dd123a245c60285e90b4e0514293847f0b0e21c41c7886e800b))) (q (ReplayFast.packedGroup 6 0x1c0df823b01de1f04110882710a204f435586ad11ba1a8c48e86430bd6061c3ef83df06a5061e03c82671772292c10980bf084a05d40c386ef01b6100c35c423b84ba1fdc11f8bec837f08843c1829512ce082c44781b3111a06fc0e0858d11220dcc1278a9104fe30420dfc0ef0f8106b601d85e5052a16344488007031304e40f2413d8f4a2a445a440ef849a2fb2060c8dd123a301428b85e880af287c4ac40558e061f4a028c11300f20fec3af403b8b1a03bc2f28295000a015402880c1007604340c4805701de04e40f540578b12015c02881a080af16240608055052a179400280ef0b1a014401d80570e2e043201dc3a9022604e4162820b040a0d3c416876710be1f9c4de81e903ca1f2403b8221049e00441fd84e3173a105420d841911060a44453840f113204f409d81ad054e1aac35686b3123a190c467870301b60994222802d009e00ea0d6c1b9037e18da0c4c24d049e16243e480570021030614a85e5000a25cc028c0ef0272079407781390b1a01540c487f9035a0a542f2800504760b9c02880c085cf0144559423b8f1a26243b68acd11fe043c1fd86b30f021c0c2ca8b93143a1de43e98788835b062402a858d01de04e414a85e5000a08ec1d283a9052a072c0f281ad0a6a10643fc834103d201dc08983fb049e25c420d83150522105402181b305cd0e9614a85e5036618bc021855f162108ee0c487f900aa163414a85e5000a1e343278083008606cc3b687790f12089408783fb074a31444de876e831301542c680ef02720a542f2800516d207943c6823b047a1f2c3d78b1300ae072c0d9862f153501562c680ef0bca0a54002818904ba04e43fc8b6900a90d3e1628b690ff10b163c6820b11590626131825d04aa17943fc8139052a07a40f28077044208fc11d823d0f1a1fa43e58a910f5e25642cb8b1307f6021c2d9862f0366284433386690c861abc06d81890555068604187ac81df179414a80070b1a0014162853b0f1a0ea40898863105e10143fc805104ba1ebc57b87cb04462b6c35586b30d4624743818a63154e23c420f884501de084c10a817507fd03be12e8adb0d5624742f4852702260ea4359870311e217ac55386a311ba0144431882f0ed211145ba834f01de228c4e687e9180a06844fd44058bca0a54003858d000a0b1429d878d161e1f2c52e87af00ae16342f28295000e0b14002853b0f1a0ea412a82630fd2165c100808714ba1ebc03c8a110cca1b8404e84048a771e3414a85f30b2e06cc31789451621003e0078bce8a670884117823110522c1220fc595077e29621abc36f013a0e2a192c20b02990b1600381308327168c29d416d8c86199a02aca851159001e162800700aa0c94068810706e605b44b38597143a26f413f888d0f82222c0e0822d126905b603c841f045a041c1ef87df054a1abc334816d0382223450e896d0b2a0e4c1ab416d845a041c15286ab123a1a8c46e83df0fbe064c446816d047e14ca0c9ca1d12da16541c9887b011a064a0b6c22d020e0a94356868d0d56247435188dd02da14ce3fb8c0504ce084c6208ab7157e08542f58173017e053c220c4250dea1a220b6c5c10a0a07940a0806d1112087c27a816d0321107e4de87c087bf03442cb89bd04fe28743e0888b111a08b40e08a7686e70954131825d0e5e1f7a1abcb0b10f50c9600389890f4902961be8a8b0149064e5a382a880ab0d4c003c2c5000a0ea408980070442093c126823f03261fe412e81ad00f20fec5ce84150682106420d80510396015418ac7bf15d6010c13f87c70f721f1450c894114bd01461fd807904ba044c1d48051142d06b611f87f904ba093c1108113158a03045de8597143a09fc3d589370f510306127875b0f321e74562823f0ff20974110811307520a9435586b311ba1a8c48e8703154e299c2f488f1035a1e4c6028213042a068409a8175018219cc33a86770c6a18cc367807b06b106b62ca823f0ff20884562824f143a09fc3d583df0f51064e003823f049a093c16281130752004403c83fb0326081410587e710be1ffc3fc87c9173a105420c841b0dee0a4444188a7051e078c20789a88327093c11f8011049a256c02b825d0ff1015e1fd807902260ea402b40118b121eb2003c2c50752001436980070396079c03b801101a201ac4ac82550a6a10541a08419083606b43fc822503260156148805500860b9e13f808911010a4611283a902260fec27181c118a20a9c35586ad0d5e1acc48e8643119e19a43818abf01b60dd41a8802b00520afc2998649001e02820c9c0d1137a010c13f87bf01130b8435e40118396079c2cb88ef00221fe420f822304ba072c0f3811303820a9c355891d156e2bb4041827e802314140f281410b1e30d2003c6d3058a001c3bb81130752004403c83fb00af2f4c028c35905cd004608983a900221fe411182a50d561abc35986a3123a19a43818aa70ad623c402881ed03ce01dc05183150429014608983a904460a94359870311e21abc3348ac90d5624742f4856b154e1d7435188dd00ae01446028213042a06840ba8193018202a433a86770c660d6400e80890d9d064e0898223054a1aac351805700a2084c46e8c05026a24742f481a1042a0ea4359870311e21abc3348ac90ad62a9c3ae807b01820dcc3398675088a18d431983570113) (q (ReplayFast.packedGroup 6 0x2e407682a30382059438b4115822a0712017c00d005d0d6627684d28483167404b41ef8b4207ba088c11106b108ee2e08240837f06fc11d41a78796069a017c04d005d10ce2ce843281bb187c06e46cf84ba23fa2b3c225188109461288566812b0f0c04a46898b76212a204c40918051a1e0928b5686af168c1ab43a788720e9a33bc609106919d62cd89048ce7164445f46718b222cc232ec59d0e95193e2868bb288b314ec0858636885310a422c463782ca25ca319c10700f2028a2b4c141156514ee2c68165021905fe09f81a114b50596003817f05ce05fc00381ad02ca05fc00385e505b60c520b2c17f000e0594173c625125e157a0b2c17f000e05940d6c61b092a157a0b2c17f0986001c1ef800702fe059429d8569177e06b417380b90fae17ce5788a5e835b14ec0d64569852a065c4ee453b8a3e0c062c6884482cb05fc261800707be0c0404f82e502fe05945df81ad00be051426f82e680bf130c0a0805e89bf127c16c8b70835b098c3eb416585ce05fc5df81ad05b2127c0b2822112b905965c886ab02fe02e415181b7098605040b2814516e106b60d682e6860305fc261800706020f7e2ca83bb0b6d0c060bf84c30172001c14a830107be0b640cb878d0f121dc44c08141093e098c5b88b91028a1aac0b281b713d90f7e0cb8780860305fc003859706e61e243c08141093e06b416c8b71152607a20bfc0b9000e27ac30d858f07be22540bf8897165a13245c1878515121f8443e82e3011a0c0441e85cb0dd21a7c00b84df0ff10f7e00389eb0c362d320d6c59704aa06b4100417f8b1e001c4f5861b01721794526849510fa20f41ef87850a761f845e4817e8a770a542cb8a9b137a14ec3e18a6f0ff2088c53c43df8c36179414a83df0fc22f245c889bd13121aac3e18a6f0f4e08b44f643018992186c180453b96d22d042824301878a0d7c55683010aee0b5229ac24f1689135e26b8468892b13344b441f991ba24740fc85e9028a149c24a423b84762cba28fc3c516f9145e2c687ca89d3297c48d8a3e89c7165c274447384421c6c27185170bbe11cc2ee45178b7a16fc3cf44e38816147c2f144df8b8208fc2ee85df181a12be2818487880e0c82239c50b084b101c3cf441f881a19c2202c31916a10ffe426833f06860d0453f43df8b2e28221a7c8dd14950d2e1098135029d0b6e2c98b8705b630dc4dd42db878a25d20f1c15511b61b440f440b98172082c0f182db000e0d2c45381f113510d2e105834b03d205044b7434b841608143f389bd0f9207042e6809f0696236c2d088a10b1e22640a0834f03ca093c3d6810706490d2e10582050fce26f43e481c10b9a027c0aa808311421eb408383250da20d3a192c25d044a24d216dc0b903c60c92062c09b018a01d20f1c2950172072c04f800703c6186c0d98b8118660a5405c81cb000e078c2cb84e9078a252414a80b90396001c0f1861b17022d3454d859709d20e4c52682db03d214140ae87f90406021c207825d14be1d543738b9918590b6e14a80b90396165c00381e30c3629345c08b4d1536125c46d814502ba2da43fc840f04ba2dc416c8c2c83c702e404f8043129202e404f81b305ce02e404f8007008627ac0a084c3052a072c02f81450b2e24942f281b303c6082c21c858d11460b6c24f82d9069609545b8434b8b2e25640d6c1ff010e05140d642e78b1a22a20fec58d162507c60a081f083c327942d6813d8816176a097c1a90ae50376097840b080e16b44f28b3e8173001c0fe81e105ce0f7c00380dd07fe254c01283c702a60d2c09e80b887ff0504256872687bf001c0fe81e105ce0f245af42e78ee2081c3c58bc5169907860fe83df03c223ec06e41f18c3e0b9a06ec0dd040e26a20f0c3df03fa03b40038295032e07c20d3c4cd164a00943548990832f2cb41e48141098624940ad8a9d134e1aa40128953034e2574184819706c207820f8c1f1000e0f242c683ff0b2a0f241718949099a2e8a1ffc4e9164a21120f8c00707920b9420283ff02b607c4207c58f112907c600383c905ca056c0f88007165a30ca0f8c2e5000e0f240ad849f05b20e5c52f81f10ea61f843758a3e880b001c1e4809487ff0b941e48c2d02b70504261815a87bf07f407680070ee21e1c103878b0366010c3c48779093e0ffc20285950f020e5c1ef440589d227721ffc0430ef206cc3c4849f07260eec3c083df85b207c652f8b710eaa07c432e43a5804202e21aec8a105ca125c24d849f1132229c30f850d074a0b4c18c835d16a90e9630f84bf0a1a0e1c239435386a6001a1b9c597079224921a9c353138222821a9c59707922d7c27483158b1a228a0fec589062a2d8c0fe431583fa001c2cb83c909d224944f542e78a1a0e1c5934291809206d42b941fd83fa25ca11dc15516be30dc26f849483fb001c2c6878d0c362e0446141e3896e2d7c61b8348837f18942578a9a835b14bc24f823a82b714e4492413d82a60d2c05b40ed84c616340ad80ed027a1dc20adc58d04ba095400381bf052222cc12a81e3012607f40ad815103590a463b9892b0f1906fe2c6825d11f206fa11dc39705b20df459a8486837f1dcc5b4878c835b0d2c05840ef84aa03ba0c3c23f16f504f608587e881df024c4ac4007807606b42f282950b1a224411f87f7000a1e0c1278a910f4a) (ReplayFast.packedGroup 6 0x18fa163c50d13390ad647d81f8853316fc203834484c70b4415a41f9855221bc2c3800683eb16f419041f18a0610920f7c1f303ea052c0a48a5082cb0e7448840138b8208fc2f040078026001c43a415b836e27a2059c58d10e900ee0098875029a004e0098b930076059400980b3013e010c3ed886b04c602340ad81f107722f2c0f741f1892a004a0adc1f102b500ee01d81f913b609fa0fcc0130b2e02cc04f8043099a00ec14a816510e207c40ad8995092a0d741dc852f0226079c4ae89bd10de307c0358499161907c601d895d17f500ee0098b9302ca004c059809f008607c4110823f0ff200ec0fc886a807700ec1dc41f182b6004c059809f00862e4c01d82210166027c5e5816510d621b40fc841b06a6044c3fc86470fb608f412a87a112b223cc0438bfe837b162c44a403b80260f1411080b3037a1fe4497803b09c6093430d805f02ca1ef43a68873038229e4438403b8166004c49781bd0ff2097401d8165053221cc57e87db17262a6443585f310e106f611f81bd047a05943d041bd853200ec00983c5044202cc0838afd02ca1f6c13182a50d56247417387db04c621cc52f88710b262c9201dc0130166027c021400f801e05bc1094013826a00ec09a8875037a04d4009807d03e107e612e83de83e307c4453403b911e00ec43a41ef808e292a0dec135135105ee1aa869a826b004c0598135035a157c0a0861916d21fe40b2886d10e605ec394887082f726243d08113052a0c944de8c1e826b0bac00980b30bca0a541a7817b0b2a28741fa83730ff2059443787631092208c436887302260ecc1aa81bd10e207bc0e587db03f20b5c4c487a109460d541d98a17044a1aac357869b11ba1a8c48e86c30832301410985e905d204d429582c683f307e44c487a083f312dc2ca8a17044a1aac34d81f9018210540438c3883df2d3425b89cd0692122c0f741bd89460d542978a5f0eaa1d4c38186ed16da2de40de855c86e70a54587850502ca21bc43688730f7a020c2518c1f09ea1e841168a3882f7004c059809f06e60f3c4b68b5f06ba05ec4358871121e21b21a7c2eb002602cc30d8a4d169a0dcc0b2886b10de21c420187f909d20b6c1ae820511aa0d3c2bb86ab0a6a285c3d044038b8208fc28285df181a1774203806d0642087e26d821e87eb20dc03e884087bf13dc54b43b982ca21b21b9c165106d0d760b2887285d71ddc00942db8fb62e0c43942b58a1e11ea009c0130503053443a41d38326220a009c01302b7059443b405f852a072a009c013053202cc04f85e5052a130c0b2883710da157c0a08113076618bc48f81b300be1fe412e82a50d5e19a44ae81e9010601dc12981d30151017e04f8141123e20dc43683b30226157c26181e903ca08f43d0840100be1f6c0ad8263079e16ac394871d173a0b842c0806b149d017e0f48077013e06cc57c83cf1646095414082a50c021abc0b586691545004e14c80b300261fe412e805e8027004c02fc2e70986027c2f28165106e21cc02f814505b60f7c43884df10d506fe25d8a9a8027098c00981650fb5004e14a8597170206fc3128165106e21cc4388b0f093e1ef460f82b4801b004c00682ea86a7098c0468ade83a700540e9429982ca0a621a5c46517a90d1630f8ad68167001c0598874832f162c44c40b3800e0d1405985e5052a1f6c1318005079222cc596819716be21cc43788710932162c43b824d0f7a307c1fa40b3800e21d41a28007052a0d2c2cb85e510ee13cc059434b800e0d142f28295000a0dcc5fb4345800e1dfa15ac52f09f2155c552872304aa277a154c589000f05942c688ad02ca01f4453800703e205944b7417f81ca003a03ec58900f903b62d0865080fb14ec0b2807d017326243d6407d82fe11f40bd8377017205943f380070872098c03e820505521fe450b82250d562374351891d04ce085455f85eb017e110407642a982fe05ec0b2853b12de167c23184ad028224641a2847483d71bc4326801e82ff02e40b281eb0f5a1f9c450807d040a15340bf87f9156e1d5c35a8af7116905fe29d80b902ca1f9c00381eb0f5a103412788a10a5e05ec131807d040a17942e085e109ce05fc0e08a5f0eae1d4c35a86ed0552155c2ad80ff06ba12641a6884311320ee4214890082ff05fc3e441eb80fa041c05c816511421f9c13182050a7607ac3ab86b505520a3e0e0871683d702e40b287e704c6297a0e2c2050d2a18ca0bdc165110614ec05c81650fce01f4102808d0732098c1a786650c661eb4127817b0da207aa0bdc0b902ca1f9c03e8205011a0e64131834f0cca18cc0d040b980fa059429d89890f5a041c3bb89bd0f9207042f282950172001c0bd82a911061aac2d1891d038a055446d8505051d0716450852f0bda105435e835707720b820bdc07d073214ec0b28777137a1f240e0810700f208b415486ab123a297c45085a1146d053e112810387f6043c15389310fa501f603e853b02ca16243c582b50f5901f62c4807c81db0d2c602407d88b20d4c076816501721f9c3fc8767105a217c11281c50d561ab446e86a3123a190c6028213042a2afc55b85e9026a134405f814f0d061a1434580010d72040c0bd802b080601f406d457b91661e2a269c4ad0af50d4e31b845909a61aac48e85890ff22adc1a944d38b12071629d863713c6))))) (q (q (q (ReplayFast.packedGroup 6 0xe642fe85fb082a039c3d6810700f20a1c0438b3c82db30342ee84d50b59039e1278a9f0bba135442740c3873209540b980c30c0a18243f3888f04ae1fe4600823f01760d3c06ec11300f218cc0b684a281870aa42e88255018616443f382570ff208fc10d8c0d0bbe177453684db0b59030e0b982a90ba20e6412a85fd0bf6105406e87f904ae030c073879281bb30041f680dc82e701ec15485d104aa02343f380ad0c0a19cc2fe841501861e4c0b987df1852163c38387e10d6a1b143d98187849a25da0b9c08d055217443f3860504aa19cc05685fd092618140b984d5136a111c3384173951e19dc5fc40dd847e086c60684e10641030e1278a9f0bba1354429407b855217441bb8255013e01ec143808701860f7c45340c3855216742e8839906ee027c3038347066617f43d6841501cd01ee15485d104aa01ec06185910fce229c12b86070ff208fc11d80dd07ee1a22061c255055217442c680c302e62a440c388a7111a0a7c3d585fd00f210545464187855217441cc82550c0e17f420a8b3d00f20e720b9c5d104aa093c19987e504ae26143fc40c384aa0aa42e883990c1217f404d84150186039e08380791679030e3c987ab04ae1fe411f81f08137093c5fe407b811a061a017c589005d01c62fe8415159e2cf2017c58d10c61da4028839906ee095445680c312b2021c03885c50b86110456e825906462e34454809b022600bc3d780790c660fec33386690c86233c35780db06ea1b1462180e6805f044c12d825904aa2564043858d105e218c3b4839901a22bdc3e586c503821ab435786b514ae1a34334802f142201dc03d81e90272063c0ba821102e618ec1f984170ca9026e2c6825505520812038c58d115a09544ac8071010e0aa44318769171a22a410281130706200412c821d0b1a22b412a82a9040a10e404d43838b1a095452e895f0f5e1f2c31988d10d89081605681ff12b20ee444840c3855202b42c688630ed20e643f4825f011a2e3445480c30db6044c102821d8f5e01e431983fb0cce19a432188cf0d5e1bfc06d83750d8a310c45c80e6840b163412b8a5d1001030e2c6825710021104046839904aa17f420a865b0dd21914319820480a3163412a82a9013e014412b80c307260ebc1d4821d0ba20e0c5e587dd09c6220a1c1c9550fbe0684447421d910a22b458c88908187014412b82550552027c06185d1043a1f741c183df8b3a18144ac842907bd0e0e2c488828667093c19943478b3a181c2fd85fd07be253454d84470ac2176a10ec0c300a2095412b858904390cce3038bb70d1217ec5388488843b0aa42e88955043a0ccc0d0828f111e2eb43578669068d0d4e2fe8415087e249c1f88a9f0f590d1e3478087131218cc3d64333855217444aa859b0fbe1f9c08986050ce617f44bf8415086210fc38386b50d8a1ecc1268c0f0bba1354547421d8326061a0d0c59b0c0a0e0a0c3c41f0fcd030e028825704aa163444281930fd101462c68255013e110402883af07521fe40618187090e2f2a0c3c23f0b3625541a38605111d030e442889106a622b2028c7f90b1a0954028849512562212028c58d088209540288885047e086c2c488830c0a11d2028c33308b20954028823f0186261454840c38666014412a858d0882166c11f83470c0a11642c48255180201c405d888f0fce217c12f8261018601e41fd80c7894619ec321866900321ab437e80a906ea310c29b40c38f5a0684063405188b21634220876910c61fa4448825f04c2044c10e8187047a1b140e087af0d6601e41fd80510e06044421f83dd0cae030a10ec58d1122095410e80bb14ba2c3c3d787cb0382014222cc58d0882095422c8487910a182411f8c0d0bba177c10d84db090d11662c6844104aa0d4c320860902190cce2c6844104aa116419983a9179a1fe4245888c89470fec06c4347843617ec6068346892b09540c9433384aa163422082a9066622a43fe823f04360e3414f84758ce6303c1a3c5df09c20d1a1c6c589114d0cce12a858d071a0ccc2cd8b8a866709542c6838d0b36110423a88010c0e0ccc2fd80790a7a1e5445d8a9e88eb09542c6838d08820ccc03c859b0b1a09541028607047e17ec2ef8c0d08e9081610287ae871b110444287f50c0e08fc3448c0d0bba29b4331433384aa163422c84410ff2163c12a858d0916044c2cd8333071a226c303823f0bf61a2423ac53d068d0e360a081310c0e08fc33643338b360ccc44d8607047e3032199c317013e050425f864f144a11d423d858106660b44009884507aa0b8445688a3094215241c6448b8b362244303823f0bfa17ec6068431091314f419044598882202c320888511021fd411f8c0d0bba12bc34444418b76171c400442983fe0ee630783b91535109630985fd0bf610bc3b043b980d60ee220fcb8d0fc9026e4ac80ad146a01cc04d89070b060504234831f09ba21921fac4dd08d10f7e0ff89590bfa17ec54d894d163603ec24483cf086a131c18f8546870725642fe838312990ee60ae81e885d306dc1744205847a261202fc20b040a017c3f3439d971a1eb21b9c42d06ad0d763e6815f0f910d4e3078640869f26143d6434980ee19e21a2c173042507c630f85c10bba177c606841f03e10c9628685dc85d716f42df832085d3008c034421f8b92087a16bc7b5045e) (q (ReplayFast.packedGroup 6 0x2d401e813100f2041c00980710506154c3fc804b02da0fc420584070b5a133c14782a10d561ab43518643119e040406c80db06ea02fc005832b0c76084c0bb893e82db02d40388289055200f409885d10a9a16744da813d827a2a542fc413d8856030e48089a880e3030c44182a9013602d409885d10b3a01e4083807081870aa405a803d026217442a6859d085a25542fc828916ee151a045c08b01d900f62c4803c811316742a98424807b02d42ce82a9114e05342e8803d0856298402b403d816a0aa42e8813d02da27940f0821b0a7a00fc01e83650ae2071c06189a880af0224171859d013e101c14c842b092626d402b85f90aa615842b2805d08ae0f4c16a8304811316742168ae903c2101c044416d8b3a2484141886081bf0e4417b82e08113208421681d7011102d604d80b50b12031e00981c50fcd02d62c482a90136031c09885d112aa166c2168859036a0a5410e80b504b20a341f8840b080e037c07c85ad02da13542a187e7085a04c40bf8393075a0c7422f898710860bd41768ba1135105fe450882d10be01e40838013049a1f240e082a10d561ab435788dd0c86233c33481f301b60dd4054814b009a002c0bf8648843b0aa42e8821d047e05b205ac0b513690876203836d07de08642ef413d8a2604f2063c5890136004c15487e7114e05342e880c7038b220c1cc80d3811a0712063c59b085a208457481e1080e075c17080c681731634028409b8136082c04f858d00a2057c05c40b58b36255421680b501e221640da828c816b166c4aa842d15c6232442c845d0aca02d2063c36d0862238205ac33106d1026e063809b043a26fc3d686050552004c3d28a91137e1eb405683a9013e031c2e880d3171a2a6c3d582a50d621acc376870304c22b143d2821106ee02d2130c7ab0f4a177c60683f1082228641f0879b096a0e02069c2a900261e9454889bf0f5a02b4063879301a60a9435886ed04c208fc56287950382237c05ac0b5128a0c4c3d342618a9a0aa405685d10bbe303420883e1169a0e02069c0d3171a1eaa12fca0b13b2140c44b425981e20a3210ec989018d026e15480c70c12026c2c487ad0552182404d81ad071d075e30981d6843716742d685530b8610920bfc01d003607ba063c58d0ad22c42061c50108ca05f4272405795a20f4c22d402f875e0ea4447401380260aa401780c3044a08b410d88028027004c1bb82a90b1a00bc458809f02fe02b402b80430b1e22740d683cf1249015e12c80c704b205fc154858d005e22c42e8825504be224c10e805684b3030c0bf801307320aa42c6802f1162095436d8619053e096412f8803049a095c3e687eb0d8a256435780870cd218ca12fc17f005e0954154825900af200c12b80570fd50966061817f00260e64154858d005e22c412a8c010daa02ec3f5808d01b9031e154817f005e1634458823f1006095c3f5858f17022272061c02f05521ec4154802f0b1a2624458408b810e18ca009c08b0552163401788b10186004c2e985d50ba2031c3d8822d0f9a2b0c51740c78552163401788b10186004c2ea888704aa064c01782a90b1a22c42e882550fd6095c58b880281170aa42c6802f1162030c443825502fe1b6c30c829f0116064c1fd80790752044c154858d005e22c44338255052a302c3f5825704be09843fc8c010176031a045c2a90186163401788b1002617544ed87b0802700bc154888704aa05fc591858d055200bc4588255002608843f582571006022c3d8823b845a086e58787cc8117174458b4013805e0aa4443825502fe2c8c154858d018605fc36d83a9022600bc4588619053e17444338255052a302c3f5825704be09843fc8c01002602ec1f8808b0f6201e4063408b811622c20bfc02f0552289a06cc10700f20362064c0790c8a032405440c3805e0aa412a80c30326221a064c079020e191433f863301b2036c026817e81870aa401787eb04ae200c2c688b10ba2095411d8c01047e030c0648c0d0436177211dc2a9005e1fac12b88030b1a22c42e88255043b08fc2ef8c0d0bba101c10dc4231641074e1d783a91106255444741a196da007410d4173899a2422017c2a9013e163401780510ba2017c2ce82970536082c12a82011312287c11f824d0ff20d7412c825b001206841ef40098b3a080404382a90ba21eb442f882d0ece01e451a86a1114201cc1d483fb03a605cc30388a7043a1bec38386fd0dc2191433f88cf06fa028406d837505b200240148648843b0fec49388b7088a105447e8603099e151a0b9c3530bfa1bec20a891280e7223c30485fb00d601cc0f4858302820fd2028c15f058900be02882a90ba200bc110825502e6087412a858904421eb4112822d0ff208ec3e4421d8b120aa4028802f044209542e88173043a1fe4111871682e702b430281728477300409f89aa843b09540178221130901ee3d7822d00f5086e31e842680a31634017822100a21ebc112822d100201ee58787ca80a3034455a402f80a201ec01742118496081633881f1899a0f3a03dc58900f5063e1f4858282e717ec2ef8a7101cf30342ee84d50641030e11f871880f70aa42e8839906ee095404f807b01860f7c14780e70c12223c0898bad0d5e19a40b9863301460d243d6417384aa030c2ce8ace81cf030c04f825506ee0aa42e883df0b3a) (ReplayFast.packedGroup 6 0x30b40058bf88047183c21683bb162a2bfc4aa885905c206d454a82f50bba117c11f8258801f2e34000400b8026034a004c0010c1e0aa405681fd0b6500062c4802d013601e408380130552027c42f803d03da0004019802f111e0fec0258607137a229c1ae828f18a20a9c42186ab0d5a1abc35986a30c86233c334870301b2036c1ba8927088a02ec07483dd0052002c1618415069a002414185530ff2008c007837707a20c2c0998302801f003c21381eb014100260838013054e1ac415485d10b3a034460081ff0c061fe40a28527001205bc0d1404b809a0002019c09f013600b400086090171000601e8079020e004c15286ad0d5e1acc46780330cd21c0c453804b005e223c0a68633015222e41fd8111010e28641ba82a50d5a190c06d80030d5616744168767003e26f4325865d04061f2435b80010ff20514167813b026d012e304814c807b01e408380130552017c3f382a50d5a1abc3598643119e19a43818033114e04c4304802f111e18cc054892707f62cac08884a301d6036c50c837507ba109c00581ea8067181c0a6402d8066082c02f802d07260e640b6802e805b00cc105805f0b3a026c03c81070026027c016888f07f600f40aa8a3501da2c7c14185530ff2012c453858d00a20a3c153814f0d5a210c467802309720dd403082c3061602741e8404b8a7e12cc30080610ae500f604d8033041600b444783fb00be167408380130552027c02985d1137a0d7401e88a70702070420a8c4f087d00f606588a1111e1674068809f0bb6012c14585530c0200f42fc852711b2226402c884300ae126c13288830dae0b645ad405986c627a202bc3d506ad012e2ce8a71040217f407d8193086900b6019805f041616740f180330416015c02f86a10b3a0aa404f858d00a2174409e803300be082c04f84390136015c2c680510552174402c855300960a0c3fc89bd06ba229c14788a1105a217c3b380790bb60fc420584070b5a133c0168375058626a41c38a22805b01e408380130dbe1b7433f80d901b6040405f802b005a24fc31d8531028d01662ce80730401015e019805f00ae14fc51a84b310b9015e019820b00be0aa402985d10112015c1b281dd13ca2f9c0f040538066013604f80b880671624019403d8bee0f8439084108067026c01e802f020e004c447814d009a1674019854d054a1abc35986690e0618cc4938087082a03b41c04033809a1674154809b007a05342e8888f005e041c4538033136614fc5d882890bf21054300853f07f612c442184a71132099400c86ff09662ebc21e4033914e0134154809b007a05342e8888f07f620b442f8767005e01e4083801300660a8435586ad0d5e1a8c32188cf0cd2128c06d83750c660cac00589a9010e143414385dd050609343fc87c9017e25941094033914e0534019850d135100ce453803300b201342ce82a9013600f40a685d1111e0a54068809f00a600bc2ee807115d217f42fc82830aa6149c3fc80690b5a0f8c2c188d908d101c61f08435051603ec1434059829a0aa459489a88067229c02681ed0552026c01e814d0ba2223c1fd885f005e01e4083801306ee10cc025803305421aac35686af0d46190c46786690946036c1ba863301760394195800b012219843298031001e1fe41418c0080670aa404d80d1007a05342e8804d114e016421983770b3a07b444783fb10be0a5404f8053005e041c03885f901161454289850d0aca1f2444c81b901921b7c132884300660ba2045c04d0b3a0aa404d803d029a17442fe82830ff217e42938ae9036e034402c84330096223c1fd882d10be1d9c14a809f00a600bc03c81070bba01a42d683d706da02d4043863301ba199c50180bd0c86233c06d83750656022a05ac9870722037c1ea82f30ae901a60db804b07f620b442f876700f2041c191832f067201a400a80a90cce280c32184a301b6040405f808b849a1f240dc818d030a1a4c49f4071836e026c01e88a7009a034421884110e4217dc0c94059936a2ca428189e508d22b82026c09b007a223c1fd802f00f2041c00982a9018e0ddc02688a7022a0a9435686af0d66190c33487030946036c31980a9143210fc070800307ba07ac213404d813600f40a680c705521744068829500e2013429f8bb10cea10443008720809b1f9c04d803d111e0fec416885f005e01e408380131142013404d814d018e166c0458ae900b216b41b682a90ba217e42a085fd052a06dc05a828d01f20e4406f838b05c20bcc2ba80cb8a1a25ba05ac09b029a031c2cd808b15d201642d682a90ba20a5403880b50a2a176406640b5829a0aa42e887f080b3228404587e7052a026c01e814d055217440638071111e0fec416885f005e01e40838013181a144c1978059009b0a8435586ad0d5e2374321866901b602a4001804d03dd01662cd82a9029a17442fc85410bfa0a5404f823f051a03e40ad83d500b1022e04d803d082a223c1fd802f020e24e40838013054901c62cd85df136a279433a836d086215041f785fd0432032c146403d8b120aa405a81310ba21674038803d07260eb41cc81d31086220c2a982dd06c210b44f884570bf2102c42b403d8026026c08380b5007a04c4038828f05421abc334808a80e302d40388393073205b61b98882828f05bc0a381a280e320b442f87670136))) (q (ReplayFast.packedGroup 6 0x2a627f8195065611b2002c0a9102e13245d4880f000a157c05c8812800b205c2648005125e27244088775036620344c58a9b08361f440f3858d016a196a05dc4bd0cbd02d6374881b0c8a01ec56340058152205c0028807098e16e40028807101a0efc40783c510220f2c3ba8393102e131c03b80a915361f440e5808d0172204c05a8b3d0212163440d8ac70cbd02d620d898a800b205c05c8813097602d405d8b8f000902ee05a80b910260b94054881709762dfc58085b88173163c40640b5901a2394173881681532f8c60940a1901a23ec472409d8b2625f204dc4f90466173a048c585000d022e154877e811308e450d407b80f22caa039c00710f200043c7407184d6084c0cf85e880d319bc5e04059862e0c7c29040578e76177202ac0070f9218743db4053828212fc0b5404d85b21284242403d8b0a0022019c257187d007e004800113ad0026001801f00120004029854d0c0a16ec2f280ad049a2d3460785dd0bbe142c56c8407006500b6284866a803f007c03b89790011007e00088770006002400088230ec621242f2809f171a04fc5878873123e1fe400f87db15ee1e8413f810710e2013443580550c1e255c5e58401007a2b3401686ad0d5e1acc20e864311d619a438184eb0b9e028c222854f0aa2021c586403d820e095412d8959010e028c33386690c8623ac357803c809b041c0008b8d10e6208c3b1884916322e4c43688370766100450c87070dfa1ad433f88eb020a00f627582aa803f02b40008257003e21ac52588dd0d56162c152886f0226255c4a2401f84ae00044118763109202b41bb8b93106e007c4ab811307660d540bd82a50d561abc35986a30cd21c0c10a821301522b0422283db084e0ff40d086ef02f21ae200fc001128a2fda004c003007a179400087bd0f4208b400f860d12ae0024365401f800200f4001801f04fe013443588710f42041c3de822d0b3a07b404f8b8110de015c2dd82110ce2092c16d851f0726125c0e0883705b20f7c12a82a10d561b843868a4909020514293820310b2021c20a837e80af000400f800310ee01565c08bfa809b00f400087a10f7a08b4001801f03da0154302804c80ab00f400087a10f7a08b400185e510ee01543068957001321cc200800880ab000401e8003003e1e843de822d03da0136000804d05b5007e01e801f0006015402b8069020e000414a809f0fb6307c43580590c0a179405685b30ce2100c0f840698c0a00043de822d009b00040b988370abe2934437804d10d9015e01e805680b31fe438d88de803f00f40018055003e015c02c805f800221da02cc2310802002400087bc801313e400486c480af00043d0401f800221dc2f2800112ae007a02ac00300a700045c6887280a302b44a2403d931200f2026c6c5163a0c4a025c2c1057e207c5ca882a807b000443b8bbb17f5008e2dd877c803f02b42d984c317f5000e43a80018552000c00080231006089c4588225003d008e00182a900461ec411d800080071624001403387c20e02017c6d906e9000e001802f0c0a0aa40568001013e008c019803d0ff208942d98473040900f61548605015a2d3c15480ad0ba2000404f8b0f044218142ee85df181e18145c6855f0ce214841e784d508a100ce30282a90ba2000411085dd0bbe303c0b98b4d0abe293426b8ae1082100c64c382ef072100be001800100461eb41168716804730bc0004013850624aa005c36d08620e2a001c0030002002c16b87f9044a04fc559400b8002297403d40038a66000600982a9013e0004001820b115e06cc02188ab001626f43e681c1145e26243d88847035a040c449400b855200045f940038b120aa400080231126044c00588ab00260a9435688eb115e00bc4588003003f26243d840038752044c00982a50d661c0c1a886af0cd21ab446786430d560aa4000883110ce01e41fd84a301b6249c0548ac1022a1f4c1ba83dd0006007c324864b0ca61adc35c8031059e13bc0b8852d0d0100be1548001112602b414a85cd07f218bc2e784f10b65008e00082a9115e163445881ad145d002e1548001115e0aa400080ad0b1a1daa004c8ed0b9d000604f800102be026c005800101a209fc0118001001600bc004809b013e0b8c10883fb0026041c03c8bcd0b1a027c58982a515f21ab435786b3079e233c334870306ea02a41068444805f002c000809b01a209fc01740238012000415480ad0b1a1b6c007c9450d75002e004800f0066000404d807900261634005803d0c0a2d32007c0330002003c5a68aab004500ce009809b020e01e4004800f005e2f342c682a9000202b400583fb006600f608387e9110a2cac46882a480172f343ef800b10f500ce3028381082a00b2017c00f00120aa400080ad0136041c0098b930676008c2d989450b1a2c4c1c084150d760fec016c9390549008e00480010136041c00982a90c0a0a942c6830111221acc14f83fb00a90026000800907262eac1cc83ad099a2d7458a8838801300043078b4d001200043078a9b092e25341e2809b004600b42c68b13055202b40d689bd186625242c78079020e004c14a8a6f112a0a8450082d90d5605143868484805b0004004860f16322a6c2c68b13035a30b2011c0010012183c5c140098002183c5a6829500020aa405680090ba2003c011809b035a) (q (ReplayFast.packedGroup 6 0x143c56c41e1847209ac16f414f829e078218ac24f0f410c461f682da8607053c2c141018b76040201dc03b10ea255c05680bc80370b641aa86c70dce2dbc1bf801b083a18d418140bd850616d201ac03501790c3e01a863a861b00d449f430b806a18e2181c0350cb107860aa81e085d70504175403784b600da180c61d12890bae33782eb000e16fc2de857d126620644cf84c30d99062e1aa852f16f2062c2ae42eb83d215f417585190cde17040f289710442091c2c487f3101a2c9c0668873043629e410580810efd08c62738b78837714c40dd855c844f057c0a0871c843b05144a94035909200d42c68862831f0fac0c7414782820d2a02bc291060500e62ca826b0b6900de14885e2806b051c01b8809006a0c0442f85950c3a2e4c4a285b5106621541c98231109100de180803510be001c433860501a628343bd4035909a051c01a8037043a1c4c373884906820cfc1ca8378806f213401a8849072a125c180885f04960ffc43340358616089c404825b028e0c44187830d007200dc01a8057072608e441988490462157c3b240579012096c12385b50b7215dc0f2805708e20c52113c30110be001c05682650b6a0a0c1134317854215d218ac8490b1e21520a3c14706170c0442f4147828e219c30281bc828f051c2c3830a860b18740de414786220c3c1868039006e00d43b281471066050404780cd10b6139c182830b90be001c0de861d10110c161a08343067a12942aa414790921624182880910be05b40a38a13044d0c16180885f02da051c5154303859a0c82180c589109102f611480bc83ff18440ff401d87660072069c09f01a5031e31380c685ff10e431742f7887218b217ac43907990bce21c83d485d310e41e8412d887204b2173c43908210b8e21c863085c310e41b342dd88720daa16dc439086d003e22f800e85af117400742d588b6003a167c461001d049e093800e825704ac007411b8236003a08ec11d001d0b36203800e8593114c00741298252003a162c3bd001d0b061e3800e857f115400742a586ca003a150c35f001d0a76225800e853711240074299885e003a14bc42d001d0a46205800e851f184c007428b881a003a143c447001d0a16315800e85070f24007427f8c3e003a13bc609001d09be314800e84db185c007426b8776003a091c123001d099630d800e84c3183c007425b8c46003a12cc337166d08ee2898320844f089c3bd4239878a003a020c0410ff108c61a1833f067a126c16486be844f0004424421f873e28a210ec33f0686120210dcc1f10e5030613480c0843307ac60c81b8842b073c12182b6842305c40bd8b6a841b04941d241a9812602044d08687023209d44c680b082c30f2c4ba40fd822a160a007c86d0b1a11fc07e888f001e204400386db00a1003e4488247116608340d480fd111e2244123861d001e16d42dc857703ca1774606847112da26f44db400f841a06a407e888f1122058400782470c3a06f42668a9b145a03742ee8c0d1879003e43680fd111e224430e83cf0b2a003a106c891048e03f4447861d0bc6177c0f28a2d08e211fa0d4c891048e276a07ecb6511f203f44088783000221b207ec89112662cea05ec3450179019e2fd85f90ade019c07e82850352154c14640c98472032200ec01d14a902f611480bc840b04540bc847683ff189c2d781c481cb11f407240dd88fa0372022c9830089027604e8044819b0334022404b88fa012a060c0c1008903b6076804483fb2d7c02241f189a601120f7c47d0599023e047804483d726ec02241e3890601120f0c9150089075e558804483a709fc02241cb88fa2d520e3c6c9008907165408044837b2d3402241b9970e01120d6c47d0809068e54380448343119c022419f8a8a01120c2c9fd008905fe4b5804482a7054c022417b85ba01120aac155008905e6254804482ef166402241718b3e01120b6c5930089057e256804482b712dc022414f8b4201120a3c4b5008904f62558044827711f42a3413389220112098c48d008904562318044822311f4170410b92760112082c1db097e15d2080c60b13cd03ee11c80c90572076413840e5836a152a06fc2b9057a077c13840dd8996076c15b82bd01ba09b40b440dd81e2017417f829081b312ec18d404581be205443880010f0e01140858314808b037c40a80e5000e229445080dd0fc61fec12b887100021e1c5c4888b01f6228c1258671008a0f2c41f858f112a12ec238851b113e036460d814f0f51011607288a101be205400388a500021e1c5c4888b01ba1f8c3fd82570c0a16ec1258671136a17741c983cb07e20884126824f107e1f143d4810f18a2011206fc0df048e228c07dc58d10e101b6282806d043e09ba06fc0df12ba2252075c3fb148d03a615e82b904ee19f206ec0dd114203962c4887081c3024c32e40df8b1e21c206ec0dd10e2037c40a800111661e1a06fc0df01ba07940f38597168216ca06fc61d114603744ae81bc81bb21c406e82470629037618a88150b4a001c45285970c0a251420740d99146093c0f240d78e62169a069c15f001103362318a068197100404d40c9857a0adc0928270817b085410980bd0e69031e26389c8817302e414a8bf110ee275405fc55f17f502e630e89d510e6076c2648b2d048e0adc15e8119036a0a7205ac5bb01ad) (ReplayFast.packedGroup 6 0xd4005800910e600a409a87bd009e129441b89d70282079411081e911f61dfc08a82eb12662da440687f304161b14037806b0d560c0c0bf88dd0fb600cc435404f809e20dc0a0811511f6057c23b80cd03d2019c0b382f103ae04cc0bb84d503560612033c077074e1dfc0aa87db0106082403787a10422042405c404f828204540af82e50e3900d60058029022a00d4027817b044d013e2d2804e806b002c2d28029006a013e47d82e8806b00a40a080cd022a057c23b8335001205c409884d5038a2b8456c400b805221d4005880d000e0142005c87500161f6c01481410986157c0b9894513ea06244e4886b015a050c3f9400b90ea2e040144009805200243ed800b037e21d2011c141097e09040ee8096801700a40808029097e00a40448879006a21dc01180bb001600243ed859d00ce14f40a088d904b2154c5388ad8806b00a405d880d00121f6c54d887502ae022443c85cd003e2364144400b811221e4014857d0b8a0b7c00588c08063082c00f400b897e00a2004c00910ee022443c8029006a0aca004c08910f20024435859b03da02ec014850d05d6008c2ee824f058e013c0a08b8d097e2c9c47d847b04b2019c2c082e70a820f84538828d01f2002c01882f2809f166c1668297009d0026004877f007b23ec014403589762e3a004c1ed017620340448879089e00240f680bb089e20340448879005200f443b850d05d617744ce87f30066237435580348113022405dc04710ea00a403289d681131794014880d000e04b40ab8089097a05bc3f9827110ee037c05d824f0f420504593834b08f6269c12c89a300ae2b6417682fb0d9e29ac435416f825a2034003899d13ad02260448029025a17940a084bf08f60d2c19681ca82af082c079412d901a001c01481018a1a275a079c8fb0efd0226014808f10ee06f4159406d813e0e9c469404f85220c6a01dc2cd05222b62014c029039900d6127823f0f4229143f940298052169415f4029807620345fd8877048e00a403687f2805300d401d880d17f6029c43b8247189a21d4439886f011200a201ac03b101a2fec43b8247189a21d44ed8879031e2e1408080f305920af2014c20f037a12644ed81350f7a13d42f28029036e0adc15e825501e200d4096804f05260d5418b8a9a806b00a40db82b704aa04d43de81c313b61e840de849909ea1d8c411803904ea21ac3ed81570e1211b40c48837059628fc01a86a70e29055e3bf88dd0e1a292c51f8043106d013e0ab89ac805306f429781350f7a276c3d08229093213d43b18823009e1564391872d0e4a2474348870b03220654054817502de00a411e404f837a14bc24c81350f7a13d4027872d0aad062626682390b71013e0de852f026a1ef44ed87a1045213d43b188230d2206440ca817502de0ca40278189123a08f611e8a53155108f63b1882300720c944358255084217ba0c4c52f093213d43918556811300ec4068bfb10ee091c0c4403b989a21d40038879063a21bc626803b10ea001c056887910e604d43de85b507260a0c4b1883706260d54396872b0d6a1c0c5fd88770cde022405a85dd181a0fc4290843b09aa2d2a044c1350f7a1fcc111887903820c5414a80d1021e094c1538b6d0cde1cf201dc875000e02b409a87bd10e613d4044823f047a21dc3d083230efe16d401d839312c6309c3714323800e21e406988748113001c43c887501a60c8a036c13510ee1704036808884eb09d409580e8864b0adc15c811d0cf90c8e459877e831f21e409a818f10ed06be1118c46831f19bc08089f3181a148418f82e6826b063c0d78879000e20340e7818f035e21e4003880d048604d415b82bd027e066a0d7c135031e21d40ce844d10ed0676126893c831f063c4eb419b833a066c02d80f1035d0a26120877e831f093409a85dd05d6313209ac135137a21da09ac2b317f62c3c3f981350fb6252c261855f128a1be44e48239015a21ac0a1c77f00862bd209ac5a50a3a142456c85110286165c54d89b1098205e4237880d026a063c43c85c50bfa17e4144813a863b034c3bf4317899a20da15fc047171a20340038878815702ac15e42b38b0a21d2138c0911019077e08e812b00910736437858710e9061e337818681bf001c43b8c4d017f0bac56b40b9940a023443540a7932e21da032c24705d60c92023c4c90c4e029c02380b90fe608d413880df03be01942b940b98c4e16cc2ca886b15361f6c2a6804704aa02e43bf808d014e16e4022831d10f2076c0d98573002e1a643a880bf17ae037451d82be817f091c43b856b047202fa023c0a70c4e16cc2ca886b0b720e4c54d87db063a21e42a681cd0fe602e43bf808d03b606cc15d8573002e011c15f40a78c4e16cc2ca886b062e029a0e6c577046a037c15b82b30399029e31385b907262a6c3ed831d10f215340ed82b7057608d407f87f304d202e43bf81b3011a005c34e869914061d44053856b002a047409580d500910c5e29386270b6616544358a9b0fb616e418e8879008a153412a80e5017213543bf808d03b606cc2ba8317106e157c51d82d910de0a9424d827109021fcc38a869f002d0c5e2a680b90366076c3bf86270b6616544358a9b0fb60c7443c8af3062d0c76313859111a90c6e5748ad8835f06bc024431789960c5a04bc59d02d6008404b42df8a02)))) (q (q (ReplayFast.packedGroup 6 0x1c0028627018e2f0c0ed801f037a0a0c093811903b602d4005802105c20c640728bf4803f189c5e1828303b6031c26480c903da037c15d80af003e035403040df8c4e2f0c14181db018e132406481ed036a018408040c98a9a03240d4813d0fc103262d28b8d0a9a060c002405f80be1e3205ac2fd02d1002e00582ba80e704ec06f800900e62f7c03980df001205fc06488e480e7037c004800100e6061c2d28007015a23543c4407382f602040be854d0b4a001c05680df00120004039878d02ea047c60785bb016a054419083e114e217e40da8ba682fb05f406fc0df027603e40c28605030e2f9206fc1910276027c2d2880d01a6037a0c8c58d000204ec092881a831f201c30e884480f701ec4374187827e23e20c2c5a50307001c019417f823e2f7a03dc07b102503b611c80ec82fb1634004417b827e07a206fc073101901660c1805880ab037c02a4175833a01520b9caf700a905be0cd805482cf085402a415d8eb20152016c02d00a9055e0f8805482ab094402a415392f601520a8c50b00a9052e0c185248293073c02a413f827e01520a1c24300a904ee45e8054827306d409d410790e60e34439858d0272205c2d281070b22001c14f8945186621ca09cc13d112e24cc09c88a8827b163c08d41398b1a046a09bc5bf107503ee141800f05aa0cbc1b440c981f60152027c04f019104d60cc8054805304a401480548267119413f866f0a7a1394163818702fa085c0d285ff05362fba096c2370885049e08c82ba8127024c4a840c584ee096c3c7808b0ee9024e3bf80930eea022c13280c50ef208e42668b9a818b0994172855f1185024e132824705f2024c0628056824b26f402a411f849a0152033c2a100cd046e0238872820f22ac0038004820305b42d940fd8812015203dc0010f09010e2d28595015a001c40740418836010442280fd0fd20ddc04f865b14761b944a58bc30b721bac44d88a9147e056a020c0fd0fd213344ea85b90f1a010c1c9808d10ee040420d837b0dd2191434f807b002e01043d74101899a02b42d940b7883614bc573865a804b13341e58307004a0b4418482dd024a02dc10640fd8e820e840e987af03521e342cb829515362be4577826f18260e4c45881090836243c422804310ee01e43878b3d1136021c4ae82af12b103ee175897680c315cc5fa803f85c2018401f82fc81f302843ba406780ce003a07bc269042503d62ca826b0b61007626a813080370b64363801d03ee02340a4814b003503b6313832681c3038422240e98832179a070c3d90885037e175828b0fb1033e1c28480818b16f455740bb87660ec43c5407f80fe21f2027c04f01f502e610481090e0902c62008a46815308740f9409385d6177a03ac2eb01f901563de858900ea0154049893301510266175824701ee266204bc2cd13cd024e04b87b680ab1dbc3e48055098602a203ac7cb0b1a1ef202ac0990f92024c058824b0f9a015400389d511961edc5cf87bd00ea163c3e140b18f96162c47d87c281331ef404c851681271f2414185b904c209bc04940998f92056c125809900aa1f32054c7c30b1e1ef204bc0970f9102660de87c8812f001c06987cc81271f3400387b680eb14344fc84bb0af206b4466402b850a077c15d402385b214bc53e85ee801715cc2ba84d501c9000e368802300161e2c001881880472664140400b8016229c4d481a91032001c01188ae801706a440c8007115e038403a81a910321fe447c8007115e167400582410042024c46b820102aa09541ad80930ada1eb400388af0b3a235c0a287c9044604e40e08767105a13d424c808113de02c41c980ff024e0a9c35586ad0d661c3409b868d0e161c0c5e88195015222dc294802b061d01d604b800b06ee06a440c8007115e01d4120812700420bd44f74097827e06a440c8007115e090401081d102d613144d440758352206400388af01260904010898e8017025c2d1809901da080c347808102a22b2c1e0811115960b1404c836f001601d435e80f507da0c4432e80ce812f02e404b859d11ae057447c40b9812e23ec599888304962f6a04bc8870352203c154886a811318742da407f913a243c44b406d83de1ec2033c12702360122032c23512b9013e0e48118808b1884032403d84b603a413a811d0cfa0ada01dc30b0de500d63138044806721e42f8878f000216a440e4029850a075200fc1531395002e049807f023e03140244009801200cc43b40098016013c406803d0efe082c01482eb001204d410d8873003e12743de814116d21fcc111806d006a1e840338ad509ce0edc2ed84c50cd600ea033c009026a013c10d880d10e6007c3f98a7910f2002c24e87bd00da2b5408383a3055621ac35882970b361bb453d85f8809f00a4019893310ed00ce2c2800a803f00a40058033003e275c01ac0d105d61c4454f401f8052007c08a8226803f1e840198029022a002c00481350f7a04f40a088fb019a1dfc00f887913ae0bac4998507101a086c02b820b045a041c2ef82ab047e1aac3f9891d04ba17a4293814f038e1f6c2b3886a803f00a40a080cd022a04f423b833511f61dfc019800b001204d40bb819f006a148c46284d509b206840a785f905de0bb43ed8299059e0824024801f0256203201ac1770282033408a82eb0a0e160c1b88ad88067) (q (ReplayFast.packedGroup 6 0x2d3a021c08303cd001607c8117075200142978043016e203c20d858d1036046c1fd81090f2102de5c9802e8087010c2cb8117005e00144ae8b931861010e08b800501f200bc3e880b7101e010c5b94117805e045c0c440ff806604e407f402f91ca00bc2af8077947a2f7a017c0f9100e0eb4002800b0b1e204c261855f028223a44ae8077022e0d5408585d5158e11ec1fd8091058600ba08bc26517bd034606882e68023045c00841218242004208dc24f0021046612280108107020c0084085810a0042089c5e505ed042e2f282fe8203179416d40338bf200ca07fc5fd006503f62ff803281f70a6401940f584da00ca079c261006503b613e803281d709ec01940e584e600ca06fc279006503762a0803281b717d401940d98bee00ca06ac6150065034e30580328193181401940c58c2200ca060c177006502d62cd80328153167401940a78b5607fa00bc3fb002d00760bc801c80cf0b040334091875203aa047c13f0169018e0538054805b018c0b74023859a00b200fc01f0045022e005896080af004c60b405580262032027c78b00161e22018c39b143100b612d85bf13cd005e03c810901b5004e045887513ae015402b80130fb6022c43a809100621fcc02788b30efe044c1d381410012081c2358017006616ec3038107093a169c0d787390e6e056435a870307e21eec4d28011106e1314016404f80261f6c045887500aa024401887f304ae00241038057002e00cc110808f10ee181c127811f020e00440e08c49093a290451986ab0efe20dc46e80a88063022c43a89d7009e015a009c0550122022c43a80170066004c3f9800901821dfc1d381130192088c0628030805b16ec07e8155005a2b62064c08b10ea16140928876818b181c083849d1485030647d80568027022c43a80170066004c4eb4031811621d400b8031006502460048057011e21dc0a0890d0199023e04582b280ab022c43a8017006601544eb408b80ae005c01985a501a603ca02bc01710de313443a80090b161b2a02ac2770011005e04880070b4a005c3f98877017a013e0a08b68802f005c111822502e6004200bc0070b4a0a54004825d10ee179400b82e30116082c56d83b50d561abc48e89171572169c20a80bd092e0bac0a0808f028e12843f788e904c6079419085d71389005e43b801703f2002447d80c4802f21dc00385a5017a001c10580090562097400b87570d6a2a8462280110382015200bc007041600dc14a8009056209742f48ab70a4e055c0af8115029e070402782a30d562374060801702e2015a045c2b50115031e1478032817f0a5c01940bd935e26a205ac143029204d2057c47703d20b0c03b8bdc814b054c0a481810269017e02f881a812f002c2a68285008e301a02bc86b011a1f6a01bc057006e16fc13f809680af015c01b827f059a02fc01980a50b1e002201bc27f001200dc02b80330016162402340a583f2204a01bc27f006e140c2de88c6806f08ec12380370641028600580a480af09fc00480a100ae16ec13f800b15ae02962c78992814316ec13f800b0a0617744da85e5014204cc4d440a184fe01f62c48008809f1f443ed807d0fc9011e0038818804b008c1e58b848047008c2c780468047011c005803300460f2c1e18283020e009461582190b1a028a012c997009d008e0278023004a01fe1378188804b008c00581a702c21aa40124023808e163400580a50046013c30e8a0d011205b403f861d1295013e2d28033000e0282011c5a50066001c05080a504ca011c005803302522534506808902da041c027894b0ff220f43f0887d04d20e5c011841501f60a4c4fb40a58b4a00cc003881b11360294137894a814b00cc00588a90432211448789291109028e422890f1109011e02380330b4a001c60b800880ff01fc41e40478066002c02383cb07860a0c41b887310d6243c10c8bfa808f00cc2d280070142011c137800880db002c08340478012173400582ff00da011c3fc406d806616940038bf10b9a002c17f8073116606a40fe82450fb614bc0088ae50802274404d4047846a22ca020cb93107900fe0918010807313e4119848e802b09bc01c40118f42005400840358016098411c81e103d5007e2c882610179005600a87a70b1e1e8200ac00b0f56130c0a0801515de1ec4010801f0f421ebc18085970b2a05b43c987a300da266c05b876c8043130c13781890a72251200fc58d0f4100760b681150372042c0ff801d0345005626185a50f2e001c3d8824b16721e82005c54d003e001408d858d0a9a007c002811b0b1e008400a854d003e0014313855f0a9a007c00280210c4e226c01f800b0f4d00562a6801f01da0012005c54d003e001401a800b0f0a189c26481b31786076c5c1818901ea0e4c3f0883d10fa046c04685cb05b201e437480a50c8a00540518169016a03fc0d882ba807f092409b825f0bba273c0fa40218a9a007c0028047015e00842a6801f000a189c01f84c900822ea4442403f8a9a007c0028627001600fa057c54d003e0014313800b0f1a00fe0f18bc3143a2e0c2ca8a3b048e0372010cb8d015a1daa00fcb8d0309002e5c685a50a9a002c00280070be1002e00f84bb171a189c063803501b216e42d982830af206b40ed803f001615cc08c80af01a9007e5c685a50a9a03240f684c90066) (ReplayFast.packedGroup 6 0x5c020405b80160a5402d808b10850126024802900ab02143f44049807a00a40248085002612743c68065041227fc4008731123a0062024c00b010a211201ec05d00520154024803d008a041a02ac7e5008a1fa2024c0290091013e0058845008a2102024c0130016041c02288450f1a1284032808f076e08244008145180a237406b4029805200ce2c28069004202ca014c05d002601240208401006604ec04d84f9005100ce020804900da041c09d85850066013c0098585105a1d9c08480bb0802002c0888065011e05143fc807704d22e7420a805503f6021c179838880ab04242008269173a08cc34b869d0d321a94381875101ee01c462980b08093002c49140478026028c01e40298e8e1bb45bc400f83b603d402482a501b215cc0078028806b0edc08b877e804b004c24f86c10dfa1c943a780130a5e03a41aa8b79001a15740dd84fb09da070c52f830d14a6038c5b6400b810a002c03f80e480170394012801301ca019c2d28041001600f43c6810910ee0fec5c98035110a14bc581894102c9002e00980e500ce002c0208073172600d4083852f01961cfc48e8b0317b100d605680c50b65006660a8013808e16940b680130032001c00ec0c9019900660238305002702f40238013013a00da009c04702da056c05b85b30b6e006400e8019008e056c0b685b7072616cc01a800b020e01cc009803907f616343c6884500f204244d286fd119e0dd41618069014900e643b883700721dfa00cc0690031007660c8131014e0c6426a80968033011c0ad816d0039004e02385a5002606f4079826f000d004e023815b016e004c04e80928027011c00581070082001402a805f008e01cc11784f907f2173c3a2801902b602dc0fe80690726004a00ec0a5003a0bbc2db40bd816e031c049c0690125008e12d80d10046030c4634047808e030407280d101b602dc05e88e30185011e07280db010a011a072c28101b703e40428a84817b01a405e406f80de041a057c3b701761de2009c0af002503660828012804300840094035806a004a032c0650025007600e80128133026400940d185d6004a022c045002501460288012819b251400940c782be004a05ec0cd002502de08a8012814b081400940a191d2004a029c0530025025e466801281271c74009408f976a004a045c55f002502265c08012810b24cc009408392ba004a040c479002501ee23d801280eb1194009406f897e004a034c1410025019e260801280bb23ec009402f89f2123a003c007005d016e0c788428027004c2c580bd0026163c02cc0570011010e03a88ac80830464021402d827e05240a18167057a0394024802d00b6017404784db014900fe06280d3115900f6456800b1151004608c803d03b219f40248011057100f608c82b7057a0484024403780aa163402f40338fce002c3f24015848e03d400a80490cde03d415c803301fa0a742ef403385720adc08e871e8063024c3c6402f800a2062009c013017900a606c82d6802b04ac5a140138026307444d40138026204c123861d002a00a40178033036e0adc15e80f1125a00c4037806b0aee19bc2df8a2d01122d3c0808b5d072228ea019c013102618740de802f0f0a00a400a800b112e002401885770cde28b45a7852f092e29cc41e40318c3a091c039800b13ce1774606805901a100be0098997102500a60098813010624b200ac0131026005443e861d048e002400f87850046002c44b802f04aa06f40c4803d107a1f842e589030ea200a452f806880531874005889705220c8452f85bd01ce00a2017c2470c3a0c92014c61d015a00cc14380888027019c01b87e1007e26bc44c800b112e070400380ad005208b400f804110fa00bc33780c9002616d41e5883d0206095412b83e70ff100be087800b112e0a5444d840101961d243818031005e20f2020c01f0016225c0e080ad078628342db80c9092e226c27e80cb0e8e1bb45328040806f26bc44c800b112e001c0568029007e00dc35686b311d61c0c033801f021e032c44d80c9002616d41fd87d3079620f2033c29500f500de14a807b135e226401f800b112e0704014822d003e043c07782a680530a5401b8bfb0052226a01fc0731132161414a803f010201ea01fc89b023e057201bc08500f500a608d81e680030004009400f801e16240638008804f02fc05a8032801f00dc00588ad0116002c0078027008d003e1f283e1012e02dc07e8033001621d41f283e101b600fc033810b0052003a033c18701d900fe1f2809700160c7c01b83370296009c023887501da0f8405b80fd006615e461d82a100ce12f409740278216009c1428337006e076c01f8413006e0c7c0754027850a009c004408b8116065a013c0b701420a140ed8026821702dc0854117876e0eac3bc40b7806e158c05b800881d703ac47c40ed801615340278001103103ae0a0814b027d009e25f8141004d003e142800b01fa00cc0758049016a077c15283d3001d00fe01f81190579012607680eb0091042e26582a1050a253a013c57302d60a9401340f98b12015205bc5890016053203bc7f91106242c0274075848e15ea002c00500a900be00f800b142a275408580ac800b0014472802f0b1a206c0de81410baa0332017c1e7000a05b42c7881300de163403a881a800b00bc00280ad00ee))) (q (ReplayFast.packedGroup 4 0x4c0068017001601943fc80410456003c045802d0f16210c0178019020d003e0068017018a02ca006c05d0b0a015400b800d002a004c00b8585001a0044007854d0062002c01a80f500d2006c05f80b50046007c07f8075063213541698080803f004c00b80b50016044400f40238026005c05a80bf01ea002c0888027003f15fc0f4806b0721006e009849d0412221416c808d03ee051400f82550036149c067401f811a1ccc61f401b80d203d407e841501f60dfc33e86e902c60aec32288f48023002c00a8844801f003c083400d8b0a0034042878c801b007c0118017001a034406989e707e202e4008400d8026007c00585a5015e127410485a70e6e161401183550d8e0034025801b0e061cc446e8917002e0194400826702760d64020810901c222e401d812c8047002c473401f8026005c005810701aa0066037808f03b6018406e82fc801f002c03781db00a6003c5d2802a801f03540ed805300320ab40074019801602ac0f340178052005c00c809f0016010c045801f012a18740234019802e00a42c48062802f00a40058049002e1f9c3f4861d0115005e024802900d2005c01080231159005e03287f9007a00643ab87530cfe1bb40428013007a00a4024805b16f214bc24f83550aba002c456878d00e6022c0c5818d00ae) (q (ReplayFast.packedGroup 3 0x1600180051371001e00180f9000d000e0048003010a01a443b80210219002601980038006003405480df040201ac0504003800606a40064003801a000c007800b1536026458980088017004c00780030276002c14a861d031e304c3c6882f06aa0ecc01288cf00b2010458983fb00f202441ba870105861bb4034823100f5003e00680030112000c02085cd0276002c14a8a690b1a00e2001c00d000601f42c2800f010a044a007c0130a9a0114027800f110a106c10f86e50dd601340a2808e801f003404182af0325003602e8011002e003c07a8051001a02ca007c00f0023003400b803f0016022c04288ac801f) (ReplayFast.packedGroup 0 0x5d000600dc00280db0002001c3c580ad0039))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  intro h58 h64 h73 h84 h90 h92 h106 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4063,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R (R Z1390 u89 89) u92 92),Z2345,Z3262⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4143,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1591,(R (R Z2615 u49 49) u59 59),Z3477⟩,⟨Z759,Z1865,Z2780,Z3761⟩,⟨(R (R Z1075 u69 69) u81 81),Z2197,(R u121 Z2942 121),Z3952⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4082,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1500,Z2394,Z3305⟩,⟨⟨Z568,Z4159,Z568,Z568⟩,Z1627,Z2655,Z3585⟩,⟨Z798,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2802,Z3823⟩,⟨(R u7 Z1148 7),Z2232,(R u121 Z3040 121),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4110,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1536,(R Z2459 u64 64),Z3333⟩,⟨(R (R Z621 u5 5) u9 9),(R u37 (R u1 Z1672 1) 37),Z2687,Z3653⟩,⟨(R u90 (R u84 Z905 84) 90),(R u37 (R u7 Z1973 7) 37),Z2841,Z3874⟩,⟨Z1197,Z2258,(R u121 Z3138 121),Z4010⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4127,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1559,Z2487,Z3424⟩,⟨(R u7 Z710 7),(R (R Z1814 u67 67) u97 97),(R u101 Z2742 101),Z3716⟩,⟨(R u84 Z1012 84),Z2055,Z2886,Z3918⟩,⟨Z1232,(R u101 Z2304 101),(R Z3209 u122 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1404,Z2365,Z3293⟩,⟨⟨Z499,Z4147,Z499,Z499⟩,Z1597,Z2627,Z3505⟩,⟨Z771,Z1869,Z2786,Z3775⟩,⟨Z1088,Z2218,(R u58 (R u57 Z2949 57) 58),Z3956⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,Z1508,Z2409,Z3309⟩,⟨⟨Z572,Z4163,Z572,Z572⟩,(R Z1631 u64 64),Z2675,Z3613⟩,⟨Z803,(R u37 Z1909 37),Z2807,Z3830⟩,⟨(R u71 Z1163 71),Z2236,Z3083,Z3975⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4114 u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1542,Z2463,Z3351⟩,⟨Z635,Z1726,(R u84 Z2691 84),Z3663⟩,⟨Z932,(R u101 (R u71 Z1999 71) 101),Z2856,Z3878⟩,⟨(R u84 Z1213 84),Z2268,(R u121 Z3149 121),Z4014⟩⟩,⟨⟨⟨Z386,Z4131,Z386,Z386⟩,Z1566,(R (R Z2537 u81 81) u97 97),Z3434⟩,⟨(R u7 Z720 7),Z1839,Z2754,Z3724⟩,⟨(R (R u84 Z1021 84) u92 92),Z2060,Z2900,Z3935⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2313 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4072,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1461,(R Z2377 u106 106),Z3297⟩,⟨⟨(R Z519 u9 9),Z4151,(R Z519 u9 9),(R Z519 u9 9)⟩,Z1604,Z2643,Z3534⟩,⟨Z776,(R u37 Z1880 37),Z2792,Z3789⟩,⟨Z1098,Z2222,(R u121 Z3026 121),Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4101,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1516,Z2420,Z3315⟩,⟨⟨(R Z593 u92 92),Z4167,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1647,Z2679,Z3617⟩,⟨Z808,(R u101 Z1934 101),Z2813,Z3858⟩,⟨(R u71 Z1172 71),Z2240,(R Z3099 u122 122),Z3979⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4118,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1546,Z2473,Z3372⟩,⟨Z652,Z1750,(R u37 Z2716 37),Z3689⟩,⟨(R u84 Z948 84),Z2025,Z2871,Z3883⟩,⟨(R u84 Z1220 84),(R Z2272 u106 106),Z3188,Z4035⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),(R Z4135 u106 106),(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1582,Z2580,Z3443⟩,⟨(R u71 Z739 71),Z1848,Z2764,Z3753⟩,⟨Z1027,(R u121 (R u73 Z2109 73) 121),Z2909,Z3943⟩,⟨Z1349,Z2329,Z3246,Z4055⟩⟩⟩,⟨⟨⟨⟨Z154,Z4076,Z154,Z154⟩,Z1476,Z2385,Z3301⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,Z1611,Z2648,Z3575⟩,⟨Z790,(R u101 Z1892 101),Z2796,Z3805⟩,⟨Z1123,Z2227,(R u121 Z3036 121),Z3966⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4106,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1530,Z2435,Z3324⟩,⟨(R Z598 u92 92),(R Z1655 u92 92),(R u84 Z2683 84),Z3633⟩,⟨Z864,(R u101 Z1940 101),Z2824,Z3864⟩,⟨Z1184,Z2254,(R (R Z3104 u92 92) u122 122),Z4005⟩⟩,⟨⟨⟨Z360,Z4123,Z360,Z360⟩,Z1555,Z2483,Z3385⟩,⟨Z675,Z1773,(R u101 Z2734 101),Z3708⟩,⟨(R u84 Z997 84),Z2031,Z2882,Z3895⟩,⟨(R u84 Z1225 84),(R u37 Z2278 37),Z3204,Z4040⟩⟩,⟨⟨⟨Z453,(R Z4139 u106 106),Z453,Z453⟩,Z1586,(R Z2592 u122 122),Z3452⟩,⟨(R u71 Z748 71),Z1853,Z2768,Z3757⟩,⟨Z1038,(R (R Z2191 u41 41) u59 59),(R u121 Z2936 121),Z3948⟩,⟨(R Z1366 u59 59),Z2341,Z3258,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1391 u89 89) u92 92),Z2347,Z3263⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4144,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1592,(R (R Z2616 u49 49) u59 59),Z3500⟩,⟨Z761,Z1866,Z2781,Z3762⟩,⟨Z1076,Z2203,(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3953⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4085 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1502,Z2401,Z3306⟩,⟨⟨Z569,Z4160,Z569,Z569⟩,(R Z1628 u64 64),Z2659,Z3589⟩,⟨Z800,Z1905,Z2803,Z3826⟩,⟨Z1151,Z2233,(R u121 Z3041 121),Z3972⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4111,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1537 90),(R Z2460 u64 64),Z3335⟩,⟨(R (R Z625 u5 5) u9 9),Z1712,(R u84 Z2688 84),Z3654⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1974 7) 37),Z2843,Z3875⟩,⟨Z1198,Z2259,(R u121 Z3142 121),Z4011⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4128,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1560,(R u121 Z2516 121),Z3427⟩,⟨(R u7 Z713 7),(R (R Z1817 u67 67) u97 97),(R u101 Z2745 101),Z3719⟩,⟨(R (R u84 Z1017 84) u92 92),Z2056,Z2887,(R Z3921 u106 106)⟩,⟨(R u90 Z1331 90),(R u101 Z2307 101),(R Z3210 u122 122),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4069,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1413,Z2369,Z3294⟩,⟨⟨Z500,Z4148,Z500,Z500⟩,Z1598,Z2632,Z3519⟩,⟨Z772,Z1870,Z2788,Z3776⟩,⟨Z1091,Z2219,(R u58 (R u57 Z2951 57) 58),Z3957⟩⟩,⟨⟨⟨Z264,Z4093,Z264,Z264⟩,Z1510,Z2411,Z3310⟩,⟨⟨Z583,Z4164,Z583,Z583⟩,(R Z1632 u64 64),Z2676,Z3614⟩,⟨Z804,(R u37 Z1912 37),Z2808,Z3831⟩,⟨(R u71 Z1165 71),Z2237,Z3084,Z3976⟩⟩,⟨⟨⟨Z334,(R Z4115 u106 106),Z334,Z334⟩,(R u90 Z1543 90),Z2465,Z3352⟩,⟨(R u73 Z638 73),Z1728,(R u84 Z2692 84),Z3665⟩,⟨Z935,(R u101 (R u71 Z2000 71) 101),Z2858,Z3880⟩,⟨(R u84 Z1215 84),Z2269,(R u121 Z3150 121),Z4015⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),(R Z4132 u106 106),(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1568,Z2541,Z3436⟩,⟨(R u7 Z723 7),Z1843,Z2755,Z3733⟩,⟨(R (R u84 Z1022 84) u92 92),Z2061,Z2905,Z3937⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2316 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4073,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1469 u25 25) u61 61),(R Z2380 u106 106),Z3298⟩,⟨⟨(R u73 Z522 73),Z4152,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1605,Z2644,Z3540⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z2793,Z3791⟩,⟨Z1099,Z2223,(R u121 Z3027 121),Z3963⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4103,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1520,Z2427,Z3319⟩,⟨(R Z595 u92 92),Z1648,(R u84 Z2680 84),Z3618⟩,⟨Z810,(R u101 Z1936 101),Z2815,Z3860⟩,⟨(R u71 Z1174 71),Z2241,(R (R Z3100 u92 92) u122 122),Z4000⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1550,Z2474,Z3373⟩,⟨Z653,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R Z2722 u49 49) u61 61),Z3690⟩,⟨(R u84 Z950 84),Z2026,Z2878,Z3884⟩,⟨(R u84 Z1221 84),(R Z2273 u106 106),Z3198,Z4036⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),(R Z4136 u106 106),(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1583,(R Z2588 u122 122),Z3445⟩,⟨(R u71 Z740 71),Z1849,Z2765,Z3754⟩,⟨Z1028,(R u58 Z2136 58),Z2910,Z3944⟩,⟨(R (R Z1363 u25 25) u59 59),Z2330,Z3247,(R Z4056 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z156,Z4077,Z156,Z156⟩,(R Z1495 u89 89),Z2388,Z3302⟩,⟨⟨(R u73 Z531 73),Z4156,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1612,Z2650,Z3577⟩,⟨Z791,(R u101 Z1895 101),Z2797,Z3806⟩,⟨Z1124,Z2228,(R u121 Z3037 121),Z3968⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4107,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u90 Z1531 90),(R Z2456 u64 64),Z3327⟩,⟨Z599,(R Z1657 u92 92),Z2684,Z3635⟩,⟨Z871,Z1958,Z2829,Z3866⟩,⟨Z1186,Z2255,(R u121 Z3132 121),Z4007⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4124,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1556,Z2484,Z3386⟩,⟨Z678,Z1791,(R u101 Z2736 101),Z3710⟩,⟨(R u84 Z999 84),Z2034,(R Z2883 u64 64),Z3897⟩,⟨(R u84 Z1226 84),(R u37 Z2285 37),(R Z3205 u122 122),(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z455,Z4140,Z455,Z455⟩,Z1588,(R Z2593 u122 122),Z3454⟩,⟨(R u71 Z749 71),Z1855,Z2769,Z3758⟩,⟨(R Z1046 u5 5),(R (R Z2193 u41 41) u59 59),(R u121 Z2937 121),Z3949⟩,⟨(R (R Z1367 u25 25) u59 59),Z2342,Z3259,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4065,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1400,Z2348,Z3291⟩,⟨⟨(R u90 Z478 90),Z4145,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1594,(R (R Z2618 u49 49) u59 59),Z3501⟩,⟨Z764,Z1867,Z2783,Z3763⟩,⟨Z1079,Z2205,(R u58 (R u57 Z2947 57) 58),Z3954⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4087,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1503,Z2404,Z3307⟩,⟨⟨Z570,Z4161,Z570,Z570⟩,(R Z1629 u64 64),Z2664,Z3591⟩,⟨Z801,(R u37 Z1906 37),Z2804,Z3827⟩,⟨(R u71 Z1158 71),Z2234,Z3052,Z3973⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4112,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u90 Z1538 90),(R Z2461 u64 64),Z3339⟩,⟨(R u73 Z626 73),Z1723,(R u84 Z2689 84),Z3656⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),Z2850,Z3876⟩,⟨Z1202,Z2266,(R u121 Z3143 121),Z4012⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4129,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1562,(R u121 Z2519 121),Z3432⟩,⟨(R u7 Z716 7),Z1818,Z2748,Z3721⟩,⟨(R (R u84 Z1018 84) u92 92),Z2057,Z2888,Z3927⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2310 101),Z3211,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4070 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1416 u20 20) u26 26),Z2371,Z3295⟩,⟨⟨Z503,Z4149,Z503,Z503⟩,Z1600,Z2641,Z3528⟩,⟨Z773,(R u37 Z1873 37),Z2790,Z3784⟩,⟨Z1092,Z2220,(R u58 (R u57 Z2952 57) 58),Z3958⟩⟩,⟨⟨⟨Z267,Z4097,Z267,Z267⟩,Z1514,Z2414,Z3311⟩,⟨⟨Z587,Z4165,Z587,Z587⟩,Z1635,(R u84 Z2677 84),Z3615⟩,⟨Z806,(R u101 Z1932 101),Z2810,Z3832⟩,⟨(R u71 Z1167 71),Z2238,Z3086,Z3977⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4116,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u90 Z1544 90),Z2466,Z3353⟩,⟨(R u73 Z644 73),Z1730,(R u84 Z2693 84),Z3666⟩,⟨(R Z938 u20 20),Z2011,Z2859,Z3881⟩,⟨Z1217,(R Z2270 u106 106),Z3158,Z4016⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),(R Z4133 u106 106),(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1569,(R Z2564 u49 49),Z3437⟩,⟨(R u71 Z733 71),Z1845,Z2757,Z3741⟩,⟨Z1023,(R u121 Z2102 121),Z2906,Z3939⟩,⟨Z1341,(R u101 Z2317 101),(R (R Z3236 u59 59) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R (R Z1470 u25 25) u61 61),Z2382,Z3299⟩,⟨⟨(R u73 Z523 73),Z4153,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1606,Z2645,Z3572⟩,⟨Z778,(R u101 Z1889 101),Z2794,Z3792⟩,⟨Z1102,Z2224,(R u121 Z3028 121),Z3964⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4104,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u90 Z1527 90),Z2430,Z3321⟩,⟨(R Z596 u92 92),Z1652,Z2681,Z3619⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),Z2817,Z3861⟩,⟨(R u71 Z1175 71),Z2242,(R (R Z3101 u92 92) u122 122),Z4001⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4120,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1553,Z2479,Z3382⟩,⟨Z673,(R (R (R Z1763 u66 66) u97 97) u106 106),(R u101 Z2729 101),Z3696⟩,⟨(R u84 Z952 84),Z2028,(R Z2880 u64 64),Z3885⟩,⟨Z1223,(R Z2275 u106 106),Z3199,Z4038⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),(R Z4137 u106 106),(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1584,(R Z2589 u122 122),Z3446⟩,⟨(R u71 Z745 71),Z1850,Z2766,Z3755⟩,⟨Z1032,(R Z2139 u41 41),Z2911,Z3945⟩,⟨(R (R Z1364 u25 25) u59 59),Z2333,Z3255,Z4057⟩⟩⟩,⟨⟨⟨⟨Z159,Z4078,Z159,Z159⟩,(R Z1496 u89 89),Z2389,Z3303⟩,⟨⟨(R u73 Z535 73),Z4157,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1617,Z2652,Z3578⟩,⟨Z794,(R u101 Z1896 101),Z2798,Z3808⟩,⟨Z1128,Z2230,(R u121 Z3038 121),Z3969⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4108,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 Z1532 90),Z2457,Z3328⟩,⟨Z602,(R Z1658 u92 92),Z2685,Z3651⟩,⟨Z883,(R u37 (R u7 Z1962 7) 37),Z2834,Z3868⟩,⟨Z1191,Z2256,(R u121 Z3136 121),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4125,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1557,Z2485,Z3390⟩,⟨Z681,Z1799,(R u101 Z2738 101),Z3712⟩,⟨(R u84 Z1000 84),Z2051,(R Z2884 u64 64),Z3905⟩,⟨(R u84 Z1227 84),(R u37 Z2291 37),(R Z3206 u122 122),Z4042⟩⟩,⟨⟨⟨Z458,Z4141,Z458,Z458⟩,Z1589,Z2594,Z3455⟩,⟨(R u71 Z751 71),Z1859,Z2771,Z3759⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2194 u41 41) u59 59),(R u121 Z2939 121),Z3950⟩,⟨(R (R Z1388 u89 89) u92 92),Z2343,Z3260,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1401,Z2358,Z3292⟩,⟨⟨Z493,Z4146,Z493,Z493⟩,Z1595,(R Z2619 u59 59),Z3503⟩,⟨Z770,Z1868,Z2784,Z3764⟩,⟨Z1082,Z2217,(R u58 (R u57 Z2948 57) 58),Z3955⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4089,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1504,Z2408,Z3308⟩,⟨⟨Z571,Z4162,Z571,Z571⟩,(R Z1630 u64 64),Z2674,Z3596⟩,⟨Z802,(R u37 Z1907 37),Z2806,Z3829⟩,⟨(R u71 Z1161 71),Z2235,(R (R Z3077 u59 59) u64 64),Z3974⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4113,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1539 90),Z2462,Z3341⟩,⟨(R u73 Z631 73),Z1724,Z2690,Z3658⟩,⟨Z930,(R u101 (R u71 Z1997 71) 101),Z2855,Z3877⟩,⟨Z1212,Z2267,(R u121 Z3144 121),Z4013⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1565,(R u121 Z2525 121),Z3433⟩,⟨(R u7 Z719 7),Z1831,Z2753,Z3722⟩,⟨(R (R u84 Z1020 84) u92 92),Z2059,Z2899,Z3933⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1447,Z2375,Z3296⟩,⟨⟨(R Z515 u9 9),Z4150,(R Z515 u9 9),(R Z515 u9 9)⟩,Z1603,Z2642,Z3531⟩,⟨Z774,(R u37 Z1879 37),Z2791,Z3787⟩,⟨Z1097,Z2221,(R u58 (R u57 Z2954 57) 58),Z3959⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4099,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1515,Z2418,Z3314⟩,⟨⟨Z590,Z4166,Z590,Z590⟩,Z1636,Z2678,Z3616⟩,⟨Z807,(R u101 Z1933 101),Z2811,Z3854⟩,⟨(R u71 Z1169 71),Z2239,Z3095,Z3978⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4117,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 Z1545 90),Z2468,Z3359⟩,⟨(R Z649 u69 69),Z1735,Z2700,Z3670⟩,⟨(R Z940 u20 20),Z2022,Z2862,Z3882⟩,⟨(R u84 Z1219 84),(R Z2271 u106 106),(R (R Z3182 u61 61) u64 64),Z4034⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),(R Z4134 u106 106),(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1581,Z2568,Z3439⟩,⟨(R u71 Z736 71),Z1846,Z2760,Z3752⟩,⟨Z1025,(R u121 (R u73 Z2106 73) 121),Z2907,Z3941⟩,⟨Z1347,Z2325,(R (R Z3237 u59 59) u61 61),Z4053⟩⟩⟩,⟨⟨⟨⟨Z152,Z4075,Z152,Z152⟩,Z1475,Z2383,Z3300⟩,⟨⟨Z525,Z4154,Z525,Z525⟩,Z1607,Z2647,Z3574⟩,⟨Z787,(R u101 Z1891 101),Z2795,Z3801⟩,⟨Z1117,Z2225,(R u121 Z3029 121),Z3965⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4105 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1529,Z2432,Z3322⟩,⟨(R Z597 u92 92),(R Z1654 u92 92),(R u84 Z2682 84),Z3620⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1939 101),Z2821,Z3863⟩,⟨Z1182,Z2243,(R (R Z3102 u92 92) u122 122),Z4002⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4121,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1554,Z2482,Z3384⟩,⟨Z674,Z1765,(R u101 Z2732 101),Z3707⟩,⟨(R (R Z969 u67 67) u81 81),Z2029,(R Z2881 u64 64),Z3886⟩,⟨Z1224,Z2276,Z3200,Z4039⟩⟩,⟨⟨⟨Z440,(R Z4138 u106 106),Z440,Z440⟩,Z1585,(R Z2591 u122 122),Z3449⟩,⟨(R u71 Z746 71),Z1852,Z2767,Z3756⟩,⟨Z1034,Z2170,(R u121 Z2935 121),Z3946⟩,⟨(R (R Z1365 u25 25) u59 59),Z2340,Z3257,Z4058⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z4079,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1498 u89 89),Z2392,Z3304⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,Z1623,Z2653,Z3579⟩,⟨Z795,(R u101 Z1901 101),Z2799,Z3820⟩,⟨(R u7 Z1145 7),Z2231,(R u121 Z3039 121),Z3970⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4109,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 Z1533 90),(R Z2458 u64 64),Z3331⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),(R u84 Z2686 84),Z3652⟩,⟨(R u90 (R u84 Z901 84) 90),(R u37 (R u7 Z1971 7) 37),Z2837,Z3873⟩,⟨Z1196,Z2257,(R u121 Z3137 121),Z4009⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4126,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1558,Z2486,Z3395⟩,⟨Z705,(R (R Z1813 u67 67) u97 97),(R u101 Z2740 101),Z3715⟩,⟨(R u84 Z1009 84),Z2054,(R Z2885 u64 64),Z3909⟩,⟨Z1228,(R (R Z2299 u41 41) u61 61),(R Z3207 u122 122),Z4043⟩⟩,⟨⟨⟨(R u73 Z467 73),Z4142,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1590,Z2601,Z3458⟩,⟨Z758,Z1862,Z2772,Z3760⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2195 u59 59),(R u121 Z2940 121),(R Z3951 u106 106)⟩,⟨(R (R Z1389 u89 89) u92 92),Z2344,Z3261,Z4062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
